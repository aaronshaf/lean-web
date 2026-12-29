//! `cargo xtask gen`: the generated Lean, written again from `spec-data/` and `external/` (spec 003
//! FR8). Each generator is a crate of its own with one program; this runs them all, and keeps the
//! `Gen/` directories to what they write.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::Command;

use anyhow::{Context as _, Result, bail, ensure};

use crate::cli::{Args, Verdict};
use crate::repo::{self, Repo};
use crate::tree::Tree;
use crate::{gates, layout, modules};

/// A crate whose program writes generated Lean. `<package> gen` writes it, and `<package> gen --check`
/// checks it; both exit with 0 when all is well, 1 when something is wrong, and 2 when they could not
/// run.
struct Generator {
    package: String,
    /// The directories it writes, which nothing else writes.
    writes: Vec<String>,
    /// Whether it transcribes a standard: `<package> gen --coverage` lists the standard's clauses, and
    /// which are transcribed.
    transcribes: bool,
    /// What `<package> gen --check` reads besides its data and its inputs: patterns of paths.
    checks: Vec<String>,
}

/// The main project's.
const GENERATORS: &[(&str, &[&str], bool)] =
    &[("unicode", &["lean/EcmaEngine/Gen/Unicode/"], false), ("notation", &["lean/Ecma/Gen/"], true)];

/// Every generator: those of the sub-projects are the crates that say so in their `Cargo.toml`.
fn generators(tree: &Tree) -> Result<Vec<Generator>> {
    let of_main = GENERATORS.iter().map(|&(package, writes, transcribes)| Generator {
        package: package.to_string(),
        writes: writes.iter().map(|directory| directory.to_string()).collect(),
        transcribes,
        checks: Vec::new(),
    });
    let of_crate = |own: layout::Crate| {
        let layout::Generates { writes, transcribes, checks } = own.metadata.generates?;
        let folder = layout::folder(own.sub_project);
        let writes = vec![format!("{folder}{writes}")];
        let checks = checks.iter().map(|pattern| format!("{folder}{pattern}")).collect();
        Some(Generator { package: own.name, writes, transcribes, checks })
    };
    let all: Vec<Generator> = of_main.chain(layout::crates(tree)?.into_iter().filter_map(of_crate)).collect();
    write_apart(&all)?;
    Ok(all)
}

/// An error when a directory is no `Gen/`, or when one is written twice or inside of another one.
fn write_apart(all: &[Generator]) -> Result<()> {
    let written: Vec<(&str, &str)> = all
        .iter()
        .flat_map(|generator| {
            generator.writes.iter().map(|writes| (generator.package.as_str(), writes.as_str()))
        })
        .collect();
    for (i, (package, writes)) in written.iter().enumerate() {
        ensure!(
            is_generated(writes) && writes.ends_with('/'),
            "{package} writes {writes}, which is no `Gen/`"
        );
        let mut others = written.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, other)| other);
        if let Some((other, inside)) = others.find(|(_, other)| other.starts_with(writes)) {
            bail!("{other} writes {inside}, and {package} writes {writes}: that is one place");
        }
    }
    Ok(())
}

/// The programs that generate Lean: each package, and where its `main.rs` is, in `crates/` or in that of a
/// sub-project.
#[cfg(test)]
pub fn sources(tree: &Tree) -> Vec<(String, String)> {
    let find = |package: String| {
        let main = format!("{package}/src/main.rs");
        let path = layout::under(tree, "crates/").find(|(_, inside)| *inside == main);
        let path = path.unwrap_or_else(|| panic!("no program {package}")).0.to_string();
        (package, path)
    };
    generators(tree).unwrap().into_iter().map(|generator| find(generator.package)).collect()
}

pub fn generate(repo: &Repo, args: &Args) -> Result<Verdict> {
    let mut good = if args.flag("check") { check(repo, None)? } else { write(repo)? } == Verdict::Pass;
    if args.flag("coverage") {
        for generator in generators(&Tree::load(repo)?)?.iter().filter(|g| g.transcribes) {
            good &= run(repo, generator, &["gen", "--coverage"])? == Verdict::Pass;
        }
    }
    Ok(Verdict::pass_if(good))
}

/// Where the crates of the generators are, and those of this project that they are built from by the lock file, each with a `/` at the end.
pub fn directories(tree: &Tree) -> Result<BTreeSet<String>> {
    let crates: BTreeMap<String, String> =
        layout::all_crates(tree)?.into_iter().map(|own| (own.name, own.directory)).collect();
    let lock = tree.files.get("Cargo.lock").context("no Cargo.lock")?;
    let lock: toml::Table = lock.parse().context("reading Cargo.lock")?;
    let needs = |package: &str| -> Vec<String> {
        let all = lock.get("package").and_then(toml::Value::as_array).into_iter().flatten();
        let own = all.filter(|entry| entry.get("name").and_then(toml::Value::as_str) == Some(package));
        let needs = own.filter_map(|entry| entry.get("dependencies")?.as_array()).flatten();
        // `serde`, or `serde 1.0.219` where there are several.
        needs.filter_map(|one| one.as_str()?.split(' ').next()).map(str::to_string).collect()
    };
    let mut open: Vec<String> = generators(tree)?.into_iter().map(|generator| generator.package).collect();
    let mut found = BTreeSet::new();
    while let Some(package) = open.pop() {
        let directory = crates.get(&package).with_context(|| format!("no crate {package}"))?;
        if found.insert(directory.clone()) {
            open.extend(needs(&package).into_iter().filter(|name| crates.contains_key(name)));
        }
    }
    Ok(found)
}

/// The crates that generate Lean whose check reads one of these files, though it writes nothing from it.
pub fn holding(tree: &Tree, files: &[String]) -> Result<BTreeSet<String>> {
    let reads = |generator: &Generator| {
        files.iter().any(|path| generator.checks.iter().any(|pattern| gates::matches(pattern, path)))
    };
    Ok(generators(tree)?.into_iter().filter(reads).map(|generator| generator.package).collect())
}

/// The crates that generate Lean, each with the directories that it writes.
pub fn packages(tree: &Tree) -> Result<BTreeMap<String, Vec<String>>> {
    Ok(generators(tree)?.into_iter().map(|generator| (generator.package, generator.writes)).collect())
}

/// Have the programs of these packages, as this checkout has built them, write in another place, which has what they read; those that
/// don't, each with what it says.
pub fn write_in(repo: &Repo, place: &Repo, packages: &[&str]) -> Result<BTreeMap<String, String>> {
    let write = |package: &str| -> Result<Option<String>> {
        let program = repo.path("target/release").join(package);
        ensure!(program.is_file(), "{} is not built: `cargo xtask gen` builds it", program.display());
        let output = Command::new(&program).arg("gen").current_dir(&place.root).output();
        let output = output.with_context(|| format!("running {package}"))?;
        let said = String::from_utf8_lossy(&output.stderr).trim().to_string();
        Ok((!output.status.success()).then_some(said))
    };
    let ended: Vec<Result<Option<String>>> = std::thread::scope(|scope| {
        let running: Vec<_> = packages.iter().map(|package| scope.spawn(move || write(package))).collect();
        running.into_iter().map(|one| one.join().expect("no generator panics here")).collect()
    });
    let ended =
        packages.iter().zip(ended).map(|(package, ended)| Ok(ended?.map(|why| (package.to_string(), why))));
    Ok(ended.collect::<Result<Vec<_>>>()?.into_iter().flatten().collect())
}

/// Write everything, and remove what no generator writes: git ignores generated files, so those of
/// another branch stay behind when the branch changes, and Lake would build them. All generators write at the same time,
/// and each says what it has to say in one piece.
pub fn write(repo: &Repo) -> Result<Verdict> {
    let generators = generators(&Tree::load(repo)?)?;
    // Cargo builds one after the other in any case, and all of them at once is quicker.
    let mut build = repo::cargo(repo);
    build.args(["build", "--quiet", "--release"]);
    for generator in &generators {
        build.args(["--package", &generator.package]);
    }
    if !repo::run(&mut build)? {
        println!("the generators do not build");
        return Ok(Verdict::Fail);
    }
    let mut good = true;
    for ended in at_once(repo, &generators, &["gen"]) {
        let (verdict, said) = ended?;
        good &= verdict == Verdict::Pass;
        print!("{said}");
    }
    if good {
        remove_left_over(repo, &generators)?;
    }
    Ok(Verdict::pass_if(good))
}

/// What each of these generators finds and says, all running at the same time.
fn at_once(repo: &Repo, generators: &[Generator], args: &[&str]) -> Vec<Result<(Verdict, String)>> {
    std::thread::scope(|scope| {
        let start = |generator| scope.spawn(move || said(repo, generator, args));
        let running: Vec<_> = generators.iter().map(start).collect();
        running.into_iter().map(|one| one.join().expect("no generator panics here")).collect()
    })
}

/// How a generator is run in another tree.
pub enum Program {
    /// By that tree's own cargo, which builds it.
    Built(Command),
    /// One that is built.
    There(PathBuf),
}

/// Have generators write in another tree, each with the directories that it writes, saying nothing; an error when one does not. What an
/// earlier commit wrote there goes first: it can be what no generator writes now.
pub fn write_there(
    tree: &Repo,
    generators: &[(String, Vec<String>)],
    program: &dyn Fn(&str) -> Program,
) -> Result<()> {
    for (package, writes) in generators {
        for directory in writes.iter().map(|writes| tree.path(writes)).filter(|directory| directory.is_dir())
        {
            std::fs::remove_dir_all(&directory)
                .with_context(|| format!("removing {}", directory.display()))?;
        }
        let mut command = match program(package) {
            Program::Built(mut cargo) => {
                cargo.args(["run", "--quiet", "--release", "--package", package, "--"]);
                cargo
            }
            Program::There(path) => Command::new(path),
        };
        command.current_dir(&tree.root).arg("gen");
        repo::output(&mut command)?;
    }
    Ok(())
}

/// The same for every generator of a tree, by its own cargo.
pub fn write_quietly(tree: &Repo, cargo: &dyn Fn() -> Command) -> Result<()> {
    let own: Vec<_> = packages(&Tree::load(tree)?)?.into_iter().collect();
    write_there(tree, &own, &|_| Program::Built(cargo()))
}

/// Write everything in this checkout, for a command that is about something else. It says nothing; an error has what a generator said.
pub fn write_silently(repo: &Repo) -> Result<()> {
    let generators = generators(&Tree::load(repo)?)?;
    for said in at_once(repo, &generators, &["gen"]) {
        let (verdict, text) = said?;
        ensure!(verdict == Verdict::Pass, "a generator does not write:\n{text}");
    }
    remove_left_over(repo, &generators)
}

fn remove_left_over(repo: &Repo, generators: &[Generator]) -> Result<()> {
    let modules = modules::load(repo)?;
    for path in modules.iter().map(|m| m.path.as_str()).filter(|path| is_left_over(path, generators)) {
        std::fs::remove_file(repo.path(path)).with_context(|| format!("removing {path}"))?;
        println!("{path}: removed, since no generator writes it");
    }
    Ok(())
}

/// Write everything, then have each generator, or each of these, check what is there: that writing it again gives the same
/// bytes, and what else it promises. They do so at the same time, and each says what it has to say in one piece.
pub fn check(repo: &Repo, these: Option<&BTreeSet<String>>) -> Result<Verdict> {
    if write(repo)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    let mut wrong = Vec::new();
    let mut generators = generators(&Tree::load(repo)?)?;
    generators.retain(|generator| these.is_none_or(|these| these.contains(&generator.package)));
    let said = at_once(repo, &generators, &["gen", "--check"]);
    for (generator, said) in generators.iter().zip(said) {
        let (verdict, text) = said?;
        print!("{text}");
        if verdict == Verdict::Fail {
            wrong.push(generator.package.as_str());
        }
    }
    let all: Vec<&str> = generators.iter().map(|g| g.package.as_str()).collect();
    println!("gen: {} checked", all.join(", "));
    if !wrong.is_empty() {
        println!("gen: WRONG: {}", wrong.join(", "));
    }
    Ok(Verdict::pass_if(wrong.is_empty()))
}

/// Whether a file is generated, by where it is: git ignores those.
pub fn is_generated(path: &str) -> bool {
    layout::inside(path, "lean/").is_some_and(|inside| inside.contains("/Gen/"))
}

fn is_left_over(path: &str, generators: &[Generator]) -> bool {
    let mut written = generators.iter().flat_map(|generator| &generator.writes);
    is_generated(path) && !written.any(|directory| path.starts_with(directory))
}

fn command(repo: &Repo, generator: &Generator, args: &[&str]) -> std::process::Command {
    let mut command = repo::cargo(repo);
    command.args(["run", "--quiet", "--release", "--package", generator.package.as_str(), "--"]).args(args);
    command
}

fn run(repo: &Repo, generator: &Generator, args: &[&str]) -> Result<Verdict> {
    verdict(generator, args, command(repo, generator, args).status().context("running cargo")?)
}

/// What a generator finds, and what it says.
fn said(repo: &Repo, generator: &Generator, args: &[&str]) -> Result<(Verdict, String)> {
    let output = command(repo, generator, args).output().context("running cargo")?;
    let text =
        [output.stdout, output.stderr].map(|text| String::from_utf8_lossy(&text).into_owned()).concat();
    let verdict = verdict(generator, args, output.status).with_context(|| text.clone())?;
    Ok((verdict, text))
}

fn verdict(generator: &Generator, args: &[&str], status: std::process::ExitStatus) -> Result<Verdict> {
    let package = generator.package.as_str();
    match status.code() {
        Some(0) => Ok(Verdict::Pass),
        Some(1) => Ok(Verdict::Fail),
        _ => bail!(
            "`{package} {}` could not run ({status}); `cargo xtask fetch` brings its inputs",
            args.join(" ")
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR8, spec 060 FR4: a generator is a program of this repository, and the directory it writes is one
    /// that git ignores. One of a sub-project writes in its own folder.
    #[test]
    fn generators_exist_and_write_ignored_files() {
        let repo = Repo::find().unwrap();
        let tree = Tree::load(&repo).unwrap();
        for (Generator { writes, .. }, (_, source)) in generators(&tree).unwrap().iter().zip(sources(&tree)) {
            for directory in writes {
                assert!(directory.starts_with(layout::part(&source).0), "{source} writes {directory}");
                let mut git = repo.command("git");
                let ignored = repo::run(git.args(["check-ignore", "--quiet", directory])).unwrap();
                assert!(ignored, "git does not ignore {directory}");
            }
        }
    }

    /// spec 003 FR8: what is in a `Gen/` directory and no generator writes is left over from another
    /// branch; nothing else is.
    #[test]
    fn only_unowned_generated_files_are_left_over() {
        for (path, expected) in [
            ("lean/EcmaEngine/Gen/Unicode/Identifiers.lean", false),
            ("lean/EcmaEngine/Gen/Unicodes/Identifiers.lean", true),
            ("lean/EcmaEngine/Gen/Old.lean", true),
            ("lean/Nowhere/Gen/A/B.lean", true),
            ("lean/EcmaEngine/Unicode/Identifiers.lean", false),
            ("lean/EcmaEngine/Generic/A.lean", false),
            ("subprojects/net/lean/Net/Gen/A.lean", true),
        ] {
            assert_eq!(is_left_over(path, &generators(&Tree::default()).unwrap()), expected, "{path}");
        }
    }

    /// spec 003 FR8: a generator can write in several directories. All of them are its own, and none is in another one.
    #[test]
    fn a_generator_writes_in_directories_of_its_own() {
        let of = |package: &str, writes: &[&str]| Generator {
            package: package.to_string(),
            writes: writes.iter().map(|directory| directory.to_string()).collect(),
            transcribes: false,
            checks: Vec::new(),
        };
        let both = of("notation", &["lean/Ecma/Gen/", "lean/Web/Gen/"]);
        assert!(write_apart(&[both, of("unicode", &["lean/EcmaEngine/Gen/Unicode/"])]).is_ok());
        for wrong in [
            &["lean/Ecma/Gen/", "lean/Ecma/Gen/Es2026/"][..],
            &["lean/Ecma/Gen/", "lean/Ecma/Gen/"],
            &["lean/Web/"],
        ] {
            assert!(write_apart(&[of("notation", wrong)]).is_err(), "{wrong:?}");
        }
        let all = [of("notation", &["lean/Ecma/Gen/", "lean/Web/Gen/"])];
        let shared = of("unicode", &["lean/Web/Gen/Unicode/"]);
        assert!(write_apart(&[of("notation", &["lean/Ecma/Gen/", "lean/Web/Gen/"]), shared]).is_err());
        assert!(!is_left_over("lean/Web/Gen/Dom.lean", &all) && !is_left_over("lean/Ecma/Gen/A.lean", &all));
        assert!(is_left_over("lean/Host/Gen/A.lean", &all));
    }

    /// spec 060 FR3, spec 003 FR8: a crate of a sub-project is a generator when it says so, and writes in a `Gen/`
    /// of its folder that nobody else writes.
    #[test]
    fn a_crate_says_that_it_generates() {
        let manifest = |name: &str, writes: &str| {
            format!("[package]\nname = \"{name}\"\n[package.metadata.gen]\nwrites = \"{writes}\"\n")
        };
        let with = |writes: &str| {
            let manifest = manifest("tables", writes);
            let tree = Tree::of(&[("subprojects/net/crates/tables/Cargo.toml", &manifest)]);
            generators(&tree).map(|all| all.last().unwrap().writes.clone())
        };
        assert_eq!(with("lean/Net/Gen/").unwrap(), ["subprojects/net/lean/Net/Gen/"]);
        assert!(with("lean/Net/Tables/").is_err() && with("lean/Net/Gen").is_err());
        let (one, other) = (manifest("a", "lean/Net/Gen/"), manifest("b", "lean/Net/Gen/Dns/"));
        let one = ("subprojects/net/crates/a/Cargo.toml", one.as_str());
        let other = ("subprojects/net/crates/b/Cargo.toml", other.as_str());
        assert!(generators(&Tree::of(&[one, other])).is_err());
        let all = generators(&Tree::of(&[one])).unwrap();
        assert!(!is_left_over("subprojects/net/lean/Net/Gen/A.lean", &all));
        assert!(is_left_over("subprojects/fonts/lean/Fonts/Gen/A.lean", &all));
    }
}
