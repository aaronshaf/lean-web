//! `cargo xtask gen`: the generated Lean, written again from `spec-data/` and `external/` (spec 003
//! FR8). Each generator is a crate of its own with one program; this runs them all, and keeps the
//! `Gen/` directories to what they write.

use anyhow::{Context as _, Result, bail, ensure};

use crate::cli::{Args, Verdict};
use crate::repo::{self, Repo};
use crate::tree::Tree;
use crate::{layout, modules};

/// A crate whose program writes generated Lean. `<package> gen` writes it, and `<package> gen --check`
/// checks it; both exit with 0 when all is well, 1 when something is wrong, and 2 when they could not
/// run.
struct Generator {
    package: String,
    /// The directory it writes, which nothing else writes.
    writes: String,
    /// Whether it transcribes a standard: `<package> gen --coverage` lists the standard's clauses, and
    /// which are transcribed.
    transcribes: bool,
}

/// The main project's.
const GENERATORS: &[(&str, &str, bool)] =
    &[("unicode", "lean/EcmaEngine/Gen/Unicode/", false), ("notation", "lean/Ecma/Gen/", true)];

/// Every generator: those of the sub-projects are the crates that say so in their `Cargo.toml`.
fn generators(tree: &Tree) -> Result<Vec<Generator>> {
    let of_main = GENERATORS.iter().map(|&(package, writes, transcribes)| Generator {
        package: package.to_string(),
        writes: writes.to_string(),
        transcribes,
    });
    let of_crate = |own: layout::Crate| {
        let layout::Generates { writes, transcribes } = own.metadata.generates?;
        let writes = format!("{}{writes}", layout::folder(own.sub_project));
        Some(Generator { package: own.name, writes, transcribes })
    };
    let all: Vec<Generator> = of_main.chain(layout::crates(tree)?.into_iter().filter_map(of_crate)).collect();
    for Generator { package, writes, .. } in &all {
        ensure!(
            is_generated(writes) && writes.ends_with('/'),
            "{package} writes {writes}, which is no `Gen/`"
        );
        let mut others = all.iter().filter(|other| other.package != *package);
        if let Some(other) = others.find(|other| other.writes.starts_with(writes)) {
            bail!("{package} and {} write to one place", other.package);
        }
    }
    Ok(all)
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
    let mut good = if args.flag("check") { check(repo)? } else { write(repo)? } == Verdict::Pass;
    if args.flag("coverage") {
        for generator in generators(&Tree::load(repo)?)?.iter().filter(|g| g.transcribes) {
            good &= run(repo, generator, &["gen", "--coverage"])? == Verdict::Pass;
        }
    }
    Ok(Verdict::pass_if(good))
}

/// Write everything, and remove what no generator writes: git ignores generated files, so those of
/// another branch stay behind when the branch changes, and Lake would build them.
pub fn write(repo: &Repo) -> Result<Verdict> {
    let generators = generators(&Tree::load(repo)?)?;
    for generator in &generators {
        if run(repo, generator, &["gen"])? == Verdict::Fail {
            return Ok(Verdict::Fail);
        }
    }
    let modules = modules::load(repo)?;
    for path in modules.iter().map(|m| m.path.as_str()).filter(|path| is_left_over(path, &generators)) {
        std::fs::remove_file(repo.path(path)).with_context(|| format!("removing {path}"))?;
        println!("{path}: removed, since no generator writes it");
    }
    Ok(Verdict::Pass)
}

/// Write everything, then have each generator check what is there: that writing it again gives the same
/// bytes, and what else it promises. They do so at the same time, and each says what it has to say in one piece.
pub fn check(repo: &Repo) -> Result<Verdict> {
    if write(repo)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    let mut wrong = Vec::new();
    let generators = generators(&Tree::load(repo)?)?;
    let said: Vec<Result<(Verdict, String)>> = std::thread::scope(|scope| {
        let check = |generator| scope.spawn(move || said(repo, generator, &["gen", "--check"]));
        let running: Vec<_> = generators.iter().map(check).collect();
        running.into_iter().map(|one| one.join().expect("no check panics")).collect()
    });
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
    is_generated(path) && !generators.iter().any(|generator| path.starts_with(&generator.writes))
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
            assert!(writes.starts_with(layout::part(&source).0), "{source} writes {writes}");
            let ignored = repo::run(repo.command("git").args(["check-ignore", "--quiet", writes])).unwrap();
            assert!(ignored, "git does not ignore {writes}");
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
        assert_eq!(with("lean/Net/Gen/").unwrap(), "subprojects/net/lean/Net/Gen/");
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
