//! `cargo xtask gen`: the generated Lean, written again from `spec-data/` and `external/` (spec 003
//! FR8). Each generator is a crate of its own with one program; this runs them all, and keeps the
//! `Gen/` directories to what they write.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::Command;

use anyhow::{Context as _, Result, bail, ensure};

use crate::cli::{Args, Verdict};
use crate::modules::{self, Module};
use crate::repo::{self, Repo};
use crate::tree::Tree;
use crate::{deps, gates, layout, lean, own_suites};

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
    /// The inputs that `<package> gen` reads. Its check can read more, of those that say `gen`.
    reads: Vec<String>,
    /// What `<package> gen --check` reads besides its data and its inputs: patterns of paths.
    checks: Vec<String>,
}

/// The main project's.
const GENERATORS: &[(&str, &[&str], bool, &[&str])] = &[
    ("unicode", &["lean/EcmaEngine/Gen/Unicode/"], false, &["unicode"]),
    // ECMA-262 and the texts of the web are in `spec-data/`. ECMA-262's own text says which operations a text that came after it can name. Of
    // a text whose words must not be here it writes nothing where that is not.
    ("notation", &["lean/Ecma/Gen/", "lean/Web/Gen/"], true, &["ecma262", "ecma404", "tc39-temporal"]),
    // What Node's own JavaScript asks of C++.
    ("node-source", &["lean/Node/Gen/"], false, &["node-source"]),
];

/// Every generator: those of the sub-projects are the crates that say so in their `Cargo.toml`.
fn generators(tree: &Tree) -> Result<Vec<Generator>> {
    let of_main = GENERATORS.iter().map(|&(package, writes, transcribes, reads)| Generator {
        package: package.to_string(),
        writes: writes.iter().map(|directory| directory.to_string()).collect(),
        transcribes,
        reads: reads.iter().map(|input| input.to_string()).collect(),
        checks: Vec::new(),
    });
    let of_crate = |own: layout::Crate| {
        let layout::Generates { writes, transcribes, reads, checks } = own.metadata.generates?;
        let folder = layout::folder(own.sub_project);
        let writes = vec![format!("{folder}{writes}")];
        let checks = checks.iter().map(|pattern| from_the_root(&folder, pattern)).collect();
        Some(Generator { package: own.name, writes, transcribes, reads, checks })
    };
    let all: Vec<Generator> = of_main.chain(layout::crates(tree)?.into_iter().filter_map(of_crate)).collect();
    write_apart(&all)?;
    Ok(all)
}

/// A pattern of `checks` in the crate of a sub-project: from its folder, or from the root of the repository with a `/` before it.
pub fn from_the_root(folder: &str, pattern: &str) -> String {
    pattern.strip_prefix('/').map_or_else(|| format!("{folder}{pattern}"), str::to_string)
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

/// The program of a generator, where Cargo puts it.
pub fn program(repo: &Repo, package: &str) -> PathBuf {
    repo.path("target/release").join(package)
}

/// The crates that generate Lean, each with the directories that it writes.
pub fn packages(tree: &Tree) -> Result<BTreeMap<String, Vec<String>>> {
    Ok(generators(tree)?.into_iter().map(|generator| (generator.package, generator.writes)).collect())
}

/// Have the programs of these packages, as this checkout has built them, write in another place, which has what they read; those that
/// don't, each with what it says.
pub fn write_in(repo: &Repo, place: &Repo, packages: &[&str]) -> Result<BTreeMap<String, String>> {
    let write = |package: &str| -> Result<Option<String>> {
        let program = program(repo, package);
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

/// The inputs that each generator reads to write, by its package.
pub fn reads(tree: &Tree) -> Result<BTreeMap<String, BTreeSet<String>>> {
    let of = |generator: Generator| (generator.package, generator.reads.into_iter().collect());
    Ok(generators(tree)?.into_iter().map(of).collect())
}

/// The library that a directory of generated modules is in.
fn library_of(directory: &str) -> &str {
    let inside = layout::inside(directory, "lean/").unwrap_or_default();
    inside.split('/').next().unwrap_or_default()
}

/// These libraries, and those that their modules import, however indirectly.
fn with_imports(modules: &[Module], libraries: &BTreeSet<String>) -> BTreeSet<String> {
    let mut of: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    for module in modules {
        let imports = lean::header(&module.text).imports.into_iter();
        let others = imports.map(|import| import.module.split('.').next().unwrap_or_default().to_string());
        of.entry(module.library()).or_default().extend(others.filter(|library| deps::is_library(library)));
    }
    let mut found = BTreeSet::new();
    let mut open: Vec<String> = libraries.iter().cloned().collect();
    while let Some(library) = open.pop() {
        if found.insert(library.clone()) {
            open.extend(of.get(library.as_str()).into_iter().flatten().cloned());
        }
    }
    found
}

/// The generators that write modules of one of these libraries.
fn of_libraries(generators: Vec<Generator>, libraries: &BTreeSet<String>) -> Vec<Generator> {
    let is_one = |generator: &Generator| {
        generator.writes.iter().any(|directory| libraries.contains(library_of(directory)))
    };
    generators.into_iter().filter(is_one).collect()
}

/// The inputs that these libraries and what they import are generated from, or every library without one.
pub fn inputs_of(repo: &Repo, libraries: &[String]) -> Result<BTreeSet<String>> {
    for name in libraries {
        let like = deps::libraries().find(|library| library.eq_ignore_ascii_case(name));
        let like = like.map_or(String::new(), |library| format!("; there is `{library}`"));
        ensure!(deps::is_library(name), "no library is called `{name}`{like}");
    }
    let mut generators = generators(&Tree::load(repo)?)?;
    if !libraries.is_empty() {
        let libraries = with_imports(&modules::load(repo)?, &libraries.iter().cloned().collect());
        generators = of_libraries(generators, &libraries);
    }
    Ok(generators.into_iter().flat_map(|generator| generator.reads).collect())
}

/// Write what these targets of Lake need, so that nobody has to have the inputs of the others: the modules of their libraries, and of
/// those that they import. Without one, and for a target that is no library, no module of one and no program, that is everything. What
/// no generator writes is removed, as `write` does.
pub fn write_for(repo: &Repo, targets: &[&str]) -> Result<Verdict> {
    let tree = Tree::load(repo)?;
    let library = |target: &&str| -> Result<Option<String>> {
        let name = target.trim_start_matches('+').split(':').next().unwrap_or_default();
        let module = own_suites::root(&tree, name)?.unwrap_or_else(|| name.to_string());
        let library = module.split('.').next().unwrap_or_default();
        Ok(deps::is_library(library).then(|| library.to_string()))
    };
    let libraries: Option<BTreeSet<String>> = targets.iter().map(library).collect::<Result<_>>()?;
    let Some(libraries) = libraries.filter(|libraries| !libraries.is_empty()) else { return write(repo) };
    let mut written = BTreeSet::new();
    loop {
        // What a generated module imports is known when it is there.
        let needed = with_imports(&modules::load(repo)?, &libraries);
        let mut next = of_libraries(generators(&tree)?, &needed);
        next.retain(|generator| written.insert(generator.package.clone()));
        if next.is_empty() {
            remove_left_over(repo, &generators(&tree)?)?;
            return Ok(Verdict::Pass);
        }
        if write_these(repo, &next)? == Verdict::Fail {
            return Ok(Verdict::Fail);
        }
    }
}

/// Write everything, and remove what no generator writes: git ignores generated files, so those of
/// another branch stay behind when the branch changes, and Lake would build them.
pub fn write(repo: &Repo) -> Result<Verdict> {
    let generators = generators(&Tree::load(repo)?)?;
    let verdict = write_these(repo, &generators)?;
    if verdict == Verdict::Pass {
        remove_left_over(repo, &generators)?;
    }
    Ok(verdict)
}

/// Have these generators write, all at the same time, each saying what it has to say in one piece.
fn write_these(repo: &Repo, generators: &[Generator]) -> Result<Verdict> {
    // Cargo builds one after the other in any case, and all of them at once is quicker.
    let mut build = repo::cargo(repo);
    build.args(["build", "--quiet", "--release"]);
    for generator in generators {
        build.args(["--package", &generator.package]);
    }
    if !repo::run(&mut build)? {
        println!("the generators do not build");
        return Ok(Verdict::Fail);
    }
    let mut good = true;
    for ended in at_once(repo, generators, &["gen"]) {
        let (verdict, said) = ended?;
        good &= verdict == Verdict::Pass;
        print!("{said}");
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
            "`{package} {}` could not run ({status}); `cargo xtask fetch {}` brings what it reads",
            args.join(" "),
            generator.reads.join(" ")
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

    /// spec 003 FR8, FR19: who builds some libraries needs the generators that write their modules, or those of a library that they import, and
    /// the inputs of these alone.
    #[test]
    fn a_library_needs_its_own_generators() {
        let modules = [
            ("lean/EcmaParse/A.lean", "import Ecma.Gen.A\nimport EcmaEngine.B"),
            ("lean/EcmaEngine/B.lean", "import Ecma.Notation\nimport Lean"),
            ("lean/Ecma/Gen/A.lean", ""),
            ("subprojects/crypto/lean/Crypto/A.lean", "import Protocol.Json"),
            ("subprojects/unicode/lean/Unicode/A.lean", "import Init"),
        ]
        .map(|(path, text)| Module::new(path, text));
        let set =
            |names: &[&str]| -> BTreeSet<String> { names.iter().map(|name| name.to_string()).collect() };
        let of = |names: &[&str]| -> Vec<String> {
            let libraries = with_imports(&modules, &set(names));
            let all = generators(&Tree::load(&Repo::find().unwrap()).unwrap()).unwrap();
            of_libraries(all, &libraries).into_iter().map(|generator| generator.package).collect()
        };
        assert_eq!(with_imports(&modules, &set(&["Crypto"])), set(&["Crypto", "Protocol"]));
        assert_eq!(with_imports(&modules, &set(&["EcmaParse"])), set(&["Ecma", "EcmaEngine", "EcmaParse"]));
        assert!(of(&["Crypto"]).is_empty());
        assert_eq!(of(&["EcmaParse"]), ["unicode", "notation"]);
        assert_eq!(of(&["Unicode", "Crypto"]), ["unicode-tables"]);
        assert_eq!(library_of("subprojects/unicode/lean/Unicode/Gen/"), "Unicode");

        let repo = Repo::find().unwrap();
        let inputs =
            |names: &[&str]| inputs_of(&repo, &names.iter().map(|name| name.to_string()).collect::<Vec<_>>());
        assert_eq!(inputs(&["Unicode"]).unwrap(), set(&["unicode"]));
        assert_eq!(inputs(&["Crypto"]).unwrap(), set(&[]));
        assert_eq!(inputs(&["Run"]).unwrap(), set(&["ecma262", "ecma404", "tc39-temporal", "unicode"]));
        assert!(inputs(&["Nothing"]).is_err());
        assert!(inputs(&["compression"]).unwrap_err().to_string().contains("there is `Compression`"));
        // What each reads is an input, and one that says so.
        let versions = versions::Versions::load(&repo.root).unwrap();
        for input in inputs(&[]).unwrap() {
            let found = versions.inputs().find(|(name, _)| *name == input);
            assert!(
                found.is_some_and(|(_, input)| input.used_by.iter().any(|line| line == "gen")),
                "{input}"
            );
        }
    }

    /// spec 003 FR8: a generator can write in several directories. All of them are its own, and none is in another one.
    #[test]
    fn a_generator_writes_in_directories_of_its_own() {
        let of = |package: &str, writes: &[&str]| Generator {
            package: package.to_string(),
            writes: writes.iter().map(|directory| directory.to_string()).collect(),
            transcribes: false,
            reads: Vec::new(),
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
