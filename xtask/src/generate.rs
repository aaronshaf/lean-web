//! `cargo xtask gen`: the generated Lean, written again from `spec-data/` and `external/` (spec 003
//! FR8). Each generator is a crate of its own with one program; this runs them all, and keeps the
//! `Gen/` directories to what they write.

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

use anyhow::{Context as _, Result, bail, ensure};

use crate::cli::{Args, Verdict};
use crate::modules::{self, Module};
use crate::programs::Programs;
use crate::reach::Differences;
use crate::remembered::{Own, Remembered};
use crate::repo::{self, Repo};
use crate::tree::Tree;
use crate::{deps, gates, layout, lean, own_suites, readmes};
use processors::in_parallel;
use versions::{DEFAULT_SET, Versions};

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

impl Generator {
    /// What has to be known of it to say whether it has written already.
    fn own(&self) -> Own<'_> {
        Own { package: &self.package, writes: &self.writes, reads: &self.reads }
    }
}

/// The main project's.
const GENERATORS: &[(&str, &[&str], bool, &[&str])] = &[
    ("unicode", &["lean/EcmaEngine/Gen/Unicode/"], false, &["unicode"]),
    // ECMA-262 and the texts of the web are in `spec-data/`. The grammar of Web IDL is taken from its page, and the names, labels and indexes of the Encoding Standard from its page and the
    // files beside it. ECMA-262's own text says which operations a text that came after it can name. Of a text whose words must not be here it writes nothing where that is not.
    (
        "notation",
        &["lean/Ecma/Gen/", "lean/Web/Gen/", "lean/Intl/Gen/"],
        true,
        &[
            "ecma262",
            "ecma262-draft",
            "ecma402",
            "ecma404",
            "encoding",
            "tc39-await-dictionary",
            "tc39-defer-import-eval",
            "tc39-error-capturestacktrace",
            "tc39-error-stack-accessor",
            "tc39-import-text",
            "tc39-intl-era-monthcode",
            "tc39-regexp-buffer-boundaries",
            "tc39-temporal",
            "webidl",
        ],
    ),
    // What Node's own JavaScript asks of C++.
    ("node-source", &["lean/Node/Gen/"], false, &["node-source"]),
];

/// Every generator: those above, and the crates of the main project and of the sub-projects that say so in their `Cargo.toml`.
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
        // The main project's own folder is the root.
        let folder = if own.sub_project.is_empty() { String::new() } else { layout::folder(own.sub_project) };
        let writes = vec![format!("{folder}{writes}")];
        let checks = checks.iter().map(|pattern| from_the_root(&folder, pattern)).collect();
        Some(Generator { package: own.name, writes, transcribes, reads, checks })
    };
    let all: Vec<Generator> =
        of_main.chain(layout::all_crates(tree)?.into_iter().filter_map(of_crate)).collect();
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
        let (programs, args) = (Programs::build(repo)?, ["gen", "--coverage"]);
        for generator in generators(&Tree::load(repo)?)?.iter().filter(|g| g.transcribes) {
            let status = programs.command(&generator.package).args(args).status().context("starting it")?;
            good &= verdict(generator, &args, status)? == Verdict::Pass;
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

/// Have the programs of these packages write in another place, which has what they read; those that don't, each with what it says.
pub fn write_in(programs: &Programs, place: &Repo, packages: &[&str]) -> Result<BTreeMap<String, String>> {
    let write = |package: &str| -> Result<Option<String>> {
        let output = programs.command(package).arg("gen").current_dir(&place.root).output();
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
pub fn library_of(directory: &str) -> &str {
    let inside = layout::inside(directory, "lean/").unwrap_or_default();
    inside.split('/').next().unwrap_or_default()
}

/// The libraries that the modules of each library import.
fn imports_of(modules: &[Module]) -> BTreeMap<&str, BTreeSet<String>> {
    let mut of: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    for module in modules {
        let imports = lean::header(&module.text).imports.into_iter();
        let others = imports.map(|import| import.module.split('.').next().unwrap_or_default().to_string());
        of.entry(module.library()).or_default().extend(others.filter(|library| deps::is_library(library)));
    }
    of
}

/// These libraries, and those that their modules import, however indirectly.
fn with_imports(of: &BTreeMap<&str, BTreeSet<String>>, libraries: &BTreeSet<String>) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    let mut open: Vec<String> = libraries.iter().cloned().collect();
    while let Some(library) = open.pop() {
        if found.insert(library.clone()) {
            open.extend(of.get(library.as_str()).into_iter().flatten().cloned());
        }
    }
    found
}

/// What is not made here: libraries whose text nobody can fetch, for each person gets a copy of their own (`by-hand`), and what imports them.
#[derive(Debug, Default)]
pub struct Lacking {
    /// Each input that is not here, with what is said of it.
    inputs: BTreeMap<String, String>,
    pub libraries: BTreeSet<String>,
    /// The generators that do not write.
    packages: BTreeSet<String>,
}

impl Lacking {
    /// What to say of a check that goes without them; nothing when everything is here.
    pub fn says(&self) -> Option<String> {
        let inputs: Vec<&str> = self.inputs.values().map(String::as_str).collect();
        let libraries: Vec<&str> = self.libraries.iter().map(String::as_str).collect();
        (!self.inputs.is_empty()).then(|| {
            format!(
                "without {}, made from texts that are not here ({})",
                libraries.join(", "),
                inputs.join("; ")
            )
        })
    }

    /// Leave in a file which libraries are not made: the readers of texts ask for the modules that others import.
    fn say_to_readers(&self, repo: &Repo) -> Result<()> {
        let said = repo.path(units::NOT_MADE);
        std::fs::create_dir_all(said.parent().context("a file is in a directory")?)?;
        let libraries: String = self.libraries.iter().map(|library| format!("{library}\n")).collect();
        std::fs::write(&said, libraries).with_context(|| format!("writing {}", said.display()))
    }

    /// Whether this executable of Lake cannot be built here.
    pub fn has_program(&self, tree: &Tree, executable: &str) -> Result<bool> {
        if self.libraries.is_empty() {
            return Ok(false);
        }
        let root = own_suites::root(tree, executable)?.unwrap_or_default();
        Ok(self.libraries.contains(root.split('.').next().unwrap_or_default()))
    }

    /// Whether this generator does not write here.
    pub fn has(&self, package: &str) -> bool {
        self.packages.contains(package)
    }

    /// The libraries that cannot be made here and are what a change is about, so that nobody would check it: it is in them, in what writes them,
    /// in how Lake builds them, or in a suite, a comparison or an example that runs them. What only reaches them, such as a crate that others
    /// are built from too or a library that they import, is told and is no part of this.
    pub fn of_change(&self, tree: &Tree, changed: &Differences) -> Result<BTreeSet<String>> {
        if self.libraries.is_empty() {
            return Ok(BTreeSet::new());
        }
        let has = |start: &str| changed.files.iter().any(|path| path.starts_with(start));
        let first = |module: &str| module.split('.').next().unwrap_or_default().to_string();
        let mut found: BTreeSet<String> = changed.lake.libraries.clone();
        found.extend(changed.lake.programs.values().map(|root| first(root)));
        let is_module = |path: &&String| path.ends_with(".lean") && layout::inside(path, "lean/").is_some();
        found.extend(
            changed.files.iter().filter(is_module).map(|path| Module::new(path, "").library().to_string()),
        );
        let crates: BTreeMap<String, String> =
            layout::all_crates(tree)?.into_iter().map(|own| (own.name, own.directory)).collect();
        let all = generators(tree)?;
        for generator in all.iter().filter(|generator| self.has(&generator.package)) {
            let folder = generator.writes.first().map_or("", |writes| layout::part(writes).0);
            // What it generates from beside its inputs, but for what is of a text that only another one reads.
            let is_data = |path: &String| {
                let Some((text, _)) =
                    path.strip_prefix(&format!("{folder}spec-data/")).and_then(|rest| rest.split_once('/'))
                else {
                    return false;
                };
                let reads = |generator: &Generator| generator.reads.iter().any(|input| input == text);
                reads(generator) || !folder.is_empty() && !all.iter().any(reads)
            };
            if crates.get(&generator.package).is_some_and(|directory| has(directory))
                || changed.files.iter().any(is_data)
                || generator.reads.iter().any(|input| changed.inputs.contains(input))
            {
                found.extend(generator.writes.iter().map(|writes| library_of(writes).to_string()));
            }
        }
        for own in layout::crates(tree)? {
            let folder = layout::folder(own.sub_project);
            // The tests of a folder with other libraries can be theirs.
            let is_whole = layout::libraries(&folder).iter().all(|library| self.libraries.contains(*library));
            let of_suites = own.metadata.suites.iter().map(|(name, suite)| (name, &suite.runner));
            let of_comparisons = own.metadata.comparisons.iter().map(|(name, one)| (name, &one.runner));
            for (name, runner) in of_suites.chain(of_comparisons) {
                let expected = format!("{folder}tests/expectations/{name}/");
                if has(&own.directory) || has(&expected) || is_whole && has(&format!("{folder}tests/")) {
                    found.extend(own_suites::root(tree, runner)?.map(|root| first(&root)));
                }
            }
        }
        for path in changed.files.iter().filter(|path| path.ends_with("README.md")) {
            found.extend(readmes::libraries_of(tree, path));
        }
        found.retain(|library| self.libraries.contains(library));
        Ok(found)
    }

    /// An error when one of these libraries cannot be made here.
    pub fn refuse(&self, libraries: &BTreeSet<String>) -> Result<()> {
        let wanted: Vec<&str> = libraries.intersection(&self.libraries).map(String::as_str).collect();
        let how: Vec<&str> = self.inputs.values().map(String::as_str).collect();
        ensure!(wanted.is_empty(), "{} needs a text that is not here: {}", wanted.join(", "), how.join("; "));
        Ok(())
    }
}

/// The inputs that people get by hand.
fn by_hand(versions: &Versions) -> BTreeSet<String> {
    let is_one = |pin: &versions::Version| pin.by_hand.is_some();
    versions
        .inputs()
        .filter(|(_, input)| input.versions.values().any(is_one))
        .map(|(name, _)| name.to_string())
        .collect()
}

/// These libraries, and those that import one of them, however indirectly.
fn with_importers(modules: &[Module], libraries: BTreeSet<String>) -> BTreeSet<String> {
    let of = imports_of(modules);
    let all: BTreeSet<String> =
        of.keys().map(|library| library.to_string()).chain(libraries.iter().cloned()).collect();
    let has_one = |library: &String| !with_imports(&of, &[library.clone()].into()).is_disjoint(&libraries);
    all.into_iter().filter(has_one).collect()
}

/// The libraries that are made from a text that nobody can fetch, or import one that is: a build of everything has none of them, wherever it
/// runs.
pub fn made_by_hand(repo: &Repo, tree: &Tree, modules: &[Module]) -> Result<BTreeSet<String>> {
    if !tree.files.contains_key("external.toml") {
        return Ok(BTreeSet::new());
    }
    let inputs = by_hand(&Versions::load(&repo.root)?);
    if inputs.is_empty() {
        return Ok(BTreeSet::new());
    }
    let reads_one = |generator: &Generator| generator.reads.iter().any(|input| inputs.contains(input));
    let own = generators(tree)?.into_iter().filter(reads_one);
    let own = own.flat_map(|generator| generator.writes).map(|writes| library_of(&writes).to_string());
    Ok(with_importers(modules, own.collect()))
}

/// Those of them that can be made here, for their text is here.
pub fn made_by_hand_here(repo: &Repo) -> Result<BTreeSet<String>> {
    let modules = modules::load(repo)?;
    let mut libraries = made_by_hand(repo, &Tree::load(repo)?, &modules)?;
    if !libraries.is_empty() {
        let lacking = lacking(repo)?;
        let has_begun = |library: &String| modules.iter().any(|module| module.library() == library);
        libraries.retain(|library| has_begun(library) && !lacking.libraries.contains(library));
    }
    Ok(libraries)
}

/// What cannot be made here. An input that `fetch` brings is missing by mistake, and its generator says so.
pub fn lacking(repo: &Repo) -> Result<Lacking> {
    if !repo.path("external.toml").is_file() {
        return Ok(Lacking::default());
    }
    let versions = Versions::load(&repo.root)?;
    let set = versions.set(DEFAULT_SET)?;
    let mut inputs = BTreeMap::new();
    for name in by_hand(&versions) {
        if set.if_there(&name)?.is_none() {
            // That it is not here, or that what is here is an old copy, and how to get it.
            let why = set.directory(&name).err().map_or(String::new(), |why| why.to_string());
            inputs.insert(name, why);
        }
    }
    if inputs.is_empty() {
        return Ok(Lacking::default());
    }
    let reads_one = |generator: &Generator| generator.reads.iter().any(|input| inputs.contains_key(input));
    let own: Vec<Generator> = generators(&Tree::load(repo)?)?.into_iter().filter(reads_one).collect();
    let libraries =
        own.iter().flat_map(|generator| &generator.writes).map(|writes| library_of(writes).to_string());
    let libraries = libraries.collect::<BTreeSet<_>>();
    // Of a text whose Lean nobody makes, nothing is missing.
    inputs.retain(|name, _| own.iter().any(|generator| generator.reads.contains(name)));
    let packages = own.iter().map(|generator| generator.package.clone()).collect();
    let libraries =
        if libraries.is_empty() { libraries } else { with_importers(&modules::load(repo)?, libraries) };
    Ok(Lacking { inputs, libraries, packages })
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
        let libraries =
            with_imports(&imports_of(&modules::load(repo)?), &libraries.iter().cloned().collect());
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
    if is_there() {
        lacking(repo)?.refuse(&with_imports(&imports_of(&modules::load(repo)?), &libraries))?;
        return Ok(Verdict::Pass);
    }
    // Of a text that is not here, nothing that an earlier copy has made stays.
    let (_, lacking) = there(repo)?;
    let mut written = BTreeSet::new();
    loop {
        // What a generated module imports is known when it is there.
        let needed = with_imports(&imports_of(&modules::load(repo)?), &libraries);
        lacking.refuse(&needed)?;
        let mut next = of_libraries(generators(&tree)?, &needed);
        next.retain(|generator| written.insert(generator.package.clone()));
        if next.is_empty() {
            remove_left_over(repo, &generators(&tree)?)?;
            return Ok(Verdict::Pass);
        }
        if write_these(repo, &next, false)? == Verdict::Fail {
            return Ok(Verdict::Fail);
        }
    }
}

/// A landing says with this to the steps that it starts that it has written what is generated, and which process it is. They run side by side, and
/// nobody writes a module while another one reads it. It counts only for a process that this landing itself has started.
const WRITTEN_BY: &str = "LEAN_WEB_GENERATED_BY";

/// Tell a command that this process starts that everything is written.
pub fn is_written(command: &mut Command) -> &mut Command {
    command.env(WRITTEN_BY, std::process::id().to_string())
}

fn has_written(said: Option<&str>, parent: u32) -> bool {
    said.is_some_and(|said| said == parent.to_string())
}

/// Whether whoever has started this process has written everything, and nothing is to be written now.
fn is_there() -> bool {
    has_written(std::env::var(WRITTEN_BY).ok().as_deref(), std::os::unix::process::parent_id())
}

/// The generators that can write here. What the others wrote when their text was here is removed: it would be read as if it were of now.
fn there(repo: &Repo) -> Result<(Vec<Generator>, Lacking)> {
    let lacking = lacking(repo)?;
    let (gone, there): (Vec<_>, Vec<_>) =
        generators(&Tree::load(repo)?)?.into_iter().partition(|own| lacking.has(&own.package));
    for directory in gone.iter().flat_map(|generator| &generator.writes).map(|writes| repo.path(writes)) {
        if directory.is_dir() {
            std::fs::remove_dir_all(&directory)
                .with_context(|| format!("removing {}", directory.display()))?;
        }
    }
    lacking.say_to_readers(repo)?;
    Ok((there, lacking))
}

/// Write everything that can be made here, and remove what no generator writes: git ignores generated files, so those of
/// another branch stay behind when the branch changes, and Lake would build them.
pub fn write(repo: &Repo) -> Result<Verdict> {
    if is_there() {
        return Ok(Verdict::Pass);
    }
    let (generators, lacking) = there(repo)?;
    let verdict = write_these(repo, &generators, true)?;
    if verdict == Verdict::Pass {
        remove_left_over(repo, &generators)?;
    }
    if let Some(without) = lacking.says() {
        println!("gen: {without}");
    }
    Ok(verdict)
}

/// Have these generators write, all at the same time, each saying what it has to say in one piece. With `is_all` they are all that there are, and
/// built with the other programs that a check needs; without it only these are built.
fn write_these(repo: &Repo, generators: &[Generator], is_all: bool) -> Result<Verdict> {
    let programs = match is_all {
        true => Programs::build(repo)?,
        false => {
            let packages = generators.iter().map(|generator| generator.package.clone()).collect();
            Programs::build_these(repo, &packages)?
        }
    };
    let mut good = true;
    for ended in at_once(&programs, generators, &["gen"]) {
        let (verdict, said) = ended?;
        good &= verdict == Verdict::Pass;
        print!("{said}");
    }
    Ok(Verdict::pass_if(good))
}

/// What each of these generators finds and says, all running at the same time.
fn at_once<'a>(
    programs: &Programs,
    generators: impl IntoIterator<Item = &'a (impl Borrow<Generator> + Sync + 'a)>,
    args: &[&str],
) -> Vec<Result<(Verdict, String)>> {
    std::thread::scope(|scope| {
        let start = |generator: &'a _| scope.spawn(move || said(programs, Borrow::borrow(generator), args));
        let running: Vec<_> = generators.into_iter().map(start).collect();
        running.into_iter().map(|one| one.join().expect("no generator panics here")).collect()
    })
}

/// Have generators write in the tree of these programs, each with the directories that it writes, saying nothing; an error when one does not. What an
/// earlier commit wrote there goes first: it can be what no generator writes now.
pub fn write_there(tree: &Repo, generators: &[(String, Vec<String>)], programs: &Programs) -> Result<()> {
    let write = |(package, writes): &(String, Vec<String>)| -> Result<()> {
        for directory in writes.iter().map(|writes| tree.path(writes)).filter(|directory| directory.is_dir())
        {
            std::fs::remove_dir_all(&directory)
                .with_context(|| format!("removing {}", directory.display()))?;
        }
        repo::output(programs.command(package).arg("gen")).map(drop)
    };
    in_parallel(generators, write).into_iter().collect()
}

/// Write everything in this checkout, for a command that is about something else. It says nothing; an error has what a generator said.
pub fn write_silently(repo: &Repo) -> Result<()> {
    if is_there() {
        return Ok(());
    }
    write_by(repo, &Programs::build(repo)?)
}

/// The same with these programs, in the tree that they are for.
pub fn write_by(repo: &Repo, programs: &Programs) -> Result<()> {
    let (generators, _) = there(repo)?;
    let tree = Tree::load(repo)?;
    let mut remembered = Remembered::at(repo);
    let own = |generator: &Generator| -> Result<bool> {
        Ok(!remembered.has(repo, &tree, programs, generator.own())?)
    };
    let has_to_write = in_parallel(&generators, own).into_iter().collect::<Result<Vec<bool>>>()?;
    let (writing, _): (Vec<_>, Vec<_>) =
        generators.iter().zip(has_to_write).partition(|(_, has_to_write)| *has_to_write);
    let writing: Vec<&Generator> = writing.into_iter().map(|(generator, _)| generator).collect();
    for said in at_once(programs, &writing, &["gen"]) {
        let (verdict, text) = said?;
        ensure!(verdict == Verdict::Pass, "a generator does not write:\n{text}");
    }
    remove_left_over(repo, &generators)?;
    if !writing.is_empty() {
        writing.iter().try_for_each(|generator| remembered.put(repo, &tree, programs, generator.own()))?;
        remembered.keep(repo)?;
    }
    Ok(())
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
    let (mut generators, _) = there(repo)?;
    generators.retain(|generator| these.is_none_or(|these| these.contains(&generator.package)));
    let said = at_once(&Programs::build(repo)?, &generators, &["gen", "--check"]);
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

/// The check of each generator, or of each of these, as a command.
pub fn checks(
    repo: &Repo,
    programs: &Programs,
    these: Option<&BTreeSet<String>>,
) -> Result<Vec<(String, Command)>> {
    let lacking = lacking(repo)?;
    let is_asked =
        |package: &String| these.is_none_or(|these| these.contains(package)) && !lacking.has(package);
    let own = generators(&Tree::load(repo)?)?.into_iter().map(|generator| generator.package).filter(is_asked);
    let command = |package: String| {
        let mut command = programs.command(&package);
        command.args(["gen", "--check"]);
        (package, command)
    };
    Ok(own.map(command).collect())
}

/// Whether a file is generated, by where it is: git ignores those.
pub fn is_generated(path: &str) -> bool {
    layout::inside(path, "lean/").is_some_and(|inside| inside.contains("/Gen/"))
}

fn is_left_over(path: &str, generators: &[Generator]) -> bool {
    let mut written = generators.iter().flat_map(|generator| &generator.writes);
    is_generated(path) && !written.any(|directory| path.starts_with(directory))
}

/// What a generator finds, and what it says.
fn said(programs: &Programs, generator: &Generator, args: &[&str]) -> Result<(Verdict, String)> {
    let output = programs.command(&generator.package).args(args).output().context("starting it")?;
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
    use crate::lake;
    use crate::reach::Lake;
    use crate::repo::Scratch;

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
            let libraries = with_imports(&imports_of(&modules), &set(names));
            let all = generators(&Tree::load(&Repo::find().unwrap()).unwrap()).unwrap();
            of_libraries(all, &libraries).into_iter().map(|generator| generator.package).collect()
        };
        assert_eq!(with_imports(&imports_of(&modules), &set(&["Crypto"])), set(&["Crypto", "Protocol"]));
        assert_eq!(
            with_imports(&imports_of(&modules), &set(&["EcmaParse"])),
            set(&["Ecma", "EcmaEngine", "EcmaParse"])
        );
        assert_eq!(of(&["Crypto"]), ["asn1-gen"]);
        assert_eq!(of(&["EcmaParse"]), ["unicode", "notation"]);
        assert_eq!(of(&["Unicode", "Crypto"]), ["asn1-gen", "unicode-tables"]);
        assert_eq!(library_of("subprojects/unicode/lean/Unicode/Gen/"), "Unicode");

        let repo = Repo::find().unwrap();
        let inputs =
            |names: &[&str]| inputs_of(&repo, &names.iter().map(|name| name.to_string()).collect::<Vec<_>>());
        assert_eq!(inputs(&["Unicode"]).unwrap(), set(&["cldr", "unicode"]));
        assert_eq!(
            inputs(&["Crypto"]).unwrap(),
            set(&[
                "adobe-core14-metrics",
                "adobe-glyph-list",
                "encoding",
                "x680",
                "x681",
                "x682",
                "x683",
                "x690"
            ])
        );
        assert_eq!(
            inputs(&["Run"]).unwrap(),
            set(&[
                "ecma262",
                "ecma262-draft",
                "ecma402",
                "ecma404",
                "encoding",
                "tc39-await-dictionary",
                "tc39-defer-import-eval",
                "tc39-error-capturestacktrace",
                "tc39-error-stack-accessor",
                "tc39-import-text",
                "tc39-intl-era-monthcode",
                "tc39-regexp-buffer-boundaries",
                "tc39-temporal",
                "unicode",
                "webidl"
            ])
        );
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

    /// spec 003 FR7, FR8: a library whose text nobody can fetch, and what imports it, is in no build of everything. Without the text it is not
    /// made, whoever asks for it by name is told how to get the text, and everything else is made as if it were not there.
    #[test]
    fn what_nobody_can_fetch_is_asked_for_by_name_only() {
        let scratch = Scratch::new("by-hand");
        let repo = &scratch.0;
        let pin = |name: &str, more: &str, of_file: &str| {
            let hash = "0".repeat(64);
            format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"gen\"]\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.1]\n{more}\
                 files = {{ \"a.pdf\" = \"{of_file}\" }}\nhash = \"sha256:{hash}\"\nlicense = \"x\"\n"
            )
        };
        let generator = |name: &str, library: &str, reads: &str| {
            format!(
                "[package]\nname = \"{name}\"\n[package.metadata.gen]\nwrites = \"lean/{library}/Gen/\"\nreads = [\"{reads}\"]\n"
            )
        };
        let suite = |name: &str, suite: &str| {
            format!(
                "[package]\nname = \"{name}\"\n[package.metadata.suites.{suite}]\nrunner = \"lean-web-net\"\n"
            )
        };
        let sold =
            pin("sold", "by-hand = \"https://example.com/shop\"\n", &format!("sha256:{}", "1".repeat(64)));
        let external = sold + &pin("free", "", "https://example.com/a.pdf");
        for (path, text) in [
            ("external.toml", external.as_str()),
            ("versions.toml", "[latest]\nsold = \"1\"\nfree = \"1\"\n"),
            (".gitignore", "external/\ntarget/\nGen/\n"),
            ("lean/README.md", ""),
            ("lakefile.toml", "[[lean_exe]]\nname = \"lean-web-net\"\nroot = \"Net.Run.Main\"\n"),
            ("subprojects/net/README.md", "## Use it from Lean\n\n```lean\nimport Net.A\n```\n"),
            ("subprojects/crypto/README.md", "## Use it from Lean\n\n```lean\nimport Crypto.A\n```\n"),
            ("subprojects/net/crates/net-tests/Cargo.toml", &suite("net-tests", "alone")),
            ("subprojects/crypto/crates/crypto-tests/Cargo.toml", &suite("crypto-tests", "together")),
            ("subprojects/net/crates/sold-gen/Cargo.toml", &generator("sold-gen", "Net", "sold")),
            ("subprojects/crypto/crates/free-gen/Cargo.toml", &generator("free-gen", "Crypto", "free")),
            ("subprojects/net/lean/Net/A.lean", "import Net.Gen.B\n"),
            ("subprojects/net/lean/Net/Gen/B.lean", "def of_an_old_copy := 1\n"),
            ("subprojects/crypto/lean/Crypto/A.lean", ""),
            ("lean/Web/A.lean", "import Net.A\n"),
            ("lean/Ecma/A.lean", ""),
        ] {
            let path = repo.path(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        let set =
            |names: &[&str]| -> BTreeSet<String> { names.iter().map(|name| name.to_string()).collect() };
        let packages = |generators: &[Generator]| -> Vec<String> {
            generators
                .iter()
                .map(|generator| generator.package.clone())
                .filter(|package| package.ends_with("-gen"))
                .collect()
        };
        let by_hand =
            || made_by_hand(repo, &Tree::load(repo).unwrap(), &modules::load(repo).unwrap()).unwrap();

        // It is not here: what was made of a copy that has gone is removed.
        assert_eq!(by_hand(), set(&["Net", "Web"]));
        let (there, lacking) = there(repo).unwrap();
        assert_eq!(
            (packages(&there), lacking.libraries.clone()),
            (vec!["free-gen".to_string()], set(&["Net", "Web"]))
        );
        assert!(!repo.path("subprojects/net/lean/Net/Gen").exists());
        assert_eq!(std::fs::read_to_string(repo.path(units::NOT_MADE)).unwrap(), "Net\nWeb\n");
        let says = lacking.says().unwrap();
        assert!(says.contains("Net, Web") && says.contains("https://example.com/shop"), "{says}");
        assert!(lacking.refuse(&set(&["Crypto", "Ecma"])).is_ok());
        let why = lacking.refuse(&set(&["Crypto", "Web"])).unwrap_err().to_string();
        assert!(
            why.starts_with("Web needs a text") && why.contains("`cargo xtask fetch sold --from <file>`"),
            "{why}"
        );
        let names: Vec<String> =
            modules::present(repo).unwrap().into_iter().map(|module| module.name).collect();
        assert_eq!(names, ["Ecma.A", "Crypto.A"]);
        assert_eq!(made_by_hand_here(repo).unwrap(), set(&[]));
        // A change that is about it needs the text. One that only reaches it does not, or everybody would.
        let tree = Tree::load(repo).unwrap();
        let of = |changed: Differences| {
            lacking.of_change(&tree, &changed).unwrap().into_iter().collect::<Vec<_>>().join(" ")
        };
        let file = |path: &str| of(Differences { files: vec![path.to_string()], ..Differences::default() });
        for (path, needs) in [
            ("subprojects/net/lean/Net/A.lean", "Net"),
            ("lean/Web/A.lean", "Web"),
            ("subprojects/net/crates/sold-gen/src/main.rs", "Net"),
            ("subprojects/net/spec-data/sold/1/a.txt", "Net"),
            ("subprojects/net/crates/net-tests/src/main.rs", "Net"),
            ("subprojects/net/tests/a.txt", "Net"),
            ("subprojects/crypto/crates/crypto-tests/src/main.rs", "Net"),
            ("subprojects/crypto/tests/expectations/together/latest.txt", "Net"),
            ("subprojects/net/README.md", "Net"),
            ("subprojects/crypto/README.md", ""),
            ("subprojects/crypto/tests/a.txt", ""),
            ("subprojects/crypto/lean/Crypto/A.lean", ""),
            ("subprojects/crypto/crates/free-gen/src/main.rs", ""),
            ("subprojects/net/spec-data/free/1/a.txt", ""),
            ("lean/Ecma/A.lean", ""),
        ] {
            assert_eq!(file(path), needs, "{path}");
        }
        // Another pin of a text that others read is about them, whatever its generator is built from.
        let shared = || Differences {
            generators: set(&["sold-gen", "free-gen"]),
            commands: set(&["gen"]),
            crates: set(&["sold-gen", "versions"]),
            ..Differences::default()
        };
        assert_eq!(of(Differences { inputs: set(&["free"]), ..shared() }), "");
        assert_eq!(of(Differences { inputs: set(&["sold"]), ..shared() }), "Net");
        let lake = Lake { libraries: set(&["Net", "Crypto"]), ..Lake::default() };
        assert_eq!(of(Differences { lake, ..Differences::default() }), "Net");
        let programs = [("lean-web-net".to_string(), "Net.Run.Main".to_string())].into();
        let lake = Lake { programs, ..Lake::default() };
        assert_eq!(of(Differences { lake, ..Differences::default() }), "Net");

        // It is here: everything is made, and a build of everything has it as little as before.
        let directory = repo.path("external/sold/1");
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(versions::stamp_path(&directory), format!("sha256:{}\n", "0".repeat(64))).unwrap();
        let (there, lacking) = super::there(repo).unwrap();
        assert_eq!((packages(&there).len(), lacking.libraries.len(), lacking.says()), (2, 0, None));
        assert_eq!((by_hand(), modules::present(repo).unwrap().len()), (set(&["Net", "Web"]), 4));
        assert_eq!(made_by_hand_here(repo).unwrap(), set(&["Net", "Web"]));
        // Then a build of all that there is names it, and one of a library has only that.
        std::fs::write(repo.path("lakefile.toml"), "defaultTargets = [\"Ecma\", \"Crypto\"]\n").unwrap();
        assert_eq!(lake::or_all(repo, &[]).unwrap(), ["Ecma", "Crypto", "Net", "Web"]);
        assert_eq!(lake::or_all(repo, &["Ecma"]).unwrap(), ["Ecma"]);
        // An older copy is as good as none, and is called one.
        std::fs::write(versions::stamp_path(&directory), format!("sha256:{}\n", "2".repeat(64))).unwrap();
        let old = super::lacking(repo).unwrap();
        assert_eq!(old.libraries, set(&["Net", "Web"]));
        assert!(old.says().unwrap().contains("sold 1 is here, but not as external.toml pins it"));
        std::fs::remove_dir_all(&directory).unwrap();
        assert_eq!(lake::or_all(repo, &[]).unwrap(), Vec::<String>::new());
    }

    /// spec 004 FR10, spec 003 FR8: the steps that a landing starts write nothing, for it has; and whoever else finds the variable writes.
    #[test]
    fn only_the_children_of_a_landing_go_without_writing() {
        assert!(has_written(Some("12"), 12));
        assert!(!has_written(Some("12"), 13) && !has_written(None, 12) && !has_written(Some(""), 12));
        let mut command = Command::new("sh");
        let said =
            repo::output(is_written(&mut command).args(["-c", "echo $LEAN_WEB_GENERATED_BY $PPID"])).unwrap();
        let (said, parent) = said.trim().split_once(' ').unwrap();
        assert_eq!(said, parent);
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

    /// spec 010 FR10, spec 003 FR8: the programs with later texts go where the notation's generator says that it writes, and it says which texts it
    /// reads for them.
    #[test]
    fn layers_go_where_the_notation_writes() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let all = generators(&tree).unwrap();
        let notation = all.iter().find(|generator| generator.package == "notation").unwrap();
        let of = |file: &'static str| {
            let files = tree
                .files
                .iter()
                .filter(move |(path, _)| path.starts_with("spec-data/") && path.ends_with(file));
            files.flat_map(|(path, text)| text.lines().map(move |line| (path, line)))
        };
        let layers: Vec<_> =
            of("/layers.txt").filter_map(|(path, line)| Some((path, line.split_once(" in ")?.1))).collect();
        assert!(!layers.is_empty());
        for (path, directory) in layers.iter().filter(|(_, directory)| directory.starts_with("lean/")) {
            let is_in = |writes: &String| format!("{directory}/").starts_with(writes.as_str());
            assert!(
                notation.writes.iter().any(is_in),
                "{path} has a layer in {directory}, where notation does not write"
            );
        }
        let inputs: Vec<_> =
            of("/about.txt").filter_map(|(path, line)| Some((path, line.strip_prefix("input: ")?))).collect();
        assert!(!inputs.is_empty());
        for (path, input) in inputs {
            assert!(
                notation.reads.iter().any(|read| read == input),
                "{path} is of {input}, which notation does not say it reads"
            );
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
        assert_eq!(with("lean/Net/Gen/").unwrap(), ["subprojects/net/lean/Net/Gen/"]);
        assert!(with("lean/Net/Tables/").is_err() && with("lean/Net/Gen").is_err());
        let (one, other) = (manifest("a", "lean/Net/Gen/"), manifest("b", "lean/Net/Gen/Dns/"));
        let one = ("subprojects/net/crates/a/Cargo.toml", one.as_str());
        let other = ("subprojects/net/crates/b/Cargo.toml", other.as_str());
        assert!(generators(&Tree::of(&[one, other])).is_err());
        let all = generators(&Tree::of(&[one])).unwrap();
        assert!(!is_left_over("subprojects/net/lean/Net/Gen/A.lean", &all));
        assert!(is_left_over("subprojects/fonts/lean/Fonts/Gen/A.lean", &all));
        // One of the main project says it in the same way, and `progress` finds it so on every branch.
        let own = ("crates/cldr/Cargo.toml", manifest("cldr", "lean/Intl/Data/Gen/"));
        let all = generators(&Tree::of(&[(own.0, &own.1)])).unwrap();
        assert_eq!(all.last().unwrap().writes, ["lean/Intl/Data/Gen/"]);
        assert!(!is_left_over("lean/Intl/Data/Gen/A.lean", &all));
    }
}
