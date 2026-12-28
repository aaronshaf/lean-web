//! What a change has to pass: `cargo xtask pre-push`, on the machine it is made on, and
//! `cargo xtask full-check --landing`, before it lands (spec 002 FR10, spec 003 FR6, spec 004 FR10).

use std::collections::BTreeSet;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::Occasion;
use serde::Deserialize;
use versions::Versions;

use crate::cli::{Args, Verdict};
use crate::modules::{self, Module};
use crate::own_suites::{self, OwnSuite};
use crate::repo::{self, Repo};
use crate::steps::Steps;
use crate::suites::{self, Settings};
use crate::tree::{self, Tree};
use crate::{
    axioms, commits, cycle, deps, differential, fetch, files, generate, lake, layout, public_check, replay,
    spec_check, specs, stock, test_knowledge,
};

/// `cargo xtask pre-push`: everything fast, and a type check of every target.
pub fn pre_push(repo: &Repo, args: &Args) -> Result<Verdict> {
    let base = base(repo, args)?;
    let mut steps = Steps::start();
    steps.step("format", || format(repo));
    files_and_specs(repo, &base, false, &mut steps);
    // Before `deps`: what is generated imports too, and it is not there on a fresh checkout.
    steps.step("gen", || generate::write(repo));
    steps.step("deps --external", || deps::check_present(repo));
    if args.flag("no-public-check") {
        println!("== public-check: NOT RUN, as asked; whoever pushes the branch runs it");
    } else {
        steps.step("public-check", || public_check::check_since(repo, &base));
    }
    steps.step("rust: every target checks", || clippy(repo));
    steps.step("lean: every library builds", || lake::build_all(repo));
    Ok(steps.finish("pre-push", None))
}

/// The checks that only read what is committed. Only what lands has been read by somebody else.
fn files_and_specs(repo: &Repo, base: &str, is_landing: bool, steps: &mut Steps) {
    steps.step("files and commits", || {
        let tree = Tree::load(repo)?;
        let mut findings = files::check_repo(repo, &tree)?;
        let commits = commits::since(repo, base)?;
        let specs = specs::read(&tree).0;
        findings.extend(commits::check(&commits, &specs));
        let messages: Vec<&str> = commits.iter().map(|commit| commit.message.as_str()).collect();
        findings.extend(spec_check::check_renamed(repo, base, &tree, &messages.join("\n"))?);
        if is_landing {
            findings.extend(commits::check_read(&commits));
            findings.extend(commits::check_requirements(&commits, &specs));
        }
        let verdict = tree::report("files and commits", &mut findings);
        println!("{} files, {} commits since {base}", tree.files.len() + tree.binary.len(), commits.len());
        if !commits::is_rebased(repo)? {
            println!("the branch does not start at the newest origin/main: rebase it (spec 002 FR15)");
            return Ok(Verdict::Fail);
        }
        Ok(verdict)
    });
    steps.step("spec-check", || spec_check::check_repo(repo, false));
}

fn base(repo: &Repo, args: &Args) -> Result<String> {
    args.value("base").map_or_else(|| repo.merge_base(), |rev| Ok(rev.to_string()))
}

fn cargo(repo: &Repo, args: &[&str]) -> Result<Verdict> {
    Ok(Verdict::pass_if(repo::run(repo::cargo(repo).args(args))?))
}

pub const FORMAT: &[&str] = &["fmt", "--all", "--check"];
pub const CLIPPY: &[&str] = &["clippy", "--quiet", "--workspace", "--all-targets", "--", "-D", "warnings"];
pub const TESTS: &[&str] = &["test", "--quiet", "--workspace"];

fn format(repo: &Repo) -> Result<Verdict> {
    cargo(repo, FORMAT)
}

fn clippy(repo: &Repo) -> Result<Verdict> {
    cargo(repo, CLIPPY)
}

/// The longest everything a landing waits for may take (spec 002 FR10).
const LANDING_LIMIT: Duration = Duration::from_secs(5 * 60);

/// Where the map from paths to checks is.
const MAP: &str = "xtask/landing.toml";

/// `cargo xtask full-check`: the check of one of the occasions of spec 004 FR10.
pub fn full_check(repo: &Repo, args: &Args) -> Result<Verdict> {
    match (args.flag("landing"), args.flag("cycle")) {
        (true, false) => landing(repo, args),
        (false, true) => cycle::cycle(repo, args),
        _ => bail!("which check: `--landing` or `--cycle` (spec 004 FR10)"),
    }
}

/// `cargo xtask full-check --landing`: what the change can affect, in under five minutes.
fn landing(repo: &Repo, args: &Args) -> Result<Verdict> {
    let base = base(repo, args)?;
    let text = std::fs::read_to_string(repo.path(MAP)).with_context(|| format!("reading {MAP}"))?;
    let map = Map::read(&text)?;
    let changed = changed(repo, &base)?;
    let mut steps = Steps::start();
    files_and_specs(repo, &base, true, &mut steps);
    // Before `deps`, and before what a change reaches: what is generated imports too, and it is not there on a fresh
    // checkout.
    steps.step("gen", || generate::write(repo));
    let plan = if changed.is_empty() {
        println!("nothing changed since {base}: every check of {MAP} runs");
        map.everything()
    } else {
        map.plan(&changed, &modules::load(repo)?)?
    };
    let own = own_suites::of_plan(&Tree::load(repo)?, &changed, plan.reached.as_ref())?;
    let (own, left): (Vec<_>, Vec<_>) = own.into_iter().partition(OwnSuite::is_in_landings);
    let suites = own.iter().map(|suite| suite.name.clone());
    println!("{} files changed since {base}: {}", changed.len(), plan.show(suites));
    let has = |check: Check| plan.checks.contains(&check);
    if has(Check::Gen) {
        steps.step("gen --check", || generate::check(repo));
    }
    steps.step("deps --external", || deps::check_present(repo));
    if has(Check::Rust) {
        steps.step("rust: format", || format(repo));
        steps.step("rust: clippy", || clippy(repo));
        steps.step("rust: tests", || cargo(repo, TESTS));
    }
    if has(Check::Lean) {
        let libraries = plan.libraries();
        // slean's build is what runs, and stock Lean's what the theorems are judged by (spec 005 FR11).
        let programs = plan.programs(&own);
        steps.step("lean: both Leans build", || lake::build_both(repo, &libraries, &programs));
        steps.step("lean: axioms", || axioms::check_libraries(repo, &libraries, true));
        steps.step("lean: replay", || {
            let built = stock::built(repo, &libraries)?;
            let modules = built.modules.iter().map(|module| module.name.clone());
            let refused =
                replay::again(repo, &built, modules.filter(|module| plan.reaches(module)).collect())?;
            Ok(Verdict::pass_if(refused.is_empty()))
        });
    }
    let set = args.value("versions").unwrap_or(versions::DEFAULT_SET);
    if has(Check::TestKnowledge) {
        steps.step("test-knowledge", || test_knowledge::check_present(repo, set));
    }
    if has(Check::Profiles) {
        steps.step("profiles", || differential::hold_profiles(repo, set, Vec::new(), false));
    }
    if !plan.test262.is_empty() {
        steps.step("test262", || test262(repo, set, &plan.test262));
    }
    let versions = Versions::load(&repo.root)?;
    for suite in own {
        match suite.without(&versions, set)? {
            Some(why) => steps.go_without(why),
            None => drop(steps.step(&suite.name, || suite.landing(repo, set))),
        }
    }
    if !left.is_empty() {
        let left: Vec<&str> = left.iter().map(|suite| suite.name.as_str()).collect();
        println!("left to the cycle, which the change reaches too: {}", left.join(", "));
    }
    println!("public-check is not part of this: whoever pushes the change runs it (spec 006 FR10)");
    Ok(steps.finish("full-check --landing", Some(LANDING_LIMIT)))
}

/// `cargo xtask versions --check`: every version set there is, built and tested (spec 003 FR13). The
/// generated Lean and the libraries hold every edition, so they are built once.
pub fn versions_check(repo: &Repo, args: &Args) -> Result<Verdict> {
    ensure!(args.flag("check"), "what to do: `versions --check`");
    let versions = Versions::load(&repo.root)?;
    let mut steps = Steps::start();
    steps.step("gen --check", || generate::check(repo));
    steps.step("lean: every library builds", || lake::build_all(repo));
    for set in versions.sets() {
        steps.step(&format!("{}: inputs", set.name), || fetch::bring_set(repo, &versions, set, &[], true));
        steps.step(&format!("{}: test262", set.name), || {
            let summary = suites::test262(repo, set.name, Settings::whole(repo, "test262", set.name)?)?;
            Ok(Verdict::pass_if(summary.unexpected == 0))
        });
    }
    Ok(steps.finish("versions --check", None))
}

/// Slices of test262, with a landing's budget: nothing unexpected, and no line left in the expectations that is
/// not true any more (spec 004 FR5).
fn test262(repo: &Repo, set: &str, slices: &BTreeSet<String>) -> Result<Verdict> {
    let whole = Settings::whole(repo, "test262", set)?;
    let settings =
        Settings { slices: slices.iter().cloned().collect(), occasion: Occasion::Landing, ..whole };
    let summary = suites::test262(repo, set, settings)?;
    Ok(Verdict::pass_if(summary.unexpected == 0 && summary.stale == 0))
}

/// The files that differ from `base`, in commits and in the working tree.
fn changed(repo: &Repo, base: &str) -> Result<Vec<String>> {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    let tracked = git(&["diff", "--name-only", "--no-renames", "-z", base])?;
    let new = git(&["ls-files", "-z", "--others", "--exclude-standard"])?;
    let all: BTreeSet<&str> = tracked.split('\0').chain(new.split('\0')).filter(|p| !p.is_empty()).collect();
    Ok(all.into_iter().map(str::to_string).collect())
}

/// A group of checks a rule of the map can ask for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum Check {
    /// Format, clippy and the tests of every crate.
    Rust,
    /// `gen --check`: the generated Lean, written twice, and what its generators promise.
    Gen,
    /// The build of the libraries that the change reaches, by slean and by stock Lean, the axioms of their theorems, and stock
    /// Lean's second look at the modules that it reaches.
    Lean,
    /// `test-knowledge`: nothing of a test suite is in the libraries.
    TestKnowledge,
    /// `profiles`: what each profile prints for the programs of `tests/profiles/`, and its engine.
    Profiles,
}

/// The checks that a landing can run besides the suites, by their names in the cycle, which has them all.
#[cfg(test)]
pub fn landing_checks() -> impl Iterator<Item = &'static str> {
    let of = |check: &Check| match check {
        Check::Rust => &["format", "clippy", "rust-tests"][..],
        Check::Gen => &["gen"],
        Check::Lean => &["build", "stock", "axioms", "replay"],
        Check::TestKnowledge => &["test-knowledge-latest"],
        Check::Profiles => &["profiles-latest"],
    };
    let asked = [Check::Rust, Check::Gen, Check::Lean, Check::TestKnowledge, Check::Profiles];
    ["files", "spec-check", "deps"].into_iter().chain(asked.iter().flat_map(of).copied().collect::<Vec<_>>())
}

/// The committed map from paths to checks.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Map {
    rule: Vec<Rule>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Rule {
    #[serde(default)]
    paths: Vec<String>,
    /// Modules: the rule is for every change to a module that reaches one of these, by what imports what.
    #[serde(default)]
    reaches: Vec<String>,
    #[serde(default)]
    checks: Vec<Check>,
    /// Slices of test262.
    #[serde(default)]
    test262: Vec<String>,
}

/// What to run.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Plan {
    checks: BTreeSet<Check>,
    /// The libraries that `Check::Lean` is for.
    lean: Libraries,
    test262: BTreeSet<String>,
    /// The modules that the change reaches; nothing when everything runs.
    reached: Option<BTreeSet<String>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Libraries {
    These(BTreeSet<String>),
    All,
}

impl Default for Libraries {
    fn default() -> Self {
        Libraries::These(BTreeSet::new())
    }
}

impl Plan {
    fn add(&mut self, rule: &Rule) {
        self.checks.extend(&rule.checks);
        self.test262.extend(rule.test262.iter().cloned());
    }

    /// Whether the change can make another one of a module.
    fn reaches(&self, module: &str) -> bool {
        self.lean == Libraries::All || self.reached.as_ref().is_none_or(|reached| reached.contains(module))
    }

    /// The programs in Lean that the steps after the builds run, with these suites of the sub-projects.
    fn programs<'a>(&self, own: &'a [OwnSuite]) -> BTreeSet<&'a str> {
        let is_asked = self.checks.contains(&Check::Profiles) || !self.test262.is_empty();
        own.iter().map(OwnSuite::runner).chain(is_asked.then_some(suites::RUNNER.0)).collect()
    }

    /// The libraries to build and to check, for Lake: none stands for all of them.
    fn libraries(&self) -> Vec<&str> {
        match &self.lean {
            Libraries::These(libraries) => libraries.iter().map(String::as_str).collect(),
            Libraries::All => Vec::new(),
        }
    }

    fn show(&self, own_suites: impl Iterator<Item = String>) -> String {
        let mut shown: Vec<String> = vec!["files, commits, specs, imports".to_string()];
        let libraries = match &self.lean {
            Libraries::These(libraries) => libraries.iter().cloned().collect::<Vec<_>>().join(", "),
            Libraries::All => "every library".to_string(),
        };
        shown.extend(self.checks.iter().map(|check| match check {
            Check::Lean => format!("lean of {libraries}"),
            check => format!("{check:?}").to_lowercase(),
        }));
        shown.extend(self.test262.iter().map(|slice| format!("test262/{slice}")).chain(own_suites));
        shown.join("; ")
    }
}

impl Map {
    fn read(text: &str) -> Result<Map> {
        toml::from_str(text).with_context(|| format!("reading {MAP}"))
    }

    fn everything(&self) -> Plan {
        let mut plan = Plan { lean: Libraries::All, ..Plan::default() };
        self.rule.iter().for_each(|rule| plan.add(rule));
        plan
    }

    /// Everything the rules ask for that are for one of the changed files, or for what the changes reach. A file
    /// without a rule is an error: nobody would know that nothing checks it.
    fn plan(&self, changed: &[String], modules: &[Module]) -> Result<Plan> {
        let mut plan = Plan::default();
        let mut unknown = Vec::new();
        // The modules that are other ones now. What a sub-project's tools and data change is in its own folder.
        let mut others: BTreeSet<String> = BTreeSet::new();
        let mut libraries: BTreeSet<String> = BTreeSet::new();
        for path in changed {
            let mut rules = self.rule.iter().filter(|r| r.paths.iter().any(|p| matches(p, path))).peekable();
            if rules.peek().is_none() {
                unknown.push(path.as_str());
            }
            let mut asks_for_lean = false;
            for rule in rules {
                plan.add(rule);
                asks_for_lean |= rule.checks.contains(&Check::Lean);
            }
            let folder = layout::part(path).0;
            if layout::inside(path, "lean/").is_some() && path.ends_with(".lean") {
                others.insert(Module::new(path, "").name);
            } else if asks_for_lean && folder.is_empty() {
                plan.lean = Libraries::All;
            } else if asks_for_lean {
                libraries.extend(layout::libraries(folder).iter().map(|library| library.to_string()));
                others.extend(modules.iter().filter(|m| m.path.starts_with(folder)).map(|m| m.name.clone()));
            }
        }
        if !unknown.is_empty() {
            bail!("{MAP} has no rule for {}", unknown.join(", "));
        }
        let others: Vec<&str> = others.iter().map(String::as_str).collect();
        let reached = modules::reached(modules, &others);
        for rule in self.rule.iter().filter(|r| r.reaches.iter().any(|m| reached.contains(m.as_str()))) {
            plan.add(rule);
        }
        if let Libraries::These(all) = &mut plan.lean {
            libraries.extend(reached.iter().filter_map(|module| Some(module.split('.').next()?.to_string())));
            *all = libraries;
        }
        plan.reached = Some(reached.into_iter().map(str::to_string).collect());
        Ok(plan)
    }
}

/// Whether a path matches a pattern: `*` stands for any text without `/`, `**` for any text.
fn matches(pattern: &str, path: &str) -> bool {
    match pattern.split_once('*') {
        None => pattern == path,
        Some((before, after)) => {
            let Some(rest) = path.strip_prefix(before) else { return false };
            let (deep, after) = match after.strip_prefix('*') {
                Some(after) => (true, after),
                None => (false, after),
            };
            let mut ends = rest.char_indices().map(|(i, _)| i).chain([rest.len()]);
            ends.any(|end| (deep || !rest[..end].contains('/')) && matches(after, &rest[end..]))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR10: patterns of the map match whole paths.
    #[test]
    fn landing_patterns_match_paths() {
        for (pattern, path, expected) in [
            ("**/*.md", "specs/001/spec.md", true),
            ("**.md", "README.md", true),
            ("**/*.md", "README.md", false),
            ("lean/**", "lean/Ecma/A.lean", true),
            ("lean/**", "xtask/lean/A.lean", false),
            ("crates/*/Cargo.toml", "crates/a/Cargo.toml", true),
            ("crates/*/Cargo.toml", "crates/a/b/Cargo.toml", false),
            ("Cargo.toml", "Cargo.toml", true),
            ("Cargo.toml", "Cargo.toml.orig", false),
        ] {
            assert_eq!(matches(pattern, path), expected, "{pattern} on {path}");
        }
    }

    /// spec 004 FR9, FR10, spec 060 FR3: a landing runs what the rules of its files ask for, together, has the modules checked
    /// again that the change reaches, and refuses a file that has no rule.
    #[test]
    fn landing_plan_follows_the_map() {
        let map = "[[rule]]\npaths = [\"**.md\"]\n[[rule]]\npaths = [\"**.rs\"]\nchecks = [\"rust\"]\n\
            [[rule]]\npaths = [\"**.lean\", \"**/spec-data/**\", \"lean-toolchain\"]\nchecks = [\"lean\"]\n\
            [[rule]]\nreaches = [\"Run.Main\"]\ntest262 = [\"a\", \"b\"]\n";
        let map = Map::read(map).unwrap();
        let modules = [
            Module::new("lean/Ecma/A.lean", "import Unicode.Data"),
            Module::new("lean/Ecma/Laws.lean", "import Ecma.A"),
            Module::new("lean/Run/Main.lean", "import Ecma.A"),
            Module::new("subprojects/unicode/lean/Unicode/Data.lean", ""),
            Module::new("subprojects/unicode/lean/Unicode/Bidi.lean", ""),
            Module::new("subprojects/net/lean/Net/A.lean", ""),
        ];
        let paths = |paths: &[&str]| paths.iter().map(|p| p.to_string()).collect::<Vec<_>>();
        let plan = |changed: &[&str]| map.plan(&paths(changed), &modules);
        let shown = |changed: &[&str]| {
            let plan = plan(changed).unwrap();
            (plan.libraries().join(" "), plan.test262.len(), plan.lean == Libraries::All)
        };
        let nothing = Plan { reached: Some(BTreeSet::new()), ..Plan::default() };
        assert_eq!(plan(&["README.md"]).unwrap(), nothing);
        assert_eq!(plan(&["a.rs", "b.md"]).unwrap().checks, BTreeSet::from([Check::Rust]));
        assert_eq!(plan(&["lean/Ecma/A.lean"]).unwrap().checks, BTreeSet::from([Check::Lean]));
        assert_eq!(shown(&["lean/Ecma/A.lean"]), ("Ecma Run".to_string(), 2, false));
        assert_eq!(shown(&["lean/Ecma/Laws.lean"]), ("Ecma".to_string(), 0, false));
        // One that is gone.
        assert_eq!(shown(&["lean/Host/Old.lean"]), ("Host".to_string(), 0, false));
        assert_eq!(shown(&["lean-toolchain", "lean/Ecma/Laws.lean"]), (String::new(), 0, true));
        // A sub-project, and what imports it.
        assert_eq!(shown(&["subprojects/net/lean/Net/A.lean"]), ("Net".to_string(), 0, false));
        assert_eq!(shown(&["subprojects/unicode/lean/Unicode/Bidi.lean"]), ("Unicode".to_string(), 0, false));
        let unicode = ("Ecma Run Unicode".to_string(), 2, false);
        assert_eq!(shown(&["subprojects/unicode/lean/Unicode/Data.lean"]), unicode);
        assert_eq!(shown(&["subprojects/unicode/spec-data/uax9/1/bidi.txt"]), unicode);
        assert_eq!(
            shown(&["subprojects/fonts/spec-data/opentype/1/cmap.txt"]),
            ("Fonts".to_string(), 0, false)
        );
        assert!(plan(&["a.rs", "new.xyz"]).unwrap_err().to_string().contains("new.xyz"));
        // Stock Lean looks again at what can be another one now, and at everything when nothing says what that is.
        let again = |plan: Plan| {
            let modules = modules.iter().map(|module| module.name.as_str());
            modules.filter(|module| plan.reaches(module)).collect::<Vec<_>>().join(" ")
        };
        assert_eq!(again(plan(&["lean/Ecma/A.lean"]).unwrap()), "Ecma.A Ecma.Laws Run.Main");
        assert_eq!(again(plan(&["lean/Host/Old.lean"]).unwrap()), "");
        let every = modules.iter().map(|module| module.name.as_str()).collect::<Vec<_>>().join(" ");
        assert_eq!(again(plan(&["lean-toolchain"]).unwrap()), every);
        assert_eq!(again(map.everything()), every);
        assert_eq!(map.everything().checks.len(), 2);
        assert!(Map::read("[[rule]]\npaths = []\nchecks = [\"rusty\"]").is_err());
    }

    /// spec 004 FR10, spec 002 FR10: what later steps run is built while stock Lean still builds: the runner of test262 when one of
    /// its slices is asked for or the profiles are, and the programs of the sub-projects' suites.
    #[test]
    fn programs_are_built_with_the_libraries() {
        let own = own_suites::tests::suites(&[("codecs", "a"), ("net", "b")]);
        let none = Plan::default();
        assert!(none.programs(&[]).is_empty());
        assert_eq!(none.programs(&own), ["r"].into());
        let of_test262 = Plan { test262: ["a".to_string()].into(), ..Plan::default() };
        assert_eq!(of_test262.programs(&[]), ["lean-web-run"].into());
        let profiles = Plan { checks: [Check::Profiles].into(), ..Plan::default() };
        assert_eq!(profiles.programs(&own), ["lean-web-run", "r"].into());
    }

    /// spec 004 FR10: by the committed map, a change to what a check is made of runs that check.
    #[test]
    fn a_change_to_a_check_runs_it() {
        let repo = Repo::find().unwrap();
        let map = Map::read(&std::fs::read_to_string(repo.path(MAP)).unwrap()).unwrap();
        for (path, check) in [
            ("xtask/src/axioms.rs", Check::Lean),
            ("xtask/lean/Axioms.lean", Check::Lean),
            ("xtask/src/lake.rs", Check::Lean),
            ("xtask/src/replay.rs", Check::Lean),
            ("xtask/src/stock.rs", Check::Lean),
            ("lean-toolchain", Check::Lean),
            ("xtask/src/gates.rs", Check::Lean),
            ("xtask/src/gates.rs", Check::Gen),
            ("xtask/src/generate.rs", Check::Gen),
            ("crates/unicode/src/lib.rs", Check::Gen),
            ("external.toml", Check::Gen),
            ("xtask/landing.toml", Check::Rust),
        ] {
            assert!(repo.path(path).is_file(), "no {path}");
            assert!(
                map.plan(&[path.to_string()], &[]).unwrap().checks.contains(&check),
                "{path}: no {check:?}"
            );
        }
    }

    /// spec 004 FR10, spec 010 FR3: by the committed map, a change to any generator, or to a transcription,
    /// runs the round trip and builds the Lean that comes out.
    #[test]
    fn a_change_to_a_generator_builds_its_lean() {
        let repo = Repo::find().unwrap();
        let map = Map::read(&std::fs::read_to_string(repo.path(MAP)).unwrap()).unwrap();
        let tree = Tree::load(&repo).unwrap();
        let sources = generate::sources(&tree).into_iter().map(|(_, path)| path);
        let transcriptions: Vec<String> =
            layout::under(&tree, "spec-data/").map(|(path, _)| path.into()).collect();
        assert!(!transcriptions.is_empty());
        for path in sources.chain(transcriptions) {
            let checks = map.plan(std::slice::from_ref(&path), &[]).unwrap().checks;
            assert!(
                checks.is_superset(&BTreeSet::from([Check::Gen, Check::Lean])),
                "{path}: only {checks:?}"
            );
        }
    }

    /// spec 004 FR10, FR5: by the committed map, a change to anything a run of test262 goes through runs
    /// the slices of the map, and the expectations say that those slices run. What the runner does not import is no
    /// part of that.
    #[test]
    fn a_change_to_the_semantics_runs_test262() {
        let repo = Repo::find().unwrap();
        let read = |path: &str| std::fs::read_to_string(repo.path(path)).unwrap();
        let map = Map::read(&read(MAP)).unwrap();
        let slices = map.everything().test262;
        assert!(!slices.is_empty());
        let modules = modules::load(&repo).unwrap();
        for path in [
            "lean/Ecma/Machine/Step.lean",
            "lean/EcmaEngine/Model.lean",
            "lean/EcmaParse/Es2026/Parser.lean",
            "lean/Host/Test/Program.lean",
            "lean/Run/Test262.lean",
            "crates/conformance/src/judge.rs",
            "crates/notation/src/main.rs",
            "xtask/src/suites.rs",
            "tests/expectations/test262/skip.toml",
            MAP,
        ] {
            assert!(repo.path(path).is_file(), "no {path}");
            assert_eq!(map.plan(&[path.to_string()], &modules).unwrap().test262, slices, "{path}");
        }
        for path in ["lean/Check/Bfs.lean", "lean/EcmaEngine/MathTest.lean"] {
            assert!(repo.path(path).is_file(), "no {path}");
            assert!(map.plan(&[path.to_string()], &modules).unwrap().test262.is_empty(), "{path}");
        }
        let file = format!("tests/expectations/test262/{}.txt", versions::DEFAULT_SET);
        let expected = conformance::Expectations::read(&read(&file)).unwrap();
        for slice in slices {
            assert!(expected.runs(&slice), "{file} does not say that {slice} runs");
        }
    }

    /// spec 004 FR10: every file of this repository has a rule.
    #[test]
    fn landing_map_covers_the_repository() {
        let repo = Repo::find().unwrap();
        let map = Map::read(&std::fs::read_to_string(repo.path(MAP)).unwrap()).unwrap();
        let tree = Tree::load(&repo).unwrap();
        let files: Vec<String> = tree.files.into_keys().chain(tree.binary).collect();
        map.plan(&files, &[]).unwrap();
    }

    /// spec 060 FR3, spec 004 FR10: whatever is in a sub-project's folder has a rule. Its modules, its data and its
    /// tools ask for the build of its own libraries, and for no part of the main project.
    #[test]
    fn landing_map_covers_each_sub_project() {
        let repo = Repo::find().unwrap();
        let map = Map::read(&std::fs::read_to_string(repo.path(MAP)).unwrap()).unwrap();
        for (name, libraries) in layout::SUB_PROJECTS {
            let folder = layout::folder(name);
            let plan = |inside: &str| map.plan(&[format!("{folder}{inside}")], &[]).unwrap();
            assert_eq!(plan("README.md"), Plan { reached: Some(BTreeSet::new()), ..Plan::default() });
            let library = libraries[0];
            let generates = [Check::Rust, Check::Gen, Check::Lean, Check::TestKnowledge];
            for (inside, checks) in [
                (&*format!("lean/{library}/Decode.lean"), &[Check::Lean, Check::TestKnowledge][..]),
                ("spec-data/rfc/1/a.txt", &generates),
                ("crates/tables/src/main.rs", &generates),
                ("crates/tables/Cargo.toml", &generates),
                ("tests/expectations/vectors/latest.txt", &[Check::Rust, Check::TestKnowledge]),
                ("tests/bomb.gz", &[Check::Rust, Check::TestKnowledge]),
            ] {
                let plan = plan(inside);
                assert_eq!(plan.checks, checks.iter().copied().collect(), "{folder}{inside}");
                let own = if checks.contains(&Check::Lean) { libraries } else { &[][..] };
                assert_eq!(plan.libraries(), own, "{folder}{inside}");
                assert!(plan.lean != Libraries::All && plan.test262.is_empty(), "{folder}{inside}");
            }
        }
    }
}
