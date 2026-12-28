//! What a change has to pass: `cargo xtask pre-push`, on the machine it is made on, and
//! `cargo xtask full-check --landing`, before it lands (spec 002 FR10, spec 003 FR6, spec 004 FR10).

use std::collections::BTreeSet;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::Occasion;
use serde::Deserialize;
use versions::Versions;

use crate::cli::{Args, Verdict};
use crate::repo::{self, Repo};
use crate::steps::Steps;
use crate::suites::{self, Settings};
use crate::tree::{self, Tree};
use crate::{
    axioms, commits, cycle, deps, differential, fetch, files, generate, lake, public_check, spec_check, specs,
};

/// `cargo xtask pre-push`: everything fast, and a type check of every target.
pub fn pre_push(repo: &Repo, args: &Args) -> Result<Verdict> {
    let base = base(repo, args)?;
    let mut steps = Steps::start();
    steps.step("format", || format(repo));
    files_and_specs(repo, &base, &mut steps);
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

/// The checks that only read what is committed.
fn files_and_specs(repo: &Repo, base: &str, steps: &mut Steps) {
    steps.step("files and commits", || {
        let tree = Tree::load(repo)?;
        let mut findings = files::check_repo(repo, &tree)?;
        let commits = commits::since(repo, base)?;
        findings.extend(commits::check(&commits, &specs::read(&tree).0));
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
    let plan = if changed.is_empty() {
        println!("nothing changed since {base}: every check of {MAP} runs");
        map.everything()
    } else {
        map.plan(&changed)?
    };
    println!("{} files changed since {base}: {}", changed.len(), plan.show());

    let mut steps = Steps::start();
    files_and_specs(repo, &base, &mut steps);
    let has = |check: Check| plan.checks.contains(&check);
    // Before `deps`: what is generated imports too, and it is not there on a fresh checkout.
    if has(Check::Gen) {
        steps.step("gen --check", || generate::check(repo));
    } else if has(Check::Lean) {
        steps.step("gen", || generate::write(repo));
    }
    steps.step("deps --external", || deps::check_present(repo));
    if has(Check::Rust) {
        steps.step("rust: format", || format(repo));
        steps.step("rust: clippy", || clippy(repo));
        steps.step("rust: tests", || cargo(repo, TESTS));
    }
    if has(Check::Lean) {
        steps.step("lean: every library builds", || lake::build_all(repo));
        steps.step("lean: axioms", || axioms::check_repo(repo, true));
    }
    let set = args.value("versions").unwrap_or(versions::DEFAULT_SET);
    if has(Check::Profiles) {
        steps.step("profiles", || differential::hold_profiles(repo, set, Vec::new(), false));
    }
    if !plan.test262.is_empty() {
        steps.step("test262", || test262(repo, set, &plan.test262));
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
    /// The build of every library, and the axioms of every theorem.
    Lean,
    /// `profiles`: what each profile prints for the programs of `tests/profiles/`, and its engine.
    Profiles,
}

/// The checks that a landing can run besides the suites, by their names in the cycle, which has them all.
#[cfg(test)]
pub fn landing_checks() -> impl Iterator<Item = &'static str> {
    let of = |check: &Check| match check {
        Check::Rust => &["format", "clippy", "rust-tests"][..],
        Check::Gen => &["gen"],
        Check::Lean => &["build", "axioms"],
        Check::Profiles => &["profiles-latest"],
    };
    let asked = [Check::Rust, Check::Gen, Check::Lean, Check::Profiles];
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
    paths: Vec<String>,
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
    test262: BTreeSet<String>,
}

impl Plan {
    fn add(&mut self, rule: &Rule) {
        self.checks.extend(&rule.checks);
        self.test262.extend(rule.test262.iter().cloned());
    }

    fn show(&self) -> String {
        let mut shown: Vec<String> = vec!["files, commits, specs, imports".to_string()];
        shown.extend(self.checks.iter().map(|c| format!("{c:?}").to_lowercase()));
        shown.extend(self.test262.iter().map(|slice| format!("test262/{slice}")));
        shown.join("; ")
    }
}

impl Map {
    fn read(text: &str) -> Result<Map> {
        toml::from_str(text).with_context(|| format!("reading {MAP}"))
    }

    fn everything(&self) -> Plan {
        let mut plan = Plan::default();
        self.rule.iter().for_each(|rule| plan.add(rule));
        plan
    }

    /// Everything the rules of the changed files ask for. A file without a rule is an error: nobody
    /// would know that nothing checks it.
    fn plan(&self, changed: &[String]) -> Result<Plan> {
        let mut plan = Plan::default();
        let mut unknown = Vec::new();
        for path in changed {
            let mut rules = self.rule.iter().filter(|r| r.paths.iter().any(|p| matches(p, path))).peekable();
            if rules.peek().is_none() {
                unknown.push(path.as_str());
            }
            rules.for_each(|rule| plan.add(rule));
        }
        if !unknown.is_empty() {
            bail!("{MAP} has no rule for {}", unknown.join(", "));
        }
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

    /// spec 004 FR10: a landing runs what the rules of its files ask for, together, and refuses a file
    /// that has no rule.
    #[test]
    fn landing_plan_follows_the_map() {
        let map = "[[rule]]\npaths = [\"**.md\"]\n[[rule]]\npaths = [\"**.rs\"]\nchecks = [\"rust\"]\n\
            [[rule]]\npaths = [\"lean/**\"]\nchecks = [\"lean\"]\n[[rule]]\npaths = [\"lean/Ecma/**\"]\ntest262 = [\"a\", \"b\"]\n";
        let map = Map::read(map).unwrap();
        let plan = |paths: &[&str]| map.plan(&paths.iter().map(|p| p.to_string()).collect::<Vec<_>>());
        assert_eq!(plan(&["README.md"]).unwrap(), Plan::default());
        assert_eq!(plan(&["a.rs", "b.md"]).unwrap().checks, BTreeSet::from([Check::Rust]));
        let ecma = plan(&["lean/Ecma/A.lean"]).unwrap();
        assert_eq!((ecma.checks, ecma.test262.len()), (BTreeSet::from([Check::Lean]), 2));
        assert!(plan(&["a.rs", "new.xyz"]).unwrap_err().to_string().contains("new.xyz"));
        assert_eq!(map.everything().checks.len(), 2);
        assert!(Map::read("[[rule]]\npaths = []\nchecks = [\"rusty\"]").is_err());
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
            ("xtask/src/gates.rs", Check::Lean),
            ("xtask/src/gates.rs", Check::Gen),
            ("xtask/src/generate.rs", Check::Gen),
            ("crates/unicode/src/lib.rs", Check::Gen),
            ("external.toml", Check::Gen),
            ("xtask/landing.toml", Check::Rust),
        ] {
            assert!(repo.path(path).is_file(), "no {path}");
            assert!(map.plan(&[path.to_string()]).unwrap().checks.contains(&check), "{path}: no {check:?}");
        }
    }

    /// spec 004 FR10, spec 010 FR3: by the committed map, a change to any generator, or to a transcription,
    /// runs the round trip and builds the Lean that comes out.
    #[test]
    fn a_change_to_a_generator_builds_its_lean() {
        let repo = Repo::find().unwrap();
        let map = Map::read(&std::fs::read_to_string(repo.path(MAP)).unwrap()).unwrap();
        let tree = Tree::load(&repo).unwrap();
        let sources = generate::packages().map(|package| format!("crates/{package}/src/main.rs"));
        let transcriptions: Vec<String> = tree.under("spec-data/", "").map(|(path, _)| path.into()).collect();
        assert!(!transcriptions.is_empty());
        for path in sources.chain(transcriptions) {
            assert!(repo.path(&path).is_file(), "no {path}");
            let checks = map.plan(std::slice::from_ref(&path)).unwrap().checks;
            assert!(
                checks.is_superset(&BTreeSet::from([Check::Gen, Check::Lean])),
                "{path}: only {checks:?}"
            );
        }
    }

    /// spec 004 FR10, FR5: by the committed map, a change to anything a run of test262 goes through runs
    /// the slices of the map, and the expectations say that those slices run.
    #[test]
    fn a_change_to_the_semantics_runs_test262() {
        let repo = Repo::find().unwrap();
        let read = |path: &str| std::fs::read_to_string(repo.path(path)).unwrap();
        let map = Map::read(&read(MAP)).unwrap();
        let slices = map.everything().test262;
        assert!(!slices.is_empty());
        for path in [
            "lean/Ecma/Laws.lean",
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
            assert_eq!(map.plan(&[path.to_string()]).unwrap().test262, slices, "{path}");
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
        map.plan(&files).unwrap();
    }
}
