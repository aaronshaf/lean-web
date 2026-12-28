//! `cargo xtask conformance <suite> [<slice>...]`: the upstream suites on the semantics (spec 004).
//! The suites are in `crates/conformance`; this file gives them the version set's inputs, the built
//! runner and the limits.

use std::path::PathBuf;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Budgets, Expectations, Limits, Occasion, Options, Program, Summary};
use versions::Versions;

use crate::cli::{Args, Verdict};
use crate::lake;
use crate::repo::{self, Repo};

/// The suites there are.
pub const SUITES: &[&str] = &["test262"];

/// The Lean runner: a Lake executable, and where Lake puts it.
const RUNNER: (&str, &str) = ("slean-ts-run", ".lake/build/bin/slean-ts-run");

/// How far a run goes, unless the command line says otherwise.
const BUDGETS: &str = "tests/expectations/test262/budgets.toml";

pub fn conformance(repo: &Repo, args: &Args) -> Result<Verdict> {
    let set = args.value("versions").unwrap_or(versions::DEFAULT_SET);
    if args.flag("report") {
        return report(repo, set);
    }
    let [suite, slices @ ..] = &args.positional[..] else { bail!("which suite: {}", SUITES.join(", ")) };
    ensure!(suite == "test262", "the suite `{suite}` has no runner");
    let program = match args.value("runner") {
        Some(other) => {
            ensure!(!args.flag("update"), "expectations are written from the Lean runner only");
            println!("the results below are of the program {other}, not of the semantics");
            Program { path: other.into(), args: Vec::new() }
        }
        None => lean_runner(repo)?,
    };
    let number = |name: &str| -> Result<Option<u64>> {
        let read = |v: &str| v.parse().with_context(|| format!("--{name} is a number, not `{v}`"));
        args.value(name).map(read).transpose()
    };
    let occasion = match args.value("budget") {
        None => Occasion::Landing,
        Some(name) => {
            let names = Occasion::ALL.map(Occasion::name).join(" or ");
            let named = Occasion::ALL.into_iter().find(|occasion| occasion.name() == name);
            named.with_context(|| format!("--budget is {names}, not `{name}`"))?
        }
    };
    let is_changed =
        occasion != Occasion::Landing || ["steps", "seconds"].iter().any(|n| args.value(n).is_some());
    ensure!(!args.flag("update") || !is_changed, "the expectations are written with the landing's budget");
    let settings = Settings {
        log: log(repo, "test262", set, args.value("runner").is_none()),
        program,
        slices: slices.to_vec(),
        if_present: args.flag("if-present"),
        jobs: number("jobs")?.unwrap_or(default_jobs()),
        occasion,
        steps: number("steps")?,
        seconds: number("seconds")?,
        update: args.flag("update"),
    };
    let summary = test262(repo, set, settings)?;
    Ok(Verdict::pass_if(summary.unexpected == 0))
}

pub struct Settings {
    pub program: Program,
    /// Where the results go: see `log`.
    pub log: PathBuf,
    pub slices: Vec<String>,
    pub if_present: bool,
    pub jobs: u64,
    pub occasion: Occasion,
    /// Other limits than the occasion's budget has.
    pub steps: Option<u64>,
    pub seconds: Option<u64>,
    pub update: bool,
}

impl Settings {
    /// Everything that the expectations of a suite say runs, on the semantics, as in the cycle.
    pub fn whole(repo: &Repo, suite: &str, set: &str) -> Result<Settings> {
        Ok(Settings {
            program: lean_runner(repo)?,
            log: log(repo, suite, set, true),
            slices: Vec::new(),
            if_present: false,
            jobs: default_jobs(),
            occasion: Occasion::Cycle,
            steps: None,
            seconds: None,
            update: false,
        })
    }
}

/// Run slices of test262, after making sure that the runner answers small programs as it should.
pub fn test262(repo: &Repo, set: &str, settings: Settings) -> Result<Summary> {
    let versions = Versions::load(&repo.root)?;
    let set = versions.set(set)?;
    let budgets =
        std::fs::read_to_string(repo.path(BUDGETS)).with_context(|| format!("reading {BUDGETS}"))?;
    let budgets = Budgets::read(&budgets).with_context(|| format!("reading {BUDGETS}"))?;
    let budget = budgets.of(settings.occasion);
    let steps = settings.steps.unwrap_or(budget.steps);
    let time = Duration::from_secs(settings.seconds.unwrap_or(budget.seconds));
    let limits = Limits { time, memory: budget.megabytes };
    let cases = repo.path("target/conformance/protocol");
    let wrong = conformance::check_protocol(&settings.program, limits, steps, &cases)?;
    wrong.iter().for_each(|problem| println!("the runner's protocol: {problem}"));
    ensure!(wrong.is_empty(), "the runner does not answer as spec 004 FR18 says; nothing else was run");
    conformance::run(&Options {
        suite: set.directory("test262")?,
        expectations: repo.path("tests/expectations/test262"),
        set: set.name.to_string(),
        edition: set.version("ecma262")?.to_string(),
        runner: settings.program,
        slices: settings.slices,
        if_present: settings.if_present,
        jobs: usize::try_from(settings.jobs)?,
        occasion: settings.occasion,
        steps,
        limits,
        update: settings.update,
        log: settings.log,
        origin: origin(repo),
    })
}

/// Where the results of a suite's last run are. Another runner than ours has a log of its own, so that
/// its results are never taken for the semantics'.
pub fn log(repo: &Repo, suite: &str, set: &str, ours: bool) -> PathBuf {
    repo.path(format!("target/conformance/{suite}-{set}{}.jsonl", if ours { "" } else { ".other-runner" }))
}

/// What is run: the commit, and whether something was changed since.
fn origin(repo: &Repo) -> String {
    let git = |args: &[&str]| repo::output(repo.command("git").args(args));
    match (git(&["rev-parse", "--short", "HEAD"]), git(&["status", "--porcelain"])) {
        (Ok(commit), Ok(changes)) if changes.is_empty() => format!("commit {}", commit.trim()),
        (Ok(commit), Ok(_)) => format!("commit {} with uncommitted changes", commit.trim()),
        _ => "an unknown commit".to_string(),
    }
}

/// The scoreboard of every suite, from its last run (spec 004 FR14).
fn report(repo: &Repo, set: &str) -> Result<Verdict> {
    let tags = repo::output(repo.command("git").args(["tag", "--list", "v*", "--sort=-version:refname"]))?;
    let release = tags.lines().next();
    for suite in SUITES {
        let file = format!("tests/expectations/{suite}/{set}.txt");
        let expected =
            std::fs::read_to_string(repo.path(&file)).with_context(|| format!("reading {file}"))?;
        let expected = Expectations::read(&expected).with_context(|| format!("reading {file}"))?;
        let log = std::fs::read_to_string(log(repo, suite, set, true));
        let log =
            log.with_context(|| format!("{suite} has not run here: `cargo xtask conformance {suite}`"))?;
        let released = match release {
            // A suite that came after the release has nothing to compare with.
            Some(tag) => match repo::output(repo.command("git").args(["show", &format!("{tag}:{file}")])) {
                Ok(text) => {
                    Some((tag, Expectations::read(&text).with_context(|| format!("{file} at {tag}"))?))
                }
                Err(_) => None,
            },
            None => None,
        };
        let title = format!("{suite} with the version set `{set}`");
        let released = released.as_ref().map(|(tag, expected)| (*tag, expected));
        println!("{}", conformance::report(&title, &log, &expected, released)?);
    }
    Ok(Verdict::Pass)
}

/// Build the Lean runner; the program that answers batches of requests.
pub fn lean_runner(repo: &Repo) -> Result<Program> {
    let (name, path) = RUNNER;
    let lakefile = std::fs::read_to_string(repo.path("lakefile.toml")).context("reading lakefile.toml")?;
    ensure!(lakefile.contains(&format!("name = \"{name}\"")), "lakefile.toml has no executable `{name}` yet");
    ensure!(lake::lake(repo, &["--quiet"], &[name])? == Verdict::Pass, "{name} does not build");
    let args = ["--host", "test262", "--batch"].map(str::to_string).to_vec();
    Ok(Program { path: repo.path(path), args })
}

/// One runner per processor.
pub fn default_jobs() -> u64 {
    std::thread::available_parallelism().map_or(1, |n| n.get() as u64)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR10: the committed budgets can be read, and a landing's runs fit in its five minutes (spec
    /// 002 FR10) even when one of them hangs.
    #[test]
    fn the_committed_budgets_are_read() {
        let repo = Repo::find().unwrap();
        let budgets = Budgets::read(&std::fs::read_to_string(repo.path(BUDGETS)).unwrap()).unwrap();
        assert!(budgets.of(Occasion::Landing).seconds <= 150);
    }

    /// spec 004 FR14: the scoreboard reads the results of the Lean runner. Those of any other program,
    /// which `--runner` runs to test the suite runner itself, are kept apart.
    #[test]
    fn another_runner_has_its_own_log() {
        let repo = Repo { root: "/checkout".into() };
        let ours = log(&repo, "test262", "latest", true);
        assert_eq!(ours, PathBuf::from("/checkout/target/conformance/test262-latest.jsonl"));
        assert_ne!(log(&repo, "test262", "latest", false), ours);
    }
}
