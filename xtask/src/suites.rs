//! `cargo xtask conformance <suite> [<slice>...]`: the upstream suites on the semantics (spec 004).
//! The suites are in `crates/conformance`; this file gives them the version set's inputs, the built
//! runner and the limits.

use std::path::PathBuf;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{
    Budget, Budgets, Expectations, Limits, Long, Occasion, Options, Program, Summary, Test262, Whole,
};
use versions::{VersionSet, Versions};

use crate::cli::{Args, Verdict};
use crate::repo::{self, Repo};
use crate::{lake, own_suites, processes};

/// The suites there are.
pub const SUITES: &[&str] = &["test262"];

/// The Lean runner: a Lake executable, and where Lake puts it.
pub const RUNNER: (&str, &str) = ("lean-web-run", ".lake/build/bin/lean-web-run");

/// How far a run goes, unless the command line says otherwise.
const BUDGETS: &str = "tests/expectations/test262/budgets.toml";

pub fn conformance(repo: &Repo, args: &Args) -> Result<Verdict> {
    let set = args.value("versions").unwrap_or(versions::DEFAULT_SET);
    if args.flag("report") {
        return report(repo, set);
    }
    if args.flag("landing") {
        let [suite, slices @ ..] = &args.positional[..] else { bail!("which suite: {}", SUITES.join(", ")) };
        return landing(repo, set, suite, slices);
    }
    let [suite, slices @ ..] = &args.positional[..] else { bail!("which suite: {}", SUITES.join(", ")) };
    let own = own_suites::is_name(suite).then(|| own_suites::find(repo, suite)).transpose()?;
    ensure!(suite == "test262" || own.is_some(), "the suite `{suite}` has no runner");
    let program = match args.value("runner") {
        _ if own.is_some() => {
            ensure!(args.value("runner").is_none(), "{suite} has its own runner");
            None
        }
        Some(other) => {
            ensure!(!args.flag("update"), "the expectations are written from the Lean runner only");
            println!("the results below are of the program {other}, not of the semantics");
            Some(Program { path: other.into(), args: Vec::new() })
        }
        None => Some(lean_runner(repo)?),
    };
    let number = |name: &str| -> Result<Option<u64>> {
        let read = |v: &str| v.parse().with_context(|| format!("--{name} is a number, not `{v}`"));
        args.value(name).map(read).transpose()
    };
    let update = args.flag("update");
    let occasion = match args.value("budget") {
        None if update || args.flag("last") => Occasion::Cycle,
        None => Occasion::Landing,
        Some(name) => {
            let names = Occasion::ALL.map(Occasion::name).join(" or ");
            let named = Occasion::ALL.into_iter().find(|occasion| occasion.name() == name);
            named.with_context(|| format!("--budget is {names}, not `{name}`"))?
        }
    };
    let is_changed = ["steps", "seconds"].iter().any(|n| args.value(n).is_some());
    ensure!(
        !update || occasion == Occasion::Cycle && !is_changed,
        "the expectations are written with the cycle's budget"
    );
    let resume = args.flag("resume");
    ensure!(
        !resume || is_committed(repo),
        "--resume goes on with the same code, and here it is in no commit"
    );
    let settings = Settings {
        log: log(repo, suite, set, args.value("runner").is_none()),
        program,
        slices: slices.to_vec(),
        if_present: args.flag("if-present"),
        last: args.flag("last"),
        resume,
        jobs: number("jobs")?.unwrap_or(default_jobs()),
        occasion,
        steps: number("steps")?,
        seconds: number("seconds")?,
        update,
    };
    let summary = match own {
        Some(own) => own.run(repo, set, settings)?,
        None => test262(repo, set, settings)?,
    };
    Ok(Verdict::pass_if(summary.unexpected == 0))
}

/// What a landing runs of a suite: nothing unexpected, and no line left in the expectations that is not true any more (spec 004 FR5).
fn landing(repo: &Repo, set: &str, suite: &str, slices: &[String]) -> Result<Verdict> {
    if own_suites::is_name(suite) {
        ensure!(slices.is_empty(), "the crate of {suite} names what a landing runs of it");
        return own_suites::find(repo, suite)?.landing(repo, set);
    }
    ensure!(suite == "test262", "the suite `{suite}` has no runner");
    let whole = Settings::whole(repo, suite, set)?;
    let settings = Settings { slices: slices.to_vec(), occasion: Occasion::Landing, ..whole };
    let summary = test262(repo, set, settings)?;
    Ok(Verdict::pass_if(summary.unexpected == 0 && summary.stale == 0))
}

pub struct Settings {
    /// What answers; a suite of a sub-project has its own.
    pub program: Option<Program>,
    /// Where the results go: see `log`.
    pub log: PathBuf,
    pub slices: Vec<String>,
    pub if_present: bool,
    /// Take the results from the log, and run nothing.
    pub last: bool,
    /// Go on with a run that was cut off.
    pub resume: bool,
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
        Ok(Settings { program: Some(lean_runner(repo)?), ..Settings::own(repo, suite, set) })
    }

    /// The same for a suite of a sub-project.
    pub fn own(repo: &Repo, suite: &str, set: &str) -> Settings {
        Settings {
            program: None,
            log: log(repo, suite, set, true),
            slices: Vec::new(),
            if_present: false,
            last: false,
            resume: false,
            jobs: default_jobs(),
            occasion: Occasion::Cycle,
            steps: None,
            seconds: None,
            update: false,
        }
    }
}

/// Run slices of test262, after making sure that the runner answers small programs as it should.
pub fn test262(repo: &Repo, set: &str, settings: Settings) -> Result<Summary> {
    let program = settings.program.context("nothing to ask")?;
    let versions = Versions::load(&repo.root)?;
    let set = versions.set(set)?;
    let budgets = budgets(repo)?;
    let landing = limits(budgets.of(Occasion::Landing));
    let budget = limits(budgets.of(settings.occasion));
    let (limits, long) = if settings.steps.is_some() || settings.seconds.is_some() {
        // What the command line says holds for every run.
        let steps = settings.steps.unwrap_or(budget.steps);
        let time = settings.seconds.map_or(budget.time, Duration::from_secs);
        (Limits { steps, time, ..budget }, None)
    } else {
        let long = Long { limits: budget, jobs: at_once(budget.memory, processes::free_memory()) };
        (landing, (settings.occasion == Occasion::Cycle).then_some(long))
    };
    if !settings.last {
        let cases = repo.path("target/conformance/protocol");
        let wrong = conformance::check_protocol(&program, limits, &cases)?;
        wrong.iter().for_each(|problem| println!("the runner's protocol: {problem}"));
        ensure!(wrong.is_empty(), "the runner does not answer as spec 004 FR18 says; nothing else was run");
    }
    let (suite, expectations) = of_test262(repo, set)?;
    let options = Options {
        expectations,
        set: set.name.to_string(),
        runner: program,
        slices: settings.slices,
        if_present: settings.if_present,
        last: settings.last,
        resume: settings.resume,
        jobs: usize::try_from(settings.jobs)?,
        occasion: settings.occasion,
        landing_steps: landing.steps,
        limits,
        long,
        update: settings.update,
        log: settings.log,
        origin: origin(repo),
    };
    conformance::drive(&suite, &options)
}

/// How the runs of test262 end by what is expected of them: nothing is run.
pub fn expected(repo: &Repo, set: VersionSet<'_>) -> Result<Summary> {
    let (suite, expectations) = of_test262(repo, set)?;
    conformance::expected(&suite, &expectations, set.name)
}

/// Every run of test262, with what its expectations say of it: nothing is run.
pub fn whole(repo: &Repo, set: VersionSet<'_>) -> Result<Whole> {
    let (suite, expectations) = of_test262(repo, set)?;
    conformance::whole(&suite, &expectations, set.name)
}

/// The suite, and where its expectations are.
fn of_test262(repo: &Repo, set: VersionSet<'_>) -> Result<(Test262, PathBuf)> {
    let expectations = repo.path("tests/expectations/test262");
    let suite = Test262 {
        suite: set.directory("test262")?,
        skips: expectations.join("skip.toml"),
        edition: set.version("ecma262")?.to_string(),
    };
    Ok((suite, expectations))
}

fn budgets(repo: &Repo) -> Result<Budgets> {
    let text = std::fs::read_to_string(repo.path(BUDGETS)).with_context(|| format!("reading {BUDGETS}"))?;
    Budgets::read(&text).with_context(|| format!("reading {BUDGETS}"))
}

/// Where the results of a suite's last run are. Another runner than ours has a log of its own, so that
/// its results are never taken for the semantics'.
pub fn log(repo: &Repo, suite: &str, set: &str, ours: bool) -> PathBuf {
    let suite = suite.replace('/', "-");
    repo.path(format!("target/conformance/{suite}-{set}{}.jsonl", if ours { "" } else { ".other-runner" }))
}

/// What is run: the commit, and whether something was changed since.
pub fn origin(repo: &Repo) -> String {
    match repo::output(repo.command("git").args(["rev-parse", "--short", "HEAD"])) {
        Ok(commit) if is_committed(repo) => format!("commit {}", commit.trim()),
        Ok(commit) => format!("commit {} with uncommitted changes", commit.trim()),
        Err(_) => "an unknown commit".to_string(),
    }
}

/// Whether all of what is run is in a commit, whose hash then says what it is.
fn is_committed(repo: &Repo) -> bool {
    repo::output(repo.command("git").args(["status", "--porcelain"])).is_ok_and(|changes| changes.is_empty())
}

/// The scoreboard of every suite, from its last run (spec 004 FR14).
fn report(repo: &Repo, set: &str) -> Result<Verdict> {
    let tags = repo::output(repo.command("git").args(["tag", "--list", "v*", "--sort=-version:refname"]))?;
    let release = tags.lines().next();
    let landing = budgets(repo)?.of(Occasion::Landing).steps;
    for suite in SUITES {
        let file = format!("tests/expectations/{suite}/{set}.txt");
        let expected =
            std::fs::read_to_string(repo.path(&file)).with_context(|| format!("reading {file}"))?;
        let expected = Expectations::read(&expected).with_context(|| format!("reading {file}"))?;
        let log = log(repo, suite, set, true);
        ensure!(log.exists(), "{suite} has not run here: `cargo xtask conformance {suite}`");
        let log = conformance::Log::of_last_run(&log)?;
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
        println!("{}", conformance::report(&title, &log, &expected, released, landing)?);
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

fn limits(budget: &Budget) -> Limits {
    Limits { steps: budget.steps, time: Duration::from_secs(budget.seconds), memory: budget.megabytes }
}

/// How many runs go at once when each may take this many megabytes: they get half of what is free, and there
/// is always one.
fn at_once(megabytes: u64, free: u64) -> usize {
    usize::try_from(free / 2 / megabytes.max(1)).unwrap_or(1).max(1)
}

/// One runner per processor, as long as they have room in the half of the memory that the long runs leave.
pub fn default_jobs() -> u64 {
    processes::jobs(2 * OF_A_RUNNER)
}

/// What a runner takes for a run that is not long, in MiB: all of test262 takes 26 GB with 160 of them, which is 164 for each, and the largest 575 (Dec 30 2026).
const OF_A_RUNNER: u64 = 200;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// spec 004 FR10: the committed budgets can be read, and a landing's runs fit in its five minutes (spec
    /// 002 FR10) even when one of them hangs.
    #[test]
    fn the_committed_budgets_are_read() {
        let budgets = budgets(&Repo::find().unwrap()).unwrap();
        assert!(budgets.of(Occasion::Landing).seconds <= 150);
    }

    /// spec 004 FR10: long runs get half of the free memory, and one always goes.
    #[test]
    fn long_runs_share_the_memory() {
        assert_eq!(at_once(4096, 206 * 1024), 25);
        assert_eq!([4096, 0].map(|free| at_once(4096, free)), [1, 1]);
        assert!(processes::free_memory() > 0);
    }

    /// spec 003 FR16, spec 002 FR13: a run that was cut off is gone on with by the same code only, and of code that is in no
    /// commit nobody knows whether it is the same.
    #[test]
    fn only_a_commit_goes_on() {
        let scratch = Scratch::new("origin");
        assert!(!is_committed(&Repo { root: scratch.0.path("nowhere") }));
        let commit = scratch.commit(&[("a", Some("1"))], "a");
        assert!(is_committed(&scratch.0));
        assert_eq!(origin(&scratch.0), format!("commit {commit}"));
        std::fs::write(scratch.0.path("a"), "2").unwrap();
        assert!(!is_committed(&scratch.0));
        assert_eq!(origin(&scratch.0), format!("commit {commit} with uncommitted changes"));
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
