//! `cargo xtask conformance <suite> [<slice>...]`: the upstream suites on the semantics (spec 004).
//! The suites are in `crates/conformance`; this file gives them the version set's inputs, the built
//! runner and the limits.

use std::path::PathBuf;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Expectations, Limits, Options, Program, Summary};
use versions::Versions;

use crate::cli::{Args, Verdict};
use crate::lake;
use crate::repo::{self, Repo};

/// The suites there are.
pub const SUITES: &[&str] = &["test262"];

/// The Lean runner: a Lake executable, and where Lake puts it.
const RUNNER: (&str, &str) = ("slean-ts-run", ".lake/build/bin/slean-ts-run");

/// The step budget of a run and the limits behind it, unless the command line gives others.
pub const STEPS: u64 = 20_000_000;
pub const SECONDS: u64 = 120;
const MEMORY: u64 = 2048;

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
    let number = |name: &str, default: u64| -> Result<u64> {
        let value =
            args.value(name).map(|v| v.parse().with_context(|| format!("--{name} is a number, not `{v}`")));
        value.unwrap_or(Ok(default))
    };
    let settings = Settings {
        log: log(repo, "test262", set, args.value("runner").is_none()),
        program,
        slices: slices.to_vec(),
        jobs: number("jobs", default_jobs())?,
        steps: number("steps", STEPS)?,
        seconds: number("seconds", SECONDS)?,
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
    pub jobs: u64,
    pub steps: u64,
    pub seconds: u64,
    pub update: bool,
}

/// Run slices of test262, after making sure that the runner answers small programs as it should.
pub fn test262(repo: &Repo, set: &str, settings: Settings) -> Result<Summary> {
    let versions = Versions::load(&repo.root)?;
    let set = versions.set(set)?;
    let limits = Limits { time: Duration::from_secs(settings.seconds), memory: MEMORY };
    let cases = repo.path("target/conformance/protocol");
    let wrong = conformance::check_protocol(&settings.program, limits, settings.steps, &cases)?;
    wrong.iter().for_each(|problem| println!("the runner's protocol: {problem}"));
    ensure!(wrong.is_empty(), "the runner does not answer as spec 004 FR18 says; nothing else was run");
    conformance::run(&Options {
        suite: set.directory("test262")?,
        expectations: repo.path("tests/expectations/test262"),
        set: set.name.to_string(),
        edition: set.version("ecma262")?.to_string(),
        runner: settings.program,
        slices: settings.slices,
        jobs: usize::try_from(settings.jobs)?,
        steps: settings.steps,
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
