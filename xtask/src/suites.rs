//! `cargo xtask conformance <suite> [<slice>...]`: the upstream suites on the semantics (spec 004).
//! The suites are in `crates/conformance`; this file gives them the version set's inputs, the built
//! runner and the limits.

use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Limits, Options, Program, Summary};
use versions::Versions;

use crate::cli::{Args, Verdict};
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
    let [suite, slices @ ..] = &args.positional[..] else { bail!("no suite") };
    ensure!(SUITES.contains(&suite.as_str()), "no suite `{suite}`; there is {}", SUITES.join(", "));
    let program = match args.value("runner") {
        Some(other) => {
            ensure!(!args.flag("update"), "expectations are written from the Lean runner only");
            Program { path: other.into(), args: Vec::new() }
        }
        None => lean_runner(repo)?,
    };
    let number = |name: &str, default: u64| -> Result<u64> {
        let value =
            args.value(name).map(|v| v.parse().with_context(|| format!("--{name} is a number, not `{v}`")));
        value.unwrap_or(Ok(default))
    };
    let set = args.value("versions").unwrap_or(versions::DEFAULT_SET);
    let settings = Settings {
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
    pub slices: Vec<String>,
    pub jobs: u64,
    pub steps: u64,
    pub seconds: u64,
    pub update: bool,
}

pub fn test262(repo: &Repo, set: &str, settings: Settings) -> Result<Summary> {
    let versions = Versions::load(&repo.root)?;
    let set = versions.set(set)?;
    conformance::run(&Options {
        suite: set.directory("test262")?,
        expectations: repo.path("tests/expectations/test262"),
        set: set.name.to_string(),
        edition: set.version("ecma262")?.to_string(),
        runner: settings.program,
        slices: settings.slices,
        jobs: usize::try_from(settings.jobs)?,
        steps: settings.steps,
        limits: Limits { time: Duration::from_secs(settings.seconds), memory: MEMORY },
        update: settings.update,
        log: repo.path(format!("target/conformance/test262-{}.jsonl", set.name)),
    })
}

/// Build the Lean runner; the program that answers batches of requests.
pub fn lean_runner(repo: &Repo) -> Result<Program> {
    let (name, path) = RUNNER;
    let lakefile = std::fs::read_to_string(repo.path("lakefile.toml")).context("reading lakefile.toml")?;
    ensure!(lakefile.contains(&format!("name = \"{name}\"")), "lakefile.toml has no executable `{name}` yet");
    ensure!(repo::run(repo.command("lake").args(["build", "--quiet", name]))?, "{name} does not build");
    let args = ["--host", "test262", "--batch"].map(str::to_string).to_vec();
    Ok(Program { path: repo.path(path), args })
}

/// One runner per processor.
pub fn default_jobs() -> u64 {
    std::thread::available_parallelism().map_or(1, |n| n.get() as u64)
}
