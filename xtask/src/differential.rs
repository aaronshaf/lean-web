//! `cargo xtask differential <engine>`: the semantics against a real engine (spec 004 FR6). M2 begins with
//! Numbers against Node's (spec 012 FR10), which `crates/numbers` compares.

use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context as _, Result, ensure};
use versions::Versions;

use crate::cli::{Args, Verdict};
use crate::lake;
use crate::repo::{self, Repo};

/// The engines there are.
pub const ENGINES: &[&str] = &["node"];

/// The Lean program that calculates: a Lake executable, and where Lake puts it.
const NUMBERS: (&str, &str) = ("slean-ts-numbers", ".lake/build/bin/slean-ts-numbers");

/// The calculations of the last run whose results differ, one on each line, as `--case` takes them.
const DIFFERENT: &str = "target/differential/numbers.txt";

pub fn differential(repo: &Repo, args: &Args) -> Result<Verdict> {
    ensure!(
        args.flag("numbers"),
        "what to compare: `--numbers` is the only thing there is so far (spec 004 FR6)"
    );
    // A seed that was not there before, so that every run looks at something new. It is printed.
    let now =
        SystemTime::now().duration_since(UNIX_EPOCH).context("reading the clock")?.as_secs().to_string();
    let seed = args.value("seed").unwrap_or(&now);
    let seconds = args.value("seconds").unwrap_or("0");
    let options = ["--seed", seed, "--seconds", seconds];
    let cases = args.values("case").iter().flat_map(|case| ["--case", case]);
    let set = args.value("versions").unwrap_or(versions::DEFAULT_SET);
    numbers(repo, set, options.into_iter().chain(cases).collect())
}

/// Compare Numbers, with these options of the program `numbers`.
fn numbers(repo: &Repo, set: &str, options: Vec<&str>) -> Result<Verdict> {
    let (name, path) = NUMBERS;
    ensure!(lake::lake(repo, &["--quiet"], &[name])? == Verdict::Pass, "{name} does not build");
    let different = repo.path(DIFFERENT);
    std::fs::create_dir_all(different.parent().context("the file has a directory")?)?;
    let mut command = repo::cargo(repo);
    command.args(["run", "--quiet", "--package", "numbers", "--"]);
    command.arg("--node").arg(node(repo, set)?).arg("--lean").arg(repo.path(path));
    command.arg("--different").arg(different).args(options);
    Ok(Verdict::pass_if(repo::run(&mut command)?))
}

/// The calculations of the last run whose results differ.
pub fn differing(repo: &Repo) -> Result<Vec<String>> {
    let text =
        std::fs::read_to_string(repo.path(DIFFERENT)).with_context(|| format!("reading {DIFFERENT}"))?;
    Ok(text.lines().map(str::to_string).collect())
}

/// The Node of a version set.
fn node(repo: &Repo, set: &str) -> Result<PathBuf> {
    let versions = Versions::load(&repo.root)?;
    let set = versions.set(set)?;
    let program = format!("release/node-v{}-linux-x64/bin/node", set.version("node")?);
    Ok(set.directory("node")?.join(program))
}
