//! `cargo xtask differential <engine>`: the semantics against a real engine (spec 004 FR6): programs that nobody
//! wrote, which `crates/differential` makes and compares, and Numbers one operation at a time (spec 012 FR10), which
//! `crates/numbers` does.

use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context as _, Result, bail, ensure};
use versions::Versions;

use crate::cli::{Args, Verdict};
use crate::repo::{self, Repo};
use crate::{lake, suites};

/// The engines there are.
pub const ENGINES: &[&str] = &["node"];

/// The Lean program that calculates: a Lake executable, and where Lake puts it.
const NUMBERS: (&str, &str) = ("slean-ts-numbers", ".lake/build/bin/slean-ts-numbers");

/// The calculations of the last run whose results differ, one on each line, as `--case` takes them.
const DIFFERENT: &str = "target/differential/numbers.txt";

/// The programs that are kept.
const KEPT: &str = "crates/differential/programs";

/// Where the programs of the last search are that did something else, as small as they got.
const FOUND: &str = "target/differential/node";

/// How long a search goes on, unless the command line says otherwise.
const SECONDS: &str = "30";

pub fn differential(repo: &Repo, args: &Args) -> Result<Verdict> {
    let set = args.value("versions").unwrap_or(versions::DEFAULT_SET);
    let now = now()?;
    let seed = args.value("seed").unwrap_or(&now);
    let seconds = args.value("seconds");
    let cases = args.values("case").iter().flat_map(|case| ["--case", case]);
    if args.flag("numbers") {
        let options = ["--seed", seed, "--seconds", seconds.unwrap_or("0")];
        return numbers(repo, set, options.into_iter().chain(cases).collect());
    }
    let options = ["--seed", seed, "--seconds", seconds.unwrap_or(SECONDS)];
    Ok(Verdict::pass_if(programs(repo, set, options.into_iter().chain(cases).collect())?))
}

/// A seed that was not there before, so that every run looks at something new. It is printed.
fn now() -> Result<String> {
    let time = SystemTime::now().duration_since(UNIX_EPOCH).context("reading the clock")?;
    Ok(time.as_millis().to_string())
}

/// Compare programs, with these options of the program `differential`; whether all did as they should.
fn programs(repo: &Repo, set: &str, options: Vec<&str>) -> Result<bool> {
    let runner = suites::lean_runner(repo)?;
    let versions = Versions::load(&repo.root)?;
    let picked = versions.set(set)?;
    let mut command = repo::cargo(repo);
    command.args(["run", "--quiet", "--package", "differential", "--"]);
    command.arg("--lean").arg(runner.path).arg("--node").arg(node(repo, set)?);
    // They say what they do where Node differs. One that is not there is not asked.
    for engine in ["spidermonkey", "javascriptcore"] {
        match picked.directory(engine) {
            Ok(directory) => drop(command.arg(format!("--{engine}")).arg(directory.join("shell"))),
            Err(why) => println!("without {engine}: {why:#}"),
        }
    }
    command.arg("--programs").arg(repo.path(KEPT)).arg("--directory").arg(repo.path(FOUND));
    command.args(["--jobs", &suites::default_jobs().to_string()]).args(options);
    match command.status().context("running differential")?.code() {
        Some(0) => Ok(true),
        Some(1) => Ok(false),
        _ => bail!("the comparison could not run"),
    }
}

/// Run only the programs that are kept.
pub fn kept(repo: &Repo, set: &str) -> Result<Verdict> {
    Ok(Verdict::pass_if(programs(repo, set, vec!["--seconds", "0"])?))
}

/// Look for differences that nobody knows, for so many seconds: the programs that show one.
pub fn search(repo: &Repo, set: &str, seconds: u64) -> Result<Vec<PathBuf>> {
    if programs(repo, set, vec!["--seed", &now()?, "--seconds", &seconds.to_string()])? {
        return Ok(Vec::new());
    }
    let directory = repo.path(FOUND);
    let entries =
        std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?;
    let paths = entries.flatten().map(|entry| entry.path());
    Ok(paths.filter(|path| path.extension().is_some_and(|extension| extension == "js")).collect())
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
