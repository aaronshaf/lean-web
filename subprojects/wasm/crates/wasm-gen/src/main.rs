#![forbid(unsafe_code)]
//! `wasm-gen`: the core language of WebAssembly, from its source in SpecTec (spec 016 FR1).
//!
//! ```text
//! wasm-gen gen [--check] [--coverage]
//! ```
//!
//! `gen` reads the source and writes the language in Lean, a module for each file. With `--check` it writes
//! nothing: it holds the modules that are there to what it would write, and what it read to what the official tool
//! says of the same source. With `--coverage` it lists every definition that is not generated, with the reason.
//!
//! Exit status: 0 all is well, 1 something was found, 2 could not run.

mod lean;
mod official;
mod source;

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context, Result, bail};
use versions::Versions;

use lean::{Generated, Status};
use source::Source;

/// Where the generated modules are.
const OUT: &str = "subprojects/wasm/lean/Wasm/Gen";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("wasm-gen: {e:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command; `false` when it found something wrong.
fn run(args: &[String]) -> Result<bool> {
    let (mut check, mut coverage) = (false, false);
    match args {
        [command, flags @ ..] if command == "gen" => {
            for flag in flags {
                match flag.as_str() {
                    "--check" => check = true,
                    "--coverage" => coverage = true,
                    _ => bail!("`gen` has no option {flag}"),
                }
            }
        }
        _ => bail!("the commands: gen [--check] [--coverage]"),
    }
    let versions = Versions::load(Path::new("."))?;
    let latest = versions.set(versions::DEFAULT_SET)?;
    let directory = latest.directory("wasm")?;
    let source = Source::read(&directory)?;
    let generated = lean::generate(&source).context("writing Lean")?;
    let version = latest.version("wasm")?;
    println!("wasm {version}: {} definitions in {} files", generated.all.len(), source.files.0.len() - 1);
    for (status, count) in counts(&generated) {
        println!("  {count:4} {status}");
    }
    println!("  {} functions have a theorem that their clauses are tried in order", generated.tried);
    generated.errors.iter().for_each(|e| println!("{e}"));
    let mut good = generated.errors.is_empty();
    if check {
        good &= is_written(&generated)?;
        good &= official::check(&source, &directory).context("comparing with the official tool")?;
    } else {
        write(&generated)?;
    }
    if coverage {
        show_coverage(&generated);
    }
    Ok(good)
}

/// How many definitions there are of each kind.
fn counts(generated: &Generated) -> Vec<(String, usize)> {
    let mut out: BTreeMap<Status, usize> = BTreeMap::new();
    generated.all.iter().for_each(|(_, _, status)| *out.entry(*status).or_default() += 1);
    let word = |s| match s {
        Status::Generated(kind) => format!("{kind}, generated"),
        Status::Replaced(why) => format!("not generated: {why}"),
        Status::NotYet(what) => format!("not there yet: {what}"),
        Status::LeftOut(why) => format!("left out: {why}"),
    };
    out.into_iter().map(|(status, n)| (word(status), n)).collect()
}

fn show_coverage(generated: &Generated) {
    for (name, file, status) in &generated.all {
        let (word, why) = match status {
            Status::Generated(_) => continue,
            Status::Replaced(why) => ("replaced", why),
            Status::NotYet(why) => ("not yet", why),
            Status::LeftOut(why) => ("left out", why),
        };
        println!("{word:10} {name} ({file}): {why}");
    }
}

fn write(generated: &Generated) -> Result<()> {
    let out = Path::new(OUT);
    fs::create_dir_all(out).with_context(|| format!("creating {OUT}"))?;
    let mut written = 0;
    for (name, text) in &generated.modules {
        let path = out.join(name);
        // Lake builds what is newer than its result.
        if fs::read_to_string(&path).ok().as_ref() != Some(text) {
            fs::write(&path, text).with_context(|| format!("writing {}", path.display()))?;
            written += 1;
        }
    }
    println!("{OUT}: {} Lean files, {written} changed", generated.modules.len());
    Ok(())
}

/// Whether the modules that are there are what the source gives.
fn is_written(generated: &Generated) -> Result<bool> {
    let mut good = true;
    for (name, text) in &generated.modules {
        let path = Path::new(OUT).join(name);
        let there = fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        if there != *text {
            println!("{}: not what the source gives", path.display());
            good = false;
        }
    }
    Ok(good)
}
