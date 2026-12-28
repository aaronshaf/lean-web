#![forbid(unsafe_code)]
//! `numbers [--node <program>] [--lean <program>] [--seed <n>] [--count <n>]`: compare the exact model's
//! Numbers with Node's (spec 012 FR10).

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result, bail};
use versions::Versions;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("numbers: {e:#}");
            ExitCode::from(2)
        }
    }
}

/// The Node that `cargo xtask fetch node` brought.
fn fetched_node() -> Result<PathBuf> {
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set("latest")?;
    let release = format!("release/node-v{}-linux-x64/bin/node", set.version("node")?);
    Ok(set.directory("node")?.join(release))
}

/// Compare, print a line for each operation, and say whether all results agree.
fn run(args: &[String]) -> Result<bool> {
    let (mut node, mut lean) = (None, PathBuf::from(".lake/build/bin/slean-ts-numbers"));
    let (mut seed, mut count) = (1, 20_000);
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let value = args.next().with_context(|| format!("{arg} needs a value"))?;
        match arg.as_str() {
            "--node" => node = Some(PathBuf::from(value)),
            "--lean" => lean = PathBuf::from(value),
            "--seed" => seed = value.parse()?,
            "--count" => count = value.parse()?,
            _ => bail!("no option {arg}"),
        }
    }
    let node = match node {
        Some(node) => node,
        None => fetched_node()?,
    };
    let tallies = numbers::compare(&node, &lean, seed, count)?;
    let mut agree = true;
    for (operation, tally) in &tallies {
        println!(
            "{operation:7} {:>8} the same, {:>5} different, {:>5} unknown",
            tally.same,
            tally.different.len(),
            tally.unknown
        );
        for (line, ours, theirs) in tally.different.iter().take(10) {
            println!("  {line}: {ours}, and Node gives {theirs}");
        }
        agree &= tally.different.is_empty();
    }
    Ok(agree)
}
