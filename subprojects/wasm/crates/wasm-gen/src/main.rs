#![forbid(unsafe_code)]
//! `wasm-gen`: the core language of WebAssembly, from its source in SpecTec (spec 016 FR1).
//!
//! ```text
//! wasm-gen gen [--check]
//! ```
//!
//! `gen` reads the source. With `--check` it also compares what it read with what the official tool says of
//! the same source.
//!
//! Exit status: 0 all is well, 1 something was found, 2 could not run.

mod official;
mod source;

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context, Result, bail};
use versions::Versions;

use source::Source;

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
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let check = match args[..] {
        ["gen"] => false,
        ["gen", "--check"] => true,
        _ => bail!("the commands: gen [--check]"),
    };
    let versions = Versions::load(Path::new("."))?;
    let latest = versions.set(versions::DEFAULT_SET)?;
    let directory = latest.directory("wasm")?;
    let source = Source::read(&directory)?;
    println!(
        "wasm {}: {} definitions in {} files",
        latest.version("wasm")?,
        source.defs.len(),
        source.files.0.len() - 1
    );
    Ok(!check || official::check(&source, &directory).context("comparing with the official tool")?)
}
