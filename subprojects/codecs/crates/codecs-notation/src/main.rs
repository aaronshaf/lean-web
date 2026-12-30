#![forbid(unsafe_code)]
//! `codecs-notation`: what the texts about codecs give formally, as Lean (spec 068 FR21): syntax tables, pseudo-code and tables of numbers.
//!
//! - `gen` reads the pinned texts and writes `subprojects/codecs/lean/Codecs/Gen/`. The words of these texts may not be in the repository, so
//!   nothing of them is.
//! - `gen --check` compares the modules with what `gen` writes, and gives every piece back from what was read of it, byte for byte.
//! - `coverage --input av1-spec=<directory>` counts the units of the texts (spec 004 FR25).
//! - `signs <section> <piece>` shows the signs of a piece with their numbers, for a correction.

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Result, bail};
use codecs_notation::{av1, coverage, markdown, read};
use versions::{DEFAULT_SET, Versions};

/// Where the modules are, from the root of the repository.
const OUT: &str = "subprojects/codecs/lean/Codecs/Gen/";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(Path::new("."), &arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("codecs-notation: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command for the repository with this root; `false` when it found something wrong.
fn run(root: &Path, arguments: &[&str]) -> Result<bool> {
    if let ["coverage", rest @ ..] = arguments {
        coverage::print(&rest.iter().map(|one| one.to_string()).collect::<Vec<_>>())?;
        return Ok(true);
    }
    let versions = Versions::load(root)?;
    let set = versions.set(DEFAULT_SET)?;
    let av1 = set.directory("av1-spec")?;
    match arguments {
        ["gen"] => {
            let modules = generated::files(av1::modules(&av1::read(&av1)?)?)?;
            println!("codecs-notation: {}", generated::write(&root.join(OUT), &modules)?);
            Ok(true)
        }
        ["gen", "--check"] => {
            let text = av1::read(&av1)?;
            let mut good = generated::is_right(&root.join(OUT), &generated::files(av1::modules(&text)?)?)?;
            for piece in &text.pieces {
                piece.check()?;
            }
            for open in &text.open {
                println!(
                    "codecs-notation: {} is {}: {}",
                    open.place,
                    if open.is_meant { "left out" } else { "not read" },
                    open.why
                );
                good &= open.is_meant;
            }
            text.check_names()?;
            let tables = text.check_sizes()?;
            let syntax = text.pieces.iter().filter(|piece| piece.is_syntax).count();
            println!(
                "codecs-notation: AV1: {syntax} syntax tables and {} blocks of code are read, and give the text back; {} constants, and {tables} \
                tables of numbers that have the sizes that they say",
                text.pieces.len() - syntax,
                text.constants.len()
            );
            Ok(good)
        }
        ["signs", section, piece] => {
            println!("{}", read::numbered(&markdown::sections(&av1)?, section, piece.parse()?)?);
            Ok(true)
        }
        _ => bail!(
            "the commands are `gen [--check]`, `coverage --input av1-spec=<directory>` and `signs <section> <piece>`"
        ),
    }
}
