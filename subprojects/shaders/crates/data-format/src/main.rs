#![forbid(unsafe_code)]
//! `data-format`: the Khronos Data Format Specification, which says how a shader's numbers stand in the blocks of a compressed texture (spec 067 FR8).
//!
//! ```text
//! data-format gen [--check]
//! data-format text [<section> …]
//! data-format coverage --input khronos-data-format=<directory>
//! ```
//!
//! `gen` writes the tables of the text and the steps that it has as code to `lean/Shaders/DataFormat/Gen/`, after the corrections in `spec-data/`. Each table is read whole, what the text says at two
//! places is compared, and code is printed back and compared with the page. With `--check` it writes nothing and holds the modules that are there to what it would write.
//!
//! `text` prints the sections with their numbers, and of those that are named, and of all below them, each paragraph, table, formula and piece of code, for people.
//!
//! `coverage` and the other commands are those of every reader (`units::run`).
//!
//! Exit status: 0 all is well, 1 something was found, 2 could not run.

mod adoc;
mod astc;
mod bptc;
mod code;
mod corrections;
mod etc;
mod lean;
mod mixtures;
mod pvrtc;
mod steps;
mod table;
mod units_of;
mod wires;

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use versions::{DEFAULT_SET, VersionSet, Versions};

use adoc::Section;

/// The name of the text in `external.toml`.
const TEXT: &str = "khronos-data-format";

/// Its first file, which includes the others.
const PAGE: &str = "dataformat.adoc";

/// Where the corrections of each version are, from the root of the repository.
const DATA: &str = "subprojects/shaders/spec-data/khronos-data-format";

/// Where the modules go.
const OUT: &str = "subprojects/shaders/lean/Shaders/DataFormat/Gen";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("data-format: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    match arguments.split_first() {
        Some((command, flags)) if command == "gen" => {
            let is_check = match flags {
                [] => false,
                [flag] if flag == "--check" => true,
                _ => bail!("`gen` has one option, `--check`"),
            };
            generate(is_check)
        }
        Some((command, names)) if command == "text" => {
            let versions = Versions::load(Path::new("."))?;
            let set = versions.set(DEFAULT_SET)?;
            show(&adoc::read(&set.directory(TEXT)?, PAGE)?, names);
            Ok(true)
        }
        _ => {
            units::run(env!("CARGO_PKG_NAME"), arguments, |inputs, _| units_of::read(inputs))?;
            Ok(true)
        }
    }
}

/// The text of a set as it is meant: with the corrections of its version.
fn read(set: &VersionSet) -> Result<Vec<Section>> {
    let mut all = adoc::read(&set.directory(TEXT)?, PAGE)?;
    let path = Path::new(DATA).join(set.version(TEXT)?).join("corrections.txt");
    let own = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let own = corrections::parse(&own).with_context(|| format!("in {}", path.display()))?;
    corrections::apply(&mut all, &own).with_context(|| format!("in {}", path.display()))?;
    Ok(all)
}

fn generate(is_check: bool) -> Result<bool> {
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let files = generated::files(lean::modules(read(&set)?)?)?;
    if is_check {
        return generated::is_right(Path::new(OUT), &files);
    }
    println!("{TEXT} {}: {}", set.version(TEXT)?, generated::write(Path::new(OUT), &files)?);
    Ok(true)
}

/// The sections with their numbers, and what the named ones and those below them have.
fn show(all: &[Section], names: &[String]) {
    for section in all {
        println!("{} {}", section.number, section.title);
        let is_named =
            |own: &String| section.number == *own || section.number.starts_with(&format!("{own}."));
        for (i, block) in section.blocks.iter().enumerate().filter(|_| names.iter().any(is_named)) {
            let is_note = if block.is_note { ", in a note" } else { "" };
            println!(
                "  {}. {}{is_note} {}: {}",
                i + 1,
                block.is.name(),
                block.ids.join(" "),
                block.words.replace('\n', " / ")
            );
        }
    }
}
