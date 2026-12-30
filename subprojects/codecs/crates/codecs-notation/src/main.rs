#![forbid(unsafe_code)]
//! `codecs-notation`: what the texts about codecs give formally, as Lean (spec 068 FR21): syntax tables, pseudo-code and tables of numbers.
//!
//! - `gen` reads the pinned texts and writes `subprojects/codecs/lean/Codecs/Gen/`. The words of these texts may not be in the repository, so
//!   nothing of them is.
//! - `gen --check` compares the modules with what `gen` writes, and gives every piece back from what was read of it, byte for byte.
//! - `coverage --input av1-spec=<directory>` counts the units of the texts (spec 004 FR25). For those that are PDFs, which have no Lean yet, `list`, `marks`, `sign` and the other
//!   commands of `units::run` are here too, and `count <text> [<parts> | show <section> | of <section> …]` says how much of what kind is in which chapter.
//! - `signs <section> <piece>` shows the signs of a piece with their numbers, for a correction.
//! - `units [--unread] [<unit> …]` shows the units that a mark or a check makes true, with their words and the Lean, and any other that is asked for by its
//!   name; `agree <lane> <unit> … [--but <unit> …]` says that a second agent has read those of them that wait: by their names, by a section (`6.8`), or
//!   `all`. `forms` has the paragraphs that
//!   a form holds.
//! - `paragraphs <section>` shows the paragraphs with their numbers, `words <section> <paragraph>` the signs of one, and `steps <process>` what is
//!   made of the words about a process: for what is said by hand (`readings.txt`). `open` has what is not read, and names that do not fit.

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use codecs_notation::pdfs::How;
use codecs_notation::processes::State;
use codecs_notation::{av1, count, coverage, markdown, pdfs, read, show, signed, texts};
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
    let given: Vec<String> = arguments.iter().map(|one| one.to_string()).collect();
    if texts::is_asked(&given) {
        texts::run(&given)?;
        return Ok(true);
    }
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
            for own in text.open()? {
                println!("codecs-notation: {own}");
                good = false;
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
            let count = |own: &State| text.processes.states.values().filter(|state| *state == own).count();
            println!(
                "codecs-notation: AV1: {} processes and functions from its words: {} paragraphs are read, {} by hand, {} say nothing that is done, \
                and {} ask something of streams",
                text.processes.routines.len(),
                count(&State::Read),
                count(&State::ByHand),
                count(&State::Remark),
                count(&State::Requires)
            );
            Ok(good)
        }
        ["paragraphs", section] => {
            print!("{}", show::paragraphs(&markdown::sections(&av1)?, section));
            Ok(true)
        }
        ["words", section, paragraph] => {
            println!("{}", show::words(&markdown::sections(&av1)?, section, paragraph.parse()?)?);
            Ok(true)
        }
        ["steps", name] => {
            print!("{}", show::steps(&av1::read(&av1)?, name));
            Ok(true)
        }
        ["open"] => {
            let all = av1::read(&av1)?.open()?;
            all.iter().for_each(|own| println!("{own}"));
            Ok(all.is_empty())
        }
        ["units", rest @ ..] => {
            let is_unread = rest.first() == Some(&"--unread");
            let asked = &rest[usize::from(is_unread)..];
            print!("{}", signed::show(root, &av1::read(&av1)?, is_unread, asked)?);
            Ok(true)
        }
        ["agree", lane, asked @ ..] if !asked.is_empty() => {
            let (signed, left) = signed::agree(root, &av1::read(&av1)?, lane, asked)?;
            println!("codecs-notation: {lane} has read {signed} units; {left} of those named are left");
            Ok(true)
        }
        ["forms"] => {
            print!("{}", show::forms(&av1::read(&av1)?)?);
            Ok(true)
        }
        ["count", name, "pages", how, path, starts @ ..] => {
            // The same by pages, for a text whose parts have the same numbers: each part from the page that is named.
            let sections = pdfs::read(Path::new(path), "", How::of(how)?, &pdfs::names(&set)?)?;
            let starts = starts.iter().map(|own| Ok(own.parse()?)).collect::<Result<Vec<usize>>>()?;
            print!("{}", count::by_pages(&sections, &starts));
            println!("{name}");
            Ok(true)
        }
        ["count", name, rest @ ..] => {
            // A text by its name, or a file with how it is read: `count 14496-12 tagged <file>`.
            let names = pdfs::names(&set)?;
            let (sections, rest) = match rest {
                [how @ ("tagged" | "printed" | "numbered" | "scanned"), path, rest @ ..] => {
                    (pdfs::read(Path::new(path), "", How::of(how)?, &names)?, rest)
                }
                _ if *name == "av1-spec" => (markdown::sections(&av1)?, rest),
                _ => {
                    let text = pdfs::TEXTS.iter().find(|text| text.name == *name).context("no such text")?;
                    (text.sections(&set.directory(name)?, &names)?, rest)
                }
            };
            match rest {
                ["of", asked @ ..] => println!("{}", count::sum(&sections, asked)),
                ["show", section] => {
                    for own in sections.iter().filter(|own| own.number == *section) {
                        for block in &own.blocks {
                            println!("[{:?} {}] {}", block.kind, block.line, block.source.trim_end());
                        }
                    }
                }
                [parts] => print!("{}", count::show(&sections, parts.parse()?)),
                _ => print!("{}", count::show(&sections, 1)),
            }
            Ok(true)
        }
        ["signs", section, piece] => {
            println!("{}", read::numbered(&markdown::sections(&av1)?, section, piece.parse()?)?);
            Ok(true)
        }
        _ => bail!(
            "the commands are `gen [--check]`, `coverage --input av1-spec=<directory>`, `units [--unread] [<unit>|<section> …]`, \
            `agree <lane> <unit>|<section>|all … [--but <unit>|<section> …]`, `forms`, `signs <section> <piece>`, `paragraphs <section>`, \
            `words <section> <paragraph>`, \
            `steps <process>` and `open`"
        ),
    }
}
