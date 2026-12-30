#![forbid(unsafe_code)]
//! `itu-tables`: the tables of the ITU's texts that only PDF needs, as Lean, from their pinned PDFs (spec 070 FR5; spec 003 FR8).
//!
//! - `gen` writes the modules, and `gen --check` compares them with the texts.
//! - `show <text>` prints the tables of a text as they are read, by their cells and lines, for whoever has the text beside it.

mod fax;

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::document::Block;
use pdf_text::tables::{Cell, Table};
use pdf_text::{Document, Names, tables};
use versions::{DEFAULT_SET, Versions};

use crate::fax::{Fax, number};

/// Where the modules go, from the root of the repository.
const OUT: &str = "subprojects/pdf/lean/Pdf/Itu/Gen";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("itu-tables: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[&str]) -> Result<bool> {
    match arguments {
        ["gen"] => {
            println!("{OUT}: {}", generated::write(Path::new(OUT), &made()?)?);
            Ok(true)
        }
        ["gen", "--check"] => generated::is_right(Path::new(OUT), &made()?),
        ["show", text] => {
            let text = Text::read(text)?;
            for (page, table) in &text.tables {
                println!("page {page}: {} rows, {} columns", table.rows, table.columns);
                // By these a reader finds it, for the words may stand in no source.
                let head: Vec<String> = table.row(0).map(Cell::text).collect();
                println!(
                    "  its first row {:#018x}, the first cell {:#018x}",
                    number(&head),
                    number(&head[..1.min(head.len())])
                );
                for cell in &table.cells {
                    let lines: Vec<String> =
                        cell.lines.iter().map(|line| line.text().trim().to_string()).collect();
                    println!(
                        "  {}.{} ({} by {}) {:#018x}",
                        cell.row,
                        cell.column,
                        cell.rows,
                        cell.columns,
                        number(&lines)
                    );
                    cell.lines.iter().for_each(|line| println!("    {}", line.text()));
                }
            }
            Ok(true)
        }
        _ => bail!("the commands are `gen [--check]` and `show <text>`"),
    }
}

/// The modules of all texts.
fn made() -> Result<generated::Files> {
    let (t4, t6) = (Text::read("t4")?, Text::read("t6")?);
    let read = |text: &Text| {
        Fax::read(&text.tables.iter().map(|(_, table)| table.clone()).collect::<Vec<_>>(), &fax::TITLES)
    };
    let of = |text: &Text, name: &str| read(text).with_context(|| format!("the tables of {name}"));
    let times = t4.behind("4.2.4", "i.e., ")?;
    let times = times.strip_suffix(" × (EOL + 1).").context("4.2.4 of T.4 says otherwise how a page ends")?;
    let lean = fax::module(
        &of(&t4, "T.4")?,
        &of(&t6, "T.6")?,
        &t4.behind("4.1.2", "Format: ")?,
        &t6.behind("2.4", "Format: ")?,
        times.parse()?,
    )?;
    generated::files([("Fax.lean".to_string(), lean)])
}

/// A text with its tables, each with its page, which are in none of its paragraphs.
struct Text {
    document: Document,
    tables: Vec<(usize, Table)>,
}

impl Text {
    /// The text by its name in `external.toml`, as the version set pins it.
    fn read(name: &str) -> Result<Text> {
        let versions = Versions::load(Path::new("."))?;
        let set = versions.set(DEFAULT_SET)?;
        let names = Names::read(
            &set.directory(pdf_text::names::GLYPHS)?,
            &set.directory(pdf_text::names::METRICS)?,
            &set.directory(pdf_text::names::ENCODINGS)?,
        )?;
        let path = set.directory(name)?.join(format!("{name}.pdf"));
        let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
        let mut tables = Vec::new();
        let document = Document::read_without(bytes, &names, |page, shown| {
            tables.extend(tables::take(shown)?.into_iter().map(|table| (page, table)));
            Ok(())
        })?;
        Ok(Text { document, tables })
    }

    /// What stands behind some words in a section, up to the end of the line. Where they are there several times, it is the first one.
    fn behind(&self, section: &str, words: &str) -> Result<String> {
        let own = self.document.section(section).with_context(|| format!("no section {section}"))?;
        let text = own.blocks.iter().map(Block::text).collect::<Vec<_>>().join("\n");
        let found = text.lines().find_map(|line| line.split_once(words));
        let (_, rest) = found.with_context(|| format!("no `{words}` in {section}"))?;
        ensure!(!rest.trim().is_empty(), "nothing is behind `{words}` in {section}");
        Ok(rest.trim().to_string())
    }
}
