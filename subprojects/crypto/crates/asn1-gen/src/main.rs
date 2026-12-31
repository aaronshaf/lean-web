#![forbid(unsafe_code)]
//! `asn1-gen`: ASN.1 as Lean, from the texts that define it (spec 063 FR8; spec 003 FR8). The words of these texts may not be in the repository
//! (spec 003 FR14), so what is written has what they define and not how they say it: productions, items, names and numbers.
//!
//! - `gen` writes the modules, and `gen --check` compares them and holds the texts to themselves: each production has to print its lines back, and to be
//!   the same in the clause that defines it and in the annex that lists all of them.
//! - `read <text>` prints the productions as they are read.

mod lean;
mod productions;
mod tables;

use std::collections::BTreeMap;
use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::{Document, Names};
use versions::{DEFAULT_SET, Versions};

use crate::productions::{Grammar, grammar};

/// Where the modules go, from the root of the repository.
const OUT: &str = "subprojects/crypto/lean/Crypto/Gen";

/// The texts that define the notation, each with the annex that lists its productions.
pub const TEXTS: [(&str, &str); 4] = [("x680", "L"), ("x681", "F"), ("x682", "B"), ("x683", "B")];

/// How the annexes list some productions otherwise than the clauses that define them, as they are printed here. Another one is a mistake in what was read.
const OTHER: [&str; 3] = [
    "EmptyElementInteger: the annex begins with `|`",
    "EncodingControlSections: the annex does not have it",
    "EncodingControlSection: the annex does not have it",
];

/// The texts that have tables or pieces of ASN.1.
const SOURCES: [&str; 5] = ["x680", "x681", "x682", "x683", "x690"];

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("asn1-gen: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[&str]) -> Result<bool> {
    match arguments {
        ["gen"] => {
            let files = files(&grammars()?)?;
            println!("{OUT}: {}", generated::write(Path::new(OUT), &files)?);
            Ok(true)
        }
        ["gen", "--check"] => {
            let grammars = grammars()?;
            for (text, own) in &grammars {
                let count = own.productions.len();
                println!(
                    "{text}: {count} productions, each as its lines and as the annex have it, but for {}",
                    own.other.len()
                );
                own.other.iter().for_each(|what| println!("  {what}"));
            }
            let other: Vec<&str> =
                grammars.iter().flat_map(|(_, own)| &own.other).map(String::as_str).collect();
            ensure!(other == OTHER, "other productions than these differ from their annexes: {OTHER:?}");
            generated::is_right(Path::new(OUT), &files(&grammars)?)
        }
        ["read", text] => {
            for production in &one(text)?.productions {
                println!("{} ({})", production.show(), production.section);
            }
            Ok(true)
        }
        _ => bail!("the commands are `asn1-gen gen [--check]` and `asn1-gen read <text>`"),
    }
}

/// The modules: the productions of each text, the tables, and what the texts write in ASN.1.
fn files(grammars: &[(&'static str, Grammar)]) -> Result<generated::Files> {
    let documents: BTreeMap<&str, Document> =
        SOURCES.iter().map(|name| Ok((*name, document(name)?))).collect::<Result<_>>()?;
    let mut tables = Vec::new();
    for (name, document) in &documents {
        tables.extend(tables::tables(name, document)?);
    }
    let read = |piece: &'static tables::Piece| Ok((piece, piece.read(&documents[piece.text])?));
    let pieces = tables::PIECES.iter().map(read).collect::<Result<Vec<_>>>()?;
    let words = tables::words_that_begin(&documents["x681"])?;
    let rules = tables::encoding_rules(&documents["x690"])?;
    generated::files(lean::files(grammars, &tables, &pieces, &words, &rules)?)
}

/// A text by its name.
pub fn document(name: &str) -> Result<Document> {
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let names = Names::read(
        &set.directory("adobe-glyph-list")?,
        &set.directory("adobe-core14-metrics")?,
        &set.directory("encoding")?,
    )?;
    let path = set.directory(name)?.join(format!("{name}.pdf"));
    let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
    Document::read(bytes, &names).with_context(|| format!("in {}", path.display()))
}

fn one(name: &str) -> Result<Grammar> {
    let (text, annex) = TEXTS
        .iter()
        .find(|(text, _)| *text == name)
        .with_context(|| format!("`{name}` is none of the texts"))?;
    grammar(&document(text)?, annex).with_context(|| format!("in {text}"))
}

fn grammars() -> Result<Vec<(&'static str, Grammar)>> {
    let own: Vec<Result<(&str, Grammar)>> = std::thread::scope(|scope| {
        let all: Vec<_> =
            TEXTS.iter().map(|(text, _)| scope.spawn(move || Ok((*text, one(text)?)))).collect();
        all.into_iter().map(|own| own.join().expect("no thread panicked")).collect()
    });
    let own = own.into_iter().collect::<Result<Vec<_>>>()?;
    let mut names = std::collections::BTreeSet::new();
    for production in own.iter().flat_map(|(_, own)| &own.productions) {
        ensure!(names.insert(&production.name), "two productions are called `{}`", production.name);
    }
    drop(names);
    Ok(own)
}
