//! `codecs-c coverage --input rfc6386=<directory> --input rfc-errata=<directory>`: the units of the RFC, a line of JSON for each (spec 004 FR25).
//!
//! The program of §20 defines the format (§1). Its units are its functions, its records and enumerations, and its tables, each by its section and its name:
//! `20.2/bool_get`. They are transcribed when `gen` makes Lean of them. What the sections before it tell in words is left out by the decision that says so, and
//! so are the errata about these, and the files that only a caller of the library would use.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use rfc_text::corrections::{self, Correction};
use rfc_text::{Rfc, errata};
use units::{Kind, Unit};

use crate::lean::{Library, PartKind};
use crate::source::Program;

pub const RFC: &str = "rfc6386";

/// The decision that takes the program and not the words around it.
const DECISION: &str = "spec 068 DEC-7";

/// The first section that is no part of the program, and tells whose it is.
const ABOUT_IT: [&str; 3] = ["20.25", "20.26", "20.27"];

/// Print the units of these texts. Without corrections there is only what stands around the program, for it cannot be read as it is printed.
pub fn print(arguments: &[String], corrections: Option<&[Correction]>) -> Result<()> {
    use std::io::Write as _;
    let (inputs, others) = units::inputs(arguments)?;
    ensure!(others.is_empty(), "no option {}", others.join(" "));
    let directory = |name: &str| {
        let own = inputs.iter().find(|(own, _)| own == name);
        own.map(|(_, directory)| directory).with_context(|| format!("no `--input {name}=…`"))
    };
    let errata = errata::read(directory(errata::INPUT)?)?;
    let errata: Vec<u32> = errata.into_iter().filter(|own| own.text == RFC).map(|own| own.id).collect();
    let all = units(&text(directory(RFC)?)?, corrections, &errata)?;
    let mut out = std::io::stdout().lock();
    writeln!(out, "{}", units::read_line(RFC, &BTreeMap::from([(format!("{RFC}.txt"), all.len())])))?;
    for unit in all {
        writeln!(out, "{}", unit.line()?)?;
    }
    Ok(())
}

/// The text of the RFC as it is.
pub fn text(directory: &Path) -> Result<String> {
    let path = directory.join(format!("{RFC}.txt"));
    let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

fn units(text: &str, corrections: Option<&[Correction]>, errata: &[u32]) -> Result<Vec<Unit>> {
    let read = |own: &[Correction]| -> Result<(Program, Library)> {
        let program = Program::rfc6386(&corrections::text(text, own)?)?;
        let library = Library::read(&program)?;
        Ok((program, library))
    };
    let has_program = corrections.is_some();
    let corrections = corrections.unwrap_or_default();
    let (program, library) = if has_program { read(corrections)? } else { Default::default() };
    let section = |file: &str| program.sections.get(file).and_then(|own| own.strip_prefix('§'));
    // What a file of ours defines, that is there for what the RFC has not, is no unit.
    let parts: Vec<_> =
        library.parts.iter().filter_map(|((file, _), own)| Some((section(file)?, own))).collect();
    let homes: BTreeMap<&str, String> = parts
        .iter()
        .filter(|(_, own)| own.kind == PartKind::Function)
        .map(|(section, own)| (&*own.name, format!("{section}/{}", own.name)))
        .collect();
    let mut all = Vec::new();
    let mut add = |unit: String, kind: Kind, uses: Vec<String>, excluded: Option<&str>| {
        let excluded = excluded.map(str::to_string);
        all.push(Unit { text: RFC.into(), unit, kind, waits: vec![], uses, excluded });
    };
    for (section, own) in &parts {
        let kind = match own.kind {
            PartKind::Function => Kind::Algorithm,
            PartKind::Variable => Kind::Table,
            PartKind::Record => Kind::Structure,
        };
        let uses = own.calls.iter().filter_map(|name| homes.get(&**name).cloned()).collect();
        // In C a record and a table can have one name: the record has its word before it.
        let has_two =
            parts.iter().filter(|(other, two)| other == section && two.name == own.name).count() > 1;
        let word = if has_two && own.kind == PartKind::Record { "struct-" } else { "" };
        add(format!("{section}/{word}{}", own.name), kind, uses, None);
    }
    // A file can have nothing but macros and declarations. They are in what the others define.
    let of_files: BTreeMap<&str, bool> = program
        .sections
        .iter()
        .map(|(file, own)| (own.trim_start_matches('§'), library.files.contains(file)))
        .collect();
    for own in &Rfc::read(text).sections {
        let has_parts = parts.iter().any(|(section, _)| *section == own.name);
        let is_apart = own.paragraphs.is_empty() || rfc_text::units::is_apart(own);
        let is_program = own.name.starts_with("20.") && !has_program;
        if own.number.is_none() || has_parts || is_apart || is_program || ABOUT_IT.contains(&&*own.name) {
            continue;
        }
        let is_read = of_files.get(&*own.name).copied().unwrap_or_default();
        add(own.name.clone(), Kind::Definition, vec![], (!is_read).then_some(DECISION));
    }
    for id in errata {
        let is_read = corrections.iter().any(|own| own.erratum == Some(*id));
        add(format!("erratum {id}"), Kind::Requirement, vec![], (!is_read).then_some(DECISION));
    }
    Ok(all)
}
