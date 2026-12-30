//! `codecs-c coverage --input rfc6386=<directory> --input rfc-errata=<directory>`: the units of the RFC, a line of JSON for each (spec 004 FR25).
//!
//! The program of §20 defines the format (§1). Its units are its functions, its records and enumerations, and its tables, each by its section and its name:
//! `20.2/bool_get`. They are transcribed when `gen` makes Lean of them, and so is what the C in the sections before it defines: `13.2/DCTextra`. What these
//! sections tell in words, and the statements and tables that they show, are the parts of their sections, `13.2/4`, with marks (`units::marked`). The files that only
//! a caller of the library would use are left out.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result};
use rfc_text::corrections::{self, Correction};
use rfc_text::units::Text;
use rfc_text::{Rfc, errata};
use units::{Counted, Inputs, Kind, Said, Tree, Unit};

use crate::lean::{Library, PartKind};
use crate::narrative::Narrative;
use crate::source::Program;

pub const RFC: &str = "rfc6386";

/// The page of what is corrected in the C of the sections before the program. A checkout without it has not read that C, and counts their sentences alone.
const OF_THE_NARRATIVE: &str = "rfc6386-slips-of-the-narrative";

/// The decision that takes the program, and not the files that nobody needs who has no C.
const DECISION: &str = "spec 068 DEC-7";

/// The first section that is no part of the program, and tells whose it is.
const ABOUT_IT: [&str; 3] = ["20.25", "20.26", "20.27"];

/// The units of the RFC. Without corrections there is only what stands around the program, for it cannot be read as it is printed.
pub fn read(inputs: &Inputs, tree: &Tree, corrections: Option<&[Correction]>) -> Result<Vec<Counted>> {
    let directory = |name: &str| {
        let own = inputs.iter().find(|(own, _)| own == name);
        own.map(|(_, directory)| directory).with_context(|| format!("no `--input {name}=…`"))
    };
    let errata = errata::read(directory(errata::INPUT)?)?;
    let errata: Vec<u32> = errata.into_iter().filter(|own| own.text == RFC).map(|own| own.id).collect();
    let units = units(&text(directory(RFC)?)?, corrections, &errata, tree)?;
    Ok(vec![Counted { text: RFC.into(), cited: RFC.into(), file: format!("{RFC}.txt"), units }])
}

/// The text of the RFC as it is.
pub fn text(directory: &Path) -> Result<String> {
    let path = directory.join(format!("{RFC}.txt"));
    let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

/// What a program defines, by its sections.
fn parts(program: &Program, library: &Library) -> Vec<Said> {
    let section = |file: &str| program.sections.get(file).and_then(|own| own.strip_prefix('§'));
    // What a file of ours defines, that is there for what the RFC has not, is no unit.
    let mut parts: Vec<_> =
        library.parts.iter().filter_map(|((file, _), own)| Some((section(file)?, own))).collect();
    // A type can be called so twice: `typedef long int32;` and, better on some machines, `typedef int int32;`.
    parts.dedup_by(|(two, next), (one, own)| {
        one == two && own.name == next.name && [own.kind, next.kind] == [PartKind::Name; 2]
    });
    let homes: BTreeMap<&str, String> = parts
        .iter()
        .filter(|(_, own)| own.kind == PartKind::Function)
        .map(|(section, own)| (&*own.name, format!("{section}/{}", own.name)))
        .collect();
    let unit = |(section, own): &(&str, &crate::lean::Part)| {
        let kind = match own.kind {
            PartKind::Function => Kind::Algorithm,
            PartKind::Variable => Kind::Table,
            PartKind::Record | PartKind::Name => Kind::Structure,
        };
        let uses = own.calls.iter().filter_map(|name| homes.get(&**name).cloned()).collect();
        // In C a record and a table can have one name: the record has its word before it.
        let has_two =
            parts.iter().filter(|(other, two)| other == section && two.name == own.name).count() > 1;
        let word = if has_two && own.kind == PartKind::Record { "struct-" } else { "" };
        said(format!("{section}/{word}{}", own.name), section, kind, uses, None)
    };
    parts.iter().map(unit).collect()
}

/// A unit that is done, or that is left out.
fn said(unit: String, section: &str, kind: Kind, uses: Vec<String>, excluded: Option<&str>) -> Said {
    let excluded = excluded.map(str::to_string);
    let unit = Unit { text: RFC.into(), unit, kind, waits: vec![], uses, excluded };
    Said { unit, section: section.to_string(), ..Said::default() }
}

fn units(text: &str, corrections: Option<&[Correction]>, errata: &[u32], tree: &Tree) -> Result<Vec<Said>> {
    let has_program = corrections.is_some();
    let corrections = corrections.unwrap_or_default();
    let corrected = corrections::text(text, corrections)?;
    let read = |program: Program| -> Result<(Program, Library)> {
        let library = Library::read(&program)?;
        Ok((program, library))
    };
    let (program, library) =
        if has_program { read(Program::rfc6386(&corrected)?)? } else { Default::default() };
    let mut all = parts(&program, &library);
    // The sections before the program: what their C defines, and then what they say.
    let has_narrative = corrections.iter().any(|own| own.page.as_deref() == Some(OF_THE_NARRATIVE));
    let narrative = Narrative::read(&corrected)?;
    if has_narrative {
        let (program, library) = read(narrative.program)?;
        all.extend(parts(&program, &library));
    }
    let of = Text { name: RFC, cited: RFC, text: &narrative.text };
    let is_of_program = |name: &str| name.starts_with("20.");
    all.extend(rfc_text::units::units(&of, &[], tree).into_iter().filter(|own| !is_of_program(&own.section)));
    // A file can have nothing but macros and declarations. They are in what the others define.
    let of_files: BTreeMap<&str, bool> = program
        .sections
        .iter()
        .map(|(file, own)| (own.trim_start_matches('§'), library.files.contains(file)))
        .collect();
    let has_parts: Vec<String> = all.iter().map(|own| own.section.clone()).collect();
    for own in Rfc::read(text).sections.iter().filter(|own| is_of_program(&own.name) && has_program) {
        let is_apart = own.paragraphs.is_empty() || rfc_text::units::is_apart(own);
        if own.number.is_none() || has_parts.contains(&own.name) || is_apart || ABOUT_IT.contains(&&*own.name)
        {
            continue;
        }
        let is_read = of_files.get(&*own.name).copied().unwrap_or_default();
        all.push(said(own.name.clone(), &own.name, Kind::Definition, vec![], (!is_read).then_some(DECISION)));
    }
    for id in errata {
        let is_read = corrections.iter().any(|own| own.erratum == Some(*id));
        let name = format!("erratum {id}");
        all.push(said(name.clone(), &name, Kind::Requirement, vec![], (!is_read).then_some(DECISION)));
    }
    Ok(all)
}
