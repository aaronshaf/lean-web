//! `notation units`, `mark` and `read`: the units of ECMA-262 with their marks (`notation::marks`), for whoever writes or reads them.

use std::collections::BTreeMap;

use anyhow::{Context, Result, ensure};
use notation::marks::marks;

use crate::clauses::{Library, general_of, name_of_sentence, units, with_marks, with_reference};
use crate::coverage::{SECOND, Unit};
use crate::edition::{Edition, Transcribed, parts};
use crate::layout::Words;
use crate::spec::Spec;

/// Whether a unit is named, or what it is in: its clause, or the table that it is a cell of.
fn is_named(unit: &Unit, name: &str) -> bool {
    unit.unit.strip_prefix(name).is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
}

/// Print units: those that are named, those of the clauses that are named, or all that wait for something. A line has the unit, its kind,
/// what it waits for or why it is left out, its mark, and what it says. With `lean`, the Lean that the mark names comes under it.
pub fn print(edition: &Edition, library: &Library, names: &[&str], lean: bool) -> Result<()> {
    let mut out = String::new();
    for unit in units(edition, library)? {
        let is_asked = names.iter().any(|name| is_named(&unit, name));
        if !is_asked && (!names.is_empty() || unit.waits.is_empty() || unit.excluded.is_some()) {
            continue;
        }
        let state = unit.excluded.map_or_else(
            || unit.waits.iter().cloned().collect::<Vec<_>>().join("; "),
            |why| format!("({why})"),
        );
        let mark = unit.mark.as_deref().unwrap_or("-");
        out += &format!("{}\t{}\t{state}\t{mark}\t{}\n", unit.unit, unit.kind, unit.says.replace('\n', " "));
        if lean && let Some(mark) = &unit.mark {
            let said = library.known.lean_of(&marks(mark)?).join("\n");
            said.lines().for_each(|line| out += &format!("    {line}\n"));
        }
    }
    print!("{out}");
    Ok(())
}

/// Whether every mark names what there is, and every reading is of a sentence that there is.
pub fn check(edition: &Edition, library: &Library) -> Result<bool> {
    let book = edition.phrasebook()?;
    let units = units(edition, library)?;
    let there = units.iter().map(|unit| unit.unit.clone());
    let there = there.chain(book.sentences.iter().map(|(_, words)| name_of_sentence(words))).collect();
    let gone = library.readings.gone(&there);
    if !gone.is_empty() {
        println!("readings.txt has what is not there any more: {}", gone.join(", "));
    }
    let marked = units.iter().filter(|unit| unit.mark.is_some()).count();
    let open = units.iter().filter(|unit| unit.mark.is_some() && unit.waits.contains(SECOND)).count();
    println!("{marked} sentences have a mark, {open} of them wait for a second reader");
    Ok(gone.is_empty())
}

/// Write marks into the layouts, from lines `<unit> <mark>`.
pub fn mark(edition: &Edition, library: &Library, lines: &str) -> Result<()> {
    let spec = Spec::read(&edition.source.join("spec.html"))?;
    let mut wanted: BTreeMap<String, String> = BTreeMap::new();
    for line in lines.lines().map(str::trim).filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let (unit, mark) =
            line.split_once(' ').with_context(|| format!("not a unit with its mark: {line}"))?;
        let clause = unit.split('/').next().unwrap_or_default();
        library.known.check(&marks(mark)?, clause).with_context(|| format!("the mark of {unit}"))?;
        ensure!(wanted.insert(unit.to_string(), mark.to_string()).is_none(), "{unit} has two marks");
    }
    let count = wanted.len();
    let transcribed = edition.read()?;
    for part in parts(&spec) {
        let known = transcribed.iter().find(|known| known.id == part.id).cloned();
        let mut of_part = known.unwrap_or_else(|| Transcribed {
            id: part.id.clone(),
            top: part.top.clone(),
            clauses: vec![],
            layout: part.text(&spec).iter().map(|(_, line)| format!("{line}\n")).collect(),
            words: Words::default(),
        });
        let before = wanted.len();
        of_part.layout = with_marks(&spec, &of_part.layout, &mut wanted)?;
        if wanted.len() < before {
            edition.write(&part, &of_part)?;
        }
    }
    ensure!(wanted.is_empty(), "no such units: {}", wanted.into_keys().collect::<Vec<_>>().join(", "));
    println!("{count} marks");
    Ok(())
}

/// Say that a lane has read the marks of some units, or of all units of some clauses. They count as read until the words, the mark or the
/// Lean change. A unit that has its mark from the phrasebook stands for all that do.
pub fn read(edition: &Edition, library: &mut Library, lane: &str, names: &[&str]) -> Result<()> {
    let book = edition.phrasebook()?;
    let units = units(edition, library)?;
    let mut count = 0;
    for name in names {
        let of_name: Vec<&Unit> =
            units.iter().filter(|unit| is_named(unit, name) && unit.mark.is_some()).collect();
        ensure!(!of_name.is_empty(), "no unit with a mark is called `{name}`");
        for unit in of_name.into_iter().filter(|unit| unit.waits.contains(SECOND)) {
            let text = unit.mark.as_deref().unwrap_or_default();
            let marks = marks(text)?;
            let general =
                general_of(&book, &unit.says).filter(|(of, _)| with_reference(of, &unit.says) == text);
            let (name, number) = match general {
                Some((of, words)) => (name_of_sentence(words), library.known.number(words, of, &marks)),
                None => (unit.unit.clone(), library.known.number(&unit.says, text, &marks)),
            };
            library.readings.add(&name, number, lane);
            count += 1;
        }
    }
    library.readings.write(&edition.data)?;
    println!("{count} read");
    Ok(())
}
