//! `notation units`, `mark` and `read`: the units of ECMA-262 with their marks (`notation::marks`), for whoever writes or reads them.

use anyhow::{Context, Result, ensure};
use notation::marks::marks;

use crate::clauses::{Units, general_of, lines_of, name_of_sentence, with_marks, with_reference};
use crate::coverage::{SECOND, Unit};
use crate::edition::{Transcribed, parts};
use crate::layout::Words;
use crate::texts::marks_of;

/// Whether a unit is named, or what it is in: its clause, or the table that it is a cell of.
fn is_named(unit: &Unit, name: &str) -> bool {
    unit.unit.strip_prefix(name).is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
}

/// Print units: those that are named, those of the clauses that are named, or all that wait for something. A line has the unit, its kind,
/// what it waits for or why it is left out, its mark, and what it says. With `lean`, the Lean that the mark names comes under it.
pub fn print(units: &Units, names: &[&str], lean: bool) -> Result<()> {
    let mut out = String::new();
    for unit in units.all()? {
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
            let said = units.library.known.lean_of(&marks(mark)?).join("\n");
            said.lines().for_each(|line| out += &format!("    {line}\n"));
        }
    }
    print!("{out}");
    Ok(())
}

/// Whether every mark names what there is, and every reading is of a sentence that there is.
pub fn check(units: &Units) -> Result<bool> {
    let all = units.all()?;
    let there = all.iter().map(|unit| unit.unit.clone());
    let sentences = units.read.book.sentences.iter().map(|(_, words)| name_of_sentence(words));
    let gone = units.library.readings.gone(&there.chain(sentences).collect());
    if !gone.is_empty() {
        println!("readings.txt has what is not there any more: {}", gone.join(", "));
    }
    let marked = all.iter().filter(|unit| unit.mark.is_some()).count();
    let open = all.iter().filter(|unit| unit.mark.is_some() && unit.waits.contains(SECOND)).count();
    let name = &units.read.edition.name;
    println!("{name}: {marked} sentences have a mark, {open} of them wait for a second reader");
    Ok(gone.is_empty())
}

/// Write marks into the layouts, or into `marks.txt` of a text that has none, from lines `<unit> <mark>`.
pub fn mark(units: &Units, lines: &str) -> Result<()> {
    let edition = &units.read.edition;
    let spec = edition.text()?;
    let mut wanted = marks_of(lines)?;
    for (unit, mark) in &wanted {
        let clause = unit.split('/').next().unwrap_or_default();
        units.library.known.check(&marks(mark)?, clause).with_context(|| format!("the mark of {unit}"))?;
    }
    let count = wanted.len();
    let texts = lines_of(&spec);
    if !edition.is_committed() {
        let all = marks_of(&edition.marks()?)?.into_iter().chain(wanted.clone()).collect();
        for part in &units.read.transcribed {
            with_marks(&texts, &part.layout, &mut wanted)?;
        }
        ensure!(wanted.is_empty(), "no such units: {}", wanted.into_keys().collect::<Vec<_>>().join(", "));
        edition.write_marks(&all)?;
        println!("{count} marks");
        return Ok(());
    }
    for part in parts(&spec) {
        let known = units.read.transcribed.iter().find(|known| known.id == part.id).cloned();
        let mut of_part = known.unwrap_or_else(|| Transcribed {
            id: part.id.clone(),
            top: part.top.clone(),
            clauses: vec![],
            layout: part.text(&spec).iter().map(|(_, line)| format!("{line}\n")).collect(),
            words: Words::default(),
        });
        let before = wanted.len();
        of_part.layout = with_marks(&texts, &of_part.layout, &mut wanted)?;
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
pub fn read(units: &mut Units, lane: &str, names: &[&str]) -> Result<()> {
    let all = units.all()?;
    let (book, library) = (&units.read.book, &mut units.library);
    let mut count = 0;
    for name in names {
        let of_name: Vec<&Unit> =
            all.iter().filter(|unit| is_named(unit, name) && unit.mark.is_some()).collect();
        ensure!(!of_name.is_empty(), "no unit with a mark is called `{name}`");
        for unit in of_name.into_iter().filter(|unit| unit.waits.contains(SECOND)) {
            let mark = unit.mark.as_deref().unwrap_or_default();
            let marks = marks(mark)?;
            let general =
                general_of(book, &unit.says).filter(|(of, _)| with_reference(of, &unit.says) == mark);
            let (name, number) = match general {
                Some((of, words)) => (name_of_sentence(words), library.known.number(words, of, &marks)),
                None => (unit.unit.clone(), library.known.number(&unit.says, mark, &marks)),
            };
            library.readings.add(&name, number, lane);
            count += 1;
        }
    }
    library.readings.write(&units.read.edition.data)?;
    println!("{count} read");
    Ok(())
}
