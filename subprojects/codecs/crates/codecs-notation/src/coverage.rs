//! `codecs-notation coverage --input av1-spec=<directory>`: the units of the texts, a line of JSON for each (spec 004 FR25).
//!
//! - A function, a table of numbers and a table of names are transcribed when `gen` makes Lean of them. Steps that are no function are a part of
//!   what the words around them say, and wait for these.
//! - Every paragraph and every item of a list is a unit by its number in the section, `7.9.2/3`, and so is a picture of a formula.
//! - A function also waits for the variables that it reads and that only words give a value, by their names.
//! - What the text calls informative is left out, and so is a piece of its notation that the reader names with a reason. A note is not called
//!   informative, and waits for somebody to look at it.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Result, ensure};
use units::sentences::{Binding, Form, Passage};
use units::{Kind as Of, Unit};

use crate::av1;
use crate::constants;
use crate::markdown::{Kind, Section};
use crate::tree::{Expr, Function, Item, Stmt};

const AV1: &str = "av1-spec";

const STEPS: &str = "the words around its pseudo-code";
const SENTENCE: &str = "a sentence of a process";
const TABLE: &str = "a table";
const COLUMN: &str = "a column of a table";
const FORMULA: &str = "a formula";
const UNSEEN: &str = "somebody to look at it";
const INFORMATIVE: &str = "the text says that it is informative";

/// The chapters that say in words what a decoder does. The others say what the words mean, and where the text comes from.
const PROCESSES: &[&str] = &["5", "6", "7", "8", "A", "B", "E"];

/// Print the units of these texts.
pub fn print(arguments: &[String]) -> Result<()> {
    use std::io::Write as _;
    let (inputs, others) = units::inputs(arguments)?;
    ensure!(others.is_empty(), "no option {}", others.join(" "));
    let mut out = std::io::stdout().lock();
    for (name, directory) in inputs {
        ensure!(name == AV1, "`{name}` is no text that this program reads");
        let (units, read) = of_av1(&directory)?;
        writeln!(out, "{}", units::read_line(AV1, &read))?;
        for unit in units {
            writeln!(out, "{}", unit.line()?)?;
        }
    }
    Ok(())
}

/// The units, and how many are from each file.
fn of_av1(directory: &Path) -> Result<(Vec<Unit>, BTreeMap<String, usize>)> {
    let text = av1::read(directory)?;
    let homes = homes(&text);
    let written = written(&text);
    let mut all: Vec<Unit> = Vec::new();
    let mut read: BTreeMap<String, usize> = BTreeMap::new();
    for section in &text.sections {
        let before = all.len();
        of_section(section, &text, &homes, &written, &mut all)?;
        *read.entry(section.file.to_string()).or_default() += all.len() - before;
    }
    let mut seen = BTreeSet::new();
    let twice = all.iter().find(|unit| !seen.insert(unit.unit.clone()));
    ensure!(twice.is_none(), "two units have the name {}", twice.map_or("", |unit| &unit.unit));
    Ok((all, read))
}

/// The unit in which each name is defined.
fn homes(text: &av1::Text) -> BTreeMap<String, String> {
    let items = text.pieces.iter().flat_map(|piece| piece.items.iter().map(|item| (&piece.section, item)));
    let mut homes: BTreeMap<String, String> = items
        .filter_map(|(section, item)| {
            let name = item.name()?;
            Some((name.to_string(), format!("{section}/{name}")))
        })
        .collect();
    for own in &text.constants {
        homes.insert(own.name.clone(), format!("{}/table-{}", own.section, own.table));
    }
    homes
}

fn of_section(
    section: &Section,
    text: &av1::Text,
    homes: &BTreeMap<String, String>,
    written: &BTreeSet<String>,
    all: &mut Vec<Unit>,
) -> Result<()> {
    let number = &section.number;
    let is_informative = section.is_informative(&text.sections);
    let chapter = number.split('.').next().unwrap_or_default();
    let mut put = |name: String, kind: Of, waits: Option<&str>, uses: Vec<String>, excluded: Option<&str>| {
        let excluded = is_informative.then_some(INFORMATIVE).or(excluded);
        all.push(Unit {
            text: AV1.into(),
            unit: format!("{number}/{name}"),
            kind,
            waits: waits.filter(|_| excluded.is_none()).map(str::to_string).into_iter().collect(),
            uses,
            excluded: excluded.map(str::to_string),
        });
    };
    for open in text.open.iter().filter(|open| open.section == *number) {
        let why = open.is_meant.then_some(&*open.why);
        put(format!("steps-{}", open.piece), Of::Algorithm, Some(STEPS), vec![], why);
    }
    let mut add =
        |name: String, kind: Of, waits: Option<&str>, uses: Vec<String>| put(name, kind, waits, uses, None);
    for piece in text.pieces.iter().filter(|piece| piece.section == *number) {
        let mut has_steps = false;
        for item in &piece.items {
            match item {
                Item::Function(function) => {
                    add(function.name.clone(), Of::Algorithm, None, calls(function, homes, written));
                }
                Item::Table(name, sizes, values) => {
                    let mut names = BTreeSet::new();
                    sizes.iter().chain([values]).for_each(|one| named(one, &mut names));
                    add(name.clone(), Of::Table, None, places(&names, homes));
                }
                Item::Step(_) | Item::Value(_) => has_steps = true,
            }
        }
        if has_steps {
            add(format!("steps-{}", piece.piece), Of::Algorithm, Some(STEPS), vec![]);
        }
    }
    let of = |kind: Kind| section.blocks.iter().filter(move |block| block.kind == kind).enumerate();
    for (at, block) in of(Kind::Table) {
        let waits = match constants::of_table(block)?.is_empty() {
            true => Some(TABLE),
            false => constants::has_more(block).then_some(COLUMN),
        };
        add(format!("table-{}", at + 1), Of::Table, waits, vec![]);
    }
    for (at, _) in of(Kind::Note) {
        add(format!("note-{}", at + 1), Of::Prose, Some(UNSEEN), vec![]);
    }
    for (at, _) in of(Kind::Picture) {
        add(format!("picture-{}", at + 1), Of::Definition, Some(FORMULA), vec![]);
    }
    for (at, block) in of(Kind::Prose) {
        let (kind, waits) = match binding(&block.source) {
            Some(binding) => (Of::Requirement, binding.waits()),
            None if PROCESSES.contains(&chapter) => (Of::Definition, SENTENCE),
            None => (Of::Prose, UNSEEN),
        };
        add((at + 1).to_string(), kind, Some(waits), vec![]);
    }
    Ok(())
}

/// What a paragraph says that binds, the strongest of it. What conforming streams keep to is asked for in other words.
fn binding(paragraph: &str) -> Option<Binding> {
    let mut passage = Passage::default();
    passage.push(paragraph, Form::Prose);
    let own = passage.sentences().iter().map(|(binding, _)| *binding).min();
    if passage.text().contains("a requirement of ") { Some(Binding::Must) } else { own }
}

/// The names in an expression: of tables, constants, variables and functions.
fn named(own: &Expr, names: &mut BTreeSet<String>) {
    own.walk(&mut |one| {
        if let Expr::Name(name) | Expr::Call(name, _) = one {
            names.insert(name.clone());
        }
    });
}

/// The variables that some function gives a value. A step that is in no function belongs to words.
fn written(text: &av1::Text) -> BTreeSet<String> {
    let mut all = BTreeSet::new();
    for item in text.pieces.iter().flat_map(|piece| &piece.items) {
        if let Item::Function(function) = item {
            all.extend(function.parameters.iter().cloned());
            all.extend(gives(function));
        }
    }
    all
}

/// The variables that a function gives a value: `a = b`, `a[ i ]++`, a syntax element.
fn gives(function: &Function) -> BTreeSet<String> {
    let mut all = BTreeSet::new();
    let mut look = |step: &Stmt| {
        if let Stmt::Set(to, ..) | Stmt::Read(to, _) = step {
            all.extend(to.base().map(str::to_string));
        }
        for own in step.expressions() {
            own.walk(&mut |one| {
                if let Expr::After(to, _) | Expr::Set(to, _) = one {
                    all.extend(to.base().map(str::to_string));
                }
            });
        }
    };
    function.body.iter().for_each(|step| step.walk(&mut look));
    all
}

/// What a function calls, and the tables and constants that it reads. A function that only words define is there by its name, and so is a
/// variable to which no function gives a value.
fn calls(function: &Function, homes: &BTreeMap<String, String>, written: &BTreeSet<String>) -> Vec<String> {
    let (mut names, mut called) = (BTreeSet::new(), BTreeSet::new());
    let mut look = |step: &Stmt| {
        for own in step.expressions() {
            named(own, &mut names);
            own.walk(&mut |one| {
                if let Expr::Call(name, _) = one {
                    called.insert(name.clone());
                }
            });
        }
    };
    function.body.iter().for_each(|step| step.walk(&mut look));
    names.remove(&function.name);
    called.remove(&function.name);
    names.retain(|name| !function.parameters.contains(name));
    let mut all = places(&names, homes);
    called.extend(names.into_iter().filter(|name| !written.contains(name)));
    all.extend(called.into_iter().filter(|name| !homes.contains_key(name)));
    all
}

fn places(names: &BTreeSet<String>, homes: &BTreeMap<String, String>) -> Vec<String> {
    let all: BTreeSet<&String> = names.iter().filter_map(|name| homes.get(name)).collect();
    all.into_iter().cloned().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse;
    use crate::signs::{Form, Piece};

    /// spec 004 FR25: a function uses what it calls and reads, by the units that define it, and what only words define by its name.
    #[test]
    fn functions_use_what_they_call() {
        let source = "a( b ) {\n  c = Tt[ b ] + a( 1 ) + Gg\n  if ( c == ONE )\n    d( e( ), Hh )\n}";
        let items = parse::items(&Piece::cut(source, Form::Code, 1).unwrap().signs).unwrap();
        let [Item::Function(own)] = &items[..] else { panic!() };
        let homes = [("Tt", "2/Tt"), ("ONE", "3/table-1"), ("d", "4/d"), ("a", "1/a")];
        let homes = homes.map(|(name, home)| (name.to_string(), home.to_string())).into_iter().collect();
        assert_eq!(gives(own), BTreeSet::from(["c".to_string()]));
        // Some other function gives `Hh` a value.
        let written = ["c", "Hh"].map(str::to_string).into_iter().collect();
        assert_eq!(calls(own, &homes, &written), ["2/Tt", "3/table-1", "4/d", "Gg", "e"]);
    }

    /// spec 004 FR25: a paragraph is a requirement by its strongest word, and by those that conforming streams are asked with.
    #[test]
    fn paragraphs_bind_by_their_words() {
        assert_eq!(binding("A must be 1. B should be 2."), Some(Binding::Must));
        assert_eq!(
            binding("It is a requirement of bitstream\nconformance that a is 1."),
            Some(Binding::Must)
        );
        assert_eq!(binding("A should be 1."), Some(Binding::Should));
        assert_eq!(binding("A is set equal to 1."), None);
    }
}
