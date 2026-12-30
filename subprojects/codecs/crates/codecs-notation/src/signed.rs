//! Who has read which mark, check and form (spec 004 FR25): `spec-data/av1-spec/readings.txt` has a number for each unit, made of its words, what makes it
//! true and the Lean of that. A unit waits for a second reader until its number is there, and again when one of the three has changed.
//!
//! A form is read once and not at each place where it holds: its unit is `form/element`, and its number that of `marks.rs`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use units::marks::{Declarations, Readings, Signed, Waiting, number_of};

use crate::av1::Text;
use crate::coverage::LEAN;
use crate::markdown::{Block, Kind, Section};
use crate::marks::{Known, Mark};
use crate::read::Read;

/// Where the readings are, from the root of the repository.
const DATA: &str = "subprojects/codecs/spec-data/av1-spec/2023-06-12";

/// The words at the top of the file.
const HEAD: &str = "\
# What a second agent has read of AV1: the unit, a number for its words with what makes it true and the Lean of that, and the lane of the reader.
# `codecs-notation agree <lane> <unit> …` writes it, and `codecs-notation units --unread` shows what is to be read. When the number of a unit changes, it has
# to be read again. A form has the code that holds it as its words.
";

/// The program that has the forms.
const FORMS: &str = include_str!("marks.rs");

/// What makes a unit true, and what is to be read of it.
pub struct Tied {
    pub words: String,
    pub what: String,
    /// The Lean, or the steps.
    pub shown: String,
}

impl Tied {
    pub fn number(&self) -> u64 {
        number_of(&format!("{}\n{}\n{}", self.words, self.what, self.shown))
    }
}

fn data(root: &Path) -> PathBuf {
    root.join(DATA)
}

pub fn readings(root: &Path) -> Result<Readings> {
    Readings::at(&data(root))
}

/// The block of a unit, by its section.
fn block<'a>(section: &'a Section, unit: &str) -> Option<&'a Block> {
    let own = unit.split_once('/')?.1;
    let (kinds, at): (&[Kind], &str) = match own.split_once('-') {
        Some(("note", at)) => (&[Kind::Note], at),
        Some(("table", at)) => (&[Kind::Table], at),
        Some(("picture", at)) => (&[Kind::Picture], at),
        Some(("steps", at)) => (&[Kind::Code, Kind::Syntax], at),
        _ => (&[Kind::Prose], own),
    };
    let mut all = section.blocks.iter().filter(|block| kinds.contains(&block.kind));
    all.nth(at.parse::<usize>().ok()?.checked_sub(1)?)
}

/// Every unit that a mark or a check makes true or leaves out, and the forms.
pub fn tied(text: &Text) -> Result<BTreeMap<String, Tied>> {
    let lean = Declarations::of(Path::new(LEAN))?;
    let words = |unit: &str| {
        let section =
            text.sections.iter().find(|own| unit.split_once('/').is_some_and(|(at, _)| at == own.number));
        let block =
            section.and_then(|own| block(own, unit)).with_context(|| format!("there is no {unit}"))?;
        anyhow::Ok(block.source.split_whitespace().collect::<Vec<_>>().join(" ").replace('\\', ""))
    };
    let mut all = BTreeMap::new();
    let mut asked: BTreeSet<String> = BTreeSet::new();
    for (places, said) in text.checks.said() {
        for unit in places {
            asked.insert(unit.clone());
            let own = all.entry(unit.clone()).or_insert(Tied {
                words: words(&unit)?,
                what: "check".into(),
                shown: String::new(),
            });
            own.shown.push_str(&said);
        }
    }
    for (unit, mark) in text.marks.all() {
        ensure!(!asked.contains(unit), "{unit} has a check and a mark");
        let (what, shown) = match mark {
            Mark::Reader => ("reader".to_string(), String::new()),
            Mark::Head => ("head".to_string(), String::new()),
            Mark::Out(why) => (format!("out {why}"), String::new()),
            Mark::Uses(names) => (format!("uses {}", names.join(" ")), String::new()),
            Mark::Lean(names) => {
                let said = names.iter().map(|name| lean.said(name).unwrap_or("not there").to_string());
                (format!("lean {}", names.join(" ")), said.collect::<Vec<_>>().join("\n"))
            }
        };
        all.insert(unit.clone(), Tied { words: words(unit)?, what, shown });
    }
    for form in ["element", "function", "head"] {
        // Without the tests below it, which hold nothing.
        let shown = format!("{}\n", FORMS.split("#[cfg(test)]").next().unwrap_or(FORMS).trim_end());
        all.insert(
            format!("form/{form}"),
            Tied { words: String::new(), what: format!("the form `{form}`, held by `marks.rs`"), shown },
        );
    }
    Ok(all)
}

/// Whether a unit is asked for: by its name, `6.8.2/38`, or by a section above it, `6.8.2` or `6`.
fn is_asked(unit: &str, asked: &str) -> bool {
    let rest = unit.strip_prefix(asked);
    rest.is_some_and(|rest| {
        rest.is_empty() || !asked.contains('/') && (rest.starts_with('/') || rest.starts_with('.'))
    })
}

/// The words of a unit: its block, or the piece of notation that defines the name.
fn words(text: &Text, unit: &str) -> Result<String> {
    let own = unit.split_once('/').and_then(|(number, name)| {
        let section = text.sections.iter().find(|own| own.number == number)?;
        let defines = |piece: &&Read| {
            piece.section == number && piece.items.iter().any(|item| item.name() == Some(name))
        };
        let piece = text.pieces.iter().find(defines).map(Read::source);
        piece.or_else(|| block(section, unit).map(|own| &*own.source))
    });
    Ok(own.with_context(|| format!("there is no {unit}"))?.to_string())
}

/// What is to be read, or all of it: each unit with its words, what makes it true, and the Lean once, where it is first named. One that is asked for by its name and has neither a mark nor
/// a check is shown too: the program reads it, or it is open.
pub fn show(root: &Path, text: &Text, is_unread: bool, asked: &[&str]) -> Result<String> {
    let readings = readings(root)?;
    let mut out = String::new();
    let mut seen = BTreeSet::new();
    let mut count = 0;
    let all = tied(text)?;
    for (unit, own) in &all {
        let is_meant = asked.is_empty() || asked.iter().any(|one| is_asked(unit, one));
        if !is_meant || is_unread && readings.has(unit, own.number()) {
            continue;
        }
        count += 1;
        out.push_str(&format!("## {unit}\n{}\n  = {}\n", own.words, own.what));
        if !own.shown.is_empty() && seen.insert(own.shown.clone()) {
            out.push_str(&format!("{}\n", own.shown.trim_end()));
        }
    }
    for unit in asked.iter().filter(|unit| !is_unread && unit.contains('/') && !all.contains_key(**unit)) {
        count += 1;
        out.push_str(&format!("## {unit}\n{}\n  = no mark\n", words(text, unit)?.trim_end()));
    }
    out.push_str(&format!("{count} units\n"));
    Ok(out)
}

/// Say that a lane has read units as they are, of those that wait: by their names, by a section above them (`6.8`), or `all`, but for those behind `--but`. Gives how many are signed, and how
/// many of the named ones are left.
pub fn agree(root: &Path, text: &Text, lane: &str, asked: &[&str]) -> Result<(usize, usize)> {
    let mut readings = readings(root)?;
    let all = tied(text)?;
    let signed = Signed::of(asked)?;
    let is_named = |unit: &str, name: &str| name == "all" || is_asked(unit, name);
    for name in &signed.names {
        ensure!(all.keys().any(|unit| is_named(unit, name)), "there is no {name}");
    }
    let waiting: Vec<Waiting> = all
        .iter()
        .filter(|(unit, own)| {
            !readings.has(unit, own.number()) && signed.names.iter().any(|name| is_named(unit, name))
        })
        .map(|(unit, own)| (unit.clone(), (unit.clone(), own.number())))
        .collect();
    let (own, left) = signed.of_waiting(&waiting, is_named)?;
    let count = own.len();
    readings.sign(own, lane);
    readings.keep(&all.into_keys().collect());
    std::fs::create_dir_all(data(root))?;
    readings.write_with(&data(root), HEAD)?;
    Ok((count, left))
}

/// Whether a unit has been read: by itself, or its form.
pub fn is_read(readings: &Readings, tied: &BTreeMap<String, Tied>, unit: &str) -> bool {
    tied.get(unit).is_some_and(|own| readings.has(unit, own.number()))
}

/// The form that holds for a paragraph, if one does.
pub fn form(
    known: &Known,
    section: &Section,
    at: usize,
    text: &Text,
    lean: &Declarations,
) -> Result<Option<&'static str>> {
    Ok(known.form(section, at, &text.marks, lean)?.and_then(Result::ok))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 068 FR21, spec 004 FR25: a unit is asked for by its name or by a section above it, and its number is another one when its words, its mark or its Lean is another one.
    #[test]
    fn units_are_read_as_they_are() {
        assert!(is_asked("6.8.2/38", "6.8.2/38") && is_asked("6.8.2/38", "6.8") && is_asked("6.8.2/38", "6"));
        assert!(
            !is_asked("6.8.2/38", "6.8.2/3") && !is_asked("6.8.20/1", "6.8.2") && !is_asked("A.3/1", "6")
        );
        let of = |words: &str, what: &str, shown: &str| {
            Tied { words: words.into(), what: what.into(), shown: shown.into() }.number()
        };
        let own = of("a", "reader", "");
        assert!(own == of("a", "reader", "") && own != of("b", "reader", "") && own != of("a", "head", ""));
        assert_ne!(own, of("a", "reader", "def x := 1"));
    }
}
