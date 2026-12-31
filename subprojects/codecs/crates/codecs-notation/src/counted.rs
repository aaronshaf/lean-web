//! Which units of a text its program has by itself, for a text whose sentences, formulas and tables are counted together (`Block::units`): H.264's. The others count in
//! `coverage`.
//!
//! Each unit is judged alone, and one that nothing here says something about stays open:
//!
//! - A **syntax table** is one that the program is made of, whose tree gives its signs back.
//! - A **formula** is so too when it defines a function, or when it stands in a process that is read to its end, or beside a syntax table that calculates it.
//! - A **table** is one whose names, arrays or choices the program has (`columns`).
//! - A **sentence** gives an element its value in the syntax tables, or says between which numbers one stays, which the program with checks asks behind it, or is a step of a process that is read to its end. One that begins with elements and says what they are
//!   for is held when a process looks at each of them, or a variable follows from it. That a syntax table asks for one says only what is there: then it is enough for a
//!   sentence about what is present.
//!
//! And each has to be run: by a function that Lean starts (`Spec::starts`), or by one that such a function calls. What only stands beside these is open.
//!
//! What `readings.txt` says by hand is not among them: it has a mark that names what is made of it, and that waits for a second reader.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;

use crate::markdown::{Block, Kind, Section, Units};
use crate::processes::{State, first_open, functions};
use crate::scopes::{Kind as Of, Routine};
use crate::semantics;
use crate::signs::Sign;
use crate::spec::Spec;
use crate::text::Text;
use crate::tree::{Expr, Item, Stmt};
use crate::words::cursor::Reader;
use crate::words::{self, Paragraph};

/// The names of these units: `7.4.3/53`.
pub fn units(text: &Text) -> Result<BTreeSet<String>> {
    let reached = reached(text)?;
    let is_run = runs(text, &reached);
    let tables = tables(text);
    // What an element means is for the table that reads it.
    let is_meant = |section: &str| {
        let mut all = reached.iter().filter_map(|own| (text.spec.semantics)(&own.section));
        all.any(|own| own == section)
    };
    let phrases = text.readings.phrases(&text.sections)?;
    let asked = text.asked(&mut text.routines()?).0;
    let said = text.said.iter().enumerate().filter(|(at, (_, is_done))| *is_done || asked.contains(at));
    let said = said.filter(|(_, (own, _))| is_meant(&own.section));
    let gives: BTreeSet<(&str, usize, usize)> =
        said.map(|(_, (own, _))| (&*own.section, own.unit, own.sentence)).collect();
    let by_checks = text.checks.places();
    let is_by_hand = |section: &str, unit: usize| text.readings.of(section, unit).is_some();
    let (elements, used) = used(text, &reached, &is_run);
    let mut all = BTreeSet::new();
    for section in &text.sections {
        let number = &*section.number;
        let is_written = !Spec::is_among(text.spec.not_written, number);
        let piece =
            |units: &Units| text.pieces.iter().find(|own| own.section == number && own.piece == units.first);
        let is_step = |own: &Units| text.processes.pieces.contains(&(number.to_string(), own.first));
        for (block, own) in section.blocks.iter().filter_map(|block| Some((block, block.units.as_ref()?))) {
            let is_held = |unit: usize, says: &str| -> Result<bool> {
                Ok(match block.kind {
                    Kind::Syntax | Kind::Code if !is_written => false,
                    Kind::Syntax | Kind::Code => piece(own).is_some_and(|read| {
                        let mut names = read.items.iter().filter_map(|item| item.name());
                        names.any(|name| reached.iter().any(|own| own.function.name == name))
                            || is_step(own) && is_run.contains(number)
                    }),
                    Kind::Table => {
                        tables.contains(&(number, unit)) && (is_meant(number) || is_run.contains(number))
                    }
                    // What is said by hand has a mark.
                    _ if is_by_hand(number, unit) => false,
                    Kind::Prose if by_checks.contains(&format!("{number}/{unit}")) => true,
                    Kind::Prose if is_meant(number) || is_run.contains(number) => {
                        let place = (number.to_string(), own.first);
                        // A head says what stands under it, and is no more than that.
                        let is_hollow = text.processes.hollow.contains(&place)
                            && Some(unit) == own.numbered().last().map(|(at, _)| at);
                        let has_steps = !is_hollow
                            && is_run.contains(number)
                            && text.processes.states.get(&place) == Some(&State::Read);
                        let is_step = |signs: &[Sign]| {
                            has_steps && words::sentences(signs, &phrases).is_ok_and(|own| !own.is_empty())
                        };
                        let one = Paragraph::cut(says, block.line)?;
                        let signs = text.readings.reworded(one.signs());
                        // Each of its sentences by itself: one can say what an element is for, and the next one between which numbers it stays.
                        let all = semantics::sentences(&signs);
                        let is_done = |(sentence, signs): (usize, &[Sign])| {
                            is_meant(number) && gives.contains(&(number, unit, sentence))
                                || says_what_for(signs, &elements, &used)
                                || is_step(signs)
                        };
                        !all.is_empty() && all.into_iter().enumerate().all(is_done)
                    }
                    _ => false,
                })
            };
            for (unit, says) in own.numbered() {
                if is_held(unit, says)? {
                    all.insert(format!("{number}/{unit}"));
                }
            }
        }
    }
    Ok(all)
}

/// How a sentence goes on that says what elements are for.
const FOR: &[&str] = &[
    "specifies|specify|indicates|indicate|identifies|identify|selects|select",
    "is|are used",
    "is|are the|a|an",
    "together with",
];

/// Words of a sentence that says more than that.
const ASKS: &[&str] = &[
    "shall",
    "must",
    "should",
    "may",
    "inferred",
    "required",
    "requirement",
    "ignore",
    "ignored",
    "discard",
    "discarded",
    "constrained",
    "reserved",
    "forbidden",
];

/// Whether a sentence only says what the elements are for that it begins with, and something that runs looks at each of them: `a specifies …`, `a[ i ] and b are used …`,
/// `a equal to 1 indicates …`.
fn says_what_for(
    signs: &[Sign],
    elements: &BTreeSet<String>,
    used: &(BTreeSet<String>, BTreeSet<String>),
) -> bool {
    if signs.iter().any(|sign| ASKS.contains(&&*sign.text)) {
        return false;
    }
    let mut reader = Reader::new(signs);
    let Some(all) = reader.names_first() else { return false };
    let is_of_presence = signs.iter().any(|sign| ["present", "follow", "follows"].contains(&&*sign.text));
    let is_one = |own: &String| {
        elements.contains(own) && (used.0.contains(own) || is_of_presence && used.1.contains(own))
    };
    reader.takes("syntax? element|elements");
    reader.takes("plus|minus");
    if reader.at > 0 && ["plus", "minus"].contains(&&*signs[reader.at - 1].text) {
        reader.at += 1;
    }
    // `equal to 1`, `values equal to 3, 4, and 5`
    if reader.takes("values? not? equal to").is_some() {
        let end = (reader.at..signs.len()).find(|&at| {
            !(crate::parse::value(&signs[at].text).is_some()
                || [",", "and", "or"].contains(&&*signs[at].text))
        });
        reader.at = end.unwrap_or(signs.len());
    }
    all.iter().all(is_one) && reader.one_of(FOR).is_some()
}

/// The elements that the syntax tables read; and the names that a process looks at or a variable follows from, and those that a syntax table asks for.
#[allow(clippy::type_complexity)]
fn used(
    text: &Text,
    reached: &[Routine],
    is_run: &BTreeSet<&str>,
) -> (BTreeSet<String>, (BTreeSet<String>, BTreeSet<String>)) {
    let (mut elements, mut by_steps, mut by_tables) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    let behind = text.processes.behind.iter().filter(|(own, _)| is_run.contains(&&***own));
    let behind = behind.map(|(_, steps)| (steps.clone(), false));
    let own = reached.iter().map(|own| (own.function.body.clone(), own.kind != Of::Process));
    for (steps, is_table) in behind.chain(own) {
        let used = if is_table { &mut by_tables } else { &mut by_steps };
        steps.iter().for_each(|step| {
            step.walk(&mut |one| {
                // What is only given a value, or taken away, is not looked at; the indices of its place are.
                let to = match one {
                    Stmt::Read(to, _) | Stmt::Set(to, ..) | Stmt::Forget(to) => Some(to),
                    _ => None,
                };
                if let Stmt::Read(to, _) = one {
                    elements.extend(to.base().map(str::to_string));
                }
                let mut look = |own: &Expr| {
                    own.walk(&mut |one| {
                        if let Expr::Name(name) = one {
                            used.insert(name.clone());
                        }
                    });
                };
                let mut place = to;
                while let Some(Expr::At(array, index)) = place {
                    look(index);
                    place = Some(array);
                }
                one.expressions()
                    .into_iter()
                    .filter(|own| to.is_none_or(|to| !std::ptr::eq(*own, to)))
                    .for_each(look);
            });
        });
    }
    (elements, (by_steps, by_tables))
}

/// The functions that something starts, by itself or through others.
fn reached(text: &Text) -> Result<Vec<Routine>> {
    let mut all: BTreeMap<String, Routine> =
        text.routines()?.into_iter().map(|own| (own.function.name.clone(), own)).collect();
    let mut left: BTreeSet<String> = text.spec.starts.iter().map(|own| own.to_string()).collect();
    let mut found = Vec::new();
    while let Some(name) = left.pop_first() {
        // One that is taken already is there no more.
        let Some(own) = all.remove(&name) else { continue };
        functions::calls_of(&Item::Function(own.function.clone()), &mut left);
        own.function.body.iter().for_each(|step| {
            step.walk(&mut |one| {
                if let Stmt::Invoke(process, ..) = one {
                    left.insert(process.clone());
                }
            });
        });
        found.push(own);
    }
    Ok(found)
}

/// The sections whose processes are read to their ends, and those that say what elements mean, whose steps stand in the syntax tables.
fn runs<'a>(text: &'a Text, reached: &'a [Routine]) -> BTreeSet<&'a str> {
    let is_there = |section: &str| {
        reached.iter().any(|own| {
            (text.spec.semantics)(&own.section).as_deref() == Some(section)
                || text.readings.behind(&own.section).any(|own| own == section)
        })
    };
    let behind = text.processes.behind.keys().map(String::as_str);
    let own =
        reached.iter().filter(|own| own.kind == Of::Process && first_open(&own.function.body).is_none());
    let all = behind.filter(|own| !text.readings.is_apart(own) && is_there(own));
    all.chain(own.map(|own| &*own.section)).collect()
}

/// The tables that the program has.
fn tables(text: &Text) -> BTreeSet<(&str, usize)> {
    let mut all: BTreeSet<(&str, usize)> = text.spec.names.iter().map(|(place, ..)| *place).collect();
    all.extend(text.spec.choices.iter().map(|(place, _)| *place));
    let of = |section: &&Section| text.spec.arrays_in_rows.contains(&&*section.number);
    for section in text.sections.iter().filter(of) {
        let has_arrays = |own: &&Block| {
            let own = Section { blocks: vec![(*own).clone()], ..section.clone() };
            crate::columns::rows_of_arrays(&own) > 0
        };
        for block in section.blocks.iter().filter(|own| own.kind == Kind::Table).filter(has_arrays) {
            all.extend(block.units.as_ref().map(|own| (&*section.number, own.first)));
        }
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::signs::{Form, Piece};

    /// spec 068 FR21, spec 006 FR17: a sentence that says what elements are for is done when a process looks at each of them; one about what is there also when a syntax
    /// table asks for them. One that asks for more is not done by that.
    #[test]
    fn sentences_say_what_elements_are_for() {
        let set = |all: &[&str]| all.iter().map(|own| own.to_string()).collect::<BTreeSet<_>>();
        let elements = set(&["wool", "lamb", "hay", "goat"]);
        let used = (set(&["wool", "lamb"]), set(&["hay"]));
        let is = |source: &str| {
            says_what_for(&Piece::cut(source, Form::Words, 1).unwrap().signs, &elements, &used)
        };
        for done in [
            "wool specifies the coat.",
            "wool and lamb are used for something.",
            "wool plus 1 specifies the coat.",
            "wool equal to 1 indicates a coat.",
            "hay equal to 1 specifies that goat is present.",
        ] {
            assert!(is(done), "{done}");
        }
        for open in [
            "hay specifies the coat.",
            "goat specifies whether something follows.",
            "wool and goat specify the coat.",
            "The wool specifies the coat.",
            "wool specifies the coat, which shall be warm.",
            "wool is warm.",
        ] {
            assert!(!is(open), "{open}");
        }
    }
}
