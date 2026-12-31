//! The units of the texts that are PDFs (spec 004 FR25): what `units::run` asks of each of them, `coverage` first of all. A unit is a section, and its parts are each sentence
//! of it, each syntax table, each other table, each formula or piece of pseudo-code and each picture. Captions and headings are none, but for a heading that is a sentence
//! itself, as those are that define the terms of ITU-T H.222.0.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result};
use pdf_text::Names;
use pdf_text::names::{ENCODINGS, GLYPHS, METRICS};
use units::citations::{Labels, references};
use units::rules::{Bound, bound};
use units::sentences::{Form, Passage};
use units::{Counted, Inputs, Kind as Of, Said, Tree, Unit};

use crate::count::is_index;
use crate::markdown::{Kind, Section};
use crate::pdfs::{TEXTS, Text};
use crate::{counted, laid, spec};

const SYNTAX: &str = "a table of syntax";
const TABLE: &str = "a table";
const FORMULA: &str = "a formula";
const FIGURE: &str = "a figure";
const DEFINITION: &str = "a definition in words";
const INFORMATIVE: &str = "the text says that its section is informative";
const LIST: &str = "its section is an index or a list of references";

/// The program's name, as it says it.
const PROGRAM: &str = "codecs-notation";

/// What `units::run` can be asked of a text by its name.
const COMMANDS: [&str; 8] = ["left-out", "list", "marks", "readings", "rules", "sentences", "show", "sign"];

/// Whether these arguments ask something of one of the texts that are PDFs.
pub fn is_asked(arguments: &[String]) -> bool {
    let is_one = |name: &str| TEXTS.iter().any(|text| text.name == name);
    match arguments {
        [command, text, ..] => COMMANDS.contains(&command.as_str()) && is_one(text),
        _ => false,
    }
}

/// Do what `units::run` is asked, of these texts alone.
pub fn run(arguments: &[String]) -> Result<()> {
    units::run(PROGRAM, arguments, read)
}

/// The units of these texts among the inputs.
fn read(inputs: &Inputs, tree: &Tree) -> Result<Vec<Counted>> {
    let directory = |name: &str| {
        let own = inputs.iter().find(|(own, _)| own == name).map(|(_, directory)| directory.as_path());
        own.with_context(|| format!("no `--input {name}=…`, which it needs besides the texts"))
    };
    let names = Names::read(directory(GLYPHS)?, directory(METRICS)?, directory(ENCODINGS)?)?;
    let asked = inputs.iter().filter_map(|(name, directory)| {
        Some((TEXTS.iter().find(|text| text.name == name)?, directory.as_path()))
    });
    let asked: Vec<(&Text, &Path)> = asked.collect();
    // The longest ones take some seconds each.
    let all: Vec<Result<Vec<Counted>>> = std::thread::scope(|scope| {
        let names = &names;
        let work = |&(text, directory): &(&'static Text, &'_ Path)| {
            let directory = directory.to_path_buf();
            scope.spawn(move || {
                let sections = text.sections(&directory, names)?;
                let of_file = |file: &&str| Counted {
                    text: text.name.into(),
                    cited: text.cited.into(),
                    file: file.to_string(),
                    units: units(text, file, &sections, tree),
                };
                let mut all: Vec<Counted> = text.files.iter().map(of_file).collect();
                if text.name == spec::H264.input {
                    let read = counted::units(&laid::read(&directory, names)?)?;
                    for own in all.iter_mut().flat_map(|own| &mut own.units) {
                        own.read = parts(own, &read);
                        // The program or a mark says of each formula and table what it does. That a comment cites the section says it of none.
                        own.by.clear();
                    }
                }
                Ok(all)
            })
        };
        let threads: Vec<_> = asked.iter().map(work).collect();
        threads.into_iter().map(|own| own.join().expect("no thread panicked")).collect()
    });
    Ok(all.into_iter().collect::<Result<Vec<_>>>()?.into_iter().flatten().collect())
}

/// The parts of a unit that are among those that a program has: `7.4.3/53` is the 53rd one of `7.4.3`.
fn parts(own: &Said, read: &BTreeSet<String>) -> BTreeSet<usize> {
    let count = own.passage.parts().len();
    (1..=count).filter(|part| read.contains(&format!("{}/{part}", own.unit.unit))).collect()
}

/// The units of the sections of a file, each with a name of its own: a number that comes again, as in each appendix of BT.601, has ` (2)` behind it.
fn units(text: &Text, file: &str, sections: &[Section], tree: &Tree) -> Vec<Said> {
    let mut times: BTreeMap<String, usize> = BTreeMap::new();
    let mut all = Vec::new();
    for section in sections.iter().filter(|own| own.file == file && !is_index(own)) {
        let own = if section.number.is_empty() { &section.title } else { &section.number };
        let count = times.entry(own.clone()).or_default();
        *count += 1;
        let name = if *count == 1 { own.clone() } else { format!("{own} ({count})") };
        all.extend(unit(text, name, section, sections, tree));
    }
    all
}

/// Whether a section only lists other texts.
fn is_list(section: &Section) -> bool {
    let title = section.title.to_lowercase();
    ["bibliography", "normative references", "references"].iter().any(|own| title == *own)
}

/// Whether a heading says something itself: `2.1.33 lid: What a box is closed with`.
pub fn says_something(title: &str) -> bool {
    let words = |text: &str| text.split_whitespace().count();
    title.ends_with('.')
        || words(title) > 14
        || title.split_once(": ").is_some_and(|(_, rest)| words(rest) > 3)
}

fn unit(text: &Text, name: String, section: &Section, all: &[Section], tree: &Tree) -> Option<Said> {
    let mut passage = Passage::without_convention();
    let mut has_constructs = false;
    for block in &section.blocks {
        let source = block.source.trim();
        let construct = match block.kind {
            Kind::Syntax => Some((Of::Algorithm, SYNTAX)),
            Kind::Code => Some((Of::Algorithm, FORMULA)),
            Kind::Table => Some((Of::Table, TABLE)),
            Kind::Picture => Some((Of::Definition, FIGURE)),
            Kind::Prose | Kind::Note => None,
            Kind::Heading if says_something(&section.title) => {
                passage.push_at(&section.title, Form::Prose, 0.0);
                continue;
            }
            Kind::Heading | Kind::Caption | Kind::Comment | Kind::Space => continue,
        };
        if source.is_empty() {
            continue;
        }
        let form = if construct.is_some() { Form::Notation } else { Form::Prose };
        passage.push_at(source, form, block.depth as f64);
        if let Some((kind, waits)) = construct {
            passage.is_of(kind, waits);
            has_constructs = true;
        }
    }
    if passage.is_empty() {
        return None;
    }
    let Bound { mut waits, by } =
        bound(&passage, tree, (text.name, text.cited), &name, false, has_constructs);
    if by.is_empty() && waits.is_empty() {
        waits.insert(DEFINITION);
    }
    let excluded = match () {
        () if is_list(section) => Some(LIST),
        () if section.is_informative(all) => Some(INFORMATIVE),
        () => tree.left_out(text.cited, &name),
    };
    let uses = |says: &str| {
        let named = references(says, text.cited, &Labels::new()).into_iter();
        named
            .filter_map(|place| match place.section {
                Some(other) if place.text == text.cited => (other != name).then_some(other),
                None if place.text == text.cited => None,
                None => Some(place.text),
                Some(other) => Some(format!("{}:{other}", place.text)),
            })
            .collect::<Vec<String>>()
    };
    let of_parts = passage.parts().into_iter().map(|(_, says)| uses(says).into_iter().collect()).collect();
    let unit = Unit {
        text: text.name.into(),
        unit: name.clone(),
        kind: if passage.sentences().is_empty() { Of::Definition } else { Of::Requirement },
        waits: waits.into_iter().map(str::to_string).collect(),
        uses: uses(passage.text())
            .into_iter()
            .collect::<std::collections::BTreeSet<String>>()
            .into_iter()
            .collect(),
        excluded: excluded.map(str::to_string),
    };
    Some(Said { unit, section: name, passage, by, uses: of_parts, ..Said::default() })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::markdown::Block;

    fn section(number: &str, title: &str, blocks: &[(Kind, &str)]) -> Section {
        let heading = (Kind::Heading, title);
        let all = std::iter::once(&heading).chain(blocks);
        let blocks = all.map(|(kind, source)| Block {
            kind: *kind,
            line: 1,
            depth: 0,
            source: source.to_string(),
            units: None,
        });
        Section { number: number.into(), title: title.into(), file: "box.pdf", blocks: blocks.collect() }
    }

    /// spec 004 FR25: a text that is a PDF counts by its sentences, its tables, its formulas and its pictures; what it says of itself in a heading counts too, and a
    /// caption and a list of references do not.
    #[test]
    fn pdfs_count_by_their_sentences() {
        let text = &TEXTS[1];
        let sections = [
            section("", "Contents", &[(Kind::Prose, "1 Boxes")]),
            section(
                "1",
                "Boxes",
                &[
                    (Kind::Prose, "The lid shall be blue. It has a key."),
                    (Kind::Syntax, "| box( ) { | Descriptor |\n| lid | u(1) |\n| } |"),
                    (Kind::Code, "area = 2 * side"),
                    (Kind::Caption, "Table 1 – Lids"),
                    (Kind::Table, "| 1 | 2 |"),
                    (Kind::Picture, "lid key"),
                ],
            ),
            section("1.1", "lid: What a box is closed with", &[]),
            section("2", "References", &[(Kind::Prose, "A book about boxes.")]),
            section("2", "Keys", &[(Kind::Prose, "They are of iron.")]),
        ];
        let all = units(text, "box.pdf", &sections, &Tree::default());
        let of = |said: &Said| {
            let parts: Vec<&str> = said.passage.parts().into_iter().map(|(_, says)| says).collect();
            (said.unit.unit.clone(), parts.len(), said.unit.excluded.is_some())
        };
        let found: Vec<(String, usize, bool)> = all.iter().map(of).collect();
        let expected = [("1", 6, false), ("1.1", 1, false), ("2", 1, true), ("2 (2)", 1, false)];
        assert_eq!(found, expected.map(|(name, parts, is_out)| (name.to_string(), parts, is_out)));
        let passage = &all[0].passage;
        let waits: Vec<Option<&str>> = passage
            .places_of_parts()
            .iter()
            .map(|(at, _)| passage.construct(*at).map(|(_, waits)| waits))
            .collect();
        assert_eq!(waits, [None, None, Some(SYNTAX), Some(FORMULA), Some(TABLE), Some(FIGURE)]);
        assert_eq!(all[0].unit.waits, ["a sentence that says what must be"]);
    }

    /// spec 004 FR25: each command that a text is asked with goes to it, and those of AV1's own reader stay with that.
    #[test]
    fn commands_go_to_their_texts() {
        let is_asked = |words: &str| is_asked(&words.split(' ').map(str::to_string).collect::<Vec<_>>());
        assert!(is_asked("list h264 --input h264=x") && is_asked("sign h265 images"));
        assert!(!is_asked("coverage --input h264=x") && !is_asked("count h264") && !is_asked("units 5.9.2"));
    }
}
