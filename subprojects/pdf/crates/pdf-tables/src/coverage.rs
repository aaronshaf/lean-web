//! `pdf-tables coverage --input iso32000-2=<directory> …`: the units of ISO 32000-2, a line of JSON for each (spec 004 FR25): its tables, its
//! clauses that have paragraphs of their own, the pages of corrections behind it, and the remarks that put something into it.
//!
//! A table is there as terms, but for its sentences, and a few wait to be read with their clauses. A sentence that binds is done when a
//! comment of the library has its number, `0x1a2b3c4d`, for its words are not to be here (spec 003 FR14), and a figure when one has its name,
//! `Figure 5`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use units::sentences::{Binding, Form as Prose, Passage};
use units::{Kind, Unit, lean};

use crate::entries::{Entry, Reference, below, references, sentences};
use crate::rows::{self, Row};
use crate::text::{Form, Paragraph, Section};
use crate::words::{Word, number, print, words};
use crate::{Text, listed};

pub const TEXT: &str = "iso32000-2";

pub const FILE: &str = "iso32000-2.pdf";

/// What a unit waits for, in the words that all readers of texts have for it.
const PROSE: &str = "somebody to look at it";
const TABLE: &str = "a table";
const FIGURE: &str = "a figure";
const GRAMMAR: &str = "a grammar";
const CORRECTION: &str = "a correction";

pub fn print_units(arguments: &[String]) -> Result<()> {
    use std::io::Write as _;
    let (inputs, others) = units::inputs(arguments)?;
    ensure!(others.is_empty(), "no option {}", others.join(" "));
    let inputs: BTreeMap<String, PathBuf> = inputs.into_iter().collect();
    let directory = |name: &str| inputs.get(name).cloned().with_context(|| format!("no `--input {name}=…`"));
    let found = units(&Text::with(directory, listed)?, &Cited::below(Path::new("subprojects/pdf/lean"))?)?;
    let mut out = std::io::stdout().lock();
    let read = BTreeMap::from([(FILE.to_string(), found.len())]);
    writeln!(out, "{}", units::read_line(TEXT, &read))?;
    for unit in found {
        writeln!(out, "{}", unit.line()?)?;
    }
    Ok(())
}

/// What the comments of the library name. A generated module has the numbers of sentences as data, and in no comment.
#[derive(Default)]
struct Cited {
    sentences: BTreeSet<u32>,
    /// `Figure 5`
    figures: BTreeSet<String>,
}

impl Cited {
    fn below(directory: &Path) -> Result<Cited> {
        let mut found = Cited::default();
        found.add_modules(directory)?;
        Ok(found)
    }

    fn add_modules(&mut self, directory: &Path) -> Result<()> {
        let entries = std::fs::read_dir(directory);
        for entry in entries.with_context(|| format!("reading {}", directory.display()))? {
            let path = entry?.path();
            if path.is_dir() {
                self.add_modules(&path)?;
            } else if path.extension().is_some_and(|extension| extension == "lean") {
                let source = std::fs::read_to_string(&path)?;
                lean::split(&source).comments.iter().for_each(|comment| self.add(&comment.text));
            }
        }
        Ok(())
    }

    fn add(&mut self, comment: &str) {
        let all: Vec<&str> = comment.split(|c: char| !(c.is_ascii_alphanumeric() || c == '.')).collect();
        for (at, word) in all.iter().enumerate() {
            let digits = word.strip_prefix("0x").map(|digits| digits.trim_end_matches('.'));
            let sentence =
                digits.filter(|digits| digits.len() == 8).map(|digits| u32::from_str_radix(digits, 16));
            self.sentences.extend(sentence.and_then(Result::ok));
            if *word == "Figure"
                && let Some(number) = all.get(at + 1)
            {
                self.figures.insert(format!("Figure {}", number.trim_end_matches('.')));
            }
        }
    }

    fn has(&self, sentence: &[Word]) -> bool {
        self.sentences.contains(&number(sentence))
    }

    /// What the sentences that bind and that nobody cites are waiting for.
    fn open(&self, all: &[Vec<Word>]) -> BTreeSet<&'static str> {
        all.iter().filter(|sentence| !self.has(sentence)).filter_map(|sentence| binds(sentence)).collect()
    }
}

fn unit(unit: String, kind: Kind, waits: &BTreeSet<&str>, uses: BTreeSet<String>) -> Unit {
    let waits = waits.iter().map(|what| (*what).to_string()).collect();
    Unit { text: TEXT.to_string(), unit, kind, waits, uses: uses.into_iter().collect(), excluded: None }
}

fn units(text: &Text, cited: &Cited) -> Result<Vec<Unit>> {
    let of_entries: BTreeMap<&str, Vec<Entry>> =
        text.of_entries()?.into_iter().map(|(table, entries)| (table.number.as_str(), entries)).collect();
    let of_rows: BTreeMap<&str, Vec<Row>> =
        text.of_rows()?.into_iter().map(|(form, rows)| (form.number, rows)).collect();
    // Those that wait for their clauses. What is in none of the three only shows something.
    let forms = rows::forms()?;
    let is_open = |number: &str| forms.iter().any(|form| form.number == number && form.is_open);
    let mut found = Vec::new();
    for table in text.whole.tables.iter().filter(|table| !table.number.is_empty()) {
        let name = format!("table {}", table.number);
        let number = table.number.as_str();
        let (waits, refers) = if let Some(entries) = of_entries.get(number) {
            let all = entries.iter().flat_map(|entry| entry.prose.clone()).chain(below(table));
            let refers = entries.iter().flat_map(|entry| entry.refers.clone()).collect();
            (cited.open(&all.collect::<Vec<_>>()), refers)
        } else if let Some(rows) = of_rows.get(number) {
            let all: Vec<Vec<Word>> = rows.iter().flat_map(|row| row.prose.clone()).collect();
            (cited.open(&all), rows.iter().flat_map(|row| row.refers.clone()).collect())
        } else if is_open(number) {
            (BTreeSet::from([TABLE]), Vec::new())
        } else {
            (BTreeSet::new(), Vec::new())
        };
        found.push(unit(name.clone(), Kind::Table, &waits, uses(&refers, &name)));
    }
    // What is in front of clause 1 is about the text and not about PDF, and so is what has no number.
    let of_pdf = |clause: &str| !clause.is_empty() && !clause.starts_with("0.");
    let sections = text.whole.sections.iter().filter(|section| of_pdf(&section.clause));
    found.extend(sections.filter_map(|section| of_a_section(section.clause.clone(), section, cited)));
    let title = |section: &Section| print(&words(&section.title)).to_lowercase();
    let corrections = text.whole.corrections.iter();
    found.extend(corrections.filter_map(|section| of_a_section(title(section), section, cited)));
    for (objects, kind, waits) in [
        (&text.remarks.sentences, Kind::Requirement, CORRECTION),
        (&text.remarks.grammars, Kind::Production, GRAMMAR),
    ] {
        let one =
            |object: &u32| unit(format!("remark {object}"), kind, &BTreeSet::from([waits]), BTreeSet::new());
        found.extend(objects.iter().map(one));
    }
    let clauses: BTreeSet<&str> = text.whole.sections.iter().map(|section| section.clause.as_str()).collect();
    let names: BTreeSet<String> = found.iter().map(|unit| unit.unit.clone()).collect();
    for unit in &mut found {
        // A clause that has no paragraph of its own is no unit, and one that is not there is a slip of the text.
        unit.uses.retain(|name| names.contains(name) || !clauses.contains(name.as_str()));
        for name in unit.uses.iter_mut().filter(|name| !names.contains(*name)) {
            *name = format!("[?]:{name}");
        }
    }
    let mut twice = BTreeSet::new();
    let twice: Vec<&String> =
        found.iter().map(|unit| &unit.unit).filter(|name| !twice.insert(*name)).collect();
    ensure!(twice.is_empty(), "two units have one name: {twice:?}");
    Ok(found)
}

/// The names of the units that something refers to, but its own.
fn uses(refers: &[Reference], own: &str) -> BTreeSet<String> {
    let name = |reference: &Reference| match reference {
        Reference::Table(number) => format!("table {number}"),
        Reference::Clause(number) => number.clone(),
    };
    refers.iter().map(name).filter(|name| name != own).collect()
}

/// The unit of what stands below a heading; none where nothing does.
fn of_a_section(name: String, section: &Section, cited: &Cited) -> Option<Unit> {
    let of = |paragraph: &Paragraph| {
        let words = words(&paragraph.letters);
        sentences(&words).into_iter().map(<[Word]>::to_vec).collect::<Vec<_>>()
    };
    let prose = section.paragraphs.iter().filter(|paragraph| paragraph.form != Form::Figure);
    let all: Vec<Vec<Word>> = prose.clone().filter(|paragraph| !is_beside(paragraph)).flat_map(of).collect();
    let figures: Vec<String> = prose.filter_map(|paragraph| figure(&words(&paragraph.letters))).collect();
    if all.is_empty() && figures.is_empty() {
        return None;
    }
    let mut waits = cited.open(&all);
    if figures.iter().any(|figure| !cited.figures.contains(figure)) {
        waits.insert(FIGURE);
    }
    let is_binding = all.iter().any(|sentence| binds(sentence).is_some());
    if !is_binding && !all.iter().any(|sentence| cited.has(sentence)) {
        waits = BTreeSet::from([PROSE]);
    }
    let refers: Vec<Reference> = all.iter().flat_map(|sentence| references(sentence)).collect();
    let kind = if is_binding { Kind::Requirement } else { Kind::Prose };
    let uses = uses(&refers, &name);
    Some(unit(name, kind, &waits, uses))
}

/// `Figure 5 — …`: the name of a figure, of the paragraph that is its caption.
fn figure(all: &[Word]) -> Option<String> {
    let [first, number, dash, ..] = all else { return None };
    let is_one = first.text == "Figure" && matches!(dash.text.as_str(), "—" | "–" | "-");
    is_one.then(|| format!("Figure {}", number.text))
}

/// What is no part of what a clause asks for: notes and examples, which are often code, and captions.
fn is_beside(paragraph: &Paragraph) -> bool {
    let words = words(&paragraph.letters);
    let first = words.first().map(|word| word.text.as_str()).unwrap_or_default();
    let fixed = paragraph.letters.iter().filter(|letter| letter.is_fixed).count();
    matches!(first, "NOTE" | "EXAMPLE") || figure(&words).is_some() || 2 * fixed > paragraph.letters.len()
}

/// How a sentence binds, by the strongest of its words.
pub fn binds(sentence: &[Word]) -> Option<&'static str> {
    let mut passage = Passage::default();
    passage.push(&print(sentence), Prose::Prose);
    passage.sentences().into_iter().map(|(binding, _)| binding).min().map(Binding::waits)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::words::tests::letters;

    fn paragraph(text: &str) -> Paragraph {
        Paragraph { letters: letters(text), form: Form::Text }
    }

    /// spec 004 FR25: a sentence is done when a comment has its number, and a figure when one has its name.
    #[test]
    fn sentences_are_cited_by_numbers() {
        let sentence = words(&letters("A key shall have a name."));
        let other = words(&letters("A key has a name."));
        let mut cited = Cited::default();
        cited.add(&format!("Table 9, `Ab` ({:#010x}, 0x12, 0x1234567g), as in Figure 5.", number(&sentence)));
        assert_eq!((cited.sentences.len(), cited.figures.len()), (1, 1));
        assert!(cited.open(&[sentence.clone(), other.clone()]).is_empty());
        let must = BTreeSet::from(["a sentence that says what must be"]);
        assert_eq!(Cited::default().open(&[sentence, other]), must);
    }

    /// spec 004 FR25: a clause waits for its sentences that bind and for its figures, one without either for somebody to look at it, and
    /// notes, examples and code are none of it.
    #[test]
    fn a_clause_waits_for_what_it_asks() {
        let of = |texts: &[&str], cited: &Cited| {
            let paragraphs = texts.iter().map(|text| paragraph(text)).collect();
            let unit = of_a_section("7.1".into(), &Section { paragraphs, ..Section::default() }, cited);
            unit.map(|unit| format!("{:?}: {}; {}", unit.kind, unit.waits.join(", "), unit.uses.join(", ")))
        };
        let none = Cited::default();
        let binding = "A key shall have a name (see 7.2, \"Names\", and Table 3).";
        assert_eq!(
            of(&[binding, "NOTE It should be short.", "Figure 2 — A key"], &none).as_deref(),
            Some("Requirement: a figure, a sentence that says what must be; 7.2, table 3")
        );
        let mut cited = Cited::default();
        cited.add(&format!("Figure 2, {:#010x}", number(&words(&letters(binding)))));
        assert_eq!(
            of(&[binding, "Figure 2 — A key"], &cited).as_deref(),
            Some("Requirement: ; 7.2, table 3")
        );
        assert_eq!(of(&["A key has a name."], &none).as_deref(), Some("Prose: somebody to look at it; "));
        assert_eq!(of(&["NOTE It should be short."], &none), None);
    }
}
