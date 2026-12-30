//! `codecs-notation count`: how much there is in the chapters of a text, by kinds, before anything of it is written: for the order of the work. A syntax
//! table and a function are a unit each, and so is a formula or a piece of pseudo-code, a table, a paragraph, an item of a list, a note and a picture.

use std::collections::BTreeMap;

use crate::markdown::{Kind, Section};

/// How many there are of each kind.
#[derive(Clone, Debug, Default)]
pub struct Count {
    kinds: BTreeMap<&'static str, usize>,
    /// The rows of its tables, for some are long.
    rows: usize,
    /// The syntax elements that its syntax tables read.
    elements: usize,
}

impl Count {
    pub fn all(&self) -> usize {
        self.kinds.values().sum()
    }

    fn add(&mut self, other: &Count) {
        other.kinds.iter().for_each(|(kind, count)| *self.kinds.entry(kind).or_default() += count);
        self.rows += other.rows;
        self.elements += other.elements;
    }

    pub fn line(&self) -> String {
        let kinds: Vec<String> = self.kinds.iter().map(|(kind, count)| format!("{count} {kind}")).collect();
        format!(
            "{} units: {}; {} rows of tables, {} syntax elements read",
            self.all(),
            kinds.join(", "),
            self.rows,
            self.elements
        )
    }
}

/// What a block counts as.
fn unit(kind: Kind) -> Option<&'static str> {
    match kind {
        Kind::Syntax => Some("syntax tables"),
        Kind::Code => Some("formulas and pseudo-code"),
        Kind::Table => Some("tables"),
        Kind::Prose => Some("paragraphs"),
        Kind::Note => Some("notes"),
        Kind::Picture => Some("pictures"),
        Kind::Heading | Kind::Space | Kind::Comment | Kind::Caption => None,
    }
}

pub fn of(section: &Section) -> Count {
    let mut own = Count::default();
    for block in &section.blocks {
        let Some(kind) = unit(block.kind) else { continue };
        *own.kinds.entry(kind).or_default() += 1;
        let rows: Vec<Vec<&str>> = block
            .source
            .lines()
            .map(|line| line.trim_matches('|').split('|').map(str::trim).collect())
            .collect();
        match block.kind {
            Kind::Table => own.rows += rows.len(),
            Kind::Syntax => {
                // An element has its descriptor beside it, in the last column.
                let has = |row: &Vec<&str>| row.len() > 1 && row.last().is_some_and(|own| !own.is_empty());
                own.elements += rows.iter().skip(1).filter(|row| has(row)).count();
            }
            _ => {}
        }
    }
    own
}

/// The chapter that a section is in, or the first two parts of its number.
fn chapter(number: &str, parts: usize) -> String {
    number.split('.').take(parts).collect::<Vec<_>>().join(".")
}

/// How many units these sections and those below them have together: `8.3`, `A`.
pub fn sum(sections: &[Section], asked: &[&str]) -> usize {
    let is_in = |section: &&Section| {
        asked.iter().any(|own| section.number == *own || section.number.starts_with(&format!("{own}.")))
    };
    sections.iter().filter(is_in).map(|section| of(section).all()).sum()
}

/// How many units there are from each of these pages to the next.
pub fn by_pages(sections: &[Section], starts: &[usize]) -> String {
    let mut out = String::new();
    for (at, first) in starts.iter().enumerate() {
        let end = starts.get(at + 1).copied().unwrap_or(usize::MAX);
        let mut own = Count::default();
        for section in sections {
            let blocks = section.blocks.iter().filter(|block| (*first..end).contains(&block.line)).cloned();
            own.add(&of(&Section { blocks: blocks.collect(), ..section.clone() }));
        }
        out.push_str(&format!("from page {first}: {}\n", own.line()));
    }
    out
}

/// Sections that are no part of what a text says: its table of contents, and lists of its figures and tables.
pub fn is_index(section: &Section) -> bool {
    let title = section.title.to_lowercase();
    section.number.is_empty()
        && ["contents", "list of figures", "list of tables"].iter().any(|own| title.starts_with(own))
}

/// The counts of a text, a line for each chapter, or for each section of the second level, and one for all. A chapter begins too where the numbers begin again, as
/// in each part of ISO/IEC 14496-3.
pub fn show(sections: &[Section], parts: usize) -> String {
    let sections: Vec<&Section> = sections.iter().filter(|section| !is_index(section)).collect();
    let mut out = String::new();
    let mut whole = Count::default();
    let mut at = 0;
    while at < sections.len() {
        let name = chapter(&sections[at].number, parts);
        let end = (at..sections.len()).find(|&end| chapter(&sections[end].number, parts) != name);
        let own = &sections[at..end.unwrap_or(sections.len())];
        let mut count = Count::default();
        own.iter().for_each(|section| count.add(&of(section)));
        out.push_str(&format!(
            "{name:6} {} [{} sections, page {}]\n       {}\n",
            own[0].title,
            own.len(),
            own[0].blocks.first().map_or(0, |block| block.line),
            count.line()
        ));
        whole.add(&count);
        at += own.len();
    }
    out + &format!("all    {}\n", whole.line())
}
