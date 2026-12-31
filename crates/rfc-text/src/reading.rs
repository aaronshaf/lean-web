//! An RFC that is read for all that it says (spec 003 FR8): its tables, its drawings, its code, the values in its sentences, and the
//! sentences that the library quotes.
//!
//! What is read is marked, and nothing is passed over without a word:
//! - Every paragraph that is no prose is read, or left out by name with a reason (`Reading::end`).
//! - A section is read once, from top to bottom: what stands in another order is refused, for a drawing after another one, or a field
//!   after another one, says that these bytes come after those.
//! - Every sentence is read, or quoted by the library word for word and sign for sign, or left out by name with a reason
//!   (`Reading::open`).
//! - What is read is used: with another word, sign or line in its place, the reader of the text writes something else or refuses it
//!   (`crate::changes`).
//!
//! A text can have corrections (`crate::corrections`). Then all of this is about the corrected one: also what a correction puts in is read,
//! left out or quoted. The library can quote the words that a correction leaves from the text itself, and only what is there has a section
//! behind it. The words of an erratum are the RFC Editor's, and nobody quotes them (spec 003 FR14): the library cites its number.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;
use std::sync::{Arc, OnceLock, RwLock};

use anyhow::{Context as _, Result, anyhow, bail, ensure};
use units::citations::Citation;
use units::sentences::{Form, Passage, Quotation};

use crate::abnf::{self, Rule, Rules};
use crate::corrections::{
    Changed, Correction, corrected, corrected_sections, errata_in, in_the_corrected, of_errata,
};
use crate::drawings::Drawing;
use crate::layouts::Structure;
use crate::notation::{Construct, Named, construct_of_each, constructs, form};
use crate::pages::{Paragraph, indentation, mark, paragraphs};
use crate::phrases::{self, Said};
use crate::presentation::{self, Placed};
use crate::references::References;
use crate::sections::{Rfc, Section};
use crate::tables::{Bits, Boxed, Bytes, Columns, Lined};
use crate::units::is_apart;

/// What is known of a paragraph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Account {
    /// The name of its section, and its own number in that, from 1.
    pub section: String,
    pub number: usize,
    pub form: Form,
    /// Its words in one line.
    pub text: String,
    /// What it says that nobody accounts for.
    pub open: Vec<String>,
    /// Where the comments stand that quote what of it no program reads, `<path>:<line>`.
    pub by: BTreeSet<String>,
    /// Why nothing of it has to be here, where all of it is left out.
    pub left_out: Option<String>,
}

/// What is known of a sentence, or of a paragraph that is no prose.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part {
    pub form: Form,
    /// Of which construct its paragraph is; none for prose.
    pub construct: Option<Construct>,
    pub text: String,
    /// Whether it says something that nobody accounts for.
    pub is_open: bool,
    /// Where the comments stand that quote what of it no program reads, `<path>:<line>`.
    pub by: BTreeSet<String>,
    /// Why nothing of it has to be here, where all of it is left out.
    pub left_out: Option<String>,
}

/// The words of a section in one line, with where each paragraph ends in it, and as a passage: whoever reads or leaves out a sentence looks into
/// them. They are made once, and what was looked for is known.
#[derive(Default)]
struct Words {
    line: OnceLock<(String, Vec<usize>)>,
    passage: OnceLock<Passage>,
    found: RwLock<HashMap<String, Found>>,
}

/// Where a section says some words, or why it does not.
type Found = Result<Arc<Said>, String>;

pub struct Reading {
    pub(crate) rfc: Rfc,
    /// The words of its sections. A text with other words in one of them shares those of all others.
    words: Vec<Arc<Words>>,
    /// The text itself, when `rfc` is with corrections, and what these do to the words of its sections, by their numbers.
    original: Option<Rfc>,
    changed: BTreeMap<usize, Vec<Changed>>,
    named: Named,
    /// The paragraphs that are no prose, by the numbers of their section and their own.
    formal: BTreeSet<(usize, usize)>,
    /// The paragraphs that were read or left out, in the same way.
    done: BTreeSet<(usize, usize)>,
    /// Those that nobody reads yet, and that the reader knows of.
    later: BTreeSet<(usize, usize)>,
    /// How far each section is read: where the last thing that was read begins, in its words in one line.
    at: BTreeMap<usize, usize>,
    /// Those of them whose words were given to a reader of tables, drawings or code, and those whose words have a check value too.
    pub(crate) given: BTreeSet<(usize, usize)>,
    pub(crate) checked: BTreeSet<(usize, usize)>,
    /// Those that are structures in QUIC's notation, or fields below a ruler of bits, in the same way.
    pub(crate) drawn: BTreeSet<(usize, usize)>,
    /// Those with rules in ABNF, which are read without their comments.
    pub(crate) ruled: BTreeMap<(usize, usize), Range<usize>>,
    /// Lines that were taken as examples, by their numbers in the paragraph, and which part of each.
    pub(crate) shown: BTreeMap<(usize, usize), BTreeMap<usize, Range<usize>>>,
    /// Those with definitions in TLS's presentation language, and the paragraph and its line with which these begin.
    pub(crate) defined: BTreeMap<(usize, usize), (usize, usize)>,
    /// These definitions, by the number of the section.
    blocks: BTreeMap<usize, Arc<Vec<Placed>>>,
    /// What stands in the holes of the sentences that were read, by the number of their section, in its words in one line.
    pub(crate) values: BTreeMap<usize, Vec<Range<usize>>>,
    /// The parts of the other paragraphs that were read, by the number of their section, in its words in one line.
    pub(crate) said: BTreeMap<usize, Vec<Range<usize>>>,
    /// The sentences and other parts that were left out, in the same way, each with the reason. What the library quotes is none of them.
    skipped: BTreeMap<usize, Vec<(Range<usize>, String)>>,
}

impl Reading {
    pub fn new(text: &str) -> Reading {
        Reading::of(Rfc::read(text), Named::of(text))
    }

    /// The text with corrections.
    pub fn corrected(text: &str, corrections: &[Correction]) -> Result<Reading> {
        let (own, changed) = corrected(text, corrections)?;
        Ok(Reading { original: Some(Rfc::read(text)), changed, ..Reading::new(&own) })
    }

    /// A text that is no RFC, by its sections, with corrections. Its paragraphs say themselves what they are made of.
    pub fn of_sections(text: Rfc, corrections: &[Correction]) -> Result<Reading> {
        let (own, changed) = corrected_sections(&text, corrections)?;
        Ok(Reading { original: Some(text), changed, ..Reading::of(own, Named::default()) })
    }

    /// A text that nobody has read yet.
    pub(crate) fn of(rfc: Rfc, named: Named) -> Reading {
        let mut formal = BTreeSet::new();
        for (own, section) in rfc.sections.iter().enumerate().filter(|(_, section)| !is_apart(section)) {
            let paragraphs = section.paragraphs.iter().enumerate();
            let apart = paragraphs.filter(|(_, paragraph)| form(paragraph, named) != Form::Prose);
            formal.extend(apart.map(|(i, _)| (own, i)));
        }
        Reading { formal, ..Reading::unread(rfc, named) }
    }

    fn unread(rfc: Rfc, named: Named) -> Reading {
        Reading {
            words: rfc.sections.iter().map(|_| Arc::default()).collect(),
            rfc,
            original: None,
            changed: BTreeMap::new(),
            named,
            formal: BTreeSet::new(),
            done: BTreeSet::new(),
            later: BTreeSet::new(),
            at: BTreeMap::new(),
            given: BTreeSet::new(),
            checked: BTreeSet::new(),
            drawn: BTreeSet::new(),
            ruled: BTreeMap::new(),
            shown: BTreeMap::new(),
            defined: BTreeMap::new(),
            blocks: BTreeMap::new(),
            values: BTreeMap::new(),
            said: BTreeMap::new(),
            skipped: BTreeMap::new(),
        }
    }

    /// The sections of the text, with its corrections.
    pub fn sections(&self) -> &[Section] {
        &self.rfc.sections
    }

    /// The words of a section in one line.
    fn line(&self, own: usize) -> &str {
        &self.in_one_line(own).0
    }

    /// The same, and where each paragraph ends in it.
    fn in_one_line(&self, own: usize) -> &(String, Vec<usize>) {
        self.words[own].line.get_or_init(|| phrases::in_one_line(&self.rfc.sections[own].paragraphs))
    }

    /// Where a paragraph is in the words of its section in one line.
    fn place(&self, own: usize, paragraph: usize) -> Range<usize> {
        let ends = &self.in_one_line(own).1;
        let start = paragraph.checked_sub(1).map_or(0, |before| ends[before]);
        start..ends[paragraph]
    }

    /// Where a section says a sentence with holes (`crate::phrases`), which it has to do once.
    fn find(&self, own: usize, sentence: &str) -> Result<Arc<Said>> {
        let found = &self.words[own].found;
        let known = found.read().ok().and_then(|all| all.get(sentence).cloned());
        let said = known.unwrap_or_else(|| {
            let said =
                phrases::says(self.line(own), sentence).map(Arc::new).map_err(|why| format!("{why:#}"));
            if let Ok(mut all) = found.write() {
                all.insert(sentence.to_string(), said.clone());
            }
            said
        });
        said.map_err(|why| anyhow!("§{}: {why}", self.rfc.sections[own].name))
    }

    fn passage_of(&self, own: usize) -> &Passage {
        self.words[own].passage.get_or_init(|| passage(&self.rfc.sections[own], self.named))
    }

    /// This text with other paragraphs in one of its sections, as if nobody had read it.
    pub(crate) fn with(&self, own: usize, paragraphs: Vec<Paragraph>) -> Reading {
        let mut rfc = self.rfc.clone();
        let mut formal = self.formal.clone();
        if !is_apart(&rfc.sections[own]) {
            formal.retain(|(section, _)| *section != own);
            let apart = paragraphs.iter().enumerate().filter(|(_, one)| form(one, self.named) != Form::Prose);
            formal.extend(apart.map(|(i, _)| (own, i)));
        }
        rfc.sections[own].paragraphs = paragraphs;
        // The words and the definitions of the other sections are the same.
        let mut words = self.words.clone();
        words[own] = Arc::default();
        let mut blocks = self.blocks.clone();
        blocks.remove(&own);
        Reading { formal, words, blocks, ..Reading::unread(rfc, self.named) }
    }

    /// Goes on to a place of a section, in its words in one line.
    fn go_on(&mut self, own: usize, to: usize) -> Result<()> {
        let at = self.at.get(&own).copied().unwrap_or_default();
        if to < at {
            let begins = |from: usize| self.line(own)[from..].chars().take(60).collect::<String>();
            bail!("§{} has `{}` before `{}`", self.rfc.sections[own].name, begins(to), begins(at));
        }
        self.at.insert(own, to);
        Ok(())
    }

    /// Marks paragraphs that follow one another as read.
    fn mark(&mut self, own: usize, paragraphs: Range<usize>) -> Result<()> {
        self.go_on(own, self.place(own, paragraphs.start).start)?;
        if paragraphs.clone().any(|i| self.formal.contains(&(own, i))) {
            let before = self.formal.range((own, 0)..(own, paragraphs.start));
            let is_known = |place: &(usize, usize)| self.done.contains(place) || self.later.contains(place);
            if let Some((_, first)) = before.into_iter().find(|place| !is_known(place)) {
                let section = &self.rfc.sections[own];
                let begins = |i: usize| section.paragraphs[i].lines[0].trim();
                bail!(
                    "§{} has something before `{}` that nobody has read yet: `{}`",
                    section.name,
                    begins(paragraphs.start),
                    begins(*first)
                );
            }
        }
        self.done.extend(paragraphs.map(|i| (own, i)));
        Ok(())
    }

    /// The section with this name, `§3.2.1` or `§A`.
    fn section(&self, name: &str) -> Result<(usize, &Section)> {
        let own = name.strip_prefix('§').with_context(|| format!("`{name}` is no name of a section"))?;
        let found = self.rfc.sections.iter().enumerate().find(|(_, section)| section.name == own);
        found.with_context(|| format!("there is no {name}"))
    }

    /// The first paragraph of a section that is what is looked for and that nobody has read yet.
    fn first<T>(&mut self, name: &str, what: &str, read: impl Fn(&Paragraph) -> Option<T>) -> Result<T> {
        let (own, section) = self.section(name)?;
        let is_known = |i: usize| self.done.contains(&(own, i)) || self.later.contains(&(own, i));
        let mut found = section.paragraphs.iter().enumerate().filter(|(i, _)| !is_known(*i));
        let found = found.find_map(|(i, paragraph)| Some((i, read(paragraph)?)));
        let (i, found) = found.with_context(|| format!("{name} has no {what}"))?;
        self.mark(own, i..i + 1)?;
        self.given.insert((own, i));
        Ok(found)
    }

    /// The next paragraph of a section that is made of this, for a reader of its own.
    pub fn next(&mut self, section: &str, form: Form) -> Result<Paragraph> {
        let named = self.named;
        let read = |paragraph: &Paragraph| (self::form(paragraph, named) == form).then(|| paragraph.clone());
        self.first(section, &format!("other paragraph that is {form:?}"), read)
    }

    /// The definitions in TLS's presentation language, by the names of the sections, but for those that are left out. They say the same in
    /// any order, so nothing has to be read before them. A paragraph with prose above its definitions is not done with them.
    pub fn definitions(&mut self) -> Result<Vec<(String, Arc<Vec<Placed>>)>> {
        let mut found = Vec::new();
        for (own, section) in self.rfc.sections.iter().enumerate().filter(|(_, section)| !is_apart(section)) {
            let blocks = match self.blocks.get(&own) {
                Some(blocks) => blocks.clone(),
                None => {
                    let blocks = Arc::new(presentation::blocks(section, |i| self.done.contains(&(own, i)))?);
                    self.blocks.insert(own, blocks.clone());
                    blocks
                }
            };
            for Placed { paragraphs, line, .. } in blocks.iter() {
                let begins = (paragraphs.start, *line);
                self.done.extend(
                    paragraphs.clone().filter(|i| *i > paragraphs.start || *line == 0).map(|i| (own, i)),
                );
                self.defined.extend(paragraphs.clone().map(|i| ((own, i), begins)));
            }
            if !blocks.is_empty() {
                found.push((section.name.clone(), blocks));
            }
        }
        Ok(found)
    }

    /// The next paragraph with an example that begins with these words. It says what it is about itself, so there can be something before it
    /// that nobody has read yet.
    pub fn example(&mut self, name: &str, beginning: &str) -> Result<Paragraph> {
        let (own, section) = self.section(name)?;
        let is_it = |(i, paragraph): &(usize, &Paragraph)| {
            !self.done.contains(&(own, *i)) && paragraph.lines[0].trim_start().starts_with(beginning)
        };
        let found = section.paragraphs.iter().enumerate().find(is_it);
        let (i, paragraph) = found.with_context(|| format!("{name} has no example `{beginning}`"))?;
        let paragraph = paragraph.clone();
        self.go_on(own, self.place(own, i).start)?;
        self.done.insert((own, i));
        self.given.insert((own, i));
        Ok(paragraph)
    }

    /// The paragraph of a section that is an example or a table by its number, from 0. As with `example`, there can be something before it that nobody has
    /// read yet.
    pub fn example_at(&mut self, name: &str, number: usize) -> Result<Paragraph> {
        let (own, section) = self.section(name)?;
        let paragraph = section.paragraphs.get(number);
        let paragraph = paragraph.with_context(|| format!("{name} has no paragraph {number}"))?.clone();
        ensure!(!self.done.contains(&(own, number)), "{name}: paragraph {number} is read twice");
        self.go_on(own, self.place(own, number).start)?;
        self.done.insert((own, number));
        self.given.insert((own, number));
        Ok(paragraph)
    }

    /// Lines of the next paragraph that has one which begins with `beginning`: those that are meant, each without the comment behind two spaces and
    /// `;`. Its other lines are left for somebody else, and there can be something before it that nobody has read yet.
    pub fn example_lines(
        &mut self,
        name: &str,
        beginning: &str,
        is_meant: impl Fn(&str) -> bool,
    ) -> Result<Vec<String>> {
        let (own, section) = self.section(name)?;
        let begins = |line: &String| line.trim_start().starts_with(beginning);
        let is_it = |(i, paragraph): &(usize, &Paragraph)| {
            let place = (own, *i);
            !self.done.contains(&place)
                && !self.shown.contains_key(&place)
                && paragraph.lines.iter().any(begins)
        };
        let found = section.paragraphs.iter().enumerate().find(is_it);
        let (i, paragraph) = found.with_context(|| format!("{name} has no example `{beginning}`"))?;
        let mut places = BTreeMap::new();
        for (n, line) in paragraph.lines.iter().enumerate() {
            let place =
                indentation(line)..line.find("  ;").map_or(line.len(), |end| line[..end].trim_end().len());
            if is_meant(&line[place.clone()]) {
                places.insert(n, place);
            }
        }
        let lines = places.iter().map(|(n, place)| paragraph.lines[*n][place.clone()].to_string()).collect();
        if places.len() == paragraph.lines.len() {
            self.done.insert((own, i));
        }
        self.shown.insert((own, i), places);
        Ok(lines)
    }

    /// The texts that its lists of references name, by their labels: `[URI]` is `rfc3986`.
    pub fn references(&self) -> BTreeMap<String, String> {
        let labels = References::of(&self.rfc).labels.into_iter();
        labels.filter_map(|(label, text)| Some((label, text?))).collect()
    }

    /// The rules in ABNF of these sections, or of all when none is named, but for those that are read, left out or for later. A paragraph in which
    /// one begins has to be rules to its end, but for sentences.
    pub fn rules(&mut self, sections: &[&str]) -> Result<Vec<(String, Vec<Rule>)>> {
        let mut found = Vec::new();
        let is_meant = |section: &Section| {
            !is_apart(section) && (sections.is_empty() || sections.contains(&section.name.as_str()))
        };
        for (own, section) in self.rfc.sections.iter().enumerate().filter(|(_, section)| is_meant(section)) {
            let mut all = Vec::new();
            let mut i = 0;
            while i < section.paragraphs.len() {
                let place = (own, i);
                let (paragraphs, first) = (&section.paragraphs[i..], section.paragraphs[i].lines[0].trim());
                i += 1;
                if self.done.contains(&place) || self.later.contains(&place) {
                    continue;
                }
                let is_grammar = constructs(&paragraphs[..1], self.named).contains(&Construct::Grammar);
                match abnf::rules(paragraphs) {
                    Some(Ok(Rules { all: mut rules, count, lines })) => {
                        if let Some(changes) = self.changed.get(&own) {
                            // Their lines stand one after the other.
                            let (text, _, places) = phrases::with_places(&section.paragraphs);
                            let mut words = places.iter().map(|word| ((word.paragraph, word.line), word.at));
                            let mut of_lines = Vec::new();
                            for (n, paragraph) in paragraphs[..count].iter().enumerate() {
                                let from = if n == 0 { lines.clone() } else { 0..paragraph.lines.len() };
                                of_lines.extend(from.map(|line| (place.1 + n, line)));
                            }
                            let start =
                                |line: &(usize, usize)| words.find(|(at, _)| at >= line).map(|(_, at)| at);
                            let mut starts: Vec<usize> = of_lines.iter().filter_map(start).collect();
                            let last = of_lines.last().and_then(|last| words.find(|(at, _)| at > last));
                            starts.push(last.map_or(text.len(), |(_, at)| at));
                            let mut from = 0;
                            for rule in &mut rules {
                                let to = from + rule.lines.len();
                                rule.errata = errata_in(changes, &(starts[from]..starts[to]));
                                from = to;
                            }
                        }
                        all.extend(rules);
                        self.done.extend((i - 1..i - 1 + count).map(|i| (own, i)));
                        self.ruled.insert(place, lines);
                        self.ruled.extend((i..i - 1 + count).map(|i| ((own, i), 0..usize::MAX)));
                        i += count - 1;
                    }
                    Some(Err(why)) => return Err(why.context(format!("§{}: `{first}`", section.name))),
                    None => ensure!(!is_grammar, "§{}: `{first}` is no rule", section.name),
                }
            }
            if !all.is_empty() {
                found.push((section.name.clone(), all));
            }
        }
        Ok(found)
    }

    /// The structures in QUIC's notation, by the names of the sections, but for those that are left out. They say the same in any order, so
    /// nothing has to be read before them.
    pub fn structures(&mut self) -> Result<Vec<(String, Vec<Structure>)>> {
        let mut found = Vec::new();
        for (own, section) in self.rfc.sections.iter().enumerate().filter(|(_, section)| !is_apart(section)) {
            let mut all = Vec::new();
            let mut i = 0;
            while i < section.paragraphs.len() {
                let read = if self.done.contains(&(own, i)) {
                    None
                } else {
                    Structure::read(&section.paragraphs[i..])
                };
                let Some(read) = read else {
                    i += 1;
                    continue;
                };
                let (structure, count) = read.with_context(|| format!("§{}", section.name))?;
                all.push(structure);
                self.done.extend((i..i + count).map(|i| (own, i)));
                self.drawn.extend((i..i + count).map(|i| (own, i)));
                i += count;
            }
            if !all.is_empty() {
                found.push((section.name.clone(), all));
            }
        }
        Ok(found)
    }

    /// The fields below a ruler of bits, by the names of the sections, but for those that are left out. They say the same in any order, so nothing
    /// has to be read before them.
    pub fn drawings(&mut self) -> Result<Vec<(String, Vec<Drawing>)>> {
        let mut found = Vec::new();
        for (own, section) in self.rfc.sections.iter().enumerate().filter(|(_, section)| !is_apart(section)) {
            let mut all = Vec::new();
            for (i, paragraph) in section.paragraphs.iter().enumerate() {
                if self.done.contains(&(own, i)) || !Drawing::is_one(paragraph) {
                    continue;
                }
                let read = Drawing::read(paragraph);
                let (drawing, start) =
                    read.with_context(|| format!("§{}: `{}`", section.name, paragraph.lines[0].trim()))?;
                ensure!(start == 0, "§{}: words stand above a drawing", section.name);
                all.push(drawing);
                self.done.insert((own, i));
                self.drawn.insert((own, i));
            }
            if !all.is_empty() {
                found.push((section.name.clone(), all));
            }
        }
        Ok(found)
    }

    /// The table in a box whose first row is this one.
    pub fn boxed(&mut self, section: &str, head: &[&str]) -> Result<Boxed> {
        let read = |paragraph: &Paragraph| Boxed::read(paragraph).ok().filter(|table| table.head == head);
        self.first(section, &format!("table with the first row {head:?}"), read)
    }

    /// The table in a box whose first line is this one, and in which every other line is a row.
    pub fn lined(&mut self, section: &str, head: &[&str]) -> Result<Lined> {
        let read = |paragraph: &Paragraph| Lined::read(paragraph).ok().filter(|table| table.head == head);
        self.first(section, &format!("table with the first line {head:?}"), read)
    }

    /// The columns with these headings, of which each row has something in each.
    pub fn columns(&mut self, section: &str, head: &[&str]) -> Result<Columns> {
        let table = self.columns_with_gaps(section, head)?;
        ensure!(table.is_full(), "the columns with the headings {head:?} in {section} have an empty cell");
        Ok(table)
    }

    /// The columns with these headings, whose empty cells mean something.
    pub fn columns_with_gaps(&mut self, section: &str, head: &[&str]) -> Result<Columns> {
        let read = |paragraph: &Paragraph| Columns::read(paragraph).ok().filter(|table| table.head == head);
        self.first(section, &format!("columns with the headings {head:?}"), read)
    }

    /// The drawing of bytes whose parts have these names.
    pub fn bytes(&mut self, section: &str, names: &[&str]) -> Result<Bytes> {
        let is_it = |bytes: &Bytes| bytes.parts.iter().map(|(name, _)| name).eq(names);
        self.first(section, &format!("bytes called {names:?}"), |paragraph| {
            Bytes::read(paragraph).ok().filter(is_it)
        })
    }

    /// Bytes that are drawn one after the other, from the paragraph that begins with these words up to the one that begins with `until`,
    /// or to the end of the section: each drawing with the condition that stands before it, `(if FLG.FEXTRA set)`.
    pub fn parts(
        &mut self,
        name: &str,
        beginning: &str,
        until: Option<&str>,
    ) -> Result<Vec<(Option<String>, Bytes)>> {
        let passage = self.passage(name, beginning, until)?;
        let (mut found, mut condition) = (Vec::new(), None);
        for paragraph in paragraphs(&passage.lines().map(str::to_string).collect::<Vec<_>>()) {
            let text = paragraph.text();
            match text.trim().strip_prefix("(if ").and_then(|rest| rest.strip_suffix(')')) {
                Some(own) => {
                    ensure!(condition.is_none(), "two conditions before one drawing in {name}");
                    condition = Some(own.to_string());
                }
                None => found.push((condition.take(), Bytes::read(&paragraph)?)),
            }
        }
        ensure!(condition.is_none(), "a condition without a drawing in {name}");
        Ok(found)
    }

    /// The paragraph that begins with these words, for a reader of its own.
    pub fn paragraph(&mut self, section: &str, beginning: &str) -> Result<Paragraph> {
        self.first(section, &format!("paragraph that begins with `{beginning}`"), |paragraph| {
            paragraph.lines[0].trim_start().starts_with(beginning).then(|| paragraph.clone())
        })
    }

    /// Bytes that are drawn by their bits.
    pub fn bits(&mut self, section: &str) -> Result<Bits> {
        self.first(section, "bytes drawn by their bits", |paragraph| Bits::read(paragraph).ok())
    }

    /// Some paragraphs that belong together, as code does with empty lines in it: from the one that begins with these words up to the
    /// one that begins with `until`, without that, or to the end of the section.
    pub fn passage(&mut self, name: &str, beginning: &str, until: Option<&str>) -> Result<String> {
        let (own, section) = self.section(name)?;
        let place = |beginning: &str, from: usize| {
            let starts = |paragraph: &Paragraph| paragraph.lines[0].trim_start().starts_with(beginning);
            let found = section.paragraphs[from..].iter().position(starts).map(|i| from + i);
            found.with_context(|| format!("{name} has no paragraph `{beginning}`"))
        };
        let first = place(beginning, 0)?;
        let end = until.map_or(Ok(section.paragraphs.len()), |until| place(until, first + 1))?;
        let all = section.paragraphs[first..end].iter().map(Paragraph::text).collect::<Vec<_>>();
        ensure!(
            (first..end).all(|i| !self.done.contains(&(own, i))),
            "a part of `{beginning}` is read twice"
        );
        self.mark(own, first..end)?;
        self.given.extend((first..end).map(|i| (own, i)));
        Ok(all.join("\n\n"))
    }

    /// The text of the paragraph that begins with these words, for pseudocode that looks like prose.
    pub fn code(&mut self, section: &str, beginning: &str) -> Result<String> {
        Ok(self.paragraph(section, beginning)?.text())
    }

    /// The paragraph that begins with these words is no prose, and nobody reads it yet. What is behind it can be read, and it stays open.
    pub fn later(&mut self, name: &str, beginning: &str) -> Result<()> {
        let (own, section) = self.section(name)?;
        let is_it = |i: &usize| {
            self.formal.contains(&(own, *i))
                && section.paragraphs[*i].lines[0].trim_start().starts_with(beginning)
        };
        let found = (0..section.paragraphs.len()).find(is_it);
        let place = (
            own,
            found.with_context(|| format!("{name} has nothing formal that begins with `{beginning}`"))?,
        );
        ensure!(!self.done.contains(&place), "`{beginning}` is read");
        self.later.insert(place);
        Ok(())
    }

    /// All the hexadecimal digits of a section, whose lines have nothing else, and which the text has a check value for. A page can end
    /// inside of them, so they are in several paragraphs.
    pub fn digits(&mut self, name: &str) -> Result<String> {
        let (own, section) = self.section(name)?;
        let is_digits =
            |line: &String| line.trim().len() >= 32 && line.trim().bytes().all(|b| b.is_ascii_hexdigit());
        let all = section.paragraphs.iter().enumerate();
        let all: Vec<_> = all.filter(|(_, paragraph)| paragraph.lines.iter().all(is_digits)).collect();
        let (Some((first, _)), Some((last, _))) = (all.first(), all.last()) else {
            bail!("{name} has no digits")
        };
        ensure!(last - first + 1 == all.len(), "something is between the digits of {name}");
        let text = all.iter().flat_map(|(_, paragraph)| &paragraph.lines).map(|line| line.trim()).collect();
        let places = *first..last + 1;
        self.mark(own, places.clone())?;
        self.checked.extend(places.map(|i| (own, i)));
        Ok(text)
    }

    /// The paragraph that has these words and no others says nothing that has to be here, for a reason. `{address}` stands for the address
    /// of a person, which is written down nowhere else.
    pub fn leave(&mut self, name: &str, words: &str, why: &str) -> Result<()> {
        ensure!(!why.is_empty(), "`{words}` is left out without a reason");
        let (own, section) = self.section(name)?;
        let has_all = |text: &str| match words.split_once("{address}") {
            None => text == words,
            Some((before, after)) => {
                let own = text.strip_prefix(before).and_then(|rest| rest.strip_suffix(after));
                own.is_some_and(is_address)
            }
        };
        let is_it = |i: &usize| {
            !self.done.contains(&(own, *i)) && has_all(self.line(own)[self.place(own, *i)].trim_end())
        };
        let found = (0..section.paragraphs.len()).find(is_it);
        let i = found.with_context(|| format!("{name} has no paragraph `{words}`"))?;
        let place = self.place(own, i);
        self.skipped.entry(own).or_default().push((place, why.to_string()));
        self.mark(own, i..i + 1)
    }

    /// The next paragraph that begins with these words says nothing that has to be here, for a reason. White space counts as one space, and there
    /// can be something before it that nobody has read.
    pub fn leave_paragraph(&mut self, name: &str, beginning: &str, why: &str) -> Result<()> {
        ensure!(!why.is_empty(), "`{beginning}` is left out without a reason");
        let (own, section) = self.section(name)?;
        let one_line = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
        let beginning = one_line(beginning);
        let is_it = |(i, paragraph): &(usize, &Paragraph)| {
            !self.done.contains(&(own, *i)) && one_line(&paragraph.text()).starts_with(&beginning)
        };
        let found = section.paragraphs.iter().enumerate().find(is_it);
        let (i, _) =
            found.with_context(|| format!("{name} has no paragraph that begins with `{beginning}`"))?;
        let start = phrases::in_one_line(&section.paragraphs[..i]).0.len();
        let end = phrases::in_one_line(&section.paragraphs[..=i]).0.len();
        self.skipped.entry(own).or_default().push((start..end, why.to_string()));
        self.done.insert((own, i));
        Ok(())
    }

    /// The table, drawing or code that has this line says nothing that has to be here, for a reason.
    pub fn leave_table(&mut self, name: &str, line: &str, why: &str) -> Result<()> {
        let (own, section) = self.section(name)?;
        let mut found = (0..section.paragraphs.len()).filter(|i| {
            self.formal.contains(&(own, *i))
                && section.paragraphs[*i].lines.iter().any(|own| own.trim() == line)
        });
        let i = found.next().with_context(|| format!("{name} has nothing formal with the line `{line}`"))?;
        ensure!(found.next().is_none(), "{name} has `{line}` in several places");
        let words = self.line(own)[self.place(own, i)].trim_end().to_string();
        self.leave(name, &words, why)
    }

    /// What stands in the holes of a sentence (`crate::phrases`) that a section has once. The paragraphs that it has whole are read.
    pub fn says(&mut self, name: &str, sentence: &str) -> Result<Vec<String>> {
        let own = self.section(name)?.0;
        let ends = &self.in_one_line(own).1;
        let Said { values, holes, place } = &*self.find(own, sentence)?;
        let starts = [0].into_iter().chain(ends.iter().copied());
        let has = |(start, end): (usize, usize)| place.start <= start && end <= place.end + 1;
        let whole = starts.zip(ends.iter().copied()).enumerate().filter(|(_, place)| has(*place));
        let whole: Vec<usize> = whole.map(|(i, _)| i).collect();
        self.go_on(own, place.start)?;
        if let (Some(first), Some(last)) = (whole.first(), whole.last()) {
            self.mark(own, *first..last + 1)?;
            self.at.insert(own, place.start);
        }
        self.said.entry(own).or_default().push(place.clone());
        self.values.entry(own).or_default().extend(holes.iter().cloned());
        Ok(values.clone())
    }

    /// Where the sentence is that begins with these words, which a section has once.
    fn sentence(&self, name: &str, beginning: &str) -> Result<(usize, Range<usize>, String)> {
        let own = self.section(name)?.0;
        let start = self.find(own, beginning)?.place.start;
        let sentence = self.passage_of(own).sentence_at(start);
        ensure!(sentence.start == start, "no sentence of {name} begins with `{beginning}`");
        let said = self.line(own)[sentence.clone()].to_string();
        Ok((own, sentence, said))
    }

    /// The sentences that begin with these words, for the comment of what is written from them: in quotation marks, those that follow one
    /// another in one pair.
    pub fn quote(&mut self, name: &str, beginnings: &[&str]) -> Result<String> {
        let mut out = String::new();
        let mut last = None;
        for beginning in beginnings {
            let (own, place, sentence) = self.sentence(name, beginning)?;
            let itself = phrases::in_one_line(&self.own_sections()[own].paragraphs).0;
            ensure!(itself.contains(&sentence), "`{sentence}` is a correction, and not what {name} says");
            match last {
                Some(end) if place.start > end && place.start <= end + 1 => {
                    out.truncate(out.len() - 1);
                    out.push(' ');
                }
                None => out.push('"'),
                Some(_) => out += " \"",
            }
            // Without the mark of an item.
            out += ["* ", "o "].iter().find_map(|mark| sentence.strip_prefix(mark)).unwrap_or(&sentence);
            out.push('"');
            last = Some(place.end);
            self.go_on(own, place.start)?;
            self.said.entry(own).or_default().push(place);
        }
        ensure!(!out.is_empty(), "nothing of {name} is quoted");
        Ok(format!("{out} ({name})"))
    }

    /// The sentences that begin with these words are those of a section of another text, but for some words: each pair has those of this
    /// text and those of the other one. So who accounts for the other text accounts for them. Each is a whole sentence there, too, or
    /// several that follow one another are one there.
    pub fn same(
        &mut self,
        name: &str,
        beginnings: &[&str],
        other: (&Reading, &str),
        words: &[(&str, &str)],
    ) -> Result<()> {
        let (reading, section) = other;
        let other = reading.passage_of(reading.section(section)?.0);
        // Whether it begins with a sentence there and ends with one.
        let is_there = |own: &str| {
            other.text().match_indices(own).any(|(at, _)| {
                other.sentence_at(at).start == at
                    && other.sentence_at(at + own.len() - 1).end == at + own.len()
            })
        };
        let mut before: Option<(String, usize)> = None;
        for beginning in beginnings {
            let (own, place, sentence) = self.sentence(name, beginning)?;
            let said = match before.take() {
                Some((said, end)) => {
                    ensure!(
                        end + 1 == place.start,
                        "{section} of the other text has no sentence `{said}`, as {name} does"
                    );
                    format!("{said} {sentence}")
                }
                None => sentence,
            };
            let there = words.iter().fold(said.clone(), |all, (here, there)| all.replace(here, there));
            if !is_there(&there) {
                before = Some((said, place.end));
            }
            self.said.entry(own).or_default().push(place);
        }
        ensure!(
            before.is_none(),
            "{section} of the other text has no sentence `{}`, as {name} does",
            before.unwrap_or_default().0
        );
        Ok(())
    }

    /// The sentences that begin with these words say nothing that has to be here, for a reason. A section has the words once, or only at the
    /// beginning of sentences that are the same, word for word.
    pub fn skip(&mut self, name: &str, why: &str, beginnings: &[&str]) -> Result<()> {
        ensure!(!why.is_empty(), "sentences of {name} are left out without a reason");
        for beginning in beginnings {
            let own = self.section(name)?.0;
            let places = match self.sentence(name, beginning) {
                Ok((_, place, _)) => vec![place],
                Err(why) => {
                    let (passage, line) = (self.passage_of(own), self.line(own));
                    let all: Vec<_> =
                        line.match_indices(beginning).map(|(at, _)| passage.sentence_at(at)).collect();
                    let is_one = |place: &Range<usize>| {
                        line[place.clone()].starts_with(beginning)
                            && line[place.clone()] == line[all[0].clone()]
                    };
                    if all.is_empty() || !all.iter().all(is_one) {
                        return Err(why);
                    }
                    all
                }
            };
            self.skipped
                .entry(own)
                .or_default()
                .extend(places.into_iter().map(|place| (place, why.to_string())));
        }
        Ok(())
    }

    /// A part of a sentence, which a section has once: these words say nothing that has to be here, for a reason, and the rest of the
    /// sentence does.
    pub fn skip_words(&mut self, name: &str, why: &str, words: &str) -> Result<()> {
        ensure!(!why.is_empty(), "`{words}` is left out without a reason");
        let own = self.section(name)?.0;
        let place = self.find(own, words)?.place.clone();
        self.skipped.entry(own).or_default().push((place, why.to_string()));
        Ok(())
    }

    /// A whole section that says nothing that has to be here, for a reason.
    pub fn skip_section(&mut self, name: &str, why: &str) -> Result<()> {
        ensure!(!why.is_empty(), "{name} is left out without a reason");
        let (own, section) = self.section(name)?;
        let (count, whole) = (section.paragraphs.len(), self.line(own).len());
        ensure!(count > 0, "{name} has nothing");
        self.done.extend((0..count).map(|i| (own, i)));
        self.skipped.entry(own).or_default().push((0..whole, why.to_string()));
        Ok(())
    }

    /// The text itself, without corrections, and what kinds of notation it names.
    pub(crate) fn itself(&self) -> (&Rfc, Named) {
        (self.original.as_ref().unwrap_or(&self.rfc), self.named)
    }

    /// The sections of the text itself.
    fn own_sections(&self) -> &[Section] {
        &self.itself().0.sections
    }

    /// The sentences that nobody accounts for, each with its section: those that are neither read nor left out here, nor quoted in one of
    /// these comments of the library, word for word, whole, and with no other section behind it. And those that are left out here though
    /// the library quotes them. `name` is that of the text, `rfc1951`, and `is_cited` says whether the library cites an erratum.
    pub fn open(
        &self,
        name: &str,
        quotations: &[Quotation],
        is_cited: impl Fn(u32) -> bool,
    ) -> Vec<(String, String)> {
        let mut open = Vec::new();
        let sections = self.rfc.sections.iter().enumerate();
        for (own, section) in sections.filter(|(_, section)| !is_apart(section)) {
            let quotations: Vec<&Quotation> =
                quotations.iter().filter(|one| one.is_from(name, &section.name)).collect();
            let skipped = self.skipped.get(&own).map_or(&[][..], Vec::as_slice);
            let text = self.line(own);
            let mut said = self.accounted(own, &quotations, &is_cited);
            let passage = self.passage_of(own);
            let mut tell = |sentence: &str| open.push((section.name.clone(), sentence.to_string()));
            for (place, _) in skipped.iter().filter(|(place, _)| passage.is_said(&quotations, &said, place)) {
                tell(&format!("left out here, and quoted by the library: {}", &text[place.clone()]));
            }
            said.extend(skipped.iter().map(|(place, _)| place.clone()));
            passage.not_said(&quotations, &said).into_iter().for_each(tell);
        }
        open
    }

    /// The parts of a section that are read, or that the corrections and what is quoted account for, in its words in one line.
    fn accounted(
        &self,
        own: usize,
        quotations: &[&Quotation],
        is_cited: impl Fn(u32) -> bool,
    ) -> Vec<Range<usize>> {
        let section = &self.rfc.sections[own];
        let skipped = self.skipped.get(&own).map_or(&[][..], Vec::as_slice);
        let ends = &self.in_one_line(own).1;
        let starts = [0].into_iter().chain(ends.iter().copied());
        let mut said = self.said.get(&own).cloned().unwrap_or_default();
        for (i, (start, end)) in starts.zip(ends.iter().copied()).enumerate() {
            let is_left_out = skipped.iter().any(|(place, _)| place.start <= start && end <= place.end);
            if self.done.contains(&(own, i)) && !is_left_out {
                said.push(start..end);
            }
            if let Some(paragraph) = section.paragraphs.get(i)
                && mark(&paragraph.lines[0]).is_some()
            {
                // The mark of an item: `o`, `1.`.
                let word = paragraph.lines[0].trim_start().split(' ').next().unwrap_or_default();
                said.push(start..start + word.len());
            }
        }
        if let (Some(changes), Some(original)) = (self.changed.get(&own), &self.original) {
            let quoted = passage(&original.sections[own], self.named).places_quoted(quotations);
            said.extend(in_the_corrected(quoted, changes));
            said.extend(of_errata(changes, is_cited));
        }
        said
    }

    /// Every paragraph, with what of it nobody accounts for (`Reading::open`): of prose its sentences, and of everything else all of it.
    pub fn accounts(
        &self,
        name: &str,
        quotations: &[Quotation],
        is_cited: impl Fn(u32) -> bool,
    ) -> Vec<Account> {
        let mut found = Vec::new();
        let sections = self.rfc.sections.iter().enumerate();
        for (own, section) in sections.filter(|(_, section)| !is_apart(section)) {
            let quotations: Vec<&Quotation> =
                quotations.iter().filter(|one| one.is_from(name, &section.name)).collect();
            let skipped = self.skipped.get(&own).map_or(&[][..], Vec::as_slice);
            let (text, ends) = self.in_one_line(own);
            let left: Vec<Range<usize>> = skipped.iter().map(|(place, _)| place.clone()).collect();
            let said = [self.accounted(own, &quotations, &is_cited), left.clone()].concat();
            let passage = self.passage_of(own);
            // No sentence goes on after a paragraph.
            let open = passage.places_not_said(&quotations, &said);
            let quoted = passage.said_only_by(&quotations, &said);
            let not_left_out = passage.places_not_said(&[], &left);
            let starts = [0].into_iter().chain(ends.iter().copied());
            for (i, (paragraph, (start, end))) in
                section.paragraphs.iter().zip(starts.zip(ends.iter().copied())).enumerate()
            {
                let form = form(paragraph, self.named);
                let is_here = |place: &&Range<usize>| start <= place.start && place.start < end;
                let mut open: Vec<&str> = match form {
                    Form::Prose => open.iter().filter(is_here).map(|place| &text[place.clone()]).collect(),
                    _ if self.done.contains(&(own, i)) => vec![],
                    _ => vec![text[start..end].trim()],
                };
                open.dedup();
                let is_part = |place: &Range<usize>| place.start < end && start < place.end;
                let mut reasons =
                    skipped.iter().filter(|(place, _)| is_part(place)).map(|(_, why)| why.as_str());
                let is_left_out = open.is_empty() && !not_left_out.iter().any(|place| is_here(&place));
                let own = quoted.iter().filter(|(token, _)| form == Form::Prose && is_here(&token));
                found.push(Account {
                    by: own.flat_map(|(_, at)| at).map(|at| at.to_string()).collect(),
                    section: section.name.clone(),
                    number: i + 1,
                    form,
                    open: open.into_iter().map(str::to_string).collect(),
                    left_out: is_left_out.then(|| reasons.next().map(str::to_string)).flatten(),
                    text: text[start..end].trim().to_string(),
                });
            }
        }
        found
    }

    /// What is known of each part of each section, in its order: a sentence of its prose, or a paragraph that is none (`Passage::parts`).
    pub fn accounts_of_parts(
        &self,
        name: &str,
        quotations: &[Quotation],
        is_cited: impl Fn(u32) -> bool,
    ) -> BTreeMap<String, Vec<Part>> {
        let mut found = BTreeMap::new();
        for (own, section) in self.rfc.sections.iter().enumerate().filter(|(_, section)| !is_apart(section)) {
            let quotations: Vec<&Quotation> =
                quotations.iter().filter(|one| one.is_from(name, &section.name)).collect();
            let skipped = self.skipped.get(&own).map_or(&[][..], Vec::as_slice);
            let left: Vec<Range<usize>> = skipped.iter().map(|(place, _)| place.clone()).collect();
            let said = [self.accounted(own, &quotations, &is_cited), left.clone()].concat();
            let passage = self.passage_of(own);
            let (open, not_left_out) =
                (passage.places_not_said(&quotations, &said), passage.places_not_said(&[], &left));
            let quoted = passage.said_only_by(&quotations, &said);
            let constructs = construct_of_each(&section.paragraphs, self.named);
            let part = |(i, place): (usize, Range<usize>)| {
                let is_in = |other: &Range<usize>| other.start < place.end && place.start < other.end;
                let form = form(&section.paragraphs[i], self.named);
                let is_open = match form {
                    Form::Prose => open.iter().any(is_in),
                    _ => !self.done.contains(&(own, i)),
                };
                let is_left_out = !is_open && !not_left_out.iter().any(is_in);
                let mut why = skipped.iter().filter(|(place, _)| is_in(place)).map(|(_, why)| why.clone());
                Part {
                    form,
                    construct: constructs[i],
                    text: passage.text()[place.clone()].to_string(),
                    is_open,
                    by: match form {
                        Form::Prose if !is_open => {
                            let own = quoted.iter().filter(|(token, _)| is_in(token));
                            own.flat_map(|(_, at)| at).map(|at| at.to_string()).collect()
                        }
                        _ => BTreeSet::new(),
                    },
                    left_out: if is_left_out { why.next() } else { None },
                }
            };
            found.insert(section.name.clone(), passage.places_of_parts().into_iter().map(part).collect());
        }
        found
    }

    /// Whether a quotation is where it says to be, by the places behind it: in one of those of this text, called `name`, if it names any.
    pub fn has(&self, name: &str, quotation: &str, places: &[Citation]) -> bool {
        let mut own = places.iter().filter(|place| place.text == name).peekable();
        let is_in = |place: &Citation| {
            let sections = self.own_sections().iter();
            let mut named = sections.filter(|one| place.section.as_deref().is_none_or(|own| own == one.name));
            named.any(|section| passage(section, self.named).has(quotation))
        };
        own.peek().is_none() || own.any(is_in)
    }

    /// What a section has besides sentences that nobody has read yet: tables, formulas, steps and the like.
    pub fn unread_constructs(&self, name: &str) -> Result<BTreeSet<Construct>> {
        let own = self.section(name)?.0;
        self.constructs(name, |i| {
            !self.done.contains(&(own, i - 1)) && !self.defined.contains_key(&(own, i - 1))
        })
    }

    /// What some paragraphs of a section have besides sentences, by their numbers from 1.
    pub fn constructs(&self, name: &str, is_it: impl Fn(usize) -> bool) -> Result<BTreeSet<Construct>> {
        let own = self.section(name)?.1.paragraphs.iter().enumerate().filter(|(i, _)| is_it(i + 1));
        let own: Vec<Paragraph> = own.map(|(_, paragraph)| paragraph.clone()).collect();
        Ok(constructs(&own, self.named))
    }

    /// What was left out, each with its section and the reason, in the order of the text.
    pub fn left_out(&self) -> Vec<(String, String, String)> {
        let mut found = Vec::new();
        for (own, parts) in &self.skipped {
            let section = &self.rfc.sections[*own];
            let text = self.line(*own);
            let mut parts: Vec<_> = parts.iter().collect();
            parts.sort_by_key(|(place, _)| place.start);
            let shown = |(place, why): &(Range<usize>, String)| {
                (section.name.clone(), why.clone(), text[place.clone()].trim().to_string())
            };
            found.extend(parts.into_iter().map(shown));
        }
        found
    }

    /// The numbers in the holes of a sentence.
    pub fn numbers<const N: usize>(&mut self, section: &str, sentence: &str) -> Result<[u64; N]> {
        let values = self.says(section, sentence)?;
        let numbers: Vec<u64> = values.iter().map(|value| phrases::number(value)).collect::<Result<_>>()?;
        numbers.try_into().ok().with_context(|| format!("`{sentence}` has not {N} holes"))
    }

    /// What is no prose and is neither read nor left out, each with its section, also what is for later. The reader of units tells what is
    /// prose (`crate::notation`); lists of references and what is about the authors is no part of it.
    pub fn open_parts(&self) -> Vec<(String, String)> {
        let shown = |(own, i): &(usize, usize)| {
            let section = &self.rfc.sections[*own];
            (section.name.clone(), section.paragraphs[*i].text())
        };
        self.formal.difference(&self.done).map(shown).collect()
    }

    /// Nobody asks for what is not read yet. Who reads one notation of a text, and not the rest of it, says so at the end: a change that only
    /// leaves more unread is one that nobody notices then (`crate::changes`).
    pub fn ask_for_no_more(&mut self) {
        self.done.extend(self.formal.iter().copied());
    }

    /// That everything is read.
    pub fn end(&self) -> Result<()> {
        let open: Vec<String> = self
            .open_parts()
            .into_iter()
            .map(|(section, text)| format!("section {section}:\n{text}"))
            .collect();
        ensure!(
            open.is_empty(),
            "{} formal parts are neither read nor left out:\n{}",
            open.len(),
            open.join("\n")
        );
        Ok(())
    }
}

/// `<somebody@example.com>`
fn is_address(own: &str) -> bool {
    let inside = own.strip_prefix('<').and_then(|own| own.strip_suffix('>')).unwrap_or_default();
    let is_word =
        |own: &str| !own.is_empty() && !own.contains(|c: char| c.is_whitespace() || "@<>".contains(c));
    inside.split_once('@').is_some_and(|(who, place)| is_word(who) && is_word(place) && place.contains('.'))
}

/// The words of a section, in the same places as `phrases::in_one_line` has them.
fn passage(section: &Section, named: Named) -> Passage {
    let (text, ends) = phrases::in_one_line(&section.paragraphs);
    let mut passage = Passage::default();
    let mut start = 0;
    for (paragraph, end) in section.paragraphs.iter().zip(ends) {
        passage.push(&text[start..end], form(paragraph, named));
        start = end;
    }
    passage
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "\n1.  Fields\n\n   The header has 14 bits.  The table has them:\n\n      +------+------+\n      | Name | Bits |\n      \
                        +------+------+\n      | HLIT |  5   |\n      +------+------+\n\n      x = (a << 2) + 1\n\n2.  References\n\n   \
                        [A]  y = (a << 2) + 1\n";

    /// spec 003 FR8: digits are read over the paragraphs that they are in, and nothing may be between them.
    #[test]
    fn digits_can_go_over_paragraphs() {
        let (a, b) = ("0123456789abcdef".repeat(2), "fedcba9876543210".repeat(2));
        let text = format!(
            "\n1.  Data\n\n   Here are all the data.\n\n      {a}\n      {b}\n\n      {a}\n\n   And here is their end.\n"
        );
        assert_eq!(Reading::new(&text).digits("§1").unwrap(), format!("{a}{b}{a}"));
        let between = text.replace(&format!("{b}\n"), &format!("{b}\n\n   A word.\n"));
        assert!(Reading::new(&between).digits("§1").is_err() && Reading::new(TEXT).digits("§1").is_err());
    }

    /// spec 069 FR1, FR2, spec 003 FR8: a table that no words tell apart is read by its place, once, and what stands before it can be read by nobody.
    #[test]
    fn examples_can_be_read_by_their_place() {
        let text = "\n1.  A\n\n   Two tables.\n\n      a  1\n\n      a  2\n";
        let mut reading = Reading::new(text);
        assert_eq!(reading.example_at("§1", 2).unwrap().lines, ["      a  2"]);
        assert!(reading.example_at("§1", 2).is_err() && reading.example_at("§1", 3).is_err());
        assert!(reading.example_at("§2", 0).is_err());
    }

    /// spec 069 FR1, spec 003 FR8: an example is read though something before it is not, once and in the order of the text, and what else a section
    /// has is told: a formula, but not its sentences.
    #[test]
    fn examples_can_stand_behind_what_nobody_reads() {
        let text = "\n1.  A\n\n   Here is a formula, and two values.\n\n      x = (a << 2) + 1\n\n      00 01\n      02\n\n      03 04\n";
        let mut reading = Reading::new(text);
        assert!(reading.unread_constructs("§1").unwrap().contains(&Construct::Formula));
        assert_eq!(reading.example("§1", "00 01").unwrap().lines.len(), 2);
        assert!(reading.example("§1", "00 01").is_err() && reading.example("§1", "05").is_err());
        assert_eq!(reading.example("§1", "03").unwrap().lines.len(), 1);
        assert_eq!(reading.unread_constructs("§1").unwrap(), [Construct::Formula].into());
        let mut reading = Reading::new(text);
        reading.example("§1", "03").unwrap();
        assert!(reading.example("§1", "00 01").is_err());
        reading.leave("§1", "x = (a << 2) + 1", "an example").unwrap_err();
        let mut reading = Reading::new(text);
        reading.leave("§1", "x = (a << 2) + 1", "an example").unwrap();
        reading.example("§1", "00 01").unwrap();
        reading.example("§1", "03").unwrap();
        assert!(
            reading.unread_constructs("§1").unwrap().is_empty() && reading.unread_constructs("§2").is_err()
        );
    }

    /// spec 069 FR2, spec 003 FR8: rules are found in every section or in those that are named, with sentences below them and over empty lines. What
    /// looks like one and is none is refused until it is left out with a reason.
    #[test]
    fn rules_are_found_where_they_stand() {
        let text = "\n1.  A\n\n   Some words.\n\n   x = \"a\" /\n\n       y\n\n   Of these:\n\n   y = <z, see [B], Section 2>\n   \
                    is another one, as its text says.\n\n2.  B\n\n   z = %x30-39\n\n   f = g(z)\n   h = 1\n\n3.  References\n\n   [B]        \
                    Last, F., \"Title\", RFC 9999, June 2020.\n";
        let printed = |found: &[(String, Vec<Rule>)]| -> Vec<String> {
            found
                .iter()
                .flat_map(|(own, all)| all.iter().map(move |rule| format!("{own} {}", rule.print())))
                .collect()
        };
        let mut reading = Reading::new(text);
        let found = printed(&reading.rules(&["1"]).unwrap());
        assert_eq!(found, ["1 x = \"a\" / y", "1 y = <z, see [B], Section 2>"]);
        assert_eq!(reading.references(), [("B".to_string(), "rfc9999".to_string())].into());
        let error = format!("{:#}", reading.rules(&[]).unwrap_err());
        assert!(error.starts_with("§2: `f = g(z)`"), "{error}");
        let mut reading = Reading::new(text);
        assert!(reading.leave_paragraph("§2", "f = g(z) h", "").is_err());
        assert!(reading.leave_paragraph("§2", "g(z)", "a formula").is_err());
        reading.leave_paragraph("§2", "f = g(z) h", "a formula").unwrap();
        assert!(reading.leave_paragraph("§2", "f = g(z) h", "a formula").is_err());
        assert_eq!(printed(&reading.rules(&[]).unwrap()).len(), 3);
    }

    /// spec 069 FR2, spec 003 FR14: a rule says which errata have words in it, so that nobody shows these as the words of its text.
    #[test]
    fn rules_say_which_errata_they_have() {
        use crate::errata::{Published, Status};
        let text = "\n1.  A\n\n   Of these:\n\n   x = \"a\" /\n\n       y\n\n   z = 1*y\n   y = %x30\n   And that is all.\n";
        let erratum = |written: &str, becomes: &str| {
            let (written, becomes) = (written.to_string(), becomes.to_string());
            Published { text: "rfc1".into(), status: Status::Verified, written, becomes }
        };
        let errata = [
            (7, erratum("x = \"a\" /\n\n y", "x = \"a\" /\n\n       y / \"b\"")),
            (8, erratum("y = %x30", "y = %x31")),
            (9, erratum("that is all.", "that is not all.")),
        ];
        let file = "erratum 7 (§1)\nerratum 8 (§1)\nerratum 9 (§1)\n";
        let corrections = crate::corrections::parse(file, "rfc1", &errata.into()).unwrap();
        let mut reading = Reading::corrected(text, &corrections).unwrap();
        let found = reading.rules(&[]).unwrap();
        let of = |rule: &Rule| (rule.print(), rule.errata.clone());
        assert_eq!(
            found[0].1.iter().map(of).collect::<Vec<_>>(),
            [
                ("x = \"a\" / y / \"b\"".to_string(), vec![7]),
                ("z = 1*y".to_string(), vec![]),
                ("y = %x31".to_string(), vec![8]),
            ]
        );
    }

    /// spec 069 FR2, spec 003 FR8: an example can be some lines of a paragraph, without the comments behind them, and only these are read.
    #[test]
    fn examples_can_be_lines_of_a_paragraph() {
        let text = "\n1.  A\n\n   Field: a  ; one\n   Field: b\n   Here is what that says.\n\n   Field: c;d\n\n   Other: e\n";
        let of = |reading: &mut Reading, beginning: &str| {
            reading.example_lines("§1", beginning, |line| line.starts_with("Field: "))
        };
        let mut reading = Reading::new(text);
        assert_eq!(of(&mut reading, "Field: b").unwrap(), ["Field: a", "Field: b"]);
        assert_eq!(of(&mut reading, "Field: ").unwrap(), ["Field: c;d"]);
        assert!(of(&mut reading, "Field: ").is_err() && of(&mut reading, "Field: a").is_err());
        // Whoever drops them is told so for these lines, and for nothing else.
        let drops = |other: &mut Reading| of(other, "Field: b").and_then(|_| of(other, "Field: ")).map(|_| 0);
        let (found, _) = crate::changes::unnoticed(&reading, &0, drops);
        assert!(found.contains(&"1: `b` for `a` in `Field: a  ; one`".to_string()), "{found:#?}");
        assert!(
            found.iter().all(|own| !own.contains("what that says") && !own.contains("`ond`")),
            "{found:#?}"
        );
    }

    /// spec 003 FR8: a formal part that nobody reads is refused, and one is read by a table, by a sentence, or left out with a reason.
    #[test]
    fn everything_formal_is_read_or_left_out() {
        let table = |reading: &mut Reading| reading.boxed("§1", &["Name", "Bits"]).map(|table| table.rows);
        let mut reading = Reading::new(TEXT);
        assert_eq!(table(&mut reading).unwrap(), [["HLIT", "5"]]);
        // It is read once.
        assert!(table(&mut reading).is_err());
        let error = reading.end().unwrap_err().to_string();
        assert!(
            error.starts_with("1 formal parts")
                && error.contains("x = (a << 2) + 1")
                && !error.contains("y =")
        );
        let mut reading = Reading::new(TEXT);
        table(&mut reading).unwrap();
        assert_eq!(reading.numbers::<2>("§1", "x = (a << {n}) + {n}").unwrap(), [2, 1]);
        reading.end().unwrap();
        let mut reading = Reading::new(TEXT);
        table(&mut reading).unwrap();
        // A sentence that has only a part of the paragraph does not read it.
        assert_eq!(reading.numbers::<1>("§1", "(a << {n})").unwrap(), [2]);
        assert!(reading.end().is_err());
        let mut reading = Reading::new(TEXT);
        table(&mut reading).unwrap();
        // It is left out by all of its words, and with a reason.
        assert!(
            reading.leave("§1", "x = (a << 2) + 1", "").is_err()
                && reading.leave("§1", "x = (a << 2)", "an example").is_err()
        );
        reading.leave("§1", "x = (a << 2) + 1", "an example").unwrap();
        reading.end().unwrap();
        assert_eq!(Reading::new(TEXT).numbers::<1>("§1", "The header has {n} bits.").unwrap(), [14]);
        assert!(Reading::new(TEXT).numbers::<2>("§1", "The header has {n} bits.").is_err());
        assert!(Reading::new(TEXT).says("§3", "The").is_err());
        let mut reading = Reading::new(TEXT);
        assert_eq!(
            reading.passage("§1", "The", Some("+--")).unwrap(),
            "   The header has 14 bits.  The table has them:"
        );
        assert!(reading.passage("§1", "+--", None).unwrap().ends_with("+\n\n      x = (a << 2) + 1"));
        assert!(
            reading.passage("§1", "x", None).is_err() && reading.passage("§1", "x", Some("The")).is_err()
        );
        assert!(reading.passage("§1", "y", None).is_err());
        reading.end().unwrap();
    }

    /// spec 003 FR8: what nobody reads yet stays open, and what is behind it can be read.
    #[test]
    fn what_is_for_later_stays_open() {
        let mut reading = Reading::new(TEXT);
        assert!(reading.numbers::<2>("§1", "x = (a << {n}) + {n}").is_err());
        assert!(reading.later("§1", "The header has").is_err() && reading.later("§1", "y =").is_err());
        reading.later("§1", "+------+------+").unwrap();
        assert_eq!(reading.numbers::<2>("§1", "x = (a << {n}) + {n}").unwrap(), [2, 1]);
        assert!(reading.end().is_err() && reading.boxed("§1", &["Name", "Bits"]).is_err());
        let open = reading.open_parts();
        assert!(open.len() == 1 && open[0].0 == "1" && open[0].1.contains("HLIT"), "{open:?}");
        // Paragraph by paragraph: a sentence, the table, the formula that is read, and the list of references is apart.
        let accounts = reading.accounts("rfc1", &[], |_| false);
        let shown: Vec<_> = accounts.iter().map(|one| (one.number, one.form, one.open.len())).collect();
        assert_eq!(shown, [(1, Form::Prose, 2), (2, Form::Notation, 1), (3, Form::Notation, 0)]);
        reading.skip("§1", "an introduction", &["The header has", "The table has"]).unwrap();
        let accounts = reading.accounts("rfc1", &[], |_| false);
        assert_eq!((accounts[0].open.len(), accounts[0].left_out.as_deref()), (0, Some("an introduction")));
        assert!(accounts[1].left_out.is_none() && accounts[2].left_out.is_none());
    }

    /// spec 003 FR8, spec 004 FR25: of paragraphs with the same words each is told, though they follow one another, and one that is left out says why.
    #[test]
    fn paragraphs_with_the_same_words_are_apart() {
        let text = "\n1.  A\n\n   It is said twice.\n\n   It is said twice.\n\n   It is said once. It is said once.\n";
        let mut reading = Reading::new(text);
        let count = |reading: &Reading| {
            let accounts = reading.accounts("rfc1", &[], |_| false);
            accounts.iter().map(|one| (one.open.len(), one.left_out.clone())).collect::<Vec<_>>()
        };
        assert_eq!(count(&reading), [(1, None), (1, None), (1, None)]);
        reading.leave("§1", "It is said twice.", "a reason").unwrap();
        assert_eq!(count(&reading), [(0, Some("a reason".to_string())), (1, None), (1, None)]);
        assert_eq!(reading.open("rfc1", &[], |_| false).len(), 2);
    }

    /// spec 003 FR8: what a section says is looked for once, and with another paragraph in it again; the other sections stay as they are.
    #[test]
    fn a_change_is_looked_for_in_its_section() {
        let mut reading = Reading::new(FIELDS);
        assert_eq!(reading.numbers::<1>("§1", "LEN has {n} bytes.").unwrap(), [2]);
        assert!(reading.says("§1", "LEN has {n} words.").is_err());
        let changed = |of: usize, from: &str, to: &str| {
            let of_text = |own: &Paragraph| {
                Paragraph::of(own.lines.iter().map(|line| line.replace(from, to)).collect::<Vec<_>>())
            };
            reading.with(of, reading.rfc.sections[of].paragraphs.iter().map(of_text).collect())
        };
        let mut other = changed(0, "2 bytes", "3 words");
        assert!(other.numbers::<1>("§1", "LEN has {n} bytes.").is_err());
        assert_eq!(other.numbers::<1>("§1", "LEN has {n} words.").unwrap(), [3]);
        let mut other = changed(1, "Nothing", "Something");
        assert_eq!(other.numbers::<1>("§1", "LEN has {n} bytes.").unwrap(), [2]);
        assert!(
            other.says("§2", "Nothing is said here.").is_err() && other.says("§2", "Something is").is_ok()
        );
        let error = other.says("§1", "LEN has {n} words.").unwrap_err().to_string();
        assert_eq!(error, "§1: the text does not say `LEN has {n} words.`");
    }

    const FIELDS: &str = "\n1.  Fields\n\n   A header has these parts:\n\n      +---+---+\n      |  LEN  | (more-->)\n      +---+---+\n\n      \
                          (if LEN is set)\n\n      +====+\n      |DATA|\n      +====+\n\n   LEN has 2 bytes.  It can be 0.  See Section 2.\n\n\
                          2.  Notes\n\n   Nothing is said here.\n";

    /// spec 003 FR8: a section is read once and from top to bottom, and drawings that follow one another have their conditions.
    #[test]
    fn sections_are_read_in_their_order() {
        let mut reading = Reading::new(FIELDS);
        assert_eq!(reading.numbers::<1>("§1", "LEN has {n} bytes.").unwrap(), [2]);
        let error = reading.bytes("§1", &["LEN"]).unwrap_err().to_string();
        assert!(
            error.contains("`+---+---+ | LEN | (more-->) +---+---+") && error.contains("before `LEN has 2"),
            "{error}"
        );
        let mut reading = Reading::new(FIELDS);
        let parts = reading.parts("§1", "+---+", Some("LEN has")).unwrap();
        let shown: Vec<_> =
            parts.iter().map(|(condition, bytes)| (condition.as_deref(), bytes.has_more())).collect();
        assert_eq!(shown, [(None, true), (Some("LEN is set"), false)]);
        assert!(parts[0].1.has(&[("LEN", Some(2))]) && !parts[1].1.has(&[("DATA", Some(4))]));
        reading.end().unwrap();
        for (from, to) in
            [("(if LEN is set)", "(when LEN is set)"), ("      +====+\n      |DATA|\n      +====+\n\n", "")]
        {
            assert!(
                Reading::new(&FIELDS.replacen(from, to, 1)).parts("§1", "+---+", Some("LEN has")).is_err(),
                "{to}"
            );
        }
    }

    /// spec 003 FR8: a sentence that is neither read, nor quoted sign for sign, nor left out with a reason is told, and so is one that is
    /// left out though the library quotes it.
    #[test]
    fn every_sentence_is_accounted_for() {
        let read = |quoted: &str, skip: bool| {
            let mut reading = Reading::new(FIELDS);
            reading.skip("§1", "it introduces them", &["A header has"]).unwrap();
            reading.parts("§1", "+---+", Some("LEN has")).unwrap();
            reading.numbers::<1>("§1", "LEN has {n} bytes.").unwrap();
            if skip {
                reading.skip("§1", "it says where more is", &["It can be 0.", "See Section"]).unwrap();
                reading.skip_section("§2", "it says nothing").unwrap();
            }
            let open = reading.open("rfc1", &units::sentences::quotations(quoted, Some("rfc1")), |_| false);
            open.into_iter().map(|(section, sentence)| format!("{section} {sentence}")).collect::<Vec<_>>()
        };
        assert_eq!(read("", false), ["1 It can be 0.", "1 See Section 2.", "2 Nothing is said here."]);
        assert_eq!(read("", true), Vec::<String>::new());
        // The list of what is left out has the reasons.
        let mut reading = Reading::new(FIELDS);
        reading.skip("§1", "it says where more is", &["See Section"]).unwrap();
        reading.skip("§1", "it introduces them", &["A header has"]).unwrap();
        reading.skip_section("§2", "it says nothing").unwrap();
        let shown = [
            ("1", "it introduces them", "A header has these parts:"),
            ("1", "it says where more is", "See Section 2."),
            ("2", "it says nothing", "Nothing is said here."),
        ];
        assert_eq!(
            reading.left_out(),
            shown.map(|(section, why, what)| (section.into(), why.into(), what.into()))
        );
        // The end of a sentence is no part of it, and every other sign is.
        assert_eq!(read("\"It can be 0\"", false), ["1 See Section 2.", "2 Nothing is said here."]);
        assert_eq!(read("\"It can be 1\"", false).len(), 3);
        assert_eq!(read("\"It can be 0\" (§2)", false).len(), 3);
        assert_eq!(read("\"It can be 0\" (§1)", false).len(), 2);
        assert_eq!(
            read("\"It can be 0\"", true),
            ["1 left out here, and quoted by the library: It can be 0."]
        );
        // Of a sentence one part can be quoted and the other one left out.
        let mut reading = Reading::new(FIELDS);
        reading.skip_section("§1", "why").unwrap();
        reading.skip_words("§2", "it is for others", "is said here").unwrap();
        let own = units::sentences::quotations("\"Nothing is said there\"", None);
        assert_eq!(reading.open("rfc1", &own, |_| false).len(), 1);
        reading.skip_words("§2", "it is for nobody", "Nothing").unwrap();
        assert!(
            reading.open("rfc1", &own, |_| false).is_empty()
                && reading.skip_words("§2", "why", "is said there").is_err()
        );
        let mut reading = Reading::new(FIELDS);
        assert!(reading.skip("§1", "", &["A header"]).is_err() && reading.skip_section("§2", "").is_err());
        // Only what begins a sentence, and stands once.
        assert!(
            reading.skip("§1", "why", &["has these parts"]).is_err()
                && reading.skip("§1", "why", &["LEN"]).is_err()
        );
    }

    /// spec 003 FR8, FR14, spec 010 FR7: of a text with corrections the corrected words are read, and what is quoted with a section is its
    /// own. The words that an erratum puts in are accounted for when the library cites it.
    #[test]
    fn corrected_texts_are_quoted_as_they_are() {
        use crate::errata::{Published, Status};
        // The change goes over two sentences, and only the first one is read.
        let words = ["LEN has 2 bytes. It can be 0.", "LEN has 4 bytes. It is never 0."].map(str::to_string);
        let own = format!("correction long-fields (§1)\n    {}\n  becomes\n    {}\n", words[0], words[1]);
        let [written, becomes] = words;
        let erratum = Published { text: "rfc1".into(), status: Status::Verified, written, becomes };
        let errata = [(7, erratum)].into();
        for (file, is_erratum) in [(own.as_str(), false), ("erratum 7 (§1)\n", true)] {
            let corrections = crate::corrections::parse(file, "rfc1", &errata).unwrap();
            let read = |quoted: &str, is_cited: bool| {
                let mut reading = Reading::corrected(FIELDS, &corrections).unwrap();
                reading.parts("§1", "+---+", Some("LEN has")).unwrap();
                assert_eq!(reading.numbers::<1>("§1", "LEN has {n} bytes.").unwrap(), [4]);
                reading.skip("§1", "it introduces them", &["A header has"]).unwrap();
                reading.skip("§1", "it says where more is", &["See Section"]).unwrap();
                reading.skip_section("§2", "it says nothing").unwrap();
                let quoted = units::sentences::quotations(quoted, Some("rfc1"));
                let place = Citation::new("rfc1", Some("1".into()));
                let has = |quotation: &str| reading.has("rfc1", quotation, std::slice::from_ref(&place));
                assert_eq!((has("It can be 0."), has("It is never 0.")), (true, false));
                let open = reading.open("rfc1", &quoted, |number| is_cited && number == 7);
                open.into_iter().map(|(_, sentence)| sentence).collect::<Vec<_>>()
            };
            assert_eq!(read("", false), ["It is never 0."]);
            assert_eq!(read("\"LEN has 2 bytes. It can be 0\"", false), ["It is never 0."]);
            assert_eq!(read("\"It is never 0\"", false), Vec::<String>::new());
            // The number accounts for the words that are new, and what is quoted for those around them.
            assert_eq!(read("", true), ["It is never 0."]);
            assert_eq!(read("\"LEN has 2 bytes. It can be 0\"", true).is_empty(), is_erratum);
            // A comment of what is generated does not say that the text has them.
            let mut reading = Reading::corrected(FIELDS, &corrections).unwrap();
            assert!(reading.quote("§1", &["It is never 0."]).is_err());
            assert!(reading.quote("§1", &["See Section 2."]).is_ok());
        }
    }

    /// spec 003 FR8: a paragraph is left out by all its words, and one with the address of a person without writing that down.
    #[test]
    fn addresses_are_told_by_their_form() {
        let text = |address: &str| FIELDS.replace("Nothing is said here.", &format!("Ask Ada {address}"));
        let is_left =
            |address: &str, words: &str| Reading::new(&text(address)).leave("§2", words, "a reason").is_ok();
        assert!(is_left("<ada@example.com>", "Ask Ada {address}"));
        for wrong in
            ["ada@example.com", "<ada at example.com>", "<@example.com>", "<ada@com>", "<a@b.c> or <c@d.e>"]
        {
            assert!(!is_left(wrong, "Ask Ada {address}"), "{wrong}");
        }
        assert!(
            !is_left("<ada@example.com>", "Ask Eva {address}") && !is_left("<ada@example.com>", "Ask Ada")
        );
    }

    /// spec 003 FR8: what a comment quotes has its section, and sentences that follow one another are in one pair of marks.
    #[test]
    fn quotations_are_made_from_the_text() {
        let mut reading = Reading::new(FIELDS);
        assert_eq!(
            reading.quote("§1", &["LEN has", "It can"]).unwrap(),
            "\"LEN has 2 bytes. It can be 0.\" (§1)"
        );
        let mut reading = Reading::new(FIELDS);
        assert_eq!(
            reading.quote("§1", &["LEN has", "See"]).unwrap(),
            "\"LEN has 2 bytes.\" \"See Section 2.\" (§1)"
        );
        assert!(reading.quote("§1", &["can be"]).is_err() && reading.quote("§1", &[]).is_err());
    }

    /// spec 003 FR8: sentences that another text has in other words are held to that text.
    #[test]
    fn sentences_are_those_of_another_text() {
        let other = Reading::new(&FIELDS.replace("LEN has 2 bytes.  It", "LENGTH has 2 bytes.  It"));
        let words = [("LEN has", "LENGTH has")];
        let mut reading = Reading::new(FIELDS);
        reading.same("§1", &["LEN has", "It can"], (&other, "§1"), &words).unwrap();
        // What is left are the five parts before them, and the sentence behind each.
        assert_eq!(reading.open("rfc1", &[], |_| false).len(), 4 + 2);
        assert!(reading.same("§1", &["LEN has"], (&other, "§1"), &[]).is_err());
        assert!(reading.same("§1", &["It can"], (&other, "§2"), &words).is_err());
        // A sentence that goes on there, or begins before, is another one; and two that are one there are in a row here.
        let longer = Reading::new(&FIELDS.replace("It can be 0.", "It can be 0 or 1."));
        assert!(Reading::new(FIELDS).same("§1", &["It can"], (&longer, "§1"), &[]).is_err());
        let one = Reading::new(&FIELDS.replace("LEN has 2 bytes.  It", "LEN has 2 bytes; it"));
        let words = [("bytes. It", "bytes; it")];
        assert!(Reading::new(FIELDS).same("§1", &["LEN has", "It can"], (&one, "§1"), &words).is_ok());
        for wrong in [&["LEN has"][..], &["It can"], &["LEN has", "See"], &["It can", "LEN has"]] {
            assert!(Reading::new(FIELDS).same("§1", wrong, (&one, "§1"), &words).is_err(), "{wrong:?}");
        }
    }
}
