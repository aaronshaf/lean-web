//! An RFC that is read for what it says formally (spec 003 FR8): its tables, its drawings, its code, and the values in its sentences.
//! What is read is marked. At the end every paragraph that is no prose has been read, or was left out by name with a reason. So a
//! table is never passed over without a word, and a new one in the next version of a text is refused until somebody reads it.

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, bail, ensure};
use units::sentences::Form;

use crate::notation::{Named, form};
use crate::pages::Paragraph;
use crate::phrases;
use crate::sections::{Rfc, Section};
use crate::tables::{Bits, Boxed, Bytes, Columns};
use crate::units::is_apart;

pub struct Reading {
    rfc: Rfc,
    named: Named,
    /// The paragraphs that were read or left out, by the numbers of their section and their own.
    done: BTreeSet<(usize, usize)>,
}

impl Reading {
    pub fn new(text: &str) -> Reading {
        Reading { rfc: Rfc::read(text), named: Named::of(text), done: BTreeSet::new() }
    }

    fn section(&self, name: &str) -> Result<(usize, &Section)> {
        let found = self.rfc.sections.iter().enumerate().find(|(_, section)| section.name == name);
        found.with_context(|| format!("there is no section {name}"))
    }

    /// The first paragraph of a section that is what is looked for and that nobody has read yet.
    fn first<T>(&mut self, name: &str, what: &str, read: impl Fn(&Paragraph) -> Option<T>) -> Result<T> {
        let (own, section) = self.section(name)?;
        let mut found =
            section.paragraphs.iter().enumerate().filter(|(i, _)| !self.done.contains(&(own, *i)));
        let found = found.find_map(|(i, paragraph)| Some((i, read(paragraph)?)));
        let (i, found) = found.with_context(|| format!("section {name} has no {what}"))?;
        self.done.insert((own, i));
        Ok(found)
    }

    /// The table in a box whose first row is this one.
    pub fn boxed(&mut self, section: &str, head: &[&str]) -> Result<Boxed> {
        let read = |paragraph: &Paragraph| Boxed::read(paragraph).ok().filter(|table| table.head == head);
        self.first(section, &format!("table with the first row {head:?}"), read)
    }

    /// The columns with these headings, of which each row has something in each.
    pub fn columns(&mut self, section: &str, head: &[&str]) -> Result<Columns> {
        let table = self.columns_with_gaps(section, head)?;
        ensure!(
            table.is_full(),
            "the columns with the headings {head:?} in section {section} have an empty cell"
        );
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
            found.with_context(|| format!("section {name} has no paragraph `{beginning}`"))
        };
        let first = place(beginning, 0)?;
        let end = until.map_or(Ok(section.paragraphs.len()), |until| place(until, first + 1))?;
        let all = section.paragraphs[first..end].iter().map(Paragraph::text).collect::<Vec<_>>();
        for i in first..end {
            ensure!(self.done.insert((own, i)), "a part of `{beginning}` is read twice");
        }
        Ok(all.join("\n\n"))
    }

    /// The text of the paragraph that begins with these words, for pseudocode that looks like prose.
    pub fn code(&mut self, section: &str, beginning: &str) -> Result<String> {
        Ok(self.paragraph(section, beginning)?.text())
    }

    /// All the hexadecimal digits of a section, whose lines have nothing else. A page can end inside of them, so they are in several
    /// paragraphs.
    pub fn digits(&mut self, name: &str) -> Result<String> {
        let (own, section) = self.section(name)?;
        let is_digits =
            |line: &String| line.trim().len() >= 32 && line.trim().bytes().all(|b| b.is_ascii_hexdigit());
        let all = section.paragraphs.iter().enumerate();
        let all: Vec<_> = all.filter(|(_, paragraph)| paragraph.lines.iter().all(is_digits)).collect();
        let (Some((first, _)), Some((last, _))) = (all.first(), all.last()) else {
            bail!("section {name} has no digits")
        };
        ensure!(last - first + 1 == all.len(), "something is between the digits of section {name}");
        let text = all.iter().flat_map(|(_, paragraph)| &paragraph.lines).map(|line| line.trim()).collect();
        let places: Vec<_> = all.iter().map(|(i, _)| (own, *i)).collect();
        self.done.extend(places);
        Ok(text)
    }

    /// The paragraph that begins with these words says nothing that has to be here, for a reason.
    pub fn leave(&mut self, section: &str, beginning: &str, why: &str) -> Result<()> {
        ensure!(!why.is_empty(), "`{beginning}` is left out without a reason");
        self.paragraph(section, beginning).map(drop)
    }

    /// What stands in the holes of a sentence (`crate::phrases`) that a section has once. The paragraphs that it has whole are read.
    pub fn says(&mut self, name: &str, sentence: &str) -> Result<Vec<String>> {
        let (own, section) = self.section(name)?;
        let (text, ends) = phrases::in_one_line(&section.paragraphs);
        let (values, place) = phrases::says(&text, sentence).with_context(|| format!("section {name}"))?;
        let starts = [0].into_iter().chain(ends.iter().copied());
        let has = |(start, end): (usize, usize)| place.start <= start && end <= place.end + 1;
        let whole = starts.zip(ends.iter().copied()).enumerate().filter(|(_, place)| has(*place));
        let whole: Vec<usize> = whole.map(|(i, _)| i).collect();
        self.done.extend(whole.into_iter().map(|i| (own, i)));
        Ok(values)
    }

    /// The numbers in the holes of a sentence.
    pub fn numbers<const N: usize>(&mut self, section: &str, sentence: &str) -> Result<[u64; N]> {
        let values = self.says(section, sentence)?;
        let numbers: Vec<u64> = values.iter().map(|value| phrases::number(value)).collect::<Result<_>>()?;
        numbers.try_into().ok().with_context(|| format!("`{sentence}` has not {N} holes"))
    }

    /// That everything is read. What is no prose is told by the reader of units (`crate::notation`); lists of references and what is
    /// about the authors is no part of it.
    pub fn end(self) -> Result<()> {
        let mut open = Vec::new();
        for (own, section) in self.rfc.sections.iter().enumerate().filter(|(_, section)| !is_apart(section)) {
            for (i, paragraph) in section.paragraphs.iter().enumerate() {
                if form(paragraph, self.named) != Form::Prose && !self.done.contains(&(own, i)) {
                    open.push(format!("section {}:\n{}", section.name, paragraph.text()));
                }
            }
        }
        ensure!(
            open.is_empty(),
            "{} formal parts are neither read nor left out:\n{}",
            open.len(),
            open.join("\n")
        );
        Ok(())
    }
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
        let text =
            format!("\n1.  Data\n\n   The data.\n\n      {a}\n      {b}\n\n      {a}\n\n   Its end.\n");
        assert_eq!(Reading::new(&text).digits("1").unwrap(), format!("{a}{b}{a}"));
        let between = text.replace(&format!("{b}\n"), &format!("{b}\n\n   A word.\n"));
        assert!(Reading::new(&between).digits("1").is_err() && Reading::new(TEXT).digits("1").is_err());
    }

    /// spec 003 FR8: a formal part that nobody reads is refused, and one is read by a table, by a sentence, or left out with a reason.
    #[test]
    fn everything_formal_is_read_or_left_out() {
        let table = |reading: &mut Reading| reading.boxed("1", &["Name", "Bits"]).map(|table| table.rows);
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
        assert_eq!(reading.numbers::<2>("1", "x = (a << {n}) + {n}").unwrap(), [2, 1]);
        reading.end().unwrap();
        let mut reading = Reading::new(TEXT);
        table(&mut reading).unwrap();
        // A sentence that has only a part of the paragraph does not read it.
        assert_eq!(reading.numbers::<1>("1", "(a << {n})").unwrap(), [2]);
        assert!(
            reading.leave("1", "x =", "").is_err() && reading.leave("1", "z", "it is not there").is_err()
        );
        reading.leave("1", "x =", "an example").unwrap();
        reading.end().unwrap();
        assert_eq!(Reading::new(TEXT).numbers::<1>("1", "The header has {n} bits.").unwrap(), [14]);
        assert!(Reading::new(TEXT).numbers::<2>("1", "The header has {n} bits.").is_err());
        assert!(Reading::new(TEXT).says("3", "The").is_err());
        let mut reading = Reading::new(TEXT);
        assert_eq!(
            reading.passage("1", "The", Some("+--")).unwrap(),
            "   The header has 14 bits.  The table has them:"
        );
        assert!(reading.passage("1", "+--", None).unwrap().ends_with("+\n\n      x = (a << 2) + 1"));
        assert!(reading.passage("1", "x", None).is_err() && reading.passage("1", "x", Some("The")).is_err());
        assert!(reading.passage("1", "y", None).is_err());
        reading.end().unwrap();
    }
}
