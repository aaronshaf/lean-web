//! Phrases that the reader looks for and whose words may not stand here (spec 003 FR14). `readings.txt` says by its name where the text has each, and
//! the words are taken from there.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};

use crate::markdown::{Kind, Section};
use crate::words::{Paragraph, Words};

/// How a text says what streams have to keep to.
pub const REQUIRES: &str = "requires";
/// Whether a value was given in this frame, behind what it is asked of.
pub const WRITTEN: &str = "written";
/// Nothing is done.
pub const NOTHING: &str = "nothing";
/// The beginning of a head that ends with a point.
pub const HEAD: &str = "head";
/// An array is chosen as that of another element, whose name stands behind it.
pub const LIKE: &str = "like";
/// What a function gives back stands behind it.
pub const GIVES: &str = "gives";

const NAMES: &[&str] = &[REQUIRES, WRITTEN, NOTHING, HEAD, LIKE, GIVES];

/// Where a text has a phrase.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub section: String,
    pub paragraph: usize,
    /// The numbers of its signs, from 1.
    pub signs: Vec<usize>,
    /// How many signs the paragraph has: with another number it is another paragraph.
    pub of: usize,
}

/// The phrases by their names. Of several with one name any can be meant.
#[derive(Clone, Debug, Default)]
pub struct Phrases(BTreeMap<String, Vec<Words>>);

/// For what has none.
pub static NONE: Phrases = Phrases(BTreeMap::new());

/// Whether the reader looks for a phrase with this name.
pub fn is_known(name: &str) -> bool {
    NAMES.contains(&name)
}

impl Phrases {
    /// Take the words from their places.
    pub fn read(places: &[(String, Place)], sections: &[Section]) -> Result<Phrases> {
        let mut all = Phrases::default();
        for (name, place) in places {
            let own = words(place, sections)
                .with_context(|| format!("`{name}` of {} {}", place.section, place.paragraph))?;
            all.0.entry(name.clone()).or_default().push(own);
        }
        Ok(all)
    }

    /// Where a phrase with this name ends that begins at a place among some words.
    pub fn behind<'w>(
        &self,
        name: &str,
        at: usize,
        word: impl Fn(usize) -> Option<&'w str>,
    ) -> Option<usize> {
        let is_it = |own: &&Words| own.iter().enumerate().all(|(i, own)| word(at + i) == Some(own));
        self.0.get(name)?.iter().find(is_it).map(|own| at + own.len())
    }
}

fn words(place: &Place, sections: &[Section]) -> Result<Words> {
    let paragraph = paragraph(sections, &place.section, place.paragraph)?;
    let signs = paragraph.signs();
    ensure!(signs.len() == place.of, "it has {} signs, and not {}", signs.len(), place.of);
    let word = |at: &usize| at.checked_sub(1).and_then(|at| signs.get(at)).map(|sign| sign.text.clone());
    place.signs.iter().map(word).collect::<Option<_>>().context("no such signs")
}

/// A paragraph by its number in its section, as it is written.
pub fn paragraph(sections: &[Section], section: &str, number: usize) -> Result<Paragraph> {
    let own = sections.iter().find(|own| own.number == section);
    let own = own.with_context(|| format!("no section {section}"))?;
    let mut paragraphs = own.blocks.iter().filter(|block| block.kind == Kind::Prose);
    let block = number.checked_sub(1).and_then(|at| paragraphs.nth(at));
    let block = block.with_context(|| format!("{section} has no paragraph {number}"))?;
    Paragraph::cut(&block.source, block.line)
}
