//! The units of the text (spec 004 FR25): its sections, by the numbers that they are printed with, each with its paragraphs, tables, formulas and pieces of code.

use std::collections::BTreeSet;

use anyhow::Result;
use units::marked::PROSE;
use units::sentences::{Form, Passage};
use units::{Counted, Inputs, Kind, Said, Unit};

use crate::PAGE;
use crate::adoc::{self, Is, Section};

impl Is {
    /// What it is called.
    pub fn name(&self) -> &'static str {
        match self {
            Is::Prose => "prose",
            Is::Title => "title",
            Is::Table(_) => "table",
            Is::Formula => "formula",
            Is::Code => "code",
            Is::Drawing => "figure",
        }
    }

    /// What kind of unit it is by itself, and what it waits for; nothing for prose, which has sentences.
    fn construct(&self) -> Option<(Kind, &'static str)> {
        Some(match self {
            Is::Prose | Is::Title => return None,
            Is::Table(_) => (Kind::Table, "a table"),
            Is::Formula => (Kind::Definition, "a formula"),
            Is::Code => (Kind::Algorithm, "code"),
            Is::Drawing => (Kind::Data, "a figure"),
        })
    }
}

/// The text that is given, as one file: what the first one includes has no number of its own. A section that only has others in it is no unit.
pub fn read(inputs: &Inputs) -> Result<Vec<Counted>> {
    let says = |section: &&Section| section.blocks.iter().any(|block| block.is != Is::Title);
    let counted = |(name, directory): &(String, std::path::PathBuf)| {
        let units = adoc::read(directory, PAGE)?.iter().filter(says).map(|own| said(name, own)).collect();
        Ok(Counted { text: name.clone(), cited: name.clone(), file: PAGE.to_string(), units })
    };
    inputs.iter().map(counted).collect()
}

fn said(name: &str, section: &Section) -> Said {
    let mut passage = Passage::default();
    let mut waits = BTreeSet::new();
    for block in section.blocks.iter().filter(|block| block.is != Is::Title) {
        // A note says so itself on the page.
        let words = if block.is_note { format!("Note: {}", block.words) } else { block.words.clone() };
        let words = words.split_whitespace().collect::<Vec<_>>().join(" ");
        match block.is.construct() {
            Some((kind, what)) => {
                passage.push(&words, Form::Notation);
                passage.is_of(kind, what);
                waits.insert(what.to_string());
            }
            None => {
                passage.push(&words, Form::Prose);
                waits.insert(PROSE.to_string());
            }
        }
    }
    waits.extend(passage.sentences().iter().map(|(binding, _)| binding.waits().to_string()));
    let waits = waits.into_iter().collect();
    let unit = Unit { text: name.to_string(), unit: section.number.clone(), waits, ..Unit::default() };
    Said { unit, section: section.number.clone(), passage, ..Said::default() }
}
