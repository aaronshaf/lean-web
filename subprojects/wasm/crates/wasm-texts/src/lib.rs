#![forbid(unsafe_code)]
//! The pages of WebAssembly's texts, each by its sections, in the four forms that they are written in: reStructuredText (`rst`), Markdown (`markdown`), Bikeshed
//! (`bikeshed`) and SpecTec (`definitions`). `texts` says what each text is made of, and finds what a proposal changes (spec 016 FR4, spec 004 FR25).

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail};
use units::Kind;
use units::sentences::Form;

pub mod bikeshed;
pub mod definitions;
pub mod markdown;
pub mod rst;
pub mod texts;

/// What a paragraph is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Is {
    Prose,
    /// Steps, with the sentence that introduces them.
    Algorithm,
    /// Formulas, and rules in a notation of their own.
    Rules,
    Grammar,
    Table,
    /// Web IDL.
    Interface,
    Example,
    /// A definition of a source in SpecTec.
    Source,
    /// What the pages that a proposal has copied have, and it has not.
    TakenOut,
}

impl Is {
    /// How its words are taken apart: only prose has sentences.
    pub fn form(self) -> Form {
        match self {
            Is::Prose => Form::Prose,
            Is::Example => Form::Code,
            _ => Form::Notation,
        }
    }

    /// What kind of unit it is by itself, and what it waits for.
    pub fn construct(self) -> Option<(Kind, &'static str)> {
        Some(match self {
            Is::Prose => return None,
            Is::Algorithm => (Kind::Algorithm, "the steps that a proposal writes itself"),
            Is::Rules => (Kind::Definition, "the rules that a proposal writes itself"),
            Is::Grammar => (Kind::Production, "the grammar that a proposal writes itself"),
            Is::Table => (Kind::Table, "a table"),
            Is::Interface => (Kind::Structure, "an interface in IDL"),
            Is::Example => (Kind::Data, "examples and test vectors"),
            Is::Source => (Kind::Definition, "the generator, for the source of a proposal"),
            Is::TakenOut => (Kind::Definition, "what a proposal takes out"),
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Paragraph {
    pub is: Is,
    /// With single spaces, and without the marks of the form that it is written in.
    pub words: String,
}

impl Paragraph {
    pub fn new(is: Is, words: &str) -> Paragraph {
        Paragraph { is, words: words.split_whitespace().collect::<Vec<_>>().join(" ") }
    }
}

/// What stands under one heading.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Section {
    /// Its title behind those around it. What stands before the first heading has none.
    pub name: String,
    pub paragraphs: Vec<Paragraph>,
}

/// A page by its sections, those that say something. The second one of a name is `<name> (2)`.
pub fn page(path: &str, text: &str) -> Result<Vec<Section>> {
    let (_, form) = path.rsplit_once('.').with_context(|| format!("the form of {path}"))?;
    let found = match form {
        "rst" => rst::page(text),
        "md" => Ok(markdown::sections(text)),
        "bs" => Ok(bikeshed::sections(text)),
        "spectec" => Ok(definitions::sections(text)),
        _ => bail!("no page is written as `.{form}`"),
    };
    let found = found.with_context(|| format!("in {path}"))?;
    let mut names: BTreeMap<String, usize> = BTreeMap::new();
    let mut out = Vec::new();
    for mut section in found.into_iter().filter(|section| !section.paragraphs.is_empty()) {
        let times = names.entry(section.name.clone()).or_default();
        *times += 1;
        if *times > 1 {
            section.name = format!("{} ({times})", section.name);
        }
        out.push(section);
    }
    Ok(out)
}
