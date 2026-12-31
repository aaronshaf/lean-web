//! The blocks of a section as a tree: a list stands under the sentence before it, and so does a piece of pseudo-code or a table.

use anyhow::Result;

use crate::markdown::{Block, Kind, Section};
use crate::read::Read;
use crate::readings::Readings;
use crate::signs::Sign;
use crate::words::phrases::Phrases;
use crate::words::{self, Paragraph, Sentence};

/// A paragraph, a piece or a table, with what stands under it.
pub struct Node<'a> {
    pub what: What<'a>,
    /// Its number in the section, among those of its kind, from 1.
    pub number: usize,
    pub children: Vec<Node<'a>>,
}

pub enum What<'a> {
    Words { paragraph: Paragraph, read: Result<Vec<Sentence>> },
    Piece(Option<&'a Read>),
    Table(&'a Block),
}

impl Node<'_> {
    pub fn is_words(&self) -> bool {
        matches!(self.what, What::Words { .. })
    }

    /// The signs of a paragraph: none for what is none.
    pub fn signs(&self) -> &[Sign] {
        match &self.what {
            What::Words { paragraph, .. } => paragraph.signs(),
            _ => &[],
        }
    }

    pub fn mark(&self) -> Option<&str> {
        match &self.what {
            What::Words { paragraph, .. } => paragraph.mark.as_deref(),
            _ => None,
        }
    }

    /// Whether something can stand under it.
    pub fn is_head(&self) -> bool {
        let What::Words { paragraph, read } = &self.what else { return false };
        // Two lists have no colon before them.
        let is_end = |sign: &Sign| sign.text == ":" || paragraph.mark.is_none() && sign.text == "are";
        paragraph.signs().last().is_some_and(is_end)
            || read.as_ref().is_ok_and(|own| own.last().is_some_and(|own| own.clause.is_head()))
    }

    /// Look at each of them, a head before what stands under it.
    pub fn walk<'n>(all: &'n [Self], look: &mut dyn FnMut(&'n Self)) {
        for own in all {
            look(own);
            Self::walk(&own.children, look);
        }
    }
}

pub fn nodes<'a>(
    section: &'a Section,
    pieces: &'a [Read],
    readings: &Readings,
    phrases: &Phrases,
) -> Result<Vec<Node<'a>>> {
    let mut all = Vec::new();
    let (mut paragraphs, mut own_pieces, mut tables) = (0, 0, 0);
    let next = |count: &mut usize, block: &Block| {
        *count += 1;
        block.units.as_ref().map_or(*count, |own| own.first)
    };
    for block in &section.blocks {
        let (what, number) = match block.kind {
            Kind::Prose => {
                let number = next(&mut paragraphs, block);
                let mut paragraph = Paragraph::cut(&block.source, block.line)?;
                readings.correct(&section.number, number, &mut paragraph)?;
                let signs = readings.without_remarks(&section.number, number, paragraph.signs())?;
                let read = words::sentences(&readings.reworded(&signs), phrases);
                (What::Words { paragraph, read }, number)
            }
            Kind::Code | Kind::Syntax => {
                let number = next(&mut own_pieces, block);
                let is_it = |one: &&Read| one.section == section.number && one.piece == number;
                (What::Piece(pieces.iter().find(is_it)), number)
            }
            Kind::Table => (What::Table(block), next(&mut tables, block)),
            _ => continue,
        };
        all.push((block.depth, Node { what, number, children: vec![] }));
    }
    Ok(under(&mut all.into_iter().peekable(), None))
}

type Blocks<'a> = std::iter::Peekable<std::vec::IntoIter<(usize, Node<'a>)>>;

/// What stands under a head at this depth, which has a mark or not. Under nothing stands all.
fn under<'a>(all: &mut Blocks<'a>, head: Option<(usize, bool)>) -> Vec<Node<'a>> {
    let mut own: Vec<Node<'a>> = Vec::new();
    while let Some((depth, node)) = all.peek() {
        if let Some((above, is_marked)) = head {
            let is_inside = if node.mark().is_some() {
                *depth > above || !is_marked && *depth >= above
            } else {
                *depth > above || !node.is_words() && own.is_empty()
            };
            if !is_inside {
                break;
            }
        }
        let Some((depth, mut node)) = all.next() else { break };
        if node.is_head() {
            node.children = under(all, Some((depth, node.mark().is_some())));
        }
        own.push(node);
    }
    own
}
