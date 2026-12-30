//! The page of WGSL as a sequence of blocks: its grammar rules, its tables and its declarations, each with the section that it is in.
//!
//! What the page says is not to be done, a note, an example, a section that is informative, has no block. A block that nobody reads
//! is an error of whoever asks for all of them, so nothing of these kinds is left out without a word.

use anyhow::{Context as _, Result};
use notation::whatwg::{self, Element, Node};

/// A section of the text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Section {
    /// `logical-expr`.
    pub id: String,
    /// `8.7`.
    pub number: String,
    pub title: String,
}

/// What a block is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A rule of the grammar: `<div class="syntax">`.
    Rule,
    Table,
    /// A block of code outside of the examples: the declarations of §17.8.
    Code,
    /// A list of items: the keywords, the names that depend on the context.
    List,
}

#[derive(Clone, Copy, Debug)]
pub struct Block<'a> {
    pub kind: Kind,
    pub section: &'a Section,
    /// Its number among the blocks of its kind in its section, from 1.
    pub number: usize,
    pub element: &'a Element,
    /// The words of the paragraph right before it: what a list is of.
    pub before: &'a str,
}

/// The page, with what its blocks refer to.
pub struct Page {
    root: Element,
}

/// Where a walk through the page is.
struct Place<'a> {
    section: usize,
    kinds: [usize; 4],
    before: String,
    /// The level of a heading whose section says that it is informative, while the walk is in it.
    informative: Option<u8>,
    found: Vec<(Kind, usize, usize, &'a Element, String)>,
    sections: Vec<Section>,
}

/// The blocks of a page with their sections.
pub struct Blocks<'a> {
    sections: Vec<Section>,
    found: Vec<(Kind, usize, usize, &'a Element, String)>,
}

impl Page {
    pub fn read(text: &str) -> Result<Page> {
        Ok(Page { root: whatwg::page(text).context("reading the page")? })
    }

    pub fn root(&self) -> &Element {
        &self.root
    }

    pub fn blocks(&self) -> Result<Blocks<'_>> {
        let mut place = Place {
            section: 0,
            kinds: [0; 4],
            before: String::new(),
            informative: None,
            found: vec![],
            sections: vec![Section { id: String::new(), number: String::new(), title: String::new() }],
        };
        walk(&self.root, &mut place)?;
        Ok(Blocks { sections: place.sections, found: place.found })
    }
}

impl Blocks<'_> {
    pub fn iter(&self) -> impl Iterator<Item = Block<'_>> {
        self.found.iter().map(|(kind, section, number, element, before)| Block {
            kind: *kind,
            section: &self.sections[*section],
            number: *number,
            element,
            before,
        })
    }

    pub fn of(&self, kind: Kind) -> impl Iterator<Item = Block<'_>> {
        self.iter().filter(move |block| block.kind == kind)
    }
}

/// The level of a heading.
fn level(element: &Element) -> Option<u8> {
    match element.name.as_bytes() {
        [b'h', n @ b'2'..=b'6'] if element.has_class("heading") => Some(n - b'0'),
        _ => None,
    }
}

/// Whether an element is for the reader only.
fn is_aside(element: &Element) -> bool {
    ["note", "example", "head", "toc", "index", "dfn-panel"].iter().any(|class| element.has_class(class))
        || matches!(element.name.as_str(), "nav" | "head" | "script" | "style" | "template")
}

/// Whether a paragraph says of its section that it asks for nothing: §8.20, §9.7.2, §18.
fn says_informative(text: &str) -> bool {
    [
        "This section is non-normative.",
        "This entire subsection is non-normative.",
        "This section is informative",
    ]
    .iter()
    .any(|says| text.starts_with(says))
}

fn walk<'a>(element: &'a Element, place: &mut Place<'a>) -> Result<()> {
    for node in &element.children {
        let Node::Element(child) = node else { continue };
        if is_aside(child) {
            continue;
        }
        if let Some(level) = level(child) {
            if place.informative.is_some_and(|outer| level <= outer) {
                place.informative = None;
            }
            let number = child.attribute("data-level").to_string();
            let words = words(&child.children);
            let title = words.strip_prefix(&format!("{number}.")).unwrap_or(&words).trim().to_string();
            place.sections.push(Section { id: child.attribute("id").to_string(), number, title });
            place.section = place.sections.len() - 1;
            place.kinds = [0; 4];
            place.before.clear();
            continue;
        }
        if child.name == "p" {
            place.before = words(&child.children);
            if says_informative(&place.before) && place.informative.is_none() {
                // Its heading is the last one that the walk has seen.
                let number = &place.sections[place.section].number;
                place.informative = Some(1 + u8::try_from(number.split('.').count())?);
            }
            continue;
        }
        let kind = match child.name.as_str() {
            "div" if child.has_class("syntax") => Kind::Rule,
            "table" => Kind::Table,
            "pre" => Kind::Code,
            "ul" => Kind::List,
            _ => {
                walk(child, place)?;
                continue;
            }
        };
        if place.informative.is_none() {
            place.kinds[kind as usize] += 1;
            let before = place.before.clone();
            place.found.push((kind, place.section, place.kinds[kind as usize], child, before));
        }
        if kind == Kind::List {
            // An item can have a table in it. A list in it belongs to it.
            let (lists, found) = (place.kinds[Kind::List as usize], place.found.len());
            walk(child, place)?;
            place.kinds[Kind::List as usize] = lists;
            let inner = place.found.split_off(found);
            place.found.extend(inner.into_iter().filter(|(kind, ..)| *kind != Kind::List));
        }
    }
    Ok(())
}

/// Elements whose words stand on lines of their own.
const BLOCKS: &[&str] = &[
    "p", "ul", "ol", "li", "div", "table", "tr", "td", "th", "caption", "dl", "dt", "dd", "pre", "thead",
    "tbody",
];

/// Stand around a piece of code in `words_with_code`.
pub const CODE: [char; 2] = ['\u{1}', '\u{2}'];

/// The words of some markup: single spaces, a line for each block and after each `<br>`, `x_{i}` and `x^{2}` for what stands lower
/// and higher. Whether a word is a variable or code is not in it: `vec<var>N</var>` is `vecN`, as `<code>vecN</code>` is.
pub fn words(nodes: &[Node]) -> String {
    let mut words = Words::default();
    words.add(nodes);
    in_lines(&words.text).replace(CODE, "")
}

/// The words of a cell, with `CODE` around each piece of code.
pub struct CellWords {
    pub text: String,
    /// Its notes and examples.
    pub asides: Vec<String>,
}

pub fn words_of_cell(cell: &Element) -> CellWords {
    let mut words = Words { asides: Some(vec![]), ..Words::default() };
    words.add(&cell.children);
    CellWords { text: in_lines(&words.text), asides: words.asides.unwrap_or_default() }
}

/// Single spaces, and no empty line.
fn in_lines(text: &str) -> String {
    let lines = text.split('\n').map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "));
    lines.filter(|line| !line.is_empty()).collect::<Vec<_>>().join("\n")
}

#[derive(Default)]
struct Words {
    text: String,
    /// Where the words of notes and examples go. They are among the others without it.
    asides: Option<Vec<String>>,
    /// Whether a line of the source is one, as in `<pre>`.
    has_lines: bool,
}

impl Words {
    fn add(&mut self, nodes: &[Node]) {
        for node in nodes {
            match node {
                Node::Text(text) => {
                    let is_kept = self.has_lines;
                    self.text.extend(text.chars().map(|c| if c == '\n' && !is_kept { ' ' } else { c }));
                }
                Node::Element(child) if child.has_class("self-link") => {}
                Node::Element(child) if self.asides.is_some() && is_aside(child) => {
                    self.asides.iter_mut().for_each(|asides| asides.push(words(&child.children)));
                    self.text.push('\n');
                }
                Node::Element(child) => match child.name.as_str() {
                    "br" => self.text.push('\n'),
                    "code" => self.around(CODE[0], &child.children, CODE[1]),
                    "sub" | "sup" => {
                        self.text.push(if child.name == "sub" { '_' } else { '^' });
                        self.around('{', &child.children, '}');
                    }
                    "pre" => {
                        let before = std::mem::replace(&mut self.has_lines, true);
                        self.around('\n', &child.children, '\n');
                        self.has_lines = before;
                    }
                    name if BLOCKS.contains(&name) => self.around('\n', &child.children, '\n'),
                    _ => self.add(&child.children),
                },
            }
        }
    }

    fn around(&mut self, before: char, nodes: &[Node], after: char) {
        self.text.push(before);
        self.add(nodes);
        self.text.push(after);
    }
}

/// A text without its white space: what a printed text has to have in common with the page's. White space says nothing in a rule or in
/// a type, and between two words of a sentence it is the only thing that can be there.
pub fn squeezed(text: &str) -> String {
    text.chars().filter(|c| !c.is_whitespace()).collect()
}

/// The elements in an element.
pub fn elements(element: &Element) -> impl Iterator<Item = &Element> {
    element.children.iter().filter_map(|node| match node {
        Node::Element(child) => Some(child),
        Node::Text(_) => None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR3: every rule, table and declaration of the page is a block of its section, and what is for the reader is none.
    #[test]
    fn a_page_has_its_blocks() {
        let page = Page::read(
            "<h2 class=heading data-level=1 id=a><span>1. </span>A</h2><p>Said:</p><ul><li>x<table></table></ul>\
             <div class=syntax></div><div class=note><table></table></div><div class='syntax'></div>\
             <h2 class=heading data-level=2 id=b>2. B</h2><p>This section is non-normative.</p><table></table>\
             <h3 class=heading data-level=2.1 id=c>2.1. C</h3><table></table>\
             <h2 class=heading data-level=3 id=d>3. D</h2><pre>x</pre>",
        );
        let page = page.unwrap();
        let blocks = page.blocks().unwrap();
        let all: Vec<_> =
            blocks.iter().map(|b| (b.kind, b.section.id.as_str(), b.number, b.before)).collect();
        assert_eq!(
            all,
            [
                (Kind::List, "a", 1, "Said:"),
                (Kind::Table, "a", 1, "Said:"),
                (Kind::Rule, "a", 1, "Said:"),
                (Kind::Rule, "a", 2, "Said:"),
                (Kind::Code, "d", 1, ""),
            ]
        );
        assert_eq!(blocks.of(Kind::Code).next().unwrap().section.title, "D");
    }

    /// spec 067 FR3: the words of a cell are its letters and signs, whatever markup is around them.
    #[test]
    fn words_have_no_markup() {
        let page = whatwg::page(
            "<p><var>e</var>: vec<var>N</var>&lt;bool><br>\n  2<sup>31</sup> K<sub>in</sub>\n x<p>`y`",
        );
        assert_eq!(words(&page.unwrap().children), "e: vecN<bool>\n2^{31} K_{in} x\n`y`");
        assert_eq!(squeezed("a b\nc"), "abc");
        let page = whatwg::page("<table><tr><td>a\nb<pre>c\nd</pre><p class=note>e</p>f").unwrap();
        let cell = words_of_cell(&page);
        assert_eq!((cell.text.as_str(), cell.asides), ("a b\nc\nd\nf", vec!["e".to_string()]));
        assert_eq!(words(&page.children), "a b\nc\nd\ne\nf");
    }
}
