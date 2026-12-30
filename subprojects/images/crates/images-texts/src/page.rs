//! A page of the W3C as sections with paragraphs, as `rfc_text::reading` reads them. Its elements say what is a table and what is code, so
//! nothing is guessed from how a paragraph looks.
//!
//! - A table is drawn in a box (`crate::table`), and its title is the paragraph above it.
//! - What stands above or below the line is in braces: `2^{31}-1`.
//! - An item of a list begins with `o` or with its number.
//! - A section without a number, `Introduction`, is a part of the one that it stands in.
//!
//! No word of the page is lost: each is in a paragraph or in the title of a section, or it stands apart, and what stands apart is known.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::pages::Paragraph;
use rfc_text::{Number, Rfc, Section};
use units::sentences::Form;

use crate::html::{Element, Node};
use crate::table::{Cell, GOES_ON, Row, Table};

/// Elements that are a part of a line.
const INLINE: [&str; 21] = [
    "a", "abbr", "b", "bdi", "br", "cite", "code", "dfn", "em", "i", "img", "kbd", "q", "small", "span",
    "strong", "sub", "sup", "time", "var", "wbr",
];

/// Elements that only hold others.
const AROUND: [&str; 14] = [
    "aside",
    "blockquote",
    "body",
    "dd",
    "details",
    "div",
    "dl",
    "dt",
    "figcaption",
    "figure",
    "main",
    "p",
    "section",
    "summary",
];

/// What of a page is in none of its sections.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Apart {
    /// Its title, who wrote it, and its state.
    Head,
    Contents,
    /// The places that refer to a term.
    Places,
    /// `Introduction`, inside of a section that has a number.
    Title,
    /// `Note`, `Example 5`
    Label,
}

/// What a paragraph is, where an element around it says so.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// What a list of definitions defines, which the next paragraph does.
    Term,
    /// That of a table or a drawing.
    Title,
    Note,
    Example,
    /// It is in a section that asks for nothing.
    Informative,
}

impl Role {
    fn of(own: &Element) -> Option<Role> {
        match own.name.as_str() {
            "dt" => Some(Role::Term),
            "figcaption" => Some(Role::Title),
            _ if own.has_class("note") => Some(Role::Note),
            _ if own.has_class("example") => Some(Role::Example),
            "section" if own.has_class("informative") => Some(Role::Informative),
            _ => None,
        }
    }
}

/// Where something is: the number of a section among all, and that of a paragraph in it, or none for the section itself.
pub type Place = (usize, Option<usize>);

/// A page, taken apart.
pub struct Page {
    pub text: Rfc,
    /// Where each `id` of the page is, and to which ones a paragraph has links.
    pub ids: BTreeMap<String, Place>,
    pub links: BTreeMap<Place, BTreeSet<String>>,
    pub roles: BTreeMap<Place, Role>,
    /// The words that stand apart.
    pub apart: Vec<(Apart, String)>,
    /// The drawings, each with the name of its section and that of its file. They are no text.
    pub drawings: Vec<(String, String)>,
    /// The words of the page in their order, without spaces. What is written here of them is held to it.
    letters: String,
    /// The `id`s of the elements that have begun since the last paragraph.
    open: Vec<String>,
    /// What the elements around the next paragraph say of it.
    around: Vec<Role>,
}

impl Page {
    /// A text that has nothing but its sections: no links, and no elements that say what a paragraph is.
    pub fn of(text: Rfc) -> Page {
        let mut roles = BTreeMap::new();
        for (own, section) in text.sections.iter().enumerate() {
            for (i, paragraph) in section.paragraphs.iter().enumerate() {
                if paragraph.form == Some(Form::Prose) && is_caption(&paragraph.text()) {
                    roles.insert((own, Some(i)), Role::Title);
                }
            }
        }
        Page {
            text,
            ids: BTreeMap::new(),
            links: BTreeMap::new(),
            roles,
            apart: Vec::new(),
            drawings: Vec::new(),
            letters: String::new(),
            open: Vec::new(),
            around: Vec::new(),
        }
    }

    /// The page that this element is.
    pub fn read(page: &Element) -> Result<Page> {
        let body = page.all("body");
        ensure!(body.len() == 1, "a page has one body, and this one {}", body.len());
        let text = Rfc { sections: Vec::new(), missing: Vec::new(), renamed: Vec::new(), front: Vec::new() };
        let mut own = Page::of(text);
        own.blocks(body[0], "")?;
        let sections = &mut own.text.sections;
        for i in 1..sections.len() {
            let pair = sections[i].number.as_ref().zip(sections[i - 1].number.as_ref());
            sections[i - 1].has_sections = pair.is_some_and(|(own, before)| own.is_below(before));
        }
        let (all, read) = (letters(&words(body[0])), &own.letters);
        if let Some(at) = all.char_indices().zip(read.chars()).position(|((_, a), b)| a != b) {
            let shown = |text: &str| text.chars().skip(at.saturating_sub(20)).take(60).collect::<String>();
            bail!("the page has `{}`, and what is read of it `{}`", shown(&all), shown(read));
        }
        ensure!(
            all.len() == read.len(),
            "{} letters of the page are read, and not {}",
            read.len(),
            all.len()
        );
        Ok(own)
    }

    /// What is inside of an element, for the section that is open. `mark` is what its first line begins with.
    fn blocks(&mut self, element: &Element, mark: &str) -> Result<()> {
        let mut line: Vec<&Node> = Vec::new();
        let mut mark = mark.to_string();
        for node in &element.children {
            match node {
                Node::Element(own) if !INLINE.contains(&own.name.as_str()) => {
                    self.line(element, &mut line, &mut mark)?;
                    self.block(own, &mut mark)?;
                }
                Node::Other(_) => {}
                node => line.push(node),
            }
        }
        self.line(element, &mut line, &mut mark)
    }

    /// Ends a line of words of an element. A paragraph that is all code, `<p><code>gamma = 1/display_exponent</code></p>`, is a formula and no
    /// sentence.
    fn line(&mut self, of: &Element, nodes: &mut Vec<&Node>, mark: &mut String) -> Result<()> {
        let text = inline(nodes.iter().copied())?;
        let is_code = |node: &&Node| match node {
            Node::Element(own) => ["code", "br"].contains(&own.name.as_str()),
            Node::Text(text) => text.trim().is_empty(),
            _ => true,
        };
        let form = if of.name == "p" && nodes.iter().all(is_code) { Form::Code } else { Form::Prose };
        let links = nodes.drain(..).filter_map(Node::element).flat_map(|own| self.look(own)).collect();
        if !text.is_empty() {
            let text = self.keep(&text);
            self.push(&format!("{}{text}", std::mem::take(mark)), form, links);
        }
        Ok(())
    }

    /// Notes the `id`s of an element and of all that is in it, and gives the ones that its links name.
    fn look(&mut self, own: &Element) -> BTreeSet<String> {
        if !own.attribute("id").is_empty() {
            self.open.push(own.attribute("id").to_string());
        }
        let link = own.attribute("href").strip_prefix('#').map(str::to_string);
        own.elements().flat_map(|inside| self.look(inside)).chain(link).collect()
    }

    /// The `id`s that have begun are those of this place.
    fn begin(&mut self, place: Place) {
        self.ids.extend(self.open.drain(..).map(|id| (id, place)));
    }

    /// Notes the letters of what is read, and gives it with the signs for its marks.
    fn keep(&mut self, text: &str) -> String {
        let is_mark = |c: char| MARKS.iter().any(|(mark, _)| *mark == c);
        self.letters += &letters(&text.replace(is_mark, ""));
        MARKS.iter().fold(text.to_string(), |text, (mark, sign)| text.replace(*mark, sign))
    }

    fn push(&mut self, text: &str, form: Form, links: BTreeSet<String>) {
        let paragraph = Paragraph { lines: text.lines().map(str::to_string).collect(), form: Some(form) };
        let own = self.text.sections.len();
        let Some(section) = self.text.sections.last_mut() else {
            self.text.front.push(paragraph);
            return;
        };
        section.paragraphs.push(paragraph);
        let place = (own - 1, Some(section.paragraphs.len() - 1));
        self.begin(place);
        self.links.insert(place, links);
        self.roles.extend(self.around.last().map(|role| (place, *role)));
    }

    fn put_apart(&mut self, what: Apart, text: String) {
        self.letters += &letters(&text);
        self.apart.push((what, text));
    }

    fn block(&mut self, own: &Element, mark: &mut String) -> Result<()> {
        if !own.attribute("id").is_empty() {
            self.open.push(own.attribute("id").to_string());
        }
        let is_apart = [("dfn-panel", Apart::Places), ("head", Apart::Head), ("marker", Apart::Label)];
        if let Some((_, what)) = is_apart.iter().find(|(class, _)| own.has_class(class)) {
            self.put_apart(*what, words(own));
            return Ok(());
        }
        match own.name.as_str() {
            "nav" => self.put_apart(Apart::Contents, words(own)),
            "script" | "style" | "hr" => {}
            "h1" | "h2" | "h3" | "h4" | "h5" | "h6" => self.title(own)?,
            "ul" | "ol" => self.list(own)?,
            "table" => self.table(own)?,
            "pre" => {
                let mut text = String::new();
                raw(own, &mut text)?;
                let text = self.keep(&text);
                let links: BTreeSet<String> = own.elements().flat_map(|inside| self.look(inside)).collect();
                // Lines that are empty divide code into paragraphs, as in an RFC.
                let lines: Vec<&str> = text.lines().map(str::trim_end).collect();
                for part in lines.split(|line| line.is_empty()).filter(|part| !part.is_empty()) {
                    self.push(&part.join("\n"), Form::Code, links.clone());
                }
            }
            "object" => {
                let section =
                    self.text.sections.last().map(|section| section.name.clone()).unwrap_or_default();
                self.drawings.push((section, own.attribute("data").to_string()));
                self.blocks(own, "")?;
            }
            name if AROUND.contains(&name) => {
                let role = Role::of(own);
                self.around.extend(role);
                self.blocks(own, &std::mem::take(mark))?;
                if role.is_some() {
                    self.around.pop();
                }
            }
            other => bail!("nobody knows how to read `<{other}>`"),
        }
        Ok(())
    }

    /// The title of a section, which begins with it.
    fn title(&mut self, own: &Element) -> Result<()> {
        let text = inline(own.children.iter())?;
        let Some(number) = own.elements().find(|one| one.has_class("secno")).map(words) else {
            // One that has no number stands in one that has, or before all of them.
            self.put_apart(Apart::Title, text);
            return Ok(());
        };
        let text = self.keep(&text);
        let title =
            text.strip_prefix(&number).with_context(|| format!("`{text}` does not begin with its number"))?;
        let name = number.trim_end_matches('.');
        let number = Number::parse(name).with_context(|| format!("`{name}` is no number of a section"))?;
        self.text.sections.push(Section {
            name: name.to_string(),
            number: Some(number),
            title: title.trim().to_string(),
            line: self.text.sections.len(),
            paragraphs: Vec::new(),
            has_sections: false,
        });
        let _links = self.look(own);
        self.begin((self.text.sections.len() - 1, None));
        Ok(())
    }

    fn list(&mut self, own: &Element) -> Result<()> {
        let start = own.attribute("start");
        let mut number: usize = if start.is_empty() { 1 } else { start.parse()? };
        for node in &own.children {
            match node {
                Node::Element(item) if item.name == "li" => {
                    let mark = if own.name == "ol" { format!("{number}. ") } else { "o ".to_string() };
                    self.blocks(item, &mark)?;
                    number += 1;
                }
                Node::Text(text) if text.trim().is_empty() => {}
                Node::Other(_) => {}
                other => bail!("`{other}` stands in a list and is no item"),
            }
        }
        Ok(())
    }

    fn table(&mut self, own: &Element) -> Result<()> {
        for caption in own.elements().filter(|one| one.name == "caption") {
            let text = inline(caption.children.iter())?;
            let text = self.keep(&text);
            // The table itself has its `id`, too.
            let open = std::mem::take(&mut self.open);
            let links = self.look(caption);
            self.around.push(Role::Title);
            self.push(&text, Form::Prose, links);
            self.around.pop();
            self.open = open;
        }
        let rows = own.all("tr");
        let links = rows.iter().flat_map(|row| self.look(row)).collect();
        let mut table = Table { rows: Vec::new() };
        // For each column, in how many of the next rows a cell of a row above goes on.
        let mut open: Vec<usize> = Vec::new();
        for row in rows {
            let mut cells = Vec::new();
            let mut at = 0;
            let mut is_title = true;
            for node in &row.children {
                let cell = match node {
                    Node::Element(cell) if matches!(cell.name.as_str(), "td" | "th") => cell,
                    Node::Text(text) if text.trim().is_empty() => continue,
                    Node::Other(_) => continue,
                    other => bail!("`{other}` stands in a row and is no cell"),
                };
                while open.get(at).is_some_and(|rows| *rows > 0) {
                    cells.push(Cell { text: GOES_ON.to_string(), columns: 1 });
                    open[at] -= 1;
                    at += 1;
                }
                let text = inline_of_blocks(cell)?;
                let text = self.keep(&text);
                let count = |name: &str| match cell.attribute(name) {
                    "" => Ok(1),
                    count => count.parse::<usize>(),
                };
                let (columns, rows) = (count("colspan")?, count("rowspan")?);
                open.resize(open.len().max(at + columns), 0);
                open[at..at + columns].fill(rows - 1);
                is_title &= cell.name == "th";
                cells.push(Cell { text, columns });
                at += columns;
            }
            table.rows.push(Row { is_title, cells });
        }
        ensure!(open.iter().all(|rows| *rows == 0), "a cell goes on below the last row");
        let drawn = Paragraph::of(table.print());
        ensure!(Table::read(&drawn)? == table, "a table is read in another way than it is drawn");
        self.push(&drawn.text(), Form::Notation, links);
        Ok(())
    }
}

/// The letters and signs of a text, without the spaces between them.
fn letters(text: &str) -> String {
    text.split_whitespace().collect()
}

/// The words of some nodes that are a part of a line, with one space between them.
fn inline<'a>(nodes: impl Iterator<Item = &'a Node>) -> Result<String> {
    let mut out = String::new();
    for node in nodes {
        write(node, &mut out)?;
    }
    Ok(tidy(&out))
}

/// What ends a line until `tidy`.
const BREAK: char = '\u{1}';

/// What stands for the marks of a line until `Page::keep`, and their signs.
const MARKS: [(char, &str); 3] = [(ABOVE, "^{"), (BELOW, "_{"), (END, "}")];
const ABOVE: char = '\u{2}';
const BELOW: char = '\u{3}';
const END: char = '\u{4}';

/// One space between words, none at the ends of lines, and no lines without words.
fn tidy(text: &str) -> String {
    let lines = text.split(BREAK).map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "));
    lines.filter(|line| !line.is_empty()).collect::<Vec<_>>().join("\n")
}

/// The text of a cell, whose paragraphs and items are lines.
fn inline_of_blocks(cell: &Element) -> Result<String> {
    fn add(element: &Element, out: &mut String) -> Result<()> {
        for node in &element.children {
            match node {
                Node::Element(own) if matches!(own.name.as_str(), "p" | "div" | "ul" | "ol" | "li") => {
                    out.push(BREAK);
                    add(own, out)?;
                    out.push(BREAK);
                }
                node => write(node, out)?,
            }
        }
        Ok(())
    }
    let mut out = String::new();
    add(cell, &mut out)?;
    Ok(tidy(&out))
}

fn write(node: &Node, out: &mut String) -> Result<()> {
    match node {
        Node::Text(text) => {
            let is_taken = ["^{", "_{"].iter().any(|sign| text.contains(sign));
            ensure!(
                !is_taken && !text.contains([BREAK, ABOVE, BELOW, END]),
                "`{text}` has a sign that stands for a mark"
            );
            out.push_str(text);
        }
        Node::Other(_) => {}
        Node::Element(own) => {
            let name = own.name.as_str();
            ensure!(INLINE.contains(&name), "`<{name}>` stands in a line");
            let mark = match name {
                "br" => {
                    out.push(BREAK);
                    return Ok(());
                }
                "sup" => Some(ABOVE),
                "sub" => Some(BELOW),
                _ => None,
            };
            out.extend(mark);
            own.children.iter().try_for_each(|node| write(node, out))?;
            out.extend(mark.map(|_| END));
        }
    }
    Ok(())
}

/// The characters of code, as they are.
fn raw(element: &Element, out: &mut String) -> Result<()> {
    for node in &element.children {
        match node {
            Node::Text(text) => out.push_str(text),
            Node::Other(_) => {}
            Node::Element(own) => match own.name.as_str() {
                "br" => out.push('\n'),
                name if INLINE.contains(&name) && !matches!(name, "sup" | "sub") => raw(own, out)?,
                name => bail!("`<{name}>` stands in code"),
            },
        }
    }
    Ok(())
}

/// The words of an element, whatever is in it, with one space between them.
fn words(element: &Element) -> String {
    fn plain(element: &Element, out: &mut String) {
        for node in &element.children {
            match node {
                Node::Text(text) => *out += text,
                Node::Element(own) if !matches!(own.name.as_str(), "script" | "style") => plain(own, out),
                _ => {}
            }
        }
    }
    let mut out = String::new();
    plain(element, &mut out);
    out.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Whether a paragraph is the title of a table or a figure of a Recommendation: `Table B.2 – …`, `Figure 5 – …`. A sentence about one goes on with a word.
fn is_caption(text: &str) -> bool {
    let rest = text.strip_prefix("Table ").or_else(|| text.strip_prefix("Figure "));
    let rest = rest.and_then(|rest| rest.trim_start().split_once([' ', '\u{a0}']));
    rest.is_some_and(|(number, rest)| {
        number.chars().any(|c| c.is_ascii_digit())
            && number.chars().all(|c| c.is_ascii_alphanumeric() || c == '.')
            && rest.trim_start().starts_with(['–', '—'])
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::html;

    const PAGE: &str = "<html><body><div class=\"head\"><h1>A text</h1></div><nav><ol><li>1. Fields</li></ol></nav>\
        <section><div><h2 id=\"a\"><bdi class=\"secno\">1. </bdi>Fields <code>x</code></h2></div>\
        <p>It has\n 2<sup>31</sup>-1 bytes.</p><ul><li>one</li><li><p>two</p><p>more</p></li></ul>\
        <section><h3>Introduction</h3><ol start=\"3\"><li>three</li></ol></section>\
        <table><caption>Table 1</caption><tbody><tr><th>Name</th><th>Size</th></tr><tr><td rowspan=\"2\">a|b</td><td>4<br>bytes</td></tr>\
        <tr><td>5</td></tr></tbody></table><pre>a = 1\n\n  b = 2\n</pre>\
        <section><h3><bdi class=\"secno\">1.1 </bdi>More</h3><figure><object data=\"a.svg\"></object></figure></section>\
        </section><script>f()</script><div class=\"dfn-panel\">Referenced in: 1.</div></body></html>";

    /// spec 066 FR18, spec 003 FR8: every element of a page is a paragraph in a section, or stands apart.
    #[test]
    fn pages_have_sections() {
        let page = Page::read(&html::read(PAGE).unwrap()).unwrap();
        let sections = &page.text.sections;
        assert_eq!((sections.len(), &*sections[0].name, &*sections[0].title), (2, "1", "Fields x"));
        assert!(sections[0].has_sections && !sections[1].has_sections);
        let shown: Vec<(String, Option<Form>)> =
            sections[0].paragraphs.iter().map(|paragraph| (paragraph.text(), paragraph.form)).collect();
        let table = "+---+---+\n| Name | Size |\n+===+===+\n| a\\|b | 4 |\n| | bytes |\n+---+---+\n| ^^ | 5 |\n+---+---+";
        let expected = [
            ("It has 2^{31}-1 bytes.", Form::Prose),
            ("o one", Form::Prose),
            ("o two", Form::Prose),
            ("more", Form::Prose),
            ("3. three", Form::Prose),
            ("Table 1", Form::Prose),
            (table, Form::Notation),
            ("a = 1", Form::Code),
            ("  b = 2", Form::Code),
        ];
        assert_eq!(shown, expected.map(|(text, form)| (text.to_string(), Some(form))));
        let apart: Vec<Apart> = page.apart.iter().map(|(what, _)| *what).collect();
        assert_eq!(apart, [Apart::Head, Apart::Contents, Apart::Title, Apart::Places]);
        assert_eq!(page.drawings, [("1.1".to_string(), "a.svg".to_string())]);
    }

    /// spec 004 FR25: every `id` is a section or a paragraph, and a paragraph has the links that are in it.
    #[test]
    fn links_lead_to_places() {
        let page = "<html><body><section id=\"s\"><h2 id=\"h\"><bdi class=\"secno\">1. </bdi>A</h2><p>See <a href=\"#t\">b</a> and \
                    <a href=\"https://c\">c</a>.</p><table id=\"t\"><caption id=\"c\">Table 1</caption><tbody><tr><td><dfn id=\"d\">x</dfn></td><td>\
                    <a href=\"#s\">y</a></td></tr></tbody></table><dl><dt id=\"e\"><dfn id=\"f\">z</dfn></dt><dd>w</dd></dl></section></body></html>";
        let page = Page::read(&html::read(page).unwrap()).unwrap();
        let shown: Vec<(&str, Place)> = page.ids.iter().map(|(id, place)| (id.as_str(), *place)).collect();
        let expected = [
            ("c", Some(1)),
            ("d", Some(2)),
            ("e", Some(3)),
            ("f", Some(3)),
            ("h", None),
            ("s", None),
            ("t", Some(2)),
        ];
        assert_eq!(shown, expected.map(|(id, i)| (id, (0, i))));
        let links = |i: usize| page.links[&(0, Some(i))].iter().map(String::as_str).collect::<Vec<_>>();
        assert_eq!((links(0), links(1), links(2), links(3)), (vec!["t"], vec![], vec!["s"], vec![]));
    }

    /// spec 004 FR25: which paragraphs are notes, examples, titles and terms is what the elements say.
    #[test]
    fn paragraphs_have_roles() {
        let page = "<html><body><section class=\"appendix informative\"><h2><bdi class=\"secno\">A. </bdi>A</h2><p>one</p><div class=\"note\">\
                    <div class=\"note-title marker\"><span>Note</span></div><p>two</p></div><p class=\"example\">three</p><dl><dt>four</dt><dd>five\
                    </dd></dl></section><section><h2><bdi class=\"secno\">B. </bdi>B</h2><table><caption>six</caption><tbody><tr><td>7</td></tr></tbody>\
                    </table><p>eight</p></section></body></html>";
        let page = Page::read(&html::read(page).unwrap()).unwrap();
        let role = |section: usize, i: usize| page.roles.get(&(section, Some(i))).copied();
        let expected = [Role::Informative, Role::Note, Role::Example, Role::Term, Role::Informative];
        assert_eq!([0, 1, 2, 3, 4].map(|i| role(0, i)), expected.map(Some));
        assert_eq!([0, 1, 2].map(|i| role(1, i)), [Some(Role::Title), None, None]);
        assert_eq!(page.apart, [(Apart::Label, "Note".to_string())]);
    }

    /// spec 066 FR18: a paragraph of code alone is a formula, whose lines are kept, and a term that is code is none.
    #[test]
    fn formulas_are_no_sentences() {
        let page = "<html><body><section><h2><bdi class=\"secno\">1. </bdi>A</h2><p>Then <code>a = b</code> is</p><p><code>c = 2<sup>n</sup><br>d = \
                    c</code><br><code>e = d</code></p><dl><dt><code>OP</code></dt><dd>one</dd></dl></section></body></html>";
        let page = Page::read(&html::read(page).unwrap()).unwrap();
        let shown: Vec<_> = page.text.sections[0]
            .paragraphs
            .iter()
            .map(|one| (one.form.unwrap(), one.lines.clone()))
            .collect();
        let code = ["c = 2^{n}", "d = c", "e = d"].map(str::to_string).to_vec();
        let prose = |line: &str| (Form::Prose, vec![line.to_string()]);
        assert_eq!(shown, [prose("Then a = b is"), (Form::Code, code), prose("OP"), prose("one")]);
    }

    /// spec 066 FR18: what nobody knows how to read is refused, and no word is passed over.
    #[test]
    fn other_elements_are_refused() {
        for (from, to) in [
            ("<p>two</p>", "<marquee>two</marquee>"),
            ("<li>one</li>", "one"),
            ("<td>5</td>", "5"),
            ("<caption>Table 1</caption>", "<thead>Table 1</thead>"),
            ("rowspan=\"2\"", "rowspan=\"3\""),
            ("a = 1", "a<sup>1</sup>"),
            ("<bdi class=\"secno\">1.1 </bdi>", "<bdi class=\"secno\">one </bdi>"),
        ] {
            assert!(PAGE.contains(from), "{from}");
            assert!(Page::read(&html::read(&PAGE.replacen(from, to, 1)).unwrap()).is_err(), "{to}");
        }
    }
}
