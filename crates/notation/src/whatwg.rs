//! The published pages of the web standards (spec 020 FR1): Bikeshed's output for DOM, Fetch, Web IDL
//! and URL, Wattsi's for HTML, ReSpec's for Pointer Events.
//!
//! A page is read into a tree. An algorithm is found by the id of the `<dfn>` that names it: the
//! paragraph around it introduces it, and the list after that paragraph holds its steps. Where the
//! definition is in a heading, the list is the first one of its section, and the paragraph in front of it, if
//! there is one, introduces it. Each step
//! becomes one line of prose with the marks of `prose.rs`: `<var>event</var>’s <a>dispatch flag</a>`
//! is `_event_'s dispatch flag`. That change of markup is one fixed function (`Writer`), so comparing
//! lines compares the standard's words.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use anyhow::{Context, Result, bail, ensure};

use crate::prose::{Link, Text};

/// A part of a page.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    Text(String),
    Element(Element),
}

/// An element with its attributes and what is in it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Element {
    pub name: String,
    pub attributes: Vec<(String, String)>,
    pub children: Vec<Node>,
}

impl Element {
    /// The value of an attribute; empty when it is not there.
    pub fn attribute(&self, name: &str) -> &str {
        self.attributes.iter().find(|(n, _)| n == name).map_or("", |(_, v)| v)
    }

    pub fn has_class(&self, class: &str) -> bool {
        self.attribute("class").split_whitespace().any(|c| c == class)
    }
}

/// The attribute of the root of a page with the file that it is from, for a text of several pages.
pub const PAGE: &str = "#file";

/// Elements that have no content and no end tag.
const VOID: &[&str] =
    &["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr"];

/// Elements whose start tag ends an open paragraph.
const ENDS_PARAGRAPH: &[&str] = &[
    "address",
    "article",
    "aside",
    "blockquote",
    "details",
    "div",
    "dl",
    "fieldset",
    "figcaption",
    "figure",
    "footer",
    "form",
    "h1",
    "h2",
    "h3",
    "h4",
    "h5",
    "h6",
    "header",
    "hgroup",
    "hr",
    "main",
    "menu",
    "nav",
    "ol",
    "p",
    "pre",
    "search",
    "section",
    "table",
    "ul",
];

/// The elements a start tag ends when they are open, and the ones that stop looking for them.
fn ends(name: &str) -> (&'static [&'static str], &'static [&'static str]) {
    match name {
        "li" => (&["li"], &["ol", "ul", "menu"]),
        "dt" | "dd" => (&["dt", "dd"], &["dl"]),
        "td" | "th" => (&["td", "th"], &["tr", "table"]),
        "tr" => (&["tr"], &["table"]),
        "tbody" | "thead" | "tfoot" => (&["tbody", "thead", "tfoot"], &["table"]),
        "option" => (&["option"], &["select"]),
        // The end tag of `head` can be left out.
        "body" => (&["head"], &[]),
        _ => (&[], &[]),
    }
}

/// Puts elements into a tree as the HTML standard's parser does for a page without errors.
struct Builder {
    open: Vec<Element>,
}

impl Builder {
    fn add(&mut self, node: Node) {
        self.open.last_mut().expect("the document stays open").children.push(node);
    }

    /// Close the innermost open element.
    fn close(&mut self) {
        let element = self.open.pop().expect("an open element");
        self.add(Node::Element(element));
    }

    /// The place of the innermost open element named `names`, unless one of `stops` is inside it.
    fn find(&self, names: &[&str], stops: &[&str]) -> Option<usize> {
        for (i, element) in self.open.iter().enumerate().skip(1).rev() {
            if names.contains(&element.name.as_str()) {
                return Some(i);
            }
            if stops.contains(&element.name.as_str()) {
                return None;
            }
        }
        None
    }

    fn close_to(&mut self, at: usize) {
        while self.open.len() > at {
            self.close();
        }
    }

    fn start(&mut self, name: &str, attributes: Vec<(String, String)>, closed: bool) {
        if ENDS_PARAGRAPH.contains(&name)
            && let Some(at) = self.find(&["p"], &["table", "td", "th", "button", "li", "div", "dd"])
        {
            self.close_to(at);
        }
        let (names, stops) = ends(name);
        if let Some(at) = self.find(names, stops) {
            self.close_to(at);
        }
        self.open.push(Element { name: name.to_string(), attributes, children: vec![] });
        if closed || VOID.contains(&name) {
            self.close();
        }
    }

    fn end(&mut self, name: &str) {
        // An end tag without its start tag, such as `</p>` after a list, says nothing here.
        if let Some(at) = self.find(&[name], &[]) {
            self.close_to(at);
        }
    }
}

/// The characters that references stand for. Others are left as they are written.
const REFERENCES: &[(&str, &str)] = &[
    ("lt", "<"),
    ("gt", ">"),
    ("amp", "&"),
    ("quot", "\""),
    ("apos", "'"),
    ("nbsp", " "),
    ("minus", "−"),
    ("times", "×"),
    ("rarr", "→"),
    ("laquo", "«"),
    ("raquo", "»"),
    ("hellip", "…"),
    ("ndash", "–"),
    ("mdash", "—"),
    ("lsquo", "‘"),
    ("rsquo", "’"),
    ("ldquo", "“"),
    ("rdquo", "”"),
];

/// A text with its character references replaced.
fn decode(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('&') {
        out.push_str(&rest[..at]);
        rest = &rest[at..];
        let reference = rest[1..].find(';').map(|end| &rest[1..=end]);
        let found = reference.and_then(|name| {
            let code = name.strip_prefix('#')?;
            let number = match code.strip_prefix(['x', 'X']) {
                Some(hex) => u32::from_str_radix(hex, 16).ok()?,
                None => code.parse().ok()?,
            };
            char::from_u32(number).map(String::from)
        });
        let found = found.or_else(|| {
            let row = REFERENCES.iter().find(|(name, _)| Some(*name) == reference)?;
            Some(row.1.to_string())
        });
        match (found, reference) {
            (Some(text), Some(name)) => {
                out.push_str(&text);
                rest = &rest[name.len() + 2..];
            }
            _ => {
                out.push('&');
                rest = &rest[1..];
            }
        }
    }
    out.push_str(rest);
    out
}

/// The attributes in a start tag, after its name.
fn attributes(text: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut rest = text.trim_start();
    while !rest.is_empty() {
        let end = rest.find(|c: char| c == '=' || c.is_whitespace()).unwrap_or(rest.len());
        let name = rest[..end].to_ascii_lowercase();
        rest = rest[end..].trim_start();
        let mut value = "";
        if let Some(after) = rest.strip_prefix('=') {
            let after = after.trim_start();
            let quote = after.chars().next().filter(|c| matches!(c, '"' | '\''));
            let (start, end) = match quote {
                Some(quote) => (1, after[1..].find(quote).map_or(after.len(), |end| end + 1)),
                None => (0, after.find(char::is_whitespace).unwrap_or(after.len())),
            };
            value = &after[start..end];
            rest = after.get(end + start..).unwrap_or("").trim_start();
        }
        if !name.is_empty() {
            out.push((name, decode(value)));
        } else if rest.len() == text.len() {
            break;
        }
    }
    out
}

/// Where a tag ends: the `>` that is not in an attribute's value.
fn tag_end(rest: &str) -> Option<usize> {
    let mut quote = None;
    for (i, c) in rest.char_indices() {
        match (quote, c) {
            (None, '>') => return Some(i),
            (None, '"' | '\'') if rest[..i].trim_end().ends_with('=') => quote = Some(c),
            (Some(open), c) if open == c => quote = None,
            _ => {}
        }
    }
    None
}

/// Read a page.
pub fn page(text: &str) -> Result<Element> {
    let root = Element { name: "#document".to_string(), attributes: vec![], children: vec![] };
    let mut builder = Builder { open: vec![root] };
    let mut rest = text;
    while !rest.is_empty() {
        let at = rest.find('<').unwrap_or(rest.len());
        if at > 0 {
            builder.add(Node::Text(decode(&rest[..at])));
            rest = &rest[at..];
            continue;
        }
        if let Some(comment) = rest.strip_prefix("<!--") {
            let end = comment.find("-->").context("a comment without end")?;
            rest = &comment[end + 3..];
            continue;
        }
        let end =
            tag_end(rest).with_context(|| format!("a tag without end: {}", &rest[..40.min(rest.len())]))?;
        let tag = &rest[1..end];
        rest = &rest[end + 1..];
        if tag.starts_with(['!', '?']) {
            continue;
        }
        if let Some(name) = tag.strip_prefix('/') {
            builder.end(&name.trim().to_ascii_lowercase());
            continue;
        }
        let closed = tag.ends_with('/') && !tag.contains("=\"") && !tag.contains('=');
        let tag = tag.strip_suffix('/').filter(|_| closed).unwrap_or(tag);
        let end = tag.find(char::is_whitespace).unwrap_or(tag.len());
        let name = tag[..end].to_ascii_lowercase();
        builder.start(&name, attributes(&tag[end..]), closed);
        if matches!(name.as_str(), "script" | "style") {
            let end = rest.find(&format!("</{name}")).context("a script without end")?;
            builder.add(Node::Text(rest[..end].to_string()));
            rest = &rest[end..];
        }
    }
    builder.close_to(1);
    Ok(builder.open.pop().expect("the document"))
}

/// One step: its line of prose, and the steps under it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub text: Text,
    pub body: Vec<Step>,
}

/// An algorithm as the standard writes it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Algorithm {
    /// The paragraph that introduces it.
    pub intro: Text,
    /// The steps of the list after it. A note can divide the list in two.
    pub steps: Vec<Step>,
    /// What the block of the algorithm says after its list.
    pub after: Vec<Text>,
}

/// Turns markup into prose.
#[derive(Default)]
struct Writer {
    out: String,
    /// Where the links lead, in the order in which they start.
    targets: Vec<String>,
}

/// Stand around the text of a `<code>` until the quotation marks around it are seen.
const CODE: [char; 2] = ['\u{1}', '\u{2}'];

/// Stand around the text of a link, and around a definition, whose target has `DEFINES` in front.
const LINK: [char; 2] = ['\u{3}', '\u{4}'];

/// In front of an id, where the text is the definition with this id and not a link to it.
pub const DEFINES: &str = "=";

/// A text with single spaces. One in front of a link's words is in front of the link, and one after them is after it.
fn single_spaces(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    // Whether there was a space since the last word, and whether the text has one there already.
    let (mut space, mut written) = (false, true);
    for c in text.chars() {
        if c.is_whitespace() {
            space = true;
            continue;
        }
        if space && !written && c != LINK[1] {
            out.push(' ');
            written = true;
        }
        out.push(c);
        if !LINK.contains(&c) {
            (space, written) = (false, false);
        }
    }
    out
}

/// A text with something replaced, wherever links start or end in it: those that start there start before what takes its place, and
/// those that end there end after it.
fn replaced(text: &str, from: &str, to: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(first) = rest.chars().next() {
        let mut inside = (String::new(), String::new());
        let mut wanted = from.chars().peekable();
        let mut end = 0;
        for c in rest.chars() {
            if wanted.peek().is_none() {
                break;
            }
            if c == LINK[0] && end > 0 {
                inside.0.push(c);
            } else if c == LINK[1] && end > 0 {
                inside.1.push(c);
            } else if Some(&c) == wanted.peek() {
                wanted.next();
            } else {
                break;
            }
            end += c.len_utf8();
        }
        if wanted.peek().is_none() {
            out.push_str(&inside.0);
            out.push_str(to);
            out.push_str(&inside.1);
            rest = &rest[end..];
        } else {
            out.push(first);
            rest = &rest[first.len_utf8()..];
        }
    }
    out
}

/// A text without the marks of code around what has marks of its own: `<code>[[slot]]</code>` and `<code>"value"</code>`.
fn without_code_marks(text: &str) -> String {
    let [open, close] = CODE;
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = rest.find(open) {
        let Some(end) = rest[start..].find(close).map(|end| start + end) else { break };
        let inside = &rest[start + open.len_utf8()..end];
        let plain: String = inside.chars().filter(|c| !LINK.contains(c)).collect();
        let name = plain.strip_prefix("[[").and_then(|rest| rest.strip_suffix("]]"));
        let is_slot = name.is_some_and(|name| !name.is_empty() && !name.contains(['[', ']', ' ', '.']));
        let value = plain.strip_prefix('"').and_then(|rest| rest.strip_suffix('"'));
        let is_value = value.is_some_and(|value| !value.contains('"'));
        out.push_str(&rest[..start]);
        if is_slot || is_value {
            out.push_str(inside);
        } else {
            out.push_str(&rest[start..end + close.len_utf8()]);
        }
        rest = &rest[end + close.len_utf8()..];
    }
    out.push_str(rest);
    out
}

/// The alias of a `<var>`, whose text can have several words: `legacyTargetOverrideFlag`.
pub fn alias(text: &str) -> String {
    let mut out = String::new();
    // `top-level browsing contexts`, `pending_list`: a name in the notation has letters and digits.
    for (i, word) in text
        .split(|c: char| c.is_whitespace() || matches!(c, '-' | '_'))
        .filter(|w| !w.is_empty())
        .enumerate()
    {
        let mut chars = word.chars();
        match chars.next() {
            Some(first) if i > 0 => out.extend(first.to_uppercase().chain(chars)),
            _ => out.push_str(word),
        }
    }
    // `2dTransform`: a name does not start with a digit.
    if out.starts_with(|c: char| c.is_ascii_digit()) {
        out.insert_str(0, "the");
    }
    // The notation keeps these words for itself.
    if matches!(out.as_str(), "is" | "this" | "not" | "if" | "new" | "null" | "true" | "false" | "undefined")
    {
        out.push_str("Value");
    }
    out
}

/// Whether an element holds nothing that belongs to the step around it: notes, examples and
/// references to the list of standards.
fn aside(element: &Element) -> bool {
    let class = ["note", "example", "warning", "domintro", "XXX", "issue", "mdn-anno"];
    let href = element.attribute("href");
    class.iter().any(|c| element.has_class(c))
        || href.starts_with("#biblio-")
        || href.starts_with("#refs")
        || (element.name == "a" && element.has_class("self-link"))
}

impl Writer {
    fn nodes(&mut self, nodes: &[Node]) {
        for node in nodes {
            self.node(node);
        }
    }

    fn node(&mut self, node: &Node) {
        let element = match node {
            Node::Text(text) => return self.out.push_str(text),
            Node::Element(element) => element,
        };
        if aside(element) {
            return;
        }
        match element.name.as_str() {
            "var" => {
                let mut inner = Writer::default();
                inner.nodes(&element.children);
                self.out.push_str(&format!("_{}_", alias(&inner.finish())));
            }
            "a" if !element.attribute("href").is_empty() => {
                self.link(element.attribute("href").to_string(), &element.children);
            }
            "dfn" => {
                // The id can be on the element around the words, or on one in them.
                let id = own_ids(element).into_iter().chain(ids_in(element)).next().unwrap_or_default();
                self.link(format!("{DEFINES}{id}"), &element.children);
            }
            "code" if !self.out.trim_end_matches(LINK).ends_with(CODE[0]) => {
                self.out.push(CODE[0]);
                self.nodes(&element.children);
                self.out.push(CODE[1]);
            }
            name @ ("sub" | "sup") => {
                self.out.push_str(&format!("<{name}>"));
                self.nodes(&element.children);
                self.out.push_str(&format!("</{name}>"));
            }
            "br" => self.out.push(' '),
            _ => self.nodes(&element.children),
        }
    }

    fn link(&mut self, target: String, nodes: &[Node]) {
        let start = self.out.len();
        self.targets.push(target);
        self.out.push(LINK[0]);
        self.nodes(nodes);
        // A link around nothing, such as an anchor, is none.
        if self.out[start..].trim_matches(|c: char| c.is_whitespace() || c == LINK[0]).is_empty() {
            self.targets.pop();
            self.out.remove(start);
            return;
        }
        self.out.push(LINK[1]);
    }

    /// The prose: single spaces, straight apostrophes, String values and code in their marks.
    fn finish(self) -> Text {
        let text = single_spaces(&self.out).replace(['’', '‘'], "'");
        let [open, close] = CODE;
        let text = without_code_marks(&text);
        let text = replaced(&replaced(&text, &format!("\"{open}"), "\""), &format!("{close}\""), "\"");
        // One page has the marks of code as they were in its source.
        let text = replaced(&replaced(&text, "\"`", "\""), "`\"", "\"");
        let mut out = String::new();
        let mut quoted = false;
        let mut chars = text.chars().peekable();
        while let Some(c) = chars.next() {
            // `U+0022 (")`: the character itself, and no quotation starts.
            if c == '"' && out.ends_with('(') && chars.peek() == Some(&')') {
                out.push(c);
                continue;
            }
            match c {
                '"' if quoted => out.push_str("\"*"),
                '"' => out.push_str("*\""),
                _ if c == open || c == close => out.push('`'),
                _ => out.push(c),
            }
            quoted ^= c == '"';
        }
        // Web IDL writes the names of intrinsics as code: `%Promise%`, [[`%Function.prototype%`]].
        let marks = [("[[`%", "[[%"), ("%`]]", "%]]"), ("`%", "%"), ("%`", "%")];
        // What a removed reference leaves in front of a full stop.
        let spaces = [(" .", "."), (" ,", ","), (" :", ":")];
        for (from, to) in marks.into_iter().chain(spaces) {
            out = replaced(&out, from, to);
        }
        // The links by their places, without the marks for them.
        let mut words = String::new();
        let mut links: Vec<Link> = Vec::new();
        let mut open = Vec::new();
        let mut targets = self.targets.into_iter();
        for c in out.chars() {
            if c == LINK[0] {
                open.push(links.len());
                let target = targets.next().unwrap_or_default();
                links.push(Link { start: words.len(), end: words.len(), target });
            } else if c == LINK[1] {
                if let Some(link) = open.pop() {
                    links[link].end = words.len();
                }
            } else {
                words.push(c);
            }
        }
        links.retain(|link| link.end > link.start);
        Text::new(words, links).trimmed()
    }
}

fn prose(nodes: &[Node]) -> Text {
    let mut writer = Writer::default();
    writer.nodes(nodes);
    writer.finish()
}

/// Whether an element's content is on a line of its own.
fn is_block(element: &Element) -> bool {
    ENDS_PARAGRAPH.contains(&element.name.as_str()) || matches!(element.name.as_str(), "li" | "dt" | "dd")
}

/// What a step does for each thing it names can stand on the same line: `For each x of xs: do y.` The
/// head, and the step after the colon with a capital first letter.
fn split_inline(text: &Text) -> Option<(Text, Text)> {
    // `If c, then for each x of xs:` with the loop's steps under it.
    if (text.starts_with("If ") || text.starts_with("Otherwise, if "))
        && let Some(at) = text.find(", then for each ")
    {
        let rest = text.slice(at + ", then ".len(), text.len());
        return Some((Text::of(&[&text.slice(0, at), &":"]), rest.capital()));
    }
    // `For each _key_ → _value_ of _map_, _s_.`
    if text.starts_with("For each ")
        && let Some(at) = text
            .find(", ")
            .filter(|at| text[..*at].contains(" → ") && !text[..*at].contains(':') && !text.ends_with(':'))
    {
        return Some((
            Text::of(&[&text.slice(0, at), &":"]),
            text.slice(at + ", ".len(), text.len()).capital(),
        ));
    }
    if !["For each ", "While "].iter().any(|start| text.starts_with(start)) {
        return None;
    }
    let mut depth = 0;
    for (i, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ':' if depth == 0 && text[i + 1..].starts_with(' ') => {
                return Some((text.slice(0, i + 1), text.slice(i + 1, text.len()).trimmed().capital()));
            }
            _ => {}
        }
    }
    None
}

/// The steps of the list at `place`, and the place after them. When there are only notes between it and another list, that one
/// goes on with it.
fn steps_of(nodes: &[Node], place: usize) -> (Vec<Step>, usize) {
    let (mut out, mut next) = (Vec::new(), place);
    for (i, node) in nodes.iter().enumerate().skip(place) {
        match node {
            Node::Text(text) if text.trim().is_empty() => {}
            Node::Element(element) if element.name == "ol" && !aside(element) => {
                out.extend(steps(element));
                next = i + 1;
            }
            Node::Element(element) if aside(element) => {}
            _ => break,
        }
    }
    (out, next)
}

/// The id of an element, if it has one.
fn own_ids(element: &Element) -> Vec<String> {
    let id = element.attribute("id");
    if id.is_empty() { vec![] } else { vec![id.to_string()] }
}

/// The ids in an element: those of definitions first.
fn ids_in(element: &Element) -> Vec<String> {
    fn go(element: &Element, definitions: &mut Vec<String>, others: &mut Vec<String>) {
        match element.name == "dfn" {
            true => definitions.extend(own_ids(element)),
            false => others.extend(own_ids(element)),
        }
        for node in &element.children {
            if let Node::Element(child) = node {
                go(child, definitions, others);
            }
        }
    }
    let (mut definitions, mut others) = (vec![], vec![]);
    go(element, &mut definitions, &mut others);
    definitions.extend(others);
    definitions
}

/// The paragraphs among some nodes, without notes.
fn texts(nodes: &[Node]) -> Vec<Text> {
    item_steps(nodes).into_iter().map(|step| step.text).filter(|text| !text.is_empty()).collect()
}

/// The steps of a list. The items of a `<ul>` under a step are part of its line, each after a `•`.
fn steps(list: &Element) -> Vec<Step> {
    let mut out = Vec::new();
    for node in &list.children {
        let Node::Element(item) = node else { continue };
        if item.name == "li" && !aside(item) {
            out.extend(item_steps(&item.children));
        }
    }
    out
}

/// The step of an element's content; with what follows a list of steps, more than one.
fn step(nodes: &[Node]) -> Step {
    let mut found = item_steps(nodes).into_iter();
    let mut first = found.next().unwrap_or(Step { text: Text::default(), body: vec![] });
    for more in found {
        first.text = Text::of(&[&first.text, &" ", &more.text]).trimmed();
        first.body.extend(more.body);
    }
    first
}

/// The steps of one item of a list. What an item says after a list of its own is a step of its own:
/// `Run these steps while catching any exceptions: … If any of these steps threw an exception: …`
fn item_steps(nodes: &[Node]) -> Vec<Step> {
    let mut out = Vec::new();
    let mut lines: Vec<Text> = Vec::new();
    let mut inline: Vec<Node> = Vec::new();
    let mut body = Vec::new();
    // What follows a step that says a value case by case: `Let _x_ be determined as follows:`
    let mut after = Vec::new();
    let finish = |lines: &mut Vec<Text>, body: &mut Vec<Step>, after: &mut Vec<Step>, out: &mut Vec<Step>| {
        let mut line = one_line(&Text::join(&std::mem::take(lines), " "));
        let body = std::mem::take(body);
        // The steps under a line belong to the last thing it opens: `If c, then for each x of xs:`
        let mut last = &mut line;
        while last.body.last().is_some_and(|step| step.text.ends_with(':')) {
            last = last.body.last_mut().expect("just seen");
        }
        last.body.extend(body);
        if !line.text.is_empty() || !line.body.is_empty() {
            // `Let steps be the following: … And then, if …:` goes on with those steps.
            match out.last_mut() {
                Some(before) if line.text.starts_with("And then") => before.body.push(line),
                _ => out.push(line),
            }
        }
        out.append(after);
    };
    let flush = |inline: &mut Vec<Node>, lines: &mut Vec<Text>| {
        let text = prose(&std::mem::take(inline));
        if !text.is_empty() {
            lines.push(text);
        }
    };
    let mut open: Vec<&Node> = nodes.iter().rev().collect();
    while let Some(node) = open.pop() {
        let element = match node {
            Node::Element(element) if is_block(element) => element,
            _ => {
                inline.push(node.clone());
                continue;
            }
        };
        flush(&mut inline, &mut lines);
        if aside(element) {
            continue;
        }
        if !body.is_empty() && !matches!(element.name.as_str(), "ol" | "dl") {
            finish(&mut lines, &mut body, &mut after, &mut out);
        }
        match element.name.as_str() {
            "p" => {
                let text = prose(&element.children);
                if !text.is_empty() {
                    lines.push(text);
                }
            }
            "ol" => body.extend(steps(element)),
            "ul" => lines.extend(points(element)),
            // “Let _entry_ be a new session history entry, with” its items.
            "dl" if element.has_class("props") => lines.push(props(element)),
            // “Let _settingsObject_ be a new environment settings object whose algorithms are defined as follows:”
            "dl" if lines
                .first()
                .is_some_and(|line| line.ends_with(" whose algorithms are defined as follows:")) =>
            {
                let algorithm = |case: Step| Step { text: Text::of(&[&case.text, &":"]), body: case.body };
                after.extend(cases(element).into_iter().map(algorithm));
            }
            "dl" => {
                let intro = Text::join(&lines, " ");
                let cases = cases(element);
                let made = intro
                    .strip_prefix("Let _")
                    .and_then(|rest| rest.split_once('_'))
                    .map(|(name, _)| format!("_{name}_"));
                if gives_items(&intro) {
                    match (items_on_a_line(&cases), made) {
                        (Some(items), _) => lines.push(items),
                        (None, Some(name)) => after.extend(algorithms_of(&name, cases)),
                        (None, None) => body.extend(cases),
                    }
                } else if made.is_some() && !FIRST_TRUE.iter().any(|words| intro.contains(words)) {
                    after.extend(one_of(&Text::default(), cases));
                } else {
                    body.extend(branches(&intro, cases));
                }
            }
            // An example or a table is for the reader; a `<div>` can hold anything.
            "div" => open.extend(element.children.iter().rev()),
            // A table's rows, each cell after a `|`: what it says is part of the step.
            "table" => lines.extend(rows(element)),
            name => lines.push(format!("<{name}>").into()),
        }
    }
    flush(&mut inline, &mut lines);
    finish(&mut lines, &mut body, &mut after, &mut out);
    out
}

/// The items that a new struct gets, `<dl class=props>`, on one line: `{ URL → _url_ ⁏ step → 0 }`. What an item is can have
/// commas of its own.
fn props(list: &Element) -> Text {
    let mut items: Vec<Text> = Vec::new();
    for node in &list.children {
        let Node::Element(part) = node else { continue };
        match part.name.as_str() {
            "dt" => items.push(Text::of(&[&prose(&part.children), &" →"])),
            "dd" => {
                let value = step(&part.children).text;
                match items.last_mut() {
                    Some(item) => *item = Text::of(&[&*item, &" ", &value]),
                    None => items.push(value),
                }
            }
            _ => {}
        }
    }
    Text::of(&[&"{ ", &Text::join(&items, " ⁏ "), &" }"])
}

/// The points of a list without an order: `• a`.
fn points(list: &Element) -> Vec<Text> {
    steps(list).into_iter().map(|item| Text::of(&[&"• ", &item.text])).collect()
}

/// A step from its line, which can hold steps of its own: `For each x of xs: do y.`
pub fn one_line(text: &Text) -> Step {
    let text = &plain_end(text);
    match split_inline(text) {
        Some((head, rest)) => Step { text: head, body: vec![one_line(&rest)] },
        None => Step { text: text.clone(), body: vec![] },
    }
}

/// A line as the WHATWG's texts end one. Others leave the full stop out, write two colons, and say that steps follow where a colon does:
/// “If _x_ is null, then run the following substeps:” is “If _x_ is null, then:”.
fn plain_end(text: &Text) -> Text {
    let mut text = text.clone().trimmed();
    while text.ends_with("::") || text.ends_with(".:") || text.ends_with(",:") {
        let end = text.len() - 2;
        text = Text::of(&[&text.slice(0, end), &":"]);
    }
    if let Some(head) = text.strip_suffix(':')
        && let Some(end) = where_steps_follow(head)
    {
        // “Otherwise, run these steps:”, and “If _x_, then run these steps:”.
        let head = text.slice(0, end);
        let head = head.strip_suffix(',').map_or(head.clone(), |rest| head.slice(0, rest.len()));
        return Text::of(&[&head, &":"]);
    }
    let closes = |c: char| matches!(c, '.' | ':' | ';' | ',' | '!' | '?' | '|');
    // A step that says something, and not a value, an item or what a list goes on with: “_changedList_”, “`c` is null; or”.
    let first = text.split([' ', ',']).next().unwrap_or("");
    let says = first.len() > 1
        && first.starts_with(|c: char| c.is_ascii_uppercase())
        && first.chars().all(|c| c.is_ascii_alphabetic());
    let goes_on = [" and", " or", " then", ".)", " |"].iter().any(|end| text.ends_with(end))
        || text.ends_with(')') && text.len() < 40;
    if says && !text.ends_with(closes) && !goes_on && !text.contains(" ⁏ ") {
        text = Text::of(&[&text, &"."]);
    }
    text
}

/// Where the words of a line end that says at its end that steps follow: “…, then perform the following sub-steps”.
fn where_steps_follow(head: &str) -> Option<usize> {
    const VERBS: &[&str] = &["run ", "perform ", "execute ", "do ", "follow ", "carry out "];
    const WHICH: &[&str] = &[
        "the following ",
        "these ",
        "this ",
        "following ",
        "the ",
        "the below ",
        "the associated ",
        "the remaining following ",
    ];
    const STEPS: &[&str] = &[
        "steps",
        "step",
        "substeps",
        "sub-steps",
        "sub steps",
        "substep",
        "steps instead",
        "substeps instead",
        "steps below",
        "steps synchronously",
        "actions",
        "action",
        "checks",
        "algorithm",
        "",
    ];
    if !(head.starts_with("If ")
        || head.starts_with("Otherwise")
        || head.starts_with("For each ")
        || head.starts_with("While ")
        || head.starts_with("Else"))
    {
        return None;
    }
    VERBS.iter().find_map(|verb| {
        let at = head.rfind(verb).filter(|at| head[..*at].ends_with([' ', ',']))?;
        let rest = &head[at + verb.len()..];
        let is_it = WHICH.iter().any(|which| {
            rest.strip_prefix(which).is_some_and(|rest| STEPS.contains(&rest))
                || rest == which.trim_end() && *which == "the following "
        });
        let before = head[..at].trim_end();
        let before = before
            .strip_suffix(" then")
            .or_else(|| before.strip_suffix(",then"))
            .unwrap_or(before)
            .trim_end();
        // Only after a comma: “If the user wants to run these steps:” is about them.
        (is_it && before.ends_with(',') || is_it && head[..at].ends_with(" then ")).then_some(before.len())
    })
}

/// The rows of a table: `| animationend | webkitAnimationEnd |`.
fn rows(table: &Element) -> Vec<Text> {
    let mut out = Vec::new();
    for node in &table.children {
        let Node::Element(part) = node else { continue };
        if part.name != "tr" {
            out.extend(rows(part));
            continue;
        }
        let cell = |node: &Node| match node {
            Node::Element(cell) => Some(step(&cell.children).text),
            Node::Text(_) => None,
        };
        let cells: Vec<Text> = part.children.iter().filter_map(cell).collect();
        out.push(Text::of(&[&"| ", &Text::join(&cells, " | "), &" |"]));
    }
    out
}

/// A list of cases (`<dl class=switch>`): a step for each, with what it does under it.
fn cases(list: &Element) -> Vec<Step> {
    let mut out: Vec<Step> = Vec::new();
    for node in &list.children {
        let Node::Element(part) = node else { continue };
        match part.name.as_str() {
            // Several cases in a row share what follows them.
            "dt" => match out.last_mut() {
                Some(case) if case.body.is_empty() => {
                    case.text = Text::of(&[&case.text, &" ↪ ", &prose(&part.children)]);
                }
                _ => out.push(Step { text: Text::of(&[&"↪ ", &prose(&part.children)]), body: vec![] }),
            },
            "dd" => {
                let inside = step(&part.children);
                if let Some(case) = out.last_mut() {
                    if !inside.text.is_empty() {
                        case.body.push(Step { text: inside.text, body: vec![] });
                    }
                    case.body.extend(inside.body);
                }
            }
            _ => {}
        }
    }
    out
}

/// The cases of “…, switching on the interface _node_ implements:” as steps that say what they are
/// about: `If _node_ ↪ `Attr`:`, `Otherwise, if _node_ ↪ `CharacterData`:`, `Otherwise:`.
fn switch(intro: &Text, cases: Vec<Step>) -> Vec<Step> {
    let subject =
        intro.split_once("switching on the interface ").and_then(|(_, t)| t.split_once(" implements"));
    if let Some((subject, _)) = subject {
        return one_of(&Text::of(&[&intro.from_slice(subject), &" "]), cases);
    }
    branches(intro, cases)
}

/// The words in front of what a list of cases is about.
const SUBJECTS: &[&str] = &[
    "switch on ",
    "Switch on ",
    "switching on ",
    "Switching on ",
    "depending on ",
    "Depending on ",
    "based on ",
    "Based on ",
    "is determined by ",
    "corresponding to the value of ",
    "corresponding to the state of ",
    "in the following list corresponding to ",
];

/// What says that each case is a condition of its own, and the first that is true counts.
const FIRST_TRUE: &[&str] = &[
    "first matching condition",
    "first matching statement",
    "for which the associated condition is true",
    "for which the condition is true",
];

/// What says that a list has the items of a new thing, each with its value.
fn gives_items(intro: &str) -> bool {
    let starts = ["with the following ", "with its ", "with their ", "has the following "];
    let things = ["properties", "items", "arguments", "attributes", "options", "keys", "members", "entries"];
    starts.iter().any(|start| {
        intro.rmatch_indices(start).next().is_some_and(|(at, _)| {
            let words: Vec<&str> =
                intro[at + start.len()..].split([' ', ':', ',']).filter(|w| !w.is_empty()).collect();
            words.len() <= 7 && words.iter().any(|word| things.contains(word)) && intro.ends_with(':')
        })
    })
}

/// The cases under a step as steps that say what they are about, where they or the step do: `↪ If c` is `If c:`, `Otherwise, if c:`;
/// and under “Switch on _x_:”, `↪ "a"` is `If _x_ is "a":`. A list of other things stays as it is.
fn branches(intro: &Text, cases: Vec<Step>) -> Vec<Step> {
    const CASE: &str = "↪ ";
    let is_otherwise = |text: &str| {
        matches!(text, "↪ Otherwise" | "↪ Anything else" | "↪ Any other value" | "↪ Any other case")
    };
    let conditions = cases.iter().all(|case| case.text.starts_with("↪ If ") || is_otherwise(&case.text));
    // HTML §13.2.5 and §13.2.6: what a state consumes, and the token that an insertion mode is given.
    let given = [
        ("Consume the next input character:", "the current input character"),
        ("must handle the token as follows:", "the token"),
        ("depending on the first character", "the first character"),
    ];
    let given =
        given.iter().find(|(words, _)| intro.contains(words)).map(|(_, subject)| Text::from(*subject));
    let subject = given.or_else(|| {
        SUBJECTS.iter().find_map(|words| {
            let at = intro.find(words)? + words.len();
            let rest = &intro[at..];
            let end = [":", ", ", " and ", ". "]
                .iter()
                .filter_map(|end| rest.find(end))
                .min()
                .unwrap_or(rest.len());
            Some(intro.slice(at, at + end))
        })
    });
    // “Switch on the interface _node_ implements:”
    let interface =
        intro.split_once("on the interface ").and_then(|(_, rest)| rest.split_once(" implements"));
    if let Some((subject, _)) = interface.filter(|_| !conditions) {
        return one_of(&Text::of(&[&intro.from_slice(subject), &" "]), cases);
    }
    // “Run the steps under the first matching condition: ↪ _x_ is a `Window` object”
    if !conditions && FIRST_TRUE.iter().any(|words| intro.contains(words)) {
        return conditions_in_turn(cases);
    }
    if !conditions && subject.is_none() {
        return cases;
    }
    let step = |(i, case): (usize, Step)| {
        let start = if i == 0 { "If " } else { "Otherwise, if " };
        let text = &case.text;
        let whole = |from: usize| text.slice(from, text.len());
        let said = match &subject {
            _ if is_otherwise(text) => return Step { text: "Otherwise:".into(), ..case },
            _ if text.starts_with("↪ If ") => {
                // Several cases in a row: `↪ If a ↪ If b`.
                let mut parts: Vec<Text> = Vec::new();
                let mut rest = whole("↪ If ".len());
                while let Some(at) = rest.find(" ↪ If ") {
                    parts.push(rest.slice(0, at));
                    rest = rest.slice(at + " ↪ If ".len(), rest.len());
                }
                parts.push(rest);
                Text::of(&[&start, &Text::join(&parts, ", or if "), &":"])
            }
            Some(subject) => {
                let mut values: Vec<Text> = Vec::new();
                let mut rest = whole(CASE.len());
                while let Some(at) = rest.find(" ↪ ") {
                    values.push(rest.slice(0, at));
                    rest = rest.slice(at + " ↪ ".len(), rest.len());
                }
                values.push(rest);
                let last = values.pop().unwrap_or_default();
                let values = match values.len() {
                    0 => match last.chars().next() {
                        // “↪ A character token that is …”, “↪ An end tag whose …”
                        Some('A') if last.starts_with("A ") || last.starts_with("An ") => {
                            Text::of(&[&"a", &last.slice(1, last.len())])
                        }
                        _ => last,
                    },
                    1 => Text::of(&[&values[0], &" or ", &last]),
                    _ => Text::of(&[&Text::join(&values, ", "), &", or ", &last]),
                };
                Text::of(&[&start, subject, &" is ", &values, &":"])
            }
            None => text.clone(),
        };
        Step { text: said, ..case }
    };
    cases.into_iter().enumerate().map(step).collect()
}

/// Cases that are conditions of their own: `↪ _x_ is null` is `If _x_ is null:`, then `Otherwise, if …:`.
fn conditions_in_turn(cases: Vec<Step>) -> Vec<Step> {
    let step = |(i, case): (usize, Step)| {
        let start = if i == 0 { "If " } else { "Otherwise, if " };
        let rest = case.text.slice("↪ ".len(), case.text.len());
        let mut parts: Vec<Text> = Vec::new();
        let mut from = 0;
        for (at, _) in rest.match_indices(" ↪ ") {
            parts.push(rest.slice(from, at));
            from = at + " ↪ ".len();
        }
        parts.push(rest.slice(from, rest.len()));
        let text = match &*case.text {
            "↪ Otherwise" => "Otherwise:".into(),
            _ => Text::of(&[&start, &Text::join(&parts, ", or if "), &":"]),
        };
        Step { text, ..case }
    };
    cases.into_iter().enumerate().map(step).collect()
}

/// The items of a new thing on one line, `{ URL → _url_ ⁏ method → `GET` }`, or nothing when one of them has steps.
fn items_on_a_line(cases: &[Step]) -> Option<Text> {
    let item = |case: &Step| {
        let name = case.text.slice("↪ ".len(), case.text.len());
        let is_value = |step: &Step| step.body.is_empty() && !step.text.ends_with(':');
        case.body.iter().all(is_value).then(|| {
            let values: Vec<Text> = case.body.iter().map(|step| step.text.clone()).collect();
            Text::of(&[&name, &" → ", &Text::join(&values, " ")])
        })
    };
    let items = cases.iter().map(item).collect::<Option<Vec<Text>>>()?;
    Some(Text::of(&[&"{ ", &Text::join(&items, " ⁏ "), &" }"]))
}

/// The algorithms that something new has, after the step that makes it: “Let _readRequest_ be a new read request with the following items:
/// ↪ chunk steps, given _chunk_” goes on with `_readRequest_'s chunk steps, given _chunk_, are these steps:`.
fn algorithms_of(name: &str, cases: Vec<Step>) -> Vec<Step> {
    let step = |case: Step| {
        let item = case.text.slice("↪ ".len(), case.text.len());
        let item = item.strip_suffix(':').map_or(item.clone(), |rest| item.slice(0, rest.len()));
        let end = if item.contains(", given ") { ", are these steps:" } else { " are these steps:" };
        Step { text: Text::of(&[&name, &"'s ", &item, &end]), ..case }
    };
    cases.into_iter().map(step).collect()
}

/// Cases as steps after each other: `If ↪ …:`, `Otherwise, if ↪ …:`, `Otherwise:`.
fn one_of(subject: &Text, cases: Vec<Step>) -> Vec<Step> {
    let step = |(i, case): (usize, Step)| {
        let text = match i {
            _ if &*case.text == "↪ Otherwise" => "Otherwise:".into(),
            0 => Text::of(&[&"If ", subject, &case.text, &":"]),
            _ => Text::of(&[&"Otherwise, if ", subject, &case.text, &":"]),
        };
        Step { text, ..case }
    };
    cases.into_iter().enumerate().map(step).collect()
}

/// A definition: the element `<dfn>` with an id.
#[derive(Clone, Debug)]
pub struct Definition {
    pub id: String,
    /// The paragraph that it is in, where it is marked as a link to its own id with `DEFINES` in front.
    pub text: Text,
    /// `data-dfn-type`: `interface`, `dict-member`.
    pub kind: String,
    /// `data-dfn-for`: what it belongs to.
    pub of: String,
    /// How many steps it has.
    pub steps: usize,
    /// Whether its words are code: a member of an interface, an element.
    pub is_code: bool,
    /// Whether it is an item of a list that says what something consists of.
    pub is_item: bool,
    /// Whether it is one of the values that something can have, by the words in front of its list: “which is one of the following:”.
    pub is_value: bool,
    /// Whether it is in a heading: “⟦Data state⟧”.
    pub is_title: bool,
}

/// What stands in front of a list of the values that something can have.
fn lists_values(intro: &str) -> bool {
    let says = [
        "one of the following",
        "potential values",
        "possible values",
        "following values",
        "following states",
        "these values",
        "these states",
        "possible states",
        "one of these",
        "one of:",
        "of the states",
        "takes one of",
        "by switching on",
    ];
    says.iter().any(|words| intro.contains(words))
}

/// A standard's page and where its definitions are.
pub struct Standard {
    root: Element,
    /// The path of each element with an id: the places of its ancestors among their siblings.
    ids: BTreeMap<String, Vec<usize>>,
    listed: OnceLock<Vec<Listed>>,
}

/// Whether an id is one of those that Bikeshed counts for the links of a page: `d4417e3331`, `afe3eb662`.
fn is_of_a_link(id: &str) -> bool {
    let is_hash = id.len() >= 8 && id.chars().all(|c| matches!(c, '0'..='9' | 'a'..='f'));
    is_hash && id.chars().any(|c| c.is_ascii_digit()) && id.chars().any(|c| c.is_ascii_alphabetic())
}

/// A list of steps with what an entry has as its id to be about it.
#[derive(Clone, Debug)]
pub struct Listed {
    /// The id of its definition, or `section/3` when no id names it: the third list under that heading.
    pub id: String,
    /// The id of the heading of the second or third level that it is under.
    pub section: String,
    /// The words of the nearest heading, and its id.
    pub title: String,
    pub heading: String,
    /// The ids of all the headings that it is under, the outer ones first.
    pub under: Vec<String>,
    pub algorithm: Algorithm,
    /// The file that it is in.
    pub page: String,
    /// Why it is none of the text's algorithms, when nothing that is to be done calls it: the text says that its section is
    /// informative, for instance.
    pub aside: Option<&'static str>,
}

/// What a text says outside its lists of steps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OtherKind {
    Paragraph,
    Table,
    /// A property or a descriptor of CSS, or what HTML says of an element: a table with fixed rows.
    Property,
    Idl,
    /// A block of a grammar: CDDL, ABNF.
    Production,
    /// A style sheet, such as that of the user agent (HTML §15.3).
    Css,
    /// Another block of code.
    Code,
}

/// A part of a text outside its lists of steps.
#[derive(Clone, Debug)]
pub struct Other {
    pub kind: OtherKind,
    /// The id of the heading that it is under.
    pub heading: String,
    pub under: Vec<String>,
    pub text: Text,
    /// The ids of the definitions in it.
    pub ids: Vec<String>,
    /// The file that it is in.
    pub page: String,
    /// Why nothing in it is to be done, when the text says so.
    pub aside: Option<&'static str>,
}

/// Whether an element shows how something is used, for the reader.
fn is_example(element: &Element) -> bool {
    [
        "example",
        "illegal",
        "bad",
        "extract",
        "css-example",
        "markup-example",
        "issue",
        "note",
        "wpt-tests-block",
    ]
    .iter()
    .any(|class| element.has_class(class))
}

/// Whether an element is a part of a line. One that holds a block is none.
fn is_inline(element: &Element) -> bool {
    const INLINE: &[&str] = &[
        "a", "abbr", "acronym", "b", "bdi", "bdo", "big", "br", "c-", "cite", "code", "data", "del", "dfn",
        "em", "font", "i", "img", "ins", "kbd", "mark", "math", "object", "q", "rb", "rp", "rt", "ruby", "s",
        "samp", "small", "span", "strike", "strong", "sub", "sup", "svg", "time", "tt", "u", "var", "wbr",
    ];
    let is_part = |node: &Node| matches!(node, Node::Element(child) if !is_inline(child));
    INLINE.contains(&element.name.as_str())
        && (matches!(element.name.as_str(), "svg" | "math" | "object")
            || !element.children.iter().any(is_part))
}

/// The ids of the definitions in an element, without those for the reader only.
fn dfn_ids(element: &Element) -> Vec<String> {
    definitions_in(element, &element.children)
}

/// The ids of the definitions in some parts of an element. One without an id has the element's.
fn definitions_in(element: &Element, nodes: &[Node]) -> Vec<String> {
    let mut out = Vec::new();
    for node in nodes {
        let Node::Element(child) = node else { continue };
        if aside(child) || is_example(child) {
            continue;
        }
        if child.name == "dfn" {
            out.extend(own_ids(child).into_iter().chain(ids_in(child)).chain(own_ids(element)).next());
        } else {
            out.extend(dfn_ids(child));
        }
    }
    out
}

/// Add what stands under the last heading, when it has any words.
fn add_other(kind: OtherKind, text: Text, ids: Vec<String>, found: &Found, out: &mut Vec<Other>) {
    if text.trim_matches(|c: char| !c.is_alphanumeric()).is_empty() {
        return;
    }
    let heading = found.headings.last().map_or_else(|| "start".to_string(), |(_, id, ..)| id.clone());
    let aside = found.headings.iter().find_map(|(.., why)| *why);
    let under = found.headings.iter().map(|(_, id, ..)| id.clone()).collect();
    out.push(Other { kind, heading, under, text, ids, page: found.page.clone(), aside });
}

/// What `lists` found so far.
struct Found {
    out: Vec<Listed>,
    /// The headings that the place is under: the level, the id and the words of each, and why the section says nothing that is to be done.
    headings: Vec<(u8, String, String, Option<&'static str>)>,
    counts: BTreeMap<String, usize>,
    ids: BTreeSet<String>,
    /// The file of the page.
    page: String,
}

impl Found {
    /// The pages after the first are the last children of its root.
    fn turn(&mut self, element: &Element) {
        let page = element.attribute(PAGE);
        if !page.is_empty() {
            self.page = page.to_string();
        }
    }

    /// Go on under a heading, in the element around it.
    fn enter(&mut self, heading: &Element, around: &Element) {
        let level = heading.name.as_bytes()[1] - b'0';
        self.headings.retain(|(known, ..)| *known < level);
        let name = heading.children.iter().filter(|node| !is_number(node)).cloned().collect::<Vec<_>>();
        let title = prose(&name).to_string();
        let id = own_ids(heading).into_iter().chain(own_ids(around)).next();
        let is_informative =
            around.has_class("informative").then_some("the text says that its section is informative");
        // The title of the whole text has everything under it.
        let why = is_about_the_text(&title).or(is_informative).filter(|_| level > 1);
        self.headings.push((level, id.unwrap_or_else(|| title.to_lowercase().replace(' ', "-")), title, why));
    }

    /// The section of the second or third level, and the words of the nearest heading.
    fn section(&self) -> (String, String) {
        let title = self.headings.last().map_or("The start", |(_, _, title, _)| title.as_str());
        let of = self.headings.iter().rfind(|(level, ..)| *level <= 3).or(self.headings.first());
        (of.map_or_else(|| "start".to_string(), |(_, id, ..)| id.clone()), title.to_string())
    }
}

impl Standard {
    #[cfg(test)]
    pub fn parse(text: &str) -> Result<Standard> {
        Ok(Standard::of(page(text)?))
    }

    /// The text that is in a page, or in several under one root.
    pub fn of(root: Element) -> Standard {
        let mut ids = BTreeMap::new();
        let mut open = vec![(&root, Vec::new())];
        while let Some((element, path)) = open.pop() {
            let id = element.attribute("id");
            if !id.is_empty() {
                // An id is on a definition or a heading; a reference to it can carry one of its own.
                ids.entry(id.to_string()).or_insert_with(|| path.clone());
            }
            for (i, child) in element.children.iter().enumerate() {
                if let Node::Element(child) = child {
                    let mut path = path.clone();
                    path.push(i);
                    open.push((child, path));
                }
            }
        }
        Standard { root, ids, listed: OnceLock::new() }
    }

    /// The paragraph around the element with an id, its place in its parent, and the parent. `id+2` is
    /// the second paragraph after it: a definition's id is on its getter, and its setter comes next.
    fn around(&self, name: &str) -> Result<(&Element, usize, &Element)> {
        let (id, more) = match name.split_once('+') {
            Some((id, more)) => (id, more.parse().with_context(|| format!("`{name}`"))?),
            None => (name, 0),
        };
        let path = self.ids.get(id).with_context(|| format!("the standard has no id `{id}`"))?;
        let mut element = &self.root;
        let mut found = None;
        for &place in path {
            let Node::Element(child) = &element.children[place] else { bail!("`{id}` is not an element") };
            if is_block(child) || child.name == "td" {
                found = Some((child, place, element));
            }
            element = child;
        }
        let (mut paragraph, mut place, parent) =
            found.with_context(|| format!("`{id}` is in no paragraph"))?;
        let paragraphs = |e: &Element| e.name == "p" || e.name == "div" && is_algorithm(e);
        for left in (0..more).rev() {
            let next = parent.children.iter().enumerate().skip(place + 1).find_map(|(i, node)| match node {
                Node::Element(element) if paragraphs(element) && !aside(element) => Some((element, i)),
                _ => None,
            });
            match next {
                Some(next) => (paragraph, place) = next,
                // Where each algorithm is in a box of its own, the paragraphs go on in the next boxes.
                None => {
                    return self.after(path, parent, left).with_context(|| format!("no paragraph `{name}`"));
                }
            }
        }
        Ok((paragraph, place, parent))
    }

    /// The first paragraph after a box, or the one that is `more` behind it, with its place and what it is in.
    fn after(&self, path: &[usize], inside: &Element, more: usize) -> Option<(&Element, usize, &Element)> {
        fn paragraphs<'a>(
            element: &'a Element,
            from: usize,
            out: &mut Vec<(&'a Element, usize, &'a Element)>,
        ) {
            for (i, node) in element.children.iter().enumerate().skip(from) {
                let Node::Element(child) = node else { continue };
                match child.name.as_str() {
                    _ if aside(child) => {}
                    "p" => out.push((child, i, element)),
                    "div" | "section" => paragraphs(child, 0, out),
                    _ => {}
                }
            }
        }
        let mut element = &self.root;
        for &place in path {
            let Node::Element(child) = &element.children[place] else { return None };
            if std::ptr::eq(child, inside) {
                let mut found = Vec::new();
                paragraphs(element, place + 1, &mut found);
                return found.get(more).copied();
            }
            element = child;
        }
        None
    }

    /// Every list of steps that is in no other one, in order.
    pub fn lists(&self) -> &[Listed] {
        self.listed.get_or_init(|| {
            let mut found = Found {
                out: Vec::new(),
                headings: Vec::new(),
                counts: BTreeMap::new(),
                ids: BTreeSet::new(),
                page: self.root.attribute(PAGE).to_string(),
            };
            self.lists_in(&self.root, &mut found);
            found.out
        })
    }

    fn lists_in(&self, element: &Element, found: &mut Found) {
        let mut next = 0;
        for (i, node) in element.children.iter().enumerate() {
            let Node::Element(child) = node else { continue };
            found.turn(child);
            // The table of contents and the index are lists too.
            let is_around = child.name == "nav" || child.has_class("toc") || child.has_class("index");
            if i < next || aside(child) || is_around {
                continue;
            }
            if says_that_it_is_informative(child)
                && let Some((.., why)) = found.headings.last_mut()
            {
                *why = Some("the text says that its section is informative");
            }
            if is_heading(child) {
                found.enter(child, element);
            }
            let is_switch = child.name == "dl" && child.has_class("switch");
            if child.name != "ol" && !is_switch {
                self.lists_in(child, found);
                continue;
            }
            let (steps, end) = match is_switch {
                true => (cases(child), i + 1),
                false => steps_of(&element.children, i),
            };
            let steps = if is_switch {
                let intro = element.children[..i].iter().rev().find_map(|node| match node {
                    Node::Element(e) if !aside(e) => Some(prose(&e.children)),
                    _ => None,
                });
                switch(&intro.unwrap_or_default(), steps)
            } else {
                steps
            };
            next = end;
            if steps.is_empty() {
                continue;
            }
            // What introduces it: the paragraphs before it, the nearest first, up to another list.
            let before = element.children[..i].iter().rev().map_while(|node| match node {
                Node::Element(e) if e.name == "ol" && !aside(e) => None,
                node => Some(node),
            });
            let mut names = own_ids(child);
            let mut intro = None;
            for node in before {
                let Node::Element(e) = node else { continue };
                if intro.is_none() && !aside(e) && !is_heading(e) {
                    intro = Some(step(&e.children).text);
                }
                names.extend(ids_in(e));
            }
            names.extend(own_ids(element));
            // Bikeshed gives each link an id: `ref-for-realm①`, `d4417e3331`. It says where the link is, not what the list is about.
            names.retain(|id| !id.starts_with("ref-for-") && !is_of_a_link(id));
            // An id that is on another paragraph can reach it with a number of paragraphs.
            let more =
                names.iter().flat_map(|id| (1..=3).map(move |n| format!("{id}+{n}"))).collect::<Vec<_>>();
            let id = names
                .into_iter()
                .chain(more)
                .find(|id| !found.ids.contains(id) && self.whole(id).is_ok_and(|a| a.steps == steps));
            let (section, title) = found.section();
            let deepest = found.headings.last().map_or_else(|| "start".to_string(), |(_, id, ..)| id.clone());
            // A section is informative with those in it.
            let aside = found.headings.iter().find_map(|(.., why)| *why);
            // One without an id has the place that it has in its section.
            let count = found.counts.entry(deepest.clone()).or_default();
            *count += 1;
            // The first list of a section whose title names an algorithm: “§ 5.4 Strip URL for use in reports”.
            let titled = (*count == 1 && !found.ids.contains(&deepest))
                .then(|| deepest.clone())
                .filter(|id| self.whole(id).is_ok_and(|a| a.steps == steps));
            let id = id.or(titled);
            let numbered = format!("{deepest}/{count}");
            let intro = match &id {
                Some(id) => self.whole(id).map_or_else(|_| Text::default(), |a| a.intro),
                None => intro.filter(|text| !text.is_empty()).unwrap_or_else(|| title.as_str().into()),
            };
            let id = id.unwrap_or(numbered);
            found.ids.insert(id.clone());
            let under = found.headings.iter().map(|(_, id, ..)| id.clone()).collect();
            found.out.push(Listed {
                id,
                section,
                title,
                heading: deepest,
                under,
                algorithm: Algorithm { intro, steps, after: vec![] },
                page: found.page.clone(),
                aside,
            });
        }
    }

    /// What the text says outside its lists of steps, in order: paragraphs, tables, blocks of IDL and of grammars.
    pub fn others(&self) -> Vec<Other> {
        let mut found = Found {
            out: Vec::new(),
            headings: Vec::new(),
            counts: BTreeMap::new(),
            ids: BTreeSet::new(),
            page: self.root.attribute(PAGE).to_string(),
        };
        let mut out = Vec::new();
        self.others_in(&self.root, &mut found, &mut out);
        out
    }

    fn others_in(&self, element: &Element, found: &mut Found, out: &mut Vec<Other>) {
        // The words that are in no block of their own, up to the next one.
        let mut loose: Vec<Node> = Vec::new();
        for node in &element.children {
            let child = match node {
                Node::Element(child) if !is_inline(child) => child,
                node => {
                    loose.push(node.clone());
                    continue;
                }
            };
            let words = std::mem::take(&mut loose);
            add_other(OtherKind::Paragraph, prose(&words), definitions_in(element, &words), found, out);
            found.turn(child);
            let class = |names: &[&str]| names.iter().any(|name| child.has_class(name));
            let is_around = matches!(child.name.as_str(), "nav" | "head" | "script" | "style" | "template")
                || class(&[
                    "toc",
                    "index",
                    "head",
                    "dfn-panel",
                    "dfn-panel-refs",
                    "copyright",
                    "footnotes-sep",
                ]);
            if aside(child) || is_around || is_example(child) {
                continue;
            }
            if says_that_it_is_informative(child)
                && let Some((.., why)) = found.headings.last_mut()
            {
                *why = Some("the text says that its section is informative");
                continue;
            }
            if is_heading(child) {
                found.enter(child, element);
                // “4.8.3 The ⟦`img`⟧ element”
                let ids = dfn_ids(child);
                if !ids.is_empty() {
                    add_other(OtherKind::Paragraph, prose(&child.children), ids, found, out);
                }
                continue;
            }
            let is_list = child.name == "ol" || child.name == "dl" && child.has_class("switch");
            // The lists of steps are units of their own (`lists`).
            if is_list && !(child.name == "ol" && steps(child).is_empty()) {
                continue;
            }
            let has = |names: &[&str]| {
                let inner = child.children.iter().filter_map(|node| match node {
                    Node::Element(inner) if inner.name == "code" => Some(inner),
                    _ => None,
                });
                class(names) || inner.into_iter().any(|inner| names.iter().any(|name| inner.has_class(name)))
            };
            let kind = match child.name.as_str() {
                "table" if class(&["propdef", "descdef", "elementdef", "definition"]) => OtherKind::Property,
                "table" => OtherKind::Table,
                "pre" if has(&["idl"]) => OtherKind::Idl,
                "pre" if has(&["cddl", "grammar", "abnf", "language-abnf", "prod", "railroad", "syntax"]) => {
                    OtherKind::Production
                }
                "pre" if has(&["css", "lang-css", "language-css"]) => OtherKind::Css,
                // Code in another language, or words as they are.
                "pre" => OtherKind::Code,
                _ => {
                    self.others_in(child, found, out);
                    continue;
                }
            };
            let text = match kind {
                OtherKind::Table | OtherKind::Property => Text::join(&rows(child), " "),
                _ => prose(&child.children),
            };
            // What a block of IDL or of a grammar defines is what it consists of.
            let ids =
                if matches!(kind, OtherKind::Table | OtherKind::Property) { dfn_ids(child) } else { vec![] };
            add_other(kind, text, ids, found, out);
        }
        add_other(OtherKind::Paragraph, prose(&loose), definitions_in(element, &loose), found, out);
    }

    /// Every definition of the page, in order.
    pub fn definitions(&self) -> Vec<Definition> {
        let mut out = Vec::new();
        let mut blocks = Vec::new();
        self.definitions_in(&self.root, &mut blocks, false, &mut out);
        out
    }

    fn definitions_in<'a>(
        &'a self,
        element: &'a Element,
        blocks: &mut Vec<(&'a Element, usize, &'a Element)>,
        values: bool,
        out: &mut Vec<Definition>,
    ) {
        // The words of the last paragraph, for the list after it.
        let mut before = String::new();
        for (i, node) in element.children.iter().enumerate() {
            let Node::Element(child) = node else { continue };
            if child.has_class("index") || child.has_class("toc") {
                continue;
            }
            let block = is_block(child) || child.name == "td" || is_heading(child);
            if block {
                blocks.push((child, i, element));
            }
            // The definition of an element is in a heading that has the id: “The ⟦`img`⟧ element”.
            let around = || {
                blocks.last().filter(|(e, ..)| is_heading(e)).map(|(e, ..)| own_ids(e)).unwrap_or_default()
            };
            if child.name == "dfn"
                && let Some(id) = own_ids(child).into_iter().chain(ids_in(child)).chain(around()).next()
                && let Some(&(paragraph, place, parent)) = blocks.last()
            {
                // The sentence is the paragraph's own: what lists under it say is not part of it.
                let own = paragraph.children.iter().filter(|node| match node {
                    Node::Element(e) => !matches!(e.name.as_str(), "ol" | "ul" | "dl" | "table" | "pre"),
                    Node::Text(_) => true,
                });
                // “`href`”, and not “close a `p` element”.
                let is_code_word = |node: &Node| match node {
                    Node::Element(e) => e.name == "code",
                    Node::Text(text) => text.trim().is_empty(),
                };
                let is_code = !child.children.is_empty() && child.children.iter().all(is_code_word)
                    || paragraph.name == "pre"
                    || paragraph.children.iter().any(|node| matches!(node, Node::Element(e) if e.name == "code" && e.children.contains(&Node::Element(child.clone()))));
                let text = prose(&own.cloned().collect::<Vec<_>>());
                let steps = self.algorithm(&id).map_or(0, |a| a.steps.len());
                let is_item = matches!(paragraph.name.as_str(), "li" | "dt")
                    || matches!(paragraph.name.as_str(), "p" | "div")
                        && matches!(parent.name.as_str(), "li" | "dt");
                let _ = place;
                out.push(Definition {
                    id,
                    text,
                    kind: child.attribute("data-dfn-type").to_string(),
                    of: child.attribute("data-dfn-for").to_string(),
                    steps,
                    is_code,
                    is_item: is_item && steps == 0,
                    is_value: is_item && steps == 0 && values,
                    is_title: is_heading(paragraph),
                });
            }
            let is_list = matches!(child.name.as_str(), "ul" | "ol" | "dl");
            if is_block(child) && !is_list {
                before = prose(&child.children).to_string();
            }
            let values = if is_list { lists_values(&before) } else { values };
            self.definitions_in(child, blocks, values, out);
            if block {
                blocks.pop();
            }
        }
    }

    /// The text of the paragraph around a definition, or of a step of an algorithm: `id#2.1`.
    pub fn paragraph(&self, id: &str) -> Result<Text> {
        match id.contains('#') {
            true => Ok(self.algorithm(id)?.intro),
            false => {
                let (paragraph, place, parent) = self.around(id)?;
                let text = step(&paragraph.children).text;
                // “… when all of the following conditions are true:” goes on with the points after it.
                let next = parent.children[place + 1..].iter().find(|node| match node {
                    Node::Element(element) => !aside(element),
                    Node::Text(text) => !text.trim().is_empty(),
                });
                match next {
                    Some(Node::Element(list)) if list.name == "ul" && text.ends_with(':') => {
                        Ok(Text::of(&[&text, &" ", &Text::join(&points(list), " ")]))
                    }
                    _ => Ok(text),
                }
            }
        }
    }

    /// The algorithm a definition names. `id#2.1` is what the first step under its second step says: that
    /// step introduces the ones under it.
    pub fn algorithm(&self, name: &str) -> Result<Algorithm> {
        let (id, path) = name.split_once('#').map_or((name, None), |(id, path)| (id, Some(path)));
        let mut found = self.whole(id)?;
        for digit in path.iter().flat_map(|path| path.split('.')) {
            let place: usize = digit.parse().with_context(|| format!("`{name}`"))?;
            ensure!((1..=found.steps.len()).contains(&place), "no step `{name}`");
            let step = found.steps.swap_remove(place - 1);
            found = Algorithm { intro: step.text, steps: step.body, after: vec![] };
        }
        Ok(found)
    }

    fn whole(&self, id: &str) -> Result<Algorithm> {
        // `section/3`: a list that no id names.
        if !self.ids.contains_key(id)
            && id.rsplit_once('/').is_some_and(|(_, n)| n.parse::<usize>().is_ok())
            && let Some(listed) = self.lists().iter().find(|listed| listed.id == id)
        {
            return Ok(listed.algorithm.clone());
        }
        let (paragraph, place, parent) = self.around(id)?;
        if is_heading(paragraph) {
            return self.of_section(id, paragraph);
        }
        if paragraph.name == "ol" {
            // The list has the id: the paragraph before it introduces it.
            let before = parent.children[..place].iter().rev().find_map(|node| match node {
                Node::Element(element) if element.name == "p" && !aside(element) => Some(element),
                _ => None,
            });
            let before = before.with_context(|| format!("nothing introduces `{id}`"))?;
            let (steps, _) = steps_of(&parent.children, place);
            return Ok(Algorithm { intro: prose(&before.children), steps, after: vec![] });
        }
        if paragraph.name == "div" {
            // The words and the list are both in the block.
            let nodes = &paragraph.children;
            let is_list = |node: &Node| matches!(node, Node::Element(e) if matches!(e.name.as_str(), "ol" | "dl") && !aside(e));
            let Some(place) = nodes.iter().position(is_list) else {
                return Ok(Algorithm { intro: step(nodes).text, steps: vec![], after: vec![] });
            };
            let (steps, next) = match &nodes[place] {
                Node::Element(list) if list.name == "dl" => {
                    (switch(&step(&nodes[..place]).text, cases(list)), place + 1)
                }
                _ => steps_of(nodes, place),
            };
            return Ok(Algorithm { intro: step(&nodes[..place]).text, steps, after: texts(&nodes[next..]) });
        }
        let intro = prose(&paragraph.children);
        let mut found = Vec::new();
        for (i, node) in parent.children.iter().enumerate().skip(place + 1) {
            match node {
                Node::Text(text) => ensure!(text.trim().is_empty(), "text after the introduction of `{id}`"),
                Node::Element(element) if element.name == "ol" => {
                    found = steps_of(&parent.children, i).0;
                    break;
                }
                Node::Element(element) if element.name == "dl" => {
                    found = switch(&intro, cases(element));
                    break;
                }
                Node::Element(element) if aside(element) => {}
                Node::Element(_) => break,
            }
        }
        Ok(Algorithm { intro, steps: found, after: vec![] })
    }
}

impl Standard {
    /// The algorithm that a heading names: the first list of steps after it, up to the next heading or the next section.
    /// The heading can be in a block of its own in front of the rest of its section.
    fn of_section(&self, id: &str, heading: &Element) -> Result<Algorithm> {
        let path = self.ids.get(id).with_context(|| format!("the standard has no id `{id}`"))?;
        let mut element = &self.root;
        let mut after = None;
        for &place in path {
            let Node::Element(child) = &element.children[place] else { bail!("`{id}` is not an element") };
            if is_heading(child) && !is_only_a_heading(element) || is_only_a_heading(child) {
                after = Some(&element.children[place + 1..]);
            }
            element = child;
        }
        let parts = after.with_context(|| format!("nothing follows the heading `{id}`"))?;
        let mut intro = None;
        for (i, node) in parts.iter().enumerate() {
            let Node::Element(element) = node else { continue };
            match element.name.as_str() {
                _ if aside(element) => {}
                "p" => intro = Some(prose(&element.children)),
                "ol" => {
                    // The number of the section is not part of its name.
                    let name = heading.children.iter().filter(|node| !is_number(node)).cloned();
                    let intro = intro.unwrap_or_else(|| prose(&name.collect::<Vec<_>>()));
                    return Ok(Algorithm { intro, steps: steps_of(parts, i).0, after: vec![] });
                }
                "div" if is_algorithm(element) => {
                    // The words and the list are both in the block.
                    let is_list = |node: &Node| matches!(node, Node::Element(list) if list.name == "ol" && !aside(list));
                    if let Some(place) = element.children.iter().position(is_list) {
                        let intro = step(&element.children[..place]).text;
                        let (steps, next) = steps_of(&element.children, place);
                        return Ok(Algorithm { intro, steps, after: texts(&element.children[next..]) });
                    }
                }
                "section" => break,
                _ if is_heading(element) || is_only_a_heading(element) => break,
                _ => {}
            }
        }
        bail!("the section of `{id}` has no steps")
    }
}

/// Whether a paragraph says that its section is informative: “This section is non-normative.”
fn says_that_it_is_informative(element: &Element) -> bool {
    if element.name != "p" {
        return false;
    }
    let text = prose(&element.children);
    let Some((first, _)) = text.split_once('.') else { return false };
    let first = first.trim_matches(['*', '(', ' ']);
    let is_about_it = ["This section", "This subsection", "This sub-section", "This appendix"]
        .iter()
        .any(|start| first.starts_with(start));
    is_about_it
        && first.len() < 80
        && ["non-normative", "not normative", "informative"].iter().any(|end| first.ends_with(end))
}

/// Why a section is about the text itself, by its title: what changed since another version, who helped, and what W3C asks for before it
/// recommends the text.
fn is_about_the_text(title: &str) -> Option<&'static str> {
    let title = title.to_lowercase();
    let is = |titles: &[&str]| titles.contains(&title.trim_end_matches('.'));
    let starts = |titles: &[&str]| titles.iter().any(|start| title.starts_with(start));
    // “Changes to other specifications” and “Changes in collapsed-borders mode” are something else.
    let changes = [
        "changes since",
        "changes from",
        "change log",
        "changelog",
        "change history",
        "recent changes",
        "substantive changes",
        "major changes",
        "minor changes",
        "earlier changes",
        "revision history",
    ];
    if is(&["changes", "history"]) || starts(&changes) {
        Some("its section says what has changed since another version")
    } else if is(&[
        "index",
        "indexes",
        "indices",
        "issue summary",
        "issues index",
        "references",
        "bibliography",
        "terms index",
        "table of contents",
    ]) || starts(&[
        "normative references",
        "informative references",
        "non-normative references",
        "terms defined ",
        "property index",
        "idl index",
        "index of ",
        "list of figures",
    ]) {
        Some("its section is an index or a list of references")
    } else if is(&["abstract", "document conventions", "copyright"]) {
        Some("its section says how the text is to be read")
    } else if starts(&["acknowledgement", "acknowledgment"]) {
        Some("its section says who helped")
    } else if starts(&[
        "cr exit criteria",
        "candidate recommendation exit criteria",
        "exit criteria",
        "status of this document",
    ]) {
        Some("its section says what W3C asks of the text")
    } else {
        None
    }
}

/// Whether an element is the block of one algorithm, as the tools mark it.
fn is_algorithm(element: &Element) -> bool {
    element.has_class("algorithm") || element.attributes.iter().any(|(name, _)| name == "data-algorithm")
}

/// Whether an element is a heading.
fn is_heading(element: &Element) -> bool {
    matches!(element.name.as_str(), "h1" | "h2" | "h3" | "h4" | "h5" | "h6")
}

/// Whether an element holds a heading, a link to it, and nothing else.
fn is_only_a_heading(element: &Element) -> bool {
    let mut parts = element.children.iter().filter_map(|node| match node {
        Node::Element(element) => Some(element),
        Node::Text(_) => None,
    });
    element.name == "div" && parts.next().is_some_and(is_heading) && parts.all(|part| part.name == "a")
}

/// Whether a part of a heading is the number of its section.
fn is_number(node: &Node) -> bool {
    matches!(node, Node::Element(element) if element.has_class("secno"))
}

/// Steps as text, for reading: two spaces deeper for each level.
pub fn show(steps: &[Step], depth: usize, out: &mut String) {
    for step in steps {
        out.push_str(&format!("{}{}\n", "  ".repeat(depth), step.text));
        show(&step.body, depth + 1, out);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 020 FR1: a line ends as the WHATWG's texts end one, however its own text does. A value, an item and what goes on in another
    /// line keep their end, and words about steps that belong to the condition stay.
    #[test]
    fn lines_end_in_one_way() {
        for (line, plain) in [
            ("Return _x_", "Return _x_."),
            ("Return _x_.", "Return _x_."),
            ("If _x_ is null, then run the following steps:", "If _x_ is null:"),
            ("If _x_ is null, run these sub-steps:", "If _x_ is null:"),
            ("Otherwise, perform the following steps:", "Otherwise:"),
            ("Otherwise::", "Otherwise:"),
            ("For each _x_ of _xs_, run the following substeps:", "For each _x_ of _xs_:"),
            ("If the user agent wants to run these steps:", "If the user agent wants to run these steps:"),
            ("Queue a task to run the following steps:", "Queue a task to run the following steps:"),
            ("_changedList_", "_changedList_"),
            ("If any of these are true: • _x_ is null; or", "If any of these are true: • _x_ is null; or"),
            ("Do it. (This asks nobody.)", "Do it. (This asks nobody.)"),
        ] {
            assert_eq!(&*plain_end(&line.into()), plain, "{line}");
        }
    }

    /// spec 020 FR1: a String value is the same with its code marked up, or with the marks as they are written in a source.
    #[test]
    fn a_string_has_no_marks_of_code() {
        for text in ["\"<code>a</code>\"", "\"`a`\"", "\"a\""] {
            let page =
                Standard::parse(&format!("<p>It is <dfn id=a>a</dfn>: {text}.")).expect("the page reads");
            assert_eq!(page.paragraph("a").expect("it is there"), "It is a: *\"a\"*.");
        }
    }

    /// spec 020 FR1: a heading names the steps that follow it, and not those of another heading in the same section. A heading
    /// without steps names none.
    #[test]
    fn a_heading_names_the_steps_after_it() {
        let page = Standard::parse(
            "<section><h2 id=a><span class=secno>1. </span>First</h2><p>Given x:<ol><li>Return 1.</ol>\
             <h3 id=b>Second</h3><div class=algorithm>Given y:<ol><li>Return 2.</ol></div>\
             <h3 id=c>Third</h3><p>It has no steps.<h3 id=d>Fourth</h3><ol><li>Return 4.</ol></section>\
             <section id=e><div class=header-wrapper><h2 id=f>Fifth</h2><a href=#e></a></div><ol><li>Return 5.</ol></section>",
        )
        .expect("the page reads");
        let steps = |id: &str| page.algorithm(id).map(|found| (found.intro, found.steps[0].text.clone()));
        for (id, intro, step) in [
            ("a", "Given x:", "Return 1."),
            ("b", "Given y:", "Return 2."),
            ("d", "Fourth", "Return 4."),
            ("f", "Fifth", "Return 5."),
        ] {
            assert_eq!(steps(id).expect(id), (intro.into(), step.into()));
        }
        assert!(steps("c").is_err());
    }

    /// spec 020 FR1: a page of either tool gives the same steps: end tags can be left out, and notes are
    /// not steps.
    #[test]
    fn steps_of_a_page() {
        let bikeshed = r##"
   <div class="algorithm">
    <p>To <dfn id="invoke">invoke</dfn>, given <var>path item</var>:

</p>
    <ol>
     <li>
      <p>Set <var>event</var>’s <a href="#flag">dispatch flag</a>.

 </p>
      <p class="note" role="note">Not a step.</p>
     <li>
      <p>If <var>phase</var> is "<code>capturing</code>" <a href="#biblio-html" title="HTML">[HTML]</a>, then:

  </p>
      <ol>
       <li>
        <p>Return.
      </p>
      </ol>
     <li>
      <p>For each <var>x</var> of <var>xs</var>: append <var>x</var> to <var>ys</var>.
    </p>
    </ol>
   </div>"##;
        let wattsi = r##"
  <p>To <dfn id=invoke>invoke</dfn>, given <var>path item</var>:</p>

  <ol><li><p>Set <var>event</var>'s <a href=#flag id=a:b>dispatch flag</a>.</p>
   <p class=note>Not a step.</p>
   <li>
    <p>If <var>phase</var> is "<code>capturing</code>" <a href=#refsHTML>[HTML]</a>, then:</p>

    <ol><li><p>Return.</ol>
   <li><p>For each <var>x</var> of <var>xs</var>: append <var>x</var> to <var>ys</var>.</ol>"##;
        let expected = "Set _event_'s dispatch flag.\nIf _phase_ is *\"capturing\"*, then:\n  Return.\n\
                        For each _x_ of _xs_:\n  Append _x_ to _ys_.\n";
        for text in [bikeshed, wattsi] {
            let algorithm = Standard::parse(text).unwrap().algorithm("invoke").unwrap();
            assert_eq!(algorithm.intro, "To invoke, given _pathItem_:");
            let mut shown = String::new();
            show(&algorithm.steps, 0, &mut shown);
            assert_eq!(shown, expected);
        }
    }

    /// spec 020 FR1: a heading can name an algorithm. Its steps are the first list of the section, and its number is
    /// not part of its name.
    #[test]
    fn a_heading_names_an_algorithm() {
        let text = r##"
   <section id="press"><div class="header-wrapper"><h4><bdi class="secno">11.2.12 </bdi><dfn id="dfn-press">handle a press</dfn></h4><a class="self-link" href="#press"></a></div>
    <div class="warning"><p>To be revised.</p></div>
    <ol class="algorithm">
     <li>Let <var>target</var> be the <a href="#hit">hit test</a>
        <div class="note"><p>Not a step.</p></div>
     </li>
     <li>If <var>target</var> is null, then
        <ol><li>Return</li></ol>
     </li>
    </ol>
   </section>
   <section id="none"><h4><dfn id="dfn-none">nothing</dfn></h4><section><ol><li>Another section's</li></ol></section></section>"##;
        let page = Standard::parse(text).unwrap();
        let algorithm = page.algorithm("dfn-press").unwrap();
        assert_eq!(algorithm.intro, "handle a press");
        let mut shown = String::new();
        show(&algorithm.steps, 0, &mut shown);
        assert_eq!(shown, "Let _target_ be the hit test.\nIf _target_ is null, then\n  Return.\n");
        assert!(page.algorithm("dfn-none").is_err());
    }

    /// spec 020 FR1: the items of an unordered list are part of the step above them.
    #[test]
    fn bullets_belong_to_their_step() {
        let text = "<p>To <dfn id=a>a</dfn>:<ol><li><p>If any are true:</p><ul><li><p><var>x</var> is null;</p>\
                    <li>y,</ul><p>then return.</ol>";
        let algorithm = Standard::parse(text).unwrap().algorithm("a").unwrap();
        assert_eq!(algorithm.steps[0].text, "If any are true: • _x_ is null; • y, then return.");
    }
}
