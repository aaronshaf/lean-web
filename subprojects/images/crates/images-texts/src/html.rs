//! A page of the W3C as a tree. It is printed back from the tree and has to be the same, byte for byte, so nothing of the page is lost on
//! the way: no element, no attribute, no space.
//!
//! The W3C publishes its pages as a browser writes a document down: every element has its end, every attribute its value between `"`.
//! Anything else is refused.

use std::fmt;

use anyhow::{Context as _, Result, bail, ensure};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    /// Characters, without the names that some have in the source: `<` for `&lt;`.
    Text(String),
    Element(Element),
    /// A comment, or the line that says that this is HTML, as in the source.
    Other(String),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Element {
    pub name: String,
    pub attributes: Vec<(String, String)>,
    pub children: Vec<Node>,
}

/// Elements without an end.
const EMPTY: [&str; 13] =
    ["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr"];

/// Elements whose text is written as it is.
const RAW: [&str; 2] = ["script", "style"];

/// How characters are written that HTML has a use for, and a space that keeps two words together.
const NAMED: [(char, &str); 5] =
    [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('\u{a0}', "&nbsp;"), ('"', "&quot;")];

impl Node {
    pub fn element(&self) -> Option<&Element> {
        match self {
            Node::Element(element) => Some(element),
            _ => None,
        }
    }
}

impl Element {
    /// The value of an attribute; nothing for one that is not there.
    pub fn attribute(&self, name: &str) -> &str {
        self.attributes.iter().find(|(own, _)| own == name).map_or("", |(_, value)| value)
    }

    pub fn has_class(&self, name: &str) -> bool {
        self.attribute("class").split_whitespace().any(|class| class == name)
    }

    /// The elements right inside of this one.
    pub fn elements(&self) -> impl Iterator<Item = &Element> {
        self.children.iter().filter_map(Node::element)
    }

    /// Every element inside of this one with this name, in the order of the page.
    pub fn all<'a>(&'a self, name: &str) -> Vec<&'a Element> {
        let mut found = Vec::new();
        for element in self.elements() {
            if element.name == name {
                found.push(element);
            }
            found.extend(element.all(name));
        }
        found
    }

    fn start(&self) -> String {
        let attributes = self.attributes.iter().map(|(name, value)| format!(" {name}=\"{}\"", quoted(value)));
        format!("<{}{}>", self.name, attributes.collect::<String>())
    }
}

/// The text of an attribute as it is written.
fn quoted(value: &str) -> String {
    value.chars().map(|c| if matches!(c, '<' | '>') { c.to_string() } else { written(c) }).collect()
}

fn written(c: char) -> String {
    NAMED.iter().find(|(own, _)| *own == c).map_or_else(|| c.to_string(), |(_, name)| (*name).to_string())
}

/// Characters for the names in a text.
fn named(text: &str) -> Result<String> {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('&') {
        out += &rest[..at];
        let found = NAMED.iter().find(|(_, name)| rest[at..].starts_with(name));
        let (c, name) = found
            .with_context(|| format!("`{}` is no name", rest[at..].chars().take(12).collect::<String>()))?;
        out.push(*c);
        rest = &rest[at + name.len()..];
    }
    Ok(out + rest)
}

impl fmt::Display for Node {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Node::Text(text) => text
                .chars()
                .try_for_each(|c| if c == '"' { write!(f, "\"") } else { write!(f, "{}", written(c)) }),
            Node::Other(source) => write!(f, "{source}"),
            Node::Element(element) => {
                write!(f, "{}", element.start())?;
                if RAW.contains(&element.name.as_str()) {
                    for node in &element.children {
                        if let Node::Text(text) = node {
                            write!(f, "{text}")?;
                        }
                    }
                } else {
                    element.children.iter().try_for_each(|node| write!(f, "{node}"))?;
                }
                if EMPTY.contains(&element.name.as_str()) { Ok(()) } else { write!(f, "</{}>", element.name) }
            }
        }
    }
}

/// The page as one element without a name.
pub fn read(source: &str) -> Result<Element> {
    let mut page = Element::default();
    let rest = children(source, &mut page)?;
    ensure!(rest.is_empty(), "an end without a beginning: `{}`", rest.chars().take(40).collect::<String>());
    let printed: String = page.children.iter().map(Node::to_string).collect();
    let mut lines = printed.lines().zip(source.lines()).enumerate();
    if let Some((i, (own, theirs))) = lines.find(|(_, (own, theirs))| own != theirs) {
        bail!("line {} is `{theirs}`, and is printed as `{own}`", i + 1);
    }
    ensure!(printed == source, "the page has {} bytes, and is printed with {}", source.len(), printed.len());
    Ok(page)
}

/// Reads what is inside of an element, and gives the source from its end on.
fn children<'a>(source: &'a str, into: &mut Element) -> Result<&'a str> {
    let mut rest = source;
    while !rest.is_empty() {
        let Some(at) = rest.find('<') else {
            into.children.push(Node::Text(named(rest)?));
            return Ok("");
        };
        if at > 0 {
            into.children.push(Node::Text(named(&rest[..at])?));
            rest = &rest[at..];
        }
        if rest.starts_with("</") {
            return Ok(rest);
        }
        if rest.starts_with("<!") {
            let end = if rest.starts_with("<!--") { "-->" } else { ">" };
            let length = rest.find(end).context("a comment without an end")? + end.len();
            into.children.push(Node::Other(rest[..length].to_string()));
            rest = &rest[length..];
            continue;
        }
        let (mut element, after) = start(rest)?;
        rest = after;
        if !EMPTY.contains(&element.name.as_str()) {
            let end = format!("</{}>", element.name);
            if RAW.contains(&element.name.as_str()) {
                let length = rest.find(&end).with_context(|| format!("no `{end}`"))?;
                if length > 0 {
                    element.children.push(Node::Text(rest[..length].to_string()));
                }
                rest = &rest[length..];
            } else {
                rest = children(rest, &mut element)?;
            }
            rest = rest.strip_prefix(&end).with_context(|| {
                format!("`{}` ends before `{}`", element.start(), rest.chars().take(40).collect::<String>())
            })?;
        }
        into.children.push(Node::Element(element));
    }
    Ok(rest)
}

/// The start of an element, `<a href="#x">`, and the source behind it.
fn start(source: &str) -> Result<(Element, &str)> {
    let shown = || source.chars().take(60).collect::<String>();
    let is_of_name = |c: char| !c.is_whitespace() && !matches!(c, '>' | '=' | '"' | '/');
    let word = |rest: &str| rest.find(|c| !is_of_name(c)).unwrap_or(rest.len());
    let mut rest = &source[1..];
    let length = word(rest);
    ensure!(length > 0, "`{}` is no element", shown());
    let mut element = Element { name: rest[..length].to_string(), ..Element::default() };
    rest = &rest[length..];
    loop {
        if let Some(after) = rest.strip_prefix('>') {
            return Ok((element, after));
        }
        let own = rest.strip_prefix(' ').with_context(|| format!("`{}` is no element", shown()))?;
        let length = word(own);
        let value = own[length..].strip_prefix("=\"").and_then(|value| value.split_once('"'));
        let (value, after) =
            value.with_context(|| format!("an attribute without a value in `{}`", shown()))?;
        ensure!(length > 0, "an attribute without a name in `{}`", shown());
        element.attributes.push((own[..length].to_string(), named(value)?));
        rest = after;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR18, spec 003 FR8: a page is printed back as it is, with its comments, names of characters and code.
    #[test]
    fn a_page_is_printed_back() {
        let source = "<!DOCTYPE html><html lang=\"en\"><!-- a <b> --><head><style>a > b {}</style></head>\n<body>\
                      <p class=\"x y\" title=\"a &amp; <b> &quot;c&quot;\">1 &lt; 2 &amp;&nbsp;3<br> \"4\"</p><hr></body></html>\n";
        let page = read(source).unwrap();
        let own = page.all("p")[0];
        assert_eq!(own.attribute("title"), "a & <b> \"c\"");
        assert!(own.has_class("y") && !own.has_class("x y") && own.attribute("id").is_empty());
        assert_eq!(own.children[0], Node::Text("1 < 2 &\u{a0}3".to_string()));
        assert_eq!(page.all("br").len(), 1);
    }

    /// spec 066 FR18: a page that a browser would write in another way is refused, and nobody guesses what it means.
    #[test]
    fn other_pages_are_refused() {
        for source in [
            "<p>a",
            "a</p>",
            "<p>a</b></p>",
            "<p x>a</p>",
            "<p x=1>a</p>",
            "<p>a &copy; b</p>",
            "<p>a > b</p>",
            "<p >a</p>",
            "<p>a & b</p>",
            "<br/>",
            "<style>a",
            "<!-- a",
            "<P>a</p>",
            "<p x=\"1\"y=\"2\">a</p>",
        ] {
            assert!(read(source).is_err(), "{source}");
        }
    }
}
