//! The XML of Unicode's locale data: elements, attributes, text, CDATA sections and the five entities that XML has by itself.
//! Comments, the declaration and the document type are read over.

use anyhow::{Context as _, Result, ensure};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Element {
    pub name: String,
    /// In the order of the file.
    pub attributes: Vec<(String, String)>,
    /// All text between the tags, without the white space around it.
    pub text: String,
    pub children: Vec<Element>,
    pub line: usize,
}

/// The root element of a file.
pub fn read(source: &str) -> Result<Element> {
    let mut reader = Reader { source, at: 0, counted: (0, 1) };
    let read = |reader: &mut Reader<'_>| -> Result<Element> {
        reader.skip_to_element()?;
        let root = reader.element()?;
        reader.skip_to_element()?;
        ensure!(reader.rest().is_empty(), "something is behind the root element");
        Ok(root)
    };
    let root = read(&mut reader);
    root.with_context(|| format!("line {}", reader.line()))
}

struct Reader<'a> {
    source: &'a str,
    at: usize,
    /// How far the lines are counted, and the line there.
    counted: (usize, usize),
}

impl<'a> Reader<'a> {
    fn rest(&self) -> &'a str {
        &self.source[self.at..]
    }

    fn line(&mut self) -> usize {
        let (at, line) = self.counted;
        let line = line + self.source[at..self.at].matches('\n').count();
        self.counted = (self.at, line);
        line
    }

    /// Everything up to a mark, which is passed.
    fn until(&mut self, mark: &str) -> Result<&'a str> {
        let rest = self.rest();
        let end = rest.find(mark).with_context(|| format!("`{mark}` is missing"))?;
        self.at += end + mark.len();
        Ok(&rest[..end])
    }

    fn take(&mut self, token: &str) -> bool {
        let is_next = self.rest().starts_with(token);
        if is_next {
            self.at += token.len();
        }
        is_next
    }

    fn skip_space(&mut self) {
        self.at +=
            self.rest().len() - self.rest().trim_start_matches([' ', '\t', '\r', '\n', '\u{feff}']).len();
    }

    /// Over what may stand outside of the root element.
    fn skip_to_element(&mut self) -> Result<()> {
        loop {
            self.skip_space();
            if self.take("<!--") {
                self.until("-->")?;
            } else if self.take("<?") {
                self.until("?>")?;
            } else if self.take("<!DOCTYPE") {
                ensure!(!self.until(">")?.contains('['), "a document type of its own");
            } else {
                return Ok(());
            }
        }
    }

    fn element(&mut self) -> Result<Element> {
        let line = self.line();
        ensure!(self.take("<"), "no element begins here");
        let name = self.name()?;
        let mut attributes: Vec<(String, String)> = Vec::new();
        loop {
            self.skip_space();
            if self.take("/>") {
                return Ok(Element { name, attributes, text: String::new(), children: Vec::new(), line });
            }
            if self.take(">") {
                break;
            }
            let attribute = self.name()?;
            self.skip_space();
            ensure!(self.take("="), "`{attribute}` has no value");
            self.skip_space();
            let mark = if self.take("\"") { "\"" } else { "'" };
            ensure!(mark == "\"" || self.take("'"), "the value of `{attribute}` has no quotation marks");
            // White space is a space in a value (XML §3.3.3).
            let value = plain(&self.until(mark)?.replace(['\t', '\n', '\r'], " "))?;
            ensure!(attributes.iter().all(|(known, _)| *known != attribute), "`{attribute}` is there twice");
            attributes.push((attribute, value));
        }
        let (mut text, mut children) = (String::new(), Vec::new());
        loop {
            let rest = self.rest();
            let next = rest.find('<').with_context(|| format!("<{name}> has no end"))?;
            text.push_str(&plain(&rest[..next])?);
            self.at += next;
            if self.take("<!--") {
                self.until("-->")?;
            } else if self.take("<![CDATA[") {
                text.push_str(self.until("]]>")?);
            } else if self.take("</") {
                let end = self.until(">")?;
                ensure!(end.trim_end() == name, "</{end}> ends <{name}>");
                break;
            } else {
                children.push(self.element()?);
            }
        }
        // White space between elements is no text, nor is it a part of one at its ends.
        let text = text.trim_matches([' ', '\t', '\r', '\n']).to_string();
        ensure!(text.is_empty() || children.is_empty(), "<{name}> has text beside its elements");
        Ok(Element { name, attributes, text, children, line })
    }

    fn name(&mut self) -> Result<String> {
        let rest = self.rest();
        let is_in = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | ':' | '.');
        let end = rest.find(|c| !is_in(c)).unwrap_or(rest.len());
        ensure!(end > 0, "a name is missing");
        self.at += end;
        Ok(rest[..end].to_string())
    }
}

/// Text with the characters that it writes by their names or numbers.
fn plain(text: &str) -> Result<String> {
    let mut found = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('&') {
        found.push_str(&rest[..at]);
        let (name, after) = rest[at + 1..].split_once(';').context("`&` without a name")?;
        found.push(named(name)?);
        rest = after;
    }
    found.push_str(rest);
    Ok(found)
}

/// The character that XML calls by a name (§4.6), or by a number (§4.1).
fn named(name: &str) -> Result<char> {
    let number = |digits: &str, radix| u32::from_str_radix(digits, radix).ok().and_then(char::from_u32);
    let found = match (name, name.strip_prefix("#x"), name.strip_prefix('#')) {
        ("amp", ..) => Some('&'),
        ("lt", ..) => Some('<'),
        ("gt", ..) => Some('>'),
        ("quot", ..) => Some('"'),
        ("apos", ..) => Some('\''),
        (_, Some(digits), _) => number(digits, 16),
        (_, None, Some(digits)) => number(digits, 10),
        _ => None,
    };
    found.with_context(|| format!("no character of XML is called &{name};"))
}
