//! The published text of the standard: `spec.html`, cut into its clauses.

use std::path::Path;

use anyhow::{Context, Result, bail, ensure};

/// One clause or annex.
#[derive(Debug)]
pub struct Clause {
    /// Its `id`.
    pub id: String,

    /// Its number, such as `7.2.14` or `B.1.1`.
    pub number: String,
    /// The lines from its opening tag to its closing tag, counted from 0, the end excluded.
    pub start: usize,
    pub end: usize,
    pub children: Vec<Clause>,
}

/// The standard's text.
pub struct Spec {
    pub lines: Vec<String>,
    /// The clauses that are not inside another one.
    pub clauses: Vec<Clause>,
}

/// The value of an attribute of a tag.
pub fn attribute<'a>(tag: &'a str, name: &str) -> Option<&'a str> {
    let (_, rest) = tag.split_once(&format!(" {name}=\""))?;
    Some(rest.split_once('"')?.0)
}

impl Clause {
    /// The clause and everything under it, in order.
    pub fn walk<'a>(&'a self, out: &mut Vec<&'a Clause>) {
        out.push(self);
        for child in &self.children {
            child.walk(out);
        }
    }
}

impl Spec {
    /// Read `spec.html`.
    pub fn read(path: &Path) -> Result<Spec> {
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        Spec::parse(&text)
    }

    /// Cut the text into clauses.
    pub fn parse(text: &str) -> Result<Spec> {
        let lines: Vec<String> = text.split('\n').map(str::to_string).collect();
        let mut open: Vec<Clause> = Vec::new();
        let mut clauses: Vec<Clause> = Vec::new();
        let mut annexes = 0;
        for (i, line) in lines.iter().enumerate() {
            let tag = line.trim_start();
            if tag.starts_with("<emu-clause") || tag.starts_with("<emu-annex") {
                let end =
                    tag.find('>').with_context(|| format!("line {}: a tag over several lines", i + 1))?;
                let tag = &tag[..=end];
                let id =
                    attribute(tag, "id").with_context(|| format!("line {}: a clause without id", i + 1))?;
                let number = match open.last() {
                    Some(parent) => format!("{}.{}", parent.number, parent.children.len() + 1),
                    None if tag.starts_with("<emu-annex") => {
                        annexes += 1;
                        char::from(b'A' + annexes - 1).to_string()
                    }
                    None => (clauses.len() + 1).to_string(),
                };
                open.push(Clause { id: id.to_string(), number, start: i, end: i + 1, children: vec![] });
            }
            if tag.contains("</emu-clause>") || tag.contains("</emu-annex>") {
                ensure!(
                    matches!(tag, "</emu-clause>" | "</emu-annex>"),
                    "line {}: a clause's end shares its line",
                    i + 1
                );
                let Some(mut clause) = open.pop() else { bail!("line {}: a clause ends twice", i + 1) };
                clause.end = i + 1;
                match open.last_mut() {
                    Some(parent) => parent.children.push(clause),
                    None => clauses.push(clause),
                }
            }
        }
        ensure!(open.is_empty(), "a clause does not end: {}", open.last().map_or("", |c| &c.id));
        Ok(Spec { lines, clauses })
    }

    /// Every clause, in order.
    pub fn all(&self) -> Vec<&Clause> {
        let mut out = Vec::new();
        for clause in &self.clauses {
            clause.walk(&mut out);
        }
        out
    }
}
