//! The published text of the standard: `spec.html`, cut into its clauses.

use std::path::Path;

use anyhow::{Context, Result, bail, ensure};

/// The file that imports the others.
pub const MAIN: &str = "spec.html";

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
    /// The lines of `spec.html`, with the files it imports where it does.
    pub lines: Vec<String>,
    /// The number of each line in `spec.html`, from 1. The lines of an imported file have that of the
    /// line that imports it.
    pub numbers: Vec<usize>,
    /// Where the lines of each imported file begin and end, the end excluded, by its name.
    pub imports: Vec<(String, std::ops::Range<usize>)>,
    /// The clauses that are not inside another one.
    pub clauses: Vec<Clause>,
}

/// The value of an attribute of a tag.
pub fn attribute<'a>(tag: &'a str, name: &str) -> Option<&'a str> {
    let (_, rest) = tag.split_once(&format!(" {name}=\""))?;
    Some(rest.split_once('"')?.0)
}

/// Whether a tag has an attribute without a value: `<emu-annex id="…" normative>`.
pub fn has_flag(tag: &str, name: &str) -> bool {
    tag.trim_end_matches('>').split(' ').any(|part| part == name)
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
    /// Read `spec.html` and the files it imports.
    pub fn read(path: &Path) -> Result<Spec> {
        let read = |path: &Path| {
            std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
        };
        Spec::cut(&read(path)?, &|name| read(&path.with_file_name(name)))
    }

    /// Cut the text of a standard that imports nothing into clauses.
    #[cfg(test)]
    pub fn parse(text: &str) -> Result<Spec> {
        Spec::cut(text, &|name| bail!("no file {name}"))
    }

    /// Cut a text into clauses, with the files it imports in it.
    pub fn cut(text: &str, imported: &dyn Fn(&str) -> Result<String>) -> Result<Spec> {
        let (mut lines, mut numbers, mut imports) = (Vec::new(), Vec::new(), Vec::new());
        for (i, line) in text.split('\n').enumerate() {
            let tag = line.trim();
            let import =
                tag.strip_prefix("<emu-import href=\"").and_then(|t| t.strip_suffix("\"></emu-import>"));
            let more = import.map(imported).transpose()?;
            let more = more.as_ref().map_or(line, |file| file.strip_suffix('\n').unwrap_or(file));
            let first = lines.len();
            for line in more.split('\n') {
                lines.push(line.to_string());
                numbers.push(i + 1);
            }
            imports.extend(import.map(|name| (name.to_string(), first..lines.len())));
        }
        let mut open: Vec<Clause> = Vec::new();
        let mut clauses: Vec<Clause> = Vec::new();
        let mut annexes = 0;
        for (i, line) in lines.iter().enumerate() {
            let at = numbers[i];
            let tag = line.trim_start();
            if tag.starts_with("<emu-clause") || tag.starts_with("<emu-annex") {
                let end = tag.find('>').with_context(|| format!("line {at}: a tag over several lines"))?;
                let tag = &tag[..=end];
                let id = attribute(tag, "id").with_context(|| format!("line {at}: a clause without id"))?;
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
                    "line {at}: a clause's end shares its line"
                );
                let Some(mut clause) = open.pop() else { bail!("line {at}: a clause ends twice") };
                clause.end = i + 1;
                match open.last_mut() {
                    Some(parent) => parent.children.push(clause),
                    None => clauses.push(clause),
                }
            }
        }
        ensure!(open.is_empty(), "a clause does not end: {}", open.last().map_or("", |c| &c.id));
        Ok(Spec { lines, numbers, imports, clauses })
    }

    /// The file that a line is from, by its name.
    pub fn file_of(&self, line: usize) -> &str {
        let import = self.imports.iter().find(|(_, lines)| lines.contains(&line));
        import.map_or(MAIN, |(name, _)| name)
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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: the lines that a text imports are from the file that has them, so that `coverage` can say how much is in it.
    #[test]
    fn lines_are_from_the_file_that_has_them() {
        let text = "<emu-clause id=\"a\">\n  <emu-import href=\"t.html\"></emu-import>\n  <p>Last.</p>\n\
                    <emu-import href=\"u.html\"></emu-import>\n</emu-clause>";
        let imported =
            |name: &str| Ok(if name == "t.html" { "<table>\n</table>\n" } else { "<p>One.</p>" }.to_string());
        let spec = Spec::cut(text, &imported).unwrap();
        let of: Vec<&str> = (0..spec.lines.len()).map(|line| spec.file_of(line)).collect();
        assert_eq!(of, [MAIN, "t.html", "t.html", MAIN, "u.html", MAIN]);
    }
}
