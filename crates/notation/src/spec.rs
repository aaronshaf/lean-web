//! The published text of the standard: `spec.html`, cut into its clauses.

use std::collections::BTreeSet;
use std::path::Path;
use std::sync::Arc;

use anyhow::{Context, Result, bail, ensure};

/// The file that imports the others.
pub const MAIN: &str = "spec.html";

/// Where a line is: its number in its file, from 1, and which file that is when it is one that another imports.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct At {
    pub file: Option<Arc<str>>,
    pub line: usize,
}

impl std::fmt::Display for At {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.file {
            Some(file) => write!(f, "{file}:{}", self.line),
            None => write!(f, "{}", self.line),
        }
    }
}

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
#[derive(Debug)]
pub struct Spec {
    /// The lines of `spec.html`, with the files it imports where it does.
    pub lines: Vec<String>,
    /// Where each line is.
    pub places: Vec<At>,
    /// The names of the files that it imports.
    pub imports: Vec<String>,
    /// The clauses that are not inside another one.
    pub clauses: Vec<Clause>,
}

/// The value of an attribute of a tag.
pub fn attribute<'a>(tag: &'a str, name: &str) -> Option<&'a str> {
    let (_, rest) = tag.split_once(&format!(" {name}=\""))?;
    Some(rest.split_once('"')?.0)
}

/// The ids that a clause or a paragraph had before, by its tag. A comma is between two of them, and in some texts a space (the draft after ES2026, and
/// “Intl era and monthCode”), which no id has.
pub fn old_ids(tag: &str) -> impl Iterator<Item = &str> {
    attribute(tag, "oldids").into_iter().flat_map(|ids| ids.split([',', ' '])).filter(|id| !id.is_empty())
}

/// Whether a tag has an attribute without a value: `<emu-annex id="…" normative>`.
pub fn has_flag(tag: &str, name: &str) -> bool {
    tag.trim_end_matches('>').split(' ').any(|part| part == name)
}

/// How a text is read that says what it changes in another one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Changes {
    /// It is no such text: nothing is looked for.
    None,
    Made,
    /// As the other text was before.
    Undone,
}

/// A paragraph that ends in “is refined using the following grammar:” introduces a grammar that defines something (§5.1.4), and the draft of
/// 2026-12-23 does not say so in the tag of the one for |AwaitExpression| (its §13.5). Here it does.
fn define_what_refines(lines: &mut [String]) {
    for i in 2..lines.len() {
        let introduces = lines[i - 1].trim() == "</p>"
            && lines[i - 2].trim_end().ends_with(" is refined using the following grammar:");
        if introduces && lines[i].trim() == "<emu-grammar>" {
            lines[i] = lines[i].replace("<emu-grammar>", "<emu-grammar type=\"definition\">");
        }
    }
}

/// A text that says what it changes in another one has what it takes out between `<del>` and `</del>`, and what it puts in between
/// `<ins>` and `</ins>`: words in a line, or whole lines (`class="block"`). These are the lines of the text with its changes made or undone.
/// A line of which nothing is left is not there, and neither is a step of which only the number is.
fn with_changes(lines: Vec<(At, String)>, changes: Changes) -> Result<Vec<(At, String)>> {
    let (gone, end) = match changes {
        Changes::None => return Ok(lines),
        Changes::Made => ("<del", "</del>"),
        Changes::Undone => ("<ins", "</ins>"),
    };
    let mut out = Vec::new();
    // Where the words that are taken out begin, while they go on.
    let mut open: Option<At> = None;
    for (place, line) in lines {
        let mut left = String::new();
        let mut rest = line.as_str();
        let mut changed = open.is_some();
        loop {
            if open.is_some() {
                let Some((_, after)) = rest.split_once(end) else { break };
                open = None;
                // A space on both sides of what is gone is one.
                let one = left.is_empty() || left.ends_with(' ');
                rest = if one { after.strip_prefix(' ').unwrap_or(after) } else { after };
                continue;
            }
            let tags =
                ["<del>", "<del class=\"block\">", "</del>", "<ins>", "<ins class=\"block\">", "</ins>"];
            let next = tags.iter().filter_map(|tag| Some((rest.find(tag)?, *tag))).min();
            let Some((at, tag)) = next else {
                left += rest;
                break;
            };
            changed = true;
            left += &rest[..at];
            rest = &rest[at + tag.len()..];
            if tag.starts_with(gone) {
                open = Some(place.clone());
            }
        }
        ensure!(
            !["<del", "<ins"].iter().any(|tag| left.contains(tag)),
            "line {place}: a change that nothing reads"
        );
        if !changed || !matches!(left.trim(), "" | "1." | "*") {
            out.push((place, left));
        }
    }
    ensure!(open.is_none(), "line {}: what is taken out does not end", open.unwrap_or_default());
    Ok(out)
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
    /// Read a text and the files it imports.
    pub fn read(path: &Path, changes: Changes) -> Result<Spec> {
        let read = |path: &Path| {
            std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
        };
        Spec::cut(&read(path)?, &|name| read(&path.with_file_name(name)), changes)
    }

    /// Cut the text of a standard that imports nothing into clauses.
    #[cfg(test)]
    pub fn parse(text: &str) -> Result<Spec> {
        Spec::cut(text, &|name| bail!("no file {name}"), Changes::None)
    }

    /// Cut a text into clauses, with the files it imports in it.
    pub fn cut(text: &str, imported: &dyn Fn(&str) -> Result<String>, changes: Changes) -> Result<Spec> {
        let (mut all, mut imports) = (Vec::new(), Vec::new());
        for (i, line) in text.split('\n').enumerate() {
            let tag = line.trim();
            let import =
                tag.strip_prefix("<emu-import href=\"").and_then(|t| t.strip_suffix("\"></emu-import>"));
            let Some(name) = import else {
                all.push((At { file: None, line: i + 1 }, line.to_string()));
                continue;
            };
            imports.push(name.to_string());
            let more = imported(name)?;
            let file: Arc<str> = name.into();
            for (i, line) in more.strip_suffix('\n').unwrap_or(&more).split('\n').enumerate() {
                all.push((At { file: Some(file.clone()), line: i + 1 }, line.to_string()));
            }
        }
        let (places, mut lines): (Vec<At>, Vec<String>) = with_changes(all, changes)?.into_iter().unzip();
        define_what_refines(&mut lines);
        let mut open: Vec<Clause> = Vec::new();
        let mut clauses: Vec<Clause> = Vec::new();
        let mut annexes = 0;
        for (i, line) in lines.iter().enumerate() {
            let at = &places[i];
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
        Ok(Spec { lines, places, imports, clauses })
    }

    /// The text with only these of its clauses, each with its own lines and with those of them that are inside of it. One that is inside of none
    /// of them is of the first level then. They keep their numbers, and their lines the places that they have in the files.
    pub fn only(&self, ids: &BTreeSet<String>) -> Result<Spec> {
        let mut out = Spec { lines: vec![], places: vec![], imports: self.imports.clone(), clauses: vec![] };
        for clause in &self.clauses {
            let taken = self.take(clause, ids, &mut out);
            out.clauses.extend(taken);
        }
        let there = out.all().iter().map(|clause| clause.id.clone()).collect::<BTreeSet<_>>();
        let gone: Vec<&str> = ids.difference(&there).map(String::as_str).collect();
        ensure!(gone.is_empty(), "the text has no clauses {}", gone.join(", "));
        Ok(out)
    }

    /// Put the lines of a clause that are asked for behind those of `out`, and give the clauses that they are of.
    fn take(&self, clause: &Clause, ids: &BTreeSet<String>, out: &mut Spec) -> Vec<Clause> {
        let is_asked = ids.contains(&clause.id);
        let copy = |lines: std::ops::Range<usize>, out: &mut Spec| {
            if is_asked {
                out.lines.extend_from_slice(&self.lines[lines.clone()]);
                out.places.extend_from_slice(&self.places[lines]);
            }
        };
        let (start, mut at, mut children) = (out.lines.len(), clause.start, Vec::new());
        for child in &clause.children {
            copy(at..child.start, out);
            children.extend(self.take(child, ids, out));
            at = child.end;
        }
        copy(at..clause.end, out);
        if !is_asked {
            return children;
        }
        let (id, number) = (clause.id.clone(), clause.number.clone());
        vec![Clause { id, number, start, end: out.lines.len(), children }]
    }

    /// The file that a line is from, by its name.
    pub fn file_of(&self, line: usize) -> &str {
        self.places[line].file.as_deref().unwrap_or(MAIN)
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
        let spec = Spec::cut(text, &imported, Changes::None).unwrap();
        let of: Vec<&str> = (0..spec.lines.len()).map(|line| spec.file_of(line)).collect();
        assert_eq!(of, [MAIN, "t.html", "t.html", MAIN, "u.html", MAIN]);
    }

    /// spec 010 FR10: a text that is a whole standard can be read for some of its clauses. Each keeps its number and the places of its lines, and what
    /// stands in it of the others is not there.
    #[test]
    fn some_clauses_of_a_text_are_a_text() {
        let text = "<emu-clause id=\"a\">\n<h1>A</h1>\n<emu-clause id=\"b\">\n<p>B.</p>\n<emu-clause id=\"c\">\n<p>C.</p>\n</emu-clause>\n\
                    </emu-clause>\n<emu-clause id=\"d\">\n<p>D.</p>\n</emu-clause>\n<p>A again.</p>\n</emu-clause>";
        let spec = Spec::parse(text).unwrap();
        let only = |ids: &[&str]| spec.only(&ids.iter().map(|id| id.to_string()).collect());
        let shown = |spec: &Spec| {
            let of = |clause: &&Clause| {
                format!("{} {}: {}", clause.number, clause.id, spec.lines[clause.start..clause.end].join(" "))
            };
            spec.all().iter().map(of).collect::<Vec<_>>()
        };
        let one = "<emu-clause id=\"c\"> <p>C.</p> </emu-clause>";
        assert_eq!(shown(&only(&["c"]).unwrap()), [format!("1.1.1 c: {one}")]);
        assert_eq!(
            shown(&only(&["a", "c"]).unwrap()),
            [
                format!("1 a: <emu-clause id=\"a\"> <h1>A</h1> {one} <p>A again.</p> </emu-clause>"),
                format!("1.1.1 c: {one}")
            ]
        );
        let two = only(&["c", "d"]).unwrap();
        assert_eq!(two.clauses.len(), 2);
        assert_eq!(two.places.iter().map(|at| at.line).collect::<Vec<_>>(), [5, 6, 7, 9, 10, 11]);
        assert_eq!(only(&["c", "e"]).unwrap_err().to_string(), "the text has no clauses e");
    }

    /// spec 010 FR10, FR12: a clause is found by the ids that it had before, with a comma between two of them or a space.
    #[test]
    fn ids_that_a_clause_had_before() {
        let of = |tag: &str| old_ids(tag).map(str::to_string).collect::<Vec<_>>().join(";");
        assert_eq!(of("<emu-clause id=\"a\" oldids=\"b,c\">"), "b;c");
        assert_eq!(of("<emu-clause id=\"a\" oldids=\"b, c d\">"), "b;c;d");
        assert_eq!(of("<emu-clause id=\"a\">"), "");
    }

    /// spec 010 FR10: the grammar behind “is refined using the following grammar:” defines something, also where its tag does not say so.
    #[test]
    fn a_grammar_that_refines_defines() {
        let text = |tag: &str, words: &str| {
            let spec = Spec::parse(&format!(
                "<emu-clause id=\"a\">\n<h1>A</h1>\n<p>\nIt is {words}\n</p>\n{tag}\nB :\n`b`\n</emu-grammar>\n</emu-clause>"
            ));
            spec.unwrap().lines[5].clone()
        };
        let defines = "<emu-grammar type=\"definition\">";
        let refines = "is refined using the following grammar:";
        assert_eq!(text("<emu-grammar>", refines), defines);
        assert_eq!(text(defines, refines), defines);
        assert_eq!(text("<emu-grammar>", "this one:"), "<emu-grammar>");
    }

    /// spec 010 FR10: a text that says what it changes in another one is read with its changes: words in a line, whole lines, and what goes on
    /// over several lines. A line of which nothing is left is gone, and the others keep their numbers.
    #[test]
    fn changes_are_made() {
        let read = |lines: &str, changes| {
            let text = format!("<emu-clause id=\"a\">\n{lines}\n</emu-clause>");
            let spec = Spec::cut(&text, &|name| bail!("no file {name}"), changes)?;
            let last = spec.lines.len() - 1;
            let line = |i: usize| format!("{} {}", spec.places[i], spec.lines[i]);
            anyhow::Ok((1..last).map(line).collect::<Vec<_>>())
        };
        let of = |lines: &str| read(lines, Changes::Made);
        assert_eq!(of("Return <del>one</del><ins>two</ins>.").unwrap(), ["2 Return two."]);
        assert_eq!(of("It is <del>not</del> so <ins>now</ins>.").unwrap(), ["2 It is so now."]);
        assert_eq!(
            of("<ins class=\"block\">\n1. New.\n</ins>\n1. Old.").unwrap(),
            ["3 1. New.", "5 1. Old."]
        );
        assert_eq!(
            of("1. <del>Old.</del>\n<del class=\"block\">\n1. Older.\n</del>\n1. New.").unwrap(),
            ["6 1. New."]
        );
        assert_eq!(of("1. A <del>b\nc</del> d.").unwrap(), ["2 1. A ", "3 d."]);
        // The same text as the other one was before.
        let before = |lines: &str| read(lines, Changes::Undone).unwrap();
        assert_eq!(before("Return <del>one</del><ins>two</ins>."), ["2 Return one."]);
        assert_eq!(before("<ins class=\"block\">\n1. New.\n</ins>\n1. Old."), ["5 1. Old."]);
        assert_eq!(
            before("1. <del>Old.</del>\n<del class=\"block\">\n1. Older.\n</del>\n1. <ins>New.</ins>"),
            ["2 1. Old.", "4 1. Older."]
        );
        // An empty line of the text stays.
        assert_eq!(of("A.\n\nB.").unwrap(), ["2 A.", "3 ", "4 B."]);
        assert!(of("A <del>b.").unwrap_err().to_string().contains("line 2: what is taken out does not end"));
        assert!(
            of("<del datetime=\"2026\">A</del>")
                .unwrap_err()
                .to_string()
                .contains("a change that nothing reads")
        );
    }
}
