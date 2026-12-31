//! The published text of the standard: `spec.html`, cut into its clauses.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};

use anyhow::{Context, Result, bail, ensure};

use crate::markdown;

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
#[derive(Clone, Debug)]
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
#[derive(Clone, Debug)]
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

/// A text that was cut, and each file that it is made of as it was then.
struct Cut {
    spec: Spec,
    files: Vec<(PathBuf, String)>,
}

impl Cut {
    /// Whether every file is the one that it was. Looking takes a hundredth of what cutting takes.
    fn is_of_the_same(&self) -> bool {
        self.files.iter().all(|(path, text)| std::fs::read(path).is_ok_and(|now| now == text.as_bytes()))
    }
}

/// How a text is read that says what it changes in another one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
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

/// Proposals are not written as evenly as the standard, and what is read of them is the standard's way to write the same: a step stands two characters deeper than
/// the one that it is under and has one line, without a `<br>` at its end; a heading that has no parameters has one line, and in one that has some these are two characters
/// deeper than its name, which is that behind the tag; a tag that begins or ends a clause has a line of
/// its own; and a list in a step has the marks and not their names, `«` for `&laquo;`. The first line that something is on says where it is.
fn as_the_standard(lines: Vec<(At, String)>) -> Vec<(At, String)> {
    let mut out: Vec<(At, String)> = Vec::new();
    // How deep an algorithm is, and the steps that are open in it.
    let mut depths: Option<(usize, Vec<usize>)> = None;
    // How deep the tag of the heading is that a line stands in.
    let mut heading: Option<usize> = None;
    for (place, line) in lines {
        let tag = line.trim();
        let deep = line.len() - line.trim_start().len();
        match &mut depths {
            Some((first, open)) if tag != "</emu-alg>" => {
                let text = tag.trim_end_matches("<br>").replace("&laquo;", "«").replace("&raquo;", "»");
                // A table or a figure in a step stays as it is, and so do an item of a list and the fields of a Record, one on each line.
                if !text.starts_with("1. ") {
                    let goes_on = !text.is_empty() && !text.starts_with(['<', '*', '}', '[']);
                    let is_step = |last: &str| last.trim_start().starts_with("1. ") && !last.ends_with('{');
                    match out.last_mut().filter(|(_, last)| goes_on && is_step(last)) {
                        Some((_, last)) => *last += &format!(" {text}"),
                        None => out.push((place, line)),
                    }
                    continue;
                }
                while open.last().is_some_and(|last| *last > deep) {
                    open.pop();
                }
                if open.last() != Some(&deep) {
                    open.push(deep);
                }
                let depth = *first + 2 * open.len();
                out.push((place, format!("{}{text}", " ".repeat(depth))));
                continue;
            }
            Some(_) => depths = None,
            None if tag == "<emu-alg>" => depths = Some((deep, vec![])),
            None => {}
        }
        // A name with its parameters, one on each line, and `)` with the result behind it.
        if let Some(first) = heading.filter(|_| tag != "</h1>" && !tag.is_empty()) {
            let is_name = tag.ends_with('(') || tag.starts_with(')');
            let depth = first + if is_name { 2 } else { 4 };
            out.push((place, format!("{}{tag}", " ".repeat(depth))));
            continue;
        }
        heading = if tag == "<h1>" { Some(deep) } else { None };
        // `<h1>`, the title and `</h1>`, each on its line.
        if tag == "</h1>"
            && let [.., (_, open), (_, title)] = &out[..]
            && open.trim() == "<h1>"
            && !title.contains(['(', '<'])
        {
            let title = title.trim().to_string();
            out.pop();
            if let Some((_, open)) = out.last_mut() {
                *open += &format!("{title}</h1>");
            }
            continue;
        }
        out.push((place, line));
    }
    out
}

/// A text can take out a whole clause by its heading, `<h1><del>…</del></h1>`, and put a new one in by that. These are the lines without the clauses that are
/// not there: with the changes made, one that is taken out, and all in it has to be taken out, too; with them undone, one that is put in, without
/// those in it, which can have been elsewhere.
fn with_whole_clauses(lines: Vec<(At, String)>, changes: Changes) -> Result<Vec<(At, String)>> {
    let (gone, end) = match changes {
        Changes::None => return Ok(lines),
        Changes::Made => ("<del>", "</del>"),
        Changes::Undone => ("<ins>", "</ins>"),
    };
    // The tag of a clause that is new can have that of its change in front of it: `<ins><emu-clause id="…">`.
    let bare = |tag: &str| tag.trim_start_matches("<ins>").trim_start_matches("<del>").to_string();
    let is_open = |tag: &str| bare(tag).starts_with("<emu-clause") || bare(tag).starts_with("<emu-annex");
    let is_end = |tag: &str| bare(tag).starts_with("</emu-clause>") || bare(tag).starts_with("</emu-annex>");
    // Whether the heading that begins behind the tag of a clause has nothing but what is gone.
    let is_gone = |at: usize| {
        let own = lines[at + 1..]
            .iter()
            .map(|(_, line)| line.trim())
            .take_while(|tag| !is_open(tag) && !is_end(tag));
        let mut heading = String::new();
        for line in own.skip_while(|tag| !tag.starts_with("<h1>")) {
            heading += line;
            if line.ends_with("</h1>") {
                break;
            }
        }
        let inside = heading.strip_prefix("<h1>").and_then(|text| text.strip_suffix("</h1>"));
        let words = inside.and_then(|text| text.strip_prefix(gone)?.strip_suffix(end));
        words.is_some_and(|words| !words.contains(gone) && !words.contains(end))
    };
    // The clauses around a line, each with whether it is gone.
    let mut around: Vec<bool> = Vec::new();
    let mut stays = Vec::new();
    for (i, (place, line)) in lines.iter().enumerate() {
        let tag = line.trim();
        if is_open(tag) {
            around.push(is_gone(i));
        }
        let is_out = match changes {
            Changes::Undone => around.last() == Some(&true),
            _ => around.contains(&true),
        };
        if is_out && changes == Changes::Made && !is_open(tag) && !is_end(tag) {
            let left = with_changes(vec![(place.clone(), line.clone())], changes)?;
            let words = left.iter().map(|(_, line)| crate::terms::without_tags(line)).collect::<String>();
            ensure!(
                words.trim().is_empty(),
                "line {place}: this stands in a clause that is taken out, and stays: {}",
                words.trim()
            );
        }
        if is_end(tag) {
            around.pop();
        }
        stays.push(!is_out);
    }
    Ok(lines.into_iter().zip(stays).filter(|(_, stays)| *stays).map(|(line, _)| line).collect())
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
                // A space on both sides of what is gone is one, and there is none behind a parenthesis.
                let one = left.is_empty() || left.ends_with([' ', '(']);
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
        if !changed || !matches!(left.trim(), "" | "1." | "*" | "<emu-grammar></emu-grammar>") {
            out.push((place, left));
        }
        // Steps that all are gone are no steps of nothing: the rule or the function that they were of is gone, too.
        let is_empty = |lines: &[(At, String)]| matches!(lines, [.., (_, open), (_, close)] if open.trim() == "<emu-alg>" && close.trim() == "</emu-alg>");
        if is_empty(&out) {
            out.truncate(out.len() - 2);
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
    /// Read a text and the files it imports. Every text that comes after another one asks for that one, and cutting ECMA-262 takes a fifth of a second: so a process keeps what it has cut, with the files that it
    /// has cut it from, and takes it again as long as these are the same.
    pub fn read(path: &Path, changes: Changes) -> Result<Spec> {
        static CUT: Mutex<BTreeMap<(PathBuf, Changes), Arc<Cut>>> = Mutex::new(BTreeMap::new());
        let known = || CUT.lock().unwrap_or_else(PoisonError::into_inner);
        let which = (path.to_path_buf(), changes);
        let cut = known().get(&which).cloned();
        if let Some(cut) = cut.filter(|cut| cut.is_of_the_same()) {
            return Ok(cut.spec.clone());
        }
        let files = RefCell::new(Vec::new());
        let read = |path: &Path| -> Result<String> {
            let text =
                std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
            files.borrow_mut().push((path.to_path_buf(), text.clone()));
            Ok(text)
        };
        let spec = Spec::read_with(path, changes, &read)?;
        known().insert(which, Arc::new(Cut { spec: spec.clone(), files: files.take() }));
        Ok(spec)
    }

    fn read_with(path: &Path, changes: Changes, read: &dyn Fn(&Path) -> Result<String>) -> Result<Spec> {
        let text = read(path)?;
        if path.extension().is_some_and(|ending| ending == "md") {
            let lines = markdown::as_the_standard(&text)?;
            let lines = lines.into_iter().map(|(line, text)| (At { file: None, line }, text)).collect();
            return Spec::of_lines(lines, vec![], changes);
        }
        Spec::cut(&text, &|name| read(&path.with_file_name(name)), changes)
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
            // Proposals have lines of spaces only.
            let line = if tag.is_empty() { tag } else { line };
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
        Spec::of_lines(all, imports, changes)
    }

    /// The clauses of these lines, with what they change.
    fn of_lines(all: Vec<(At, String)>, imports: Vec<String>, changes: Changes) -> Result<Spec> {
        let all = if changes == Changes::None { all } else { as_the_standard(all) };
        let there = with_whole_clauses(all, changes)?;
        let (places, mut lines): (Vec<At>, Vec<String>) = with_changes(there, changes)?.into_iter().unzip();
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

    /// spec 002 FR10: a text that was cut before is taken again only as long as it and what it imports are the same.
    #[test]
    fn a_text_that_is_another_one_is_cut_again() {
        let directory = std::env::temp_dir().join(format!("lean-web-cut-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let (main, part) = (directory.join("spec.html"), directory.join("part.html"));
        let write = |path: &Path, line: &str| std::fs::write(path, line).unwrap();
        let clause = |last: &str| {
            format!(
                "<emu-clause id=\"a\">\n  <emu-import href=\"part.html\"></emu-import>\n  {last}\n</emu-clause>"
            )
        };
        let lines = || Spec::read(&main, Changes::None).unwrap().lines.join("|");
        write(&main, &clause("<p>One.</p>"));
        write(&part, "<p>Two.</p>");
        let first = lines();
        assert_eq!(lines(), first);
        write(&part, "<p>Three.</p>");
        let second = lines();
        assert!(first.contains("Two") && second.contains("Three") && !second.contains("Two"), "{second}");
        write(&main, &clause("<p>Four.</p>"));
        assert!(lines().contains("Four"));
        std::fs::remove_dir_all(&directory).unwrap();
        assert!(Spec::read(&main, Changes::None).is_err());
    }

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

    /// spec 010 FR10: proposals have lines with spaces and nothing else. Such a line is an empty one, so it is printed back as it is read.
    #[test]
    fn a_line_of_spaces_is_empty() {
        let spec =
            Spec::parse("<emu-clause id=\"a\">\n<h1>A</h1>\n   \n\t\n<p>B. </p>\n</emu-clause>").unwrap();
        assert_eq!(spec.lines[2..5], ["", "", "<p>B. </p>"]);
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
        // A whole clause by its heading: the one that is taken out has nothing that stays, and the one that is put in says nothing of what was there.
        let ids = |lines: &str, changes| {
            let text = format!("<emu-clause id=\"a\">\n<h1>A</h1>\n{lines}\n</emu-clause>");
            let spec = Spec::cut(&text, &|name| bail!("no file {name}"), changes)?;
            anyhow::Ok(spec.all().iter().skip(1).map(|clause| clause.id.clone()).collect::<Vec<_>>())
        };
        let clause = |id: &str, inside: &str| format!("<emu-clause id=\"{id}\">\n{inside}\n</emu-clause>");
        let old = clause(
            "old",
            &format!(
                "<h1><del>B</del></h1>\n<p><del>C.</del></p>\n{}",
                clause("in", "<h1><del>D</del></h1>")
            ),
        );
        assert_eq!(ids(&old, Changes::Made).unwrap(), [""; 0]);
        assert_eq!(ids(&old, Changes::Undone).unwrap(), ["old", "in"]);
        let new = clause(
            "new",
            &format!("<h1>\n<ins>B (\n_c_\n)</ins>\n</h1>\n<p>C.</p>\n{}", clause("in", "<h1>D</h1>")),
        );
        assert_eq!(ids(&new, Changes::Made).unwrap(), ["new", "in"]);
        assert_eq!(ids(&new, Changes::Undone).unwrap(), ["in"]);
        assert_eq!(ids(&clause("part", "<h1>B <del>and C</del></h1>"), Changes::Made).unwrap(), ["part"]);
        assert_eq!(ids(&clause("two", "<h1><del>B</del><ins>C</ins></h1>"), Changes::Made).unwrap(), ["two"]);
        let stays =
            ids(&clause("old", "<h1><del>B</del></h1>\n<p>C.</p>"), Changes::Made).unwrap_err().to_string();
        assert!(
            stays.contains("line 5: this stands in a clause that is taken out, and stays: C."),
            "{stays}"
        );
        // A rule that is taken out has no heading and no steps.
        let rule =
            "<emu-grammar><del>A : B</del></emu-grammar>\n<emu-alg>\n1. <del>Old.</del>\n</emu-alg>\nEnd.";
        assert_eq!(of(rule).unwrap(), ["6 End."]);
        assert_eq!(before(rule).len(), 5);
        // What is written another way than the standard is read as that.
        let uneven = "<h1>\n  A title\n</h1>\n<emu-alg>\n    1. If _a_, then\n       1. Return\n          &laquo; _b_ &raquo;.<br>\n    1. Return.\n</emu-alg>";
        let even = [
            "2 <h1>A title</h1>",
            "5 <emu-alg>",
            "6   1. If _a_, then",
            "7     1. Return « _b_ ».",
            "9   1. Return.",
            "10 </emu-alg>",
        ];
        assert_eq!(of(uneven).unwrap(), even);
        let header = |deep: usize| {
            let line = |more: usize, text: &str| format!("{}{text}\n", " ".repeat(deep + more));
            format!(
                "<h1>\n{}{}{}</h1>\n<dl class=\"header\">\n</dl>",
                line(2, "B ("),
                line(4, "_c_: a Number,"),
                line(2, "): a Number")
            )
        };
        assert_eq!(of(&header(2)).unwrap(), of(&header(0)).unwrap());
        assert_eq!(of("Call( <del>_a_</del> <ins>_b_</ins>).").unwrap(), ["2 Call( _b_)."]);
        assert_eq!(of("Call(<del>_a_</del> <ins>_b_</ins>).").unwrap(), ["2 Call(_b_)."]);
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
