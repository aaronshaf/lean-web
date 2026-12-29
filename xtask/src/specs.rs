//! Reading `specs/`, and those of the sub-projects: each `spec.md` as its header, requirements, verification plan and decisions,
//! with everything malformed reported (specs/README.md).

use std::collections::{BTreeMap, BTreeSet};

use crate::citations::{self, Item};
use crate::layout;
use crate::tree::{Finding, Tree};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Draft,
    Active,
}

#[derive(Clone, Debug)]
pub struct Requirement {
    pub number: u16,
    /// Marked *(review)*: checked by reading.
    pub review: bool,
    pub line: usize,
}

/// One entry of a Verification cell (specs/README.md, "Verification entries").
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    Test(String),
    Xtask(String),
    Suite(String),
    Theorem(String),
    Review,
    Todo(String),
}

/// One row of the verification plan.
#[derive(Clone, Debug)]
pub struct Row {
    pub requirement: u16,
    pub entries: Vec<Entry>,
    /// What the explanations name with a word before it: a theorem, a suite, a command, or what is to be built. What
    /// explains something that is to be built is not here.
    pub explained: Vec<Entry>,
    /// Whether something here is held to what somebody else's program does.
    pub is_differential: bool,
    pub line: usize,
}

#[derive(Clone, Debug)]
pub struct Spec {
    pub number: u16,
    /// Its directory: `003-repository-and-tooling`.
    pub id: String,
    /// The path of its `spec.md`.
    pub path: String,
    pub status: Status,
    pub owners: Vec<String>,
    pub requirements: Vec<Requirement>,
    pub rows: Vec<Row>,
    pub decisions: BTreeSet<u16>,
    pub questions: BTreeSet<u16>,
    /// What each of these is called.
    pub titles: BTreeMap<Item, String>,
    pub has_plan: bool,
}

impl Spec {
    pub fn has(&self, item: Item) -> bool {
        match item {
            Item::Requirement(n) => self.requirements.iter().any(|r| r.number == n),
            Item::Decision(n) => self.decisions.contains(&n),
            Item::Question(n) => self.questions.contains(&n),
        }
    }

    pub fn is_active(&self) -> bool {
        self.status == Status::Active
    }
}

/// Every spec, by number, and what is malformed.
pub fn read(tree: &Tree) -> (BTreeMap<u16, Spec>, Vec<Finding>) {
    let mut specs: BTreeMap<u16, Spec> = BTreeMap::new();
    let mut findings = Vec::new();
    // The directories, by the folder of the part that they are in.
    let mut directories: BTreeMap<(&str, &str), Vec<&str>> = BTreeMap::new();
    let binary = tree.binary.iter().map(String::as_str);
    for path in tree.files.keys().map(String::as_str).chain(binary) {
        let Some(inside) = layout::inside(path, "specs/") else { continue };
        let folder = layout::part(path).0;
        match inside.split_once('/') {
            Some((directory, file)) => directories.entry((folder, directory)).or_default().push(file),
            None if folder.is_empty() && matches!(inside, "README.md" | "TEMPLATE.md") => {}
            None => findings.push(Finding::new(
                path,
                0,
                "specs/ holds one directory per spec, and the main project's README.md and TEMPLATE.md too",
            )),
        }
    }
    for ((folder, directory), files) in directories {
        let place = format!("{folder}specs/{directory}");
        let path = format!("{place}/spec.md");
        let Some(number) = directory_number(directory) else {
            findings.push(Finding::new(
                &place,
                0,
                "a spec's directory is `NNN-slug`, with 3 digits and lowercase words",
            ));
            continue;
        };
        for file in files.iter().filter(|file| !matches!(**file, "spec.md" | "plan.md")) {
            findings.push(Finding::new(
                &format!("{place}/{file}"),
                0,
                "a spec's directory holds spec.md and an optional plan.md",
            ));
        }
        let Some(text) = tree.files.get(&path) else {
            findings.push(Finding::new(&place, 0, "no spec.md"));
            continue;
        };
        let mut reader = Reader { path: &path, findings: &mut findings };
        let mut spec = reader.spec(directory, number, text);
        spec.has_plan = files.contains(&"plan.md");
        if let Some(other) = specs.get(&number) {
            let message = format!("number {number:03} is already used by {}", other.id);
            findings.push(Finding::new(&path, 0, message));
            continue;
        }
        specs.insert(number, spec);
    }
    (specs, findings)
}

fn directory_number(directory: &str) -> Option<u16> {
    let (number, slug) = directory.split_once('-')?;
    let slug_ok = slug
        .split('-')
        .all(|word| !word.is_empty() && word.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit()));
    (number.len() == 3 && number.bytes().all(|b| b.is_ascii_digit()) && slug_ok)
        .then(|| number.parse().ok())?
}

/// The sections every spec has, in order, and whether it must have them.
const SECTIONS: [(&str, bool); 6] = [
    ("Intent", true),
    ("Terms", false),
    ("Requirements", true),
    ("Verification plan", true),
    ("Decision log", true),
    ("Open questions", false),
];

const LEVELS: [&str; 6] = ["unit", "integration", "conformance", "differential", "proof", "review"];

struct Reader<'a> {
    path: &'a str,
    findings: &'a mut Vec<Finding>,
}

impl Reader<'_> {
    fn find(&mut self, line: usize, message: impl Into<String>) {
        self.findings.push(Finding::new(self.path, line, message));
    }

    fn spec(&mut self, id: &str, number: u16, text: &str) -> Spec {
        let mut spec = Spec {
            number,
            id: id.to_string(),
            path: self.path.to_string(),
            status: Status::Draft,
            owners: Vec::new(),
            requirements: Vec::new(),
            rows: Vec::new(),
            decisions: BTreeSet::new(),
            questions: BTreeSet::new(),
            titles: BTreeMap::new(),
            has_plan: false,
        };
        self.header(&mut spec, text.lines().next().unwrap_or_default());
        let mut sections: Vec<&str> = Vec::new();
        let mut in_code = false;
        for (i, line) in text.lines().enumerate() {
            let n = i + 1;
            if line.trim_start().starts_with("```") {
                in_code = !in_code;
            }
            if in_code {
                continue;
            }
            if let Some(section) = line.strip_prefix("## ") {
                if sections.contains(&section) {
                    self.find(n, format!("a second section `{section}`"));
                }
                sections.push(section);
                continue;
            }
            match sections.last().copied() {
                Some("Requirements") if line.starts_with(['-', '*']) => {
                    // Its text goes on in the indented lines below it.
                    let more = text.lines().skip(n).take_while(|l| l.starts_with("  "));
                    let all: Vec<&str> = std::iter::once(line).chain(more).collect();
                    self.requirement(&mut spec, n, &all.join("\n"));
                }
                Some("Verification plan") if line.starts_with('|') => self.row(&mut spec, n, line),
                Some("Decision log") if line.starts_with("### ") => {
                    match numbered(line.strip_prefix("### ").unwrap_or(line), "DEC-") {
                        Some((d, title)) if !title.is_empty() => {
                            if !spec.decisions.insert(d) {
                                self.find(n, format!("DEC-{d} is numbered twice"));
                            }
                            spec.titles.insert(Item::Decision(d), title.to_string());
                        }
                        _ => self.find(n, "a decision is `### DEC-<n> — <title>`"),
                    }
                }
                Some("Open questions") if line.starts_with(['-', '*']) => {
                    let title = line.strip_prefix("- **").and_then(|l| l.split_once("**"));
                    match title.and_then(|(title, _)| numbered(title, "OQ")) {
                        Some((q, title)) => {
                            if !spec.questions.insert(q) {
                                self.find(n, format!("OQ{q} is numbered twice"));
                            }
                            spec.titles.insert(Item::Question(q), title.to_string());
                        }
                        None => self.find(n, "an open question is `- **OQ<n> — <question>.**`"),
                    }
                }
                _ => {}
            }
        }
        self.sections(&sections);
        self.plan(&spec);
        spec
    }

    /// `**ID**: `NNN-slug` · **Created**: YYYY-MM-DD · **Status**: Draft | Active · **Decider**: vjeux ·
    /// **Owner**: <lane> · **Builds on**: spec NNN, …`
    fn header(&mut self, spec: &mut Spec, line: &str) {
        let names = ["ID", "Created", "Status", "Decider", "Owner", "Builds on"];
        let parts: Vec<&str> = line.split(" · ").collect();
        let mut values = Vec::new();
        for (part, name) in parts.iter().zip(names) {
            if let Some(value) = part.strip_prefix(&format!("**{name}**: ")) {
                values.push(value.trim());
            }
        }
        if parts.len() != names.len() || values.len() != names.len() {
            let shape: Vec<String> = names.iter().map(|n| format!("**{n}**: …")).collect();
            self.find(1, format!("the first line of a spec is `{}`", shape.join(" · ")));
            return;
        }
        if values[0] != format!("`{}`", spec.id) {
            self.find(1, format!("the ID is `{}`, as its directory is named", spec.id));
        }
        if !is_date(values[1]) {
            self.find(1, format!("`{}` is not a date YYYY-MM-DD", values[1]));
        }
        match values[2] {
            "Draft" => spec.status = Status::Draft,
            "Active" => spec.status = Status::Active,
            other => self.find(1, format!("status `{other}`: a spec is Draft or Active")),
        }
        if values[3] != "vjeux" {
            self.find(1, "the decider is vjeux");
        }
        spec.owners = values[4].split(", ").map(str::to_string).collect();
        if values[5] != "none" && citations::spec_numbers(values[5]).is_empty() {
            self.find(1, format!("`Builds on` names specs or `none`, not `{}`", values[5]));
        }
    }

    fn sections(&mut self, sections: &[&str]) {
        let mut last = 0;
        for (name, required) in SECTIONS {
            match sections.iter().position(|s| *s == name) {
                Some(at) if at < last => self.find(0, format!("section `{name}` is out of order")),
                Some(at) => last = at,
                None if required => self.find(0, format!("no section `{name}`")),
                None => {}
            }
        }
    }

    /// `- **FR<n> — <title>.** *(review)* <text with a keyword>`
    fn requirement(&mut self, spec: &mut Spec, n: usize, bullet: &str) {
        let shape = "a requirement is `- **FR<n> — <title>.** <text>`";
        let Some((title, text)) = bullet.strip_prefix("- **").and_then(|l| l.split_once("**")) else {
            return self.find(n, shape);
        };
        let Some((number, title)) = numbered(title, "FR") else { return self.find(n, shape) };
        if !title.ends_with(['.', '?', '!']) || title.len() < 2 {
            self.find(n, format!("FR{number}: {shape}"));
        }
        if spec.requirements.iter().any(|r| r.number == number) {
            self.find(n, format!("FR{number} is numbered twice"));
            return;
        }
        let review = text.trim_start().starts_with("*(review)*");
        if !["MUST", "SHOULD", "MAY"].iter().any(|word| text.contains(word)) {
            self.find(n, format!("FR{number} promises nothing: it has no MUST, SHOULD or MAY"));
        }
        spec.requirements.push(Requirement { number, review, line: n });
        spec.titles.insert(Item::Requirement(number), title.trim_end_matches('.').to_string());
    }

    /// `| FR1 | `entry`; `entry` | unit, proof |`
    fn row(&mut self, spec: &mut Spec, n: usize, line: &str) {
        let cells = cells(line);
        if cells.first().is_some_and(|c| c.chars().all(|c| matches!(c, '-' | ':'))) {
            return;
        }
        if cells == ["Req", "Verification", "Level"] {
            return;
        }
        let [requirement, verification, levels] = &cells[..] else {
            return self.find(n, "a row of the verification plan is `| FR<n> | <entries> | <level> |`");
        };
        let Some(number) = requirement.strip_prefix("FR").and_then(|r| r.parse().ok()) else {
            return self.find(n, format!("`{requirement}` is not a requirement"));
        };
        if spec.rows.iter().any(|r| r.requirement == number) {
            self.find(n, format!("FR{number} has two rows"));
        }
        for level in levels.split(", ") {
            if !LEVELS.contains(&level) {
                self.find(n, format!("FR{number}: level `{level}` is not one of {}", LEVELS.join(", ")));
            }
        }
        let mut entries = Vec::new();
        let mut explained = Vec::new();
        for (text, is_entry) in quoted(verification) {
            match entry(text) {
                Some(entry) if is_entry => entries.push(entry),
                None if is_entry => {
                    self.find(n, format!("FR{number}: `{text}` is no verification entry (specs/README.md)"))
                }
                // A word alone can be anything: a file of a suite, a parameter.
                Some(Entry::Test(_) | Entry::Review) | None => {}
                Some(_) if matches!(entries.last(), Some(Entry::Todo(_))) => {}
                Some(entry) => explained.push(entry),
            }
        }
        if verification.matches('`').count() % 2 == 1 {
            self.find(n, format!("FR{number}: a backtick is not closed"));
        }
        let is_differential = levels.split(", ").any(|level| level == "differential");
        spec.rows.push(Row { requirement: number, entries, explained, is_differential, line: n });
    }

    /// The verification plan has one row per requirement, and review entries only where they count.
    fn plan(&mut self, spec: &Spec) {
        for requirement in &spec.requirements {
            let number = requirement.number;
            let Some(row) = spec.rows.iter().find(|r| r.requirement == number) else {
                self.find(requirement.line, format!("FR{number} has no row in the verification plan"));
                continue;
            };
            if row.entries.is_empty() {
                self.find(row.line, format!("FR{number} has no verification entry"));
            }
            let only_review = row.entries.iter().all(|e| *e == Entry::Review);
            if only_review && !row.entries.is_empty() && !requirement.review {
                let message = format!("FR{number} is checked by review alone, and is not marked *(review)*");
                self.find(row.line, message);
            }
        }
        for row in &spec.rows {
            if !spec.requirements.iter().any(|r| r.number == row.requirement) {
                self.find(row.line, format!("a row for FR{}, which is not a requirement", row.requirement));
            }
        }
    }
}

/// `FR12 — Title` as `(12, "Title")`.
fn numbered<'a>(text: &'a str, prefix: &str) -> Option<(u16, &'a str)> {
    let (number, title) = text.strip_prefix(prefix)?.split_once(" — ")?;
    Some((number.parse().ok()?, title.trim()))
}

fn is_date(text: &str) -> bool {
    let parts: Vec<&str> = text.split('-').collect();
    let number = |i: usize, len: usize, max: u16| {
        parts.get(i).is_some_and(|p| p.len() == len && p.parse::<u16>().is_ok_and(|n| n >= 1 && n <= max))
    };
    parts.len() == 3 && number(0, 4, 9999) && number(1, 2, 12) && number(2, 2, 31)
}

/// The cells of a table row; a `|` inside backticks does not separate them.
fn cells(line: &str) -> Vec<String> {
    let mut cells = vec![String::new()];
    let mut in_code = false;
    for c in line.trim().trim_start_matches('|').chars() {
        match c {
            '|' if !in_code => cells.push(String::new()),
            _ => {
                in_code ^= c == '`';
                cells.last_mut().expect("never empty").push(c);
            }
        }
    }
    if cells.last().is_some_and(|c| c.trim().is_empty()) {
        cells.pop();
    }
    cells.iter().map(|c| c.trim().to_string()).collect()
}

/// What a Verification cell has in backticks, and whether each is an entry: the first one, and one after `;`, `,`, `or` or
/// `and`, with words before it or not. What is in parentheses explains the entry before it, and so does what follows it
/// without any of these.
fn quoted(cell: &str) -> Vec<(&str, bool)> {
    let mut found = Vec::new();
    let mut between = String::new();
    let mut depth = 0;
    for (k, text) in cell.split('`').enumerate() {
        if k % 2 == 0 {
            for c in text.chars() {
                match c {
                    '(' => depth += 1,
                    ')' => depth -= 1,
                    _ if depth <= 0 => between.push(c),
                    _ => {}
                }
            }
            continue;
        }
        let is_first = !found.iter().any(|(_, is_entry)| *is_entry);
        let is_next = between.contains([';', ',']) || matches!(between.trim(), "or" | "and");
        found.push((text, depth <= 0 && (is_first || is_next)));
        // What explains something in parentheses is no end of the entry.
        if depth <= 0 {
            between.clear();
        }
    }
    found
}

fn entry(text: &str) -> Option<Entry> {
    let after = |word: &str| text.strip_prefix(word).map(str::trim).filter(|rest| !rest.is_empty());
    if text == "TODO" {
        // What is to do is said after it, in plain text.
        return Some(Entry::Todo(String::new()));
    }
    if let Some(what) = after("TODO ") {
        return Some(Entry::Todo(what.to_string()));
    }
    if text == "review" || after("review:").is_some() {
        return Some(Entry::Review);
    }
    if let Some(command) = after("xtask ") {
        return Some(Entry::Xtask(command.to_string()));
    }
    if let Some(suite) = after("suite ") {
        return Some(Entry::Suite(suite.to_string()));
    }
    let is_name = |name: &str| {
        name.starts_with(|c: char| c.is_alphabetic() || c == '_')
            && name.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '\''))
    };
    if let Some(theorem) = after("theorem ") {
        return is_name(theorem).then(|| Entry::Theorem(theorem.to_string()));
    }
    is_name(text).then(|| Entry::Test(text.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR6: explanations in a Verification cell are not entries, and every entry is one.
    #[test]
    fn verification_cells_are_read() {
        for (cell, expected) in [
            ("`TODO a`", vec!["TODO a"]),
            (
                "`a`; `suite b/c`, `suite b/d` (as `e` says); `review: f`",
                vec!["a", "suite b/c", "suite b/d", "review: f"],
            ),
            ("`theorem A.b` or `xtask c` listing `D.e`", vec!["theorem A.b", "xtask c"]),
            ("`TODO theorem` statements in `lean/A.lean`; `review`", vec!["TODO theorem", "review"]),
            ("text first (`x`, `y`)", vec![]),
            // Words before an entry do not hide it.
            (
                "`a`; for curves `theorem B.c`, in `xtask d`; e (`f`, g), `h`",
                vec!["a", "theorem B.c", "xtask d", "h"],
            ),
            ("`a` (`b`; `c`) in `d`", vec!["a"]),
        ] {
            let entries: Vec<&str> =
                quoted(cell).into_iter().filter(|(_, is)| *is).map(|(text, _)| text).collect();
            assert_eq!(entries, expected, "in {cell}");
        }
    }

    /// spec 003 FR6: each kind of verification entry is told apart, and anything else is refused.
    #[test]
    fn verification_entries_are_read() {
        assert_eq!(entry("run_cases"), Some(Entry::Test("run_cases".into())));
        assert_eq!(entry("xtask gen --check"), Some(Entry::Xtask("gen --check".into())));
        assert_eq!(entry("suite test262/language"), Some(Entry::Suite("test262/language".into())));
        assert_eq!(entry("theorem A.b'"), Some(Entry::Theorem("A.b'".into())));
        assert_eq!(entry("review: the layout"), Some(Entry::Review));
        assert_eq!(entry("TODO theorem shapes"), Some(Entry::Todo("theorem shapes".into())));
        assert_eq!(entry("TODO"), Some(Entry::Todo(String::new())));
        for text in ["", "TODO ", "lean/A.lean", "two words", "theorem A.*"] {
            assert_eq!(entry(text), None, "for `{text}`");
        }
    }
}
