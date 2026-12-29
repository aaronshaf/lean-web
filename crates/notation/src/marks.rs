//! What makes a sentence true here that stands outside of the steps, tables and grammars (spec 010 FR12).
//!
//! In the layout such a sentence has a mark in front of its words, `<p>{{= Ecma.Terms.is_an_object}}Each instance of …`:
//!
//! | Mark | What it says |
//! |---|---|
//! | `Ecma.Terms.is_an_object, Ecma.Property` | These definitions and theorems of our Lean are what the sentence says. |
//! | `steps`, `steps sec-toobject` | The steps of its clause do it, or those of the clauses that are named. |
//! | `data`, `data table-x` | The data of its clause says it (facts, tables, grammar), or that of the ones that are named. |
//! | `words the ASCII word characters` | The phrasebook says what these words mean, and the steps that have them are read so. |
//! | `text ecma402#sup-date.prototype.tolocalestring` | Another text says it, which is one of the inputs: the section there. |
//! | `choice`, `choice sec-math.random` | It leaves something open, and `docs/open-points.md` says what is chosen there. |
//! | `issue descriptions-in-tables` | The text says something else elsewhere, and that page of `docs/spec-issues/` has it. |
//! | `reader` | It tells the reader something: it asks for nothing and defines nothing that is used. |
//! | `head` | It introduces what stands under it, which has its own unit. |
//! | `out <reason>` | It is not to be done, for a reason that is one of `REASONS`. |
//!
//! What rests on several of these has them all, with `; ` between them: `Ecma.Machine.isRecordOf; data table-iterator-record-fields`.
//!
//! Sentences that mean the same wherever they stand have their mark in the phrasebook, under `[sentences]`.
//!
//! `gen --check` looks for everything that a mark names. Whether it is the right mark is for a second agent to say, whose reading
//! `readings.txt` keeps with a number for the words, the mark and the Lean. When one of them changes, it has to be read again.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};

use crate::edition::{Edition, read, write};
use crate::phrase::Phrasebook;
use crate::spec::{self, Spec};

/// Why something that the text asks for is not to be done.
const REASONS: &[&str] = &["how long something takes is not part of what a program does"];

/// What a mark says.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mark {
    Lean(Vec<String>),
    Steps(Vec<String>),
    Data(Vec<String>),
    Words(String),
    Text(String),
    Choice(Vec<String>),
    Issue(Vec<String>),
    Reader,
    Head,
    Out(&'static str),
}

/// The marks of a sentence.
pub fn marks(text: &str) -> Result<Vec<Mark>> {
    let marks: Vec<Mark> = text.split("; ").map(Mark::read).collect::<Result<_>>()?;
    let is_alone = |mark: &Mark| matches!(mark, Mark::Reader | Mark::Head | Mark::Out(_));
    ensure!(
        marks.len() == 1 || !marks.iter().any(is_alone),
        "`{text}` says that there is nothing to do, and what does it"
    );
    Ok(marks)
}

impl Mark {
    fn read(text: &str) -> Result<Mark> {
        let (word, rest) = text.split_once(' ').unwrap_or((text, ""));
        let names =
            || rest.split(", ").filter(|name| !name.is_empty()).map(str::to_string).collect::<Vec<_>>();
        Ok(match word {
            "steps" => Mark::Steps(names()),
            "data" => Mark::Data(names()),
            "words" if !rest.is_empty() => Mark::Words(rest.to_string()),
            "text" => Mark::Text(rest.to_string()),
            "choice" => Mark::Choice(names()),
            "issue" if !rest.is_empty() => Mark::Issue(names()),
            "reader" if rest.is_empty() => Mark::Reader,
            "head" if rest.is_empty() => Mark::Head,
            "out" => {
                let reason = REASONS.iter().find(|reason| **reason == rest);
                Mark::Out(reason.with_context(|| format!("no reason to leave something out: `{rest}`"))?)
            }
            _ => {
                let names: Vec<String> = text.split(", ").map(str::to_string).collect();
                let is_name = |name: &String| name.contains('.') && !name.contains(' ');
                ensure!(names.iter().all(is_name), "not a mark: `{text}`");
                Mark::Lean(names)
            }
        })
    }

    /// The ids of the text that it names.
    pub fn ids(&self) -> &[String] {
        match self {
            Mark::Steps(ids) | Mark::Data(ids) | Mark::Choice(ids) => ids,
            _ => &[],
        }
    }
}

/// The definitions and theorems of the project's Lean by their whole names, each with its comment and what it states.
#[derive(Default)]
pub struct Declarations {
    by_name: BTreeMap<String, String>,
}

/// The words that declare something.
const DECLARE: &[&str] =
    &["theorem", "def", "structure", "inductive", "abbrev", "instance", "class", "opaque"];

impl Declarations {
    /// Read the Lean under a directory, without what is generated.
    pub fn of(root: &Path) -> Result<Declarations> {
        let mut out = Declarations::default();
        let mut open = vec![root.to_path_buf()];
        while let Some(directory) = open.pop() {
            let entries =
                std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?;
            for entry in entries {
                let path = entry?.path();
                if path.is_dir() && !path.ends_with("Gen") {
                    open.push(path);
                } else if path.extension().is_some_and(|end| end == "lean") {
                    out.add(&read(&path)?);
                }
            }
        }
        Ok(out)
    }

    /// The declarations of a file.
    fn add(&mut self, text: &str) {
        let lines: Vec<&str> = text.lines().collect();
        // The namespaces and sections that are open; a section adds nothing to a name.
        let mut open: Vec<Option<&str>> = Vec::new();
        let mut comment: Option<usize> = None;
        let mut i = 0;
        while i < lines.len() {
            let start = i;
            let line = lines[i];
            i += 1;
            if line.starts_with("/-") {
                if line.starts_with("/--") {
                    comment = Some(start);
                }
                while i < lines.len() && !lines[i - 1].contains("-/") {
                    i += 1;
                }
                continue;
            }
            let mut words = line.split_whitespace();
            match (words.next(), words.next()) {
                (Some("namespace"), name) => {
                    open.push(name);
                    continue;
                }
                (Some("section" | "mutual"), _) => {
                    open.push(None);
                    continue;
                }
                (Some("end"), _) if line.starts_with("end") => {
                    open.pop();
                    continue;
                }
                _ => {}
            }
            // Attributes and modifiers stand in front.
            let words: Vec<&str> = line.split_whitespace().collect();
            let declares =
                words.iter().position(|word| DECLARE.contains(word)).filter(|_| !line.starts_with(' '));
            let name = declares.and_then(|at| words.get(at + 1)).copied().unwrap_or_default();
            let name = name.split(['(', '{', '[', ':']).next().unwrap_or_default();
            let Some(at) = declares.filter(|_| !name.is_empty()) else {
                if !line.starts_with('@') {
                    comment = None;
                }
                continue;
            };
            let prefix: String = open.iter().flatten().map(|name| format!("{name}.")).collect();
            let whole = format!("{prefix}{name}");
            // It goes on over empty lines, up to the next line that is not indented.
            let is_next = |line: &str| !line.is_empty() && !line.starts_with([' ', '\t']);
            let end = (i..lines.len()).find(|&j| is_next(lines[j])).unwrap_or(lines.len());
            let first = comment.take().unwrap_or(start);
            let mut said = lines[first..end].join("\n");
            // A theorem is what it states, however it is proved.
            let before: usize = lines[first..start].iter().map(|line| line.len() + 1).sum();
            if words[at] == "theorem"
                && let Some(proof) = proof_of(&said[before..])
            {
                said.truncate(before + proof);
            }
            let said = said.trim_end().to_string();
            // Constructors and fields have names of their own.
            if matches!(words[at], "structure" | "inductive" | "class") {
                for (name, said) in members(&lines[i..end]) {
                    self.by_name.insert(format!("{whole}.{name}"), format!("{line}\n{said}"));
                }
            }
            self.by_name.insert(whole, said);
        }
    }

    /// What a declaration says.
    pub fn said(&self, name: &str) -> Option<&str> {
        self.by_name.get(name).map(String::as_str)
    }
}

/// Where the proof of a theorem starts: at the first `:=` that is in no brackets, unlike that of `(M := M)`.
fn proof_of(statement: &str) -> Option<usize> {
    let mut depth = 0_usize;
    for (i, c) in statement.char_indices() {
        match c {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth = depth.saturating_sub(1),
            ':' if depth == 0 && statement[i..].starts_with(":=") => return Some(i),
            _ => {}
        }
    }
    None
}

/// The fields or constructors among the lines of a declaration, each with its lines and its comment.
fn members(lines: &[&str]) -> Vec<(String, String)> {
    let mut starts: Vec<(usize, &str)> = Vec::new();
    let mut comment = None;
    let mut is_in_comment = false;
    for (i, line) in lines.iter().enumerate() {
        if is_in_comment {
            is_in_comment = !line.contains("-/");
            continue;
        }
        let Some(inner) = line.strip_prefix("  ").filter(|inner| !inner.starts_with(' ')) else { continue };
        if inner.starts_with("/-") {
            comment = Some(i);
            is_in_comment = !line.contains("-/");
            continue;
        }
        let inner = inner.trim_start_matches("| ");
        let is_of_name = |c: char| c.is_alphanumeric() || "_?!'".contains(c);
        let name = &inner[..inner.find(|c: char| !is_of_name(c)).unwrap_or(inner.len())];
        if !name.is_empty() {
            starts.push((comment.take().unwrap_or(i), name));
        }
    }
    let ends = starts.iter().skip(1).map(|(start, _)| *start).chain([lines.len()]);
    let said = |((start, name), end): (&(usize, &str), usize)| {
        (name.to_string(), lines[*start..end].join("\n").trim_end().to_string())
    };
    starts.iter().zip(ends).map(said).collect()
}

/// Everything that marks can name.
pub struct Known {
    lean: Declarations,
    /// The clauses and tables of the text, by their ids, with the number of the clause.
    ids: BTreeMap<String, String>,
    /// The inputs of the project, each with where it is.
    inputs: BTreeMap<String, PathBuf>,
    /// The sections of ECMA-262 that `docs/open-points.md` has a row for.
    choices: BTreeSet<String>,
    /// The pages of `docs/spec-issues/`.
    issues: BTreeSet<String>,
    /// What the phrases of the phrasebook mean, by their words.
    words: BTreeMap<String, Vec<String>>,
}

impl Known {
    pub fn new(
        root: &Path,
        spec: &Spec,
        book: &Phrasebook,
        inputs: BTreeMap<String, PathBuf>,
    ) -> Result<Known> {
        let mut ids = BTreeMap::new();
        for clause in spec.all() {
            ids.insert(clause.id.clone(), clause.number.clone());
            for line in &spec.lines[clause.start..clause.end] {
                let tag = line.trim_start();
                if let Some(id) = spec::attribute(tag, "id").filter(|_| tag.starts_with("<emu-table")) {
                    ids.insert(id.to_string(), clause.number.clone());
                }
            }
        }
        let choices = sections_of_rows(&read(&root.join("docs/open-points.md"))?);
        let mut issues = BTreeSet::new();
        for entry in std::fs::read_dir(root.join("docs/spec-issues")).context("reading docs/spec-issues")? {
            let name = entry?.file_name().to_string_lossy().into_owned();
            issues.extend(name.strip_suffix(".md").map(str::to_string));
        }
        let mut words: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for phrase in &book.phrases {
            words
                .entry(phrase.text.clone())
                .or_default()
                .push(format!("{}: {:?}", phrase.text, phrase.pattern));
        }
        Ok(Known { lean: Declarations::of(&root.join("lean"))?, ids, inputs, choices, issues, words })
    }

    /// Fail unless the marks of a sentence in a clause name what there is.
    pub fn check(&self, marks: &[Mark], clause: &str) -> Result<()> {
        marks.iter().try_for_each(|mark| self.check_one(mark, clause))
    }

    fn check_one(&self, mark: &Mark, clause: &str) -> Result<()> {
        for id in mark.ids() {
            ensure!(self.ids.contains_key(id), "the text has no `{id}`");
        }
        match mark {
            Mark::Lean(names) => {
                for name in names {
                    ensure!(self.lean.said(name).is_some(), "no Lean is called `{name}`");
                }
            }
            Mark::Words(words) => {
                ensure!(self.words.contains_key(words), "the phrasebook has no words `{words}`");
            }
            Mark::Text(section) => {
                let (name, id) =
                    section.split_once('#').with_context(|| format!("no section of a text: `{section}`"))?;
                let input = self.inputs.get(name).with_context(|| format!("no input is called `{name}`"))?;
                ensure!(has_section(input, id)?, "{name} has no section `{id}`");
            }
            Mark::Issue(pages) => {
                for page in pages {
                    ensure!(self.issues.contains(page), "docs/spec-issues has no page `{page}`");
                }
            }
            Mark::Choice(ids) => {
                let own = [clause.to_string()];
                for id in if ids.is_empty() { &own[..] } else { ids } {
                    let number = self.ids.get(id).with_context(|| format!("the text has no `{id}`"))?;
                    let is_open = self.choices.contains(number);
                    ensure!(is_open, "docs/open-points.md says nothing about §{number}, `{id}`");
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// A number for the words of a sentence, its mark and the Lean that it names.
    pub fn number(&self, says: &str, text: &str, marks: &[Mark]) -> u64 {
        let mut all = format!("{says}\n{text}");
        self.lean_of(marks).iter().for_each(|said| all += &format!("\n{said}"));
        // FNV-1a
        all.bytes()
            .fold(0xCBF2_9CE4_8422_2325, |hash, byte| (hash ^ u64::from(byte)).wrapping_mul(0x100_0000_01B3))
    }

    /// The Lean that marks name, and the meaning of the words.
    pub fn lean_of(&self, marks: &[Mark]) -> Vec<&str> {
        let of = |mark: &Mark| -> Vec<&str> {
            match mark {
                Mark::Lean(names) => names.iter().filter_map(|name| self.lean.said(name)).collect(),
                Mark::Words(words) => {
                    self.words.get(words).into_iter().flatten().map(String::as_str).collect()
                }
                _ => vec![],
            }
        };
        marks.iter().flat_map(of).collect()
    }
}

/// The sections of ECMA-262 in the first cells of the rows of `docs/open-points.md`: `| §6.1.6.1.3 Number::exponentiate, §21.3.2.27 Math.pow |`,
/// `| Annex B.3.6 [[IsHTMLDDA]] |`, `| Longest String, in code units (§6.1.4) |`. The rows for the texts of a sub-project stand under headings of
/// their own, whose words name it: “Where the texts that `subprojects/fonts/` follows leave a choice”.
fn sections_of_rows(text: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut is_ours = true;
    for line in text.lines() {
        let Some(cell) = line.strip_prefix("| ").and_then(|line| line.split(" |").next()) else {
            is_ours = line.starts_with('#') || is_ours && !line.contains("`subprojects/");
            continue;
        };
        if !is_ours {
            continue;
        }
        for (at, start) in cell.match_indices('§').chain(cell.match_indices("Annex ")) {
            let rest = &cell[at + start.len()..];
            let end = rest.find(|c: char| !c.is_ascii_alphanumeric() && c != '.').unwrap_or(rest.len());
            out.insert(rest[..end].trim_end_matches('.').to_string());
        }
    }
    out
}

/// Whether one of the pages of an input has an element with this id.
fn has_section(input: &Path, id: &str) -> Result<bool> {
    let quoted = [format!("id=\"{id}\""), format!("id={id} "), format!("id={id}>")];
    let mut open = vec![input.to_path_buf()];
    while let Some(path) = open.pop() {
        if path.is_dir() {
            for entry in std::fs::read_dir(&path).with_context(|| format!("reading {}", path.display()))? {
                open.push(entry?.path());
            }
        } else if path.extension().is_some_and(|end| end == "html") {
            let text = read(&path)?;
            if quoted.iter().any(|id| text.contains(id)) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Who has read which sentence: `sec-object-type/definition-1 0123456789abcdef machine`. One of the phrasebook has its line as its name
/// there, with `_` for a space.
#[derive(Default)]
pub struct Readings(BTreeMap<String, (u64, String)>);

const HEAD: &str = "\
# The sentences outside of lists whose mark a second agent has read: the unit, the number of the words, the mark and the Lean that it
# named then, and the lane of the reader. `notation read --by <lane> <unit> …` writes it. When the number of a sentence changes, it has
# to be read again. A sentence of the phrasebook has its words as its name.
";

impl Readings {
    pub fn of(edition: &Edition) -> Result<Readings> {
        let path = edition.data.join("readings.txt");
        if !path.is_file() {
            return Ok(Readings::default());
        }
        let mut out = BTreeMap::new();
        for line in read(&path)?.lines().filter(|line| !line.starts_with('#')) {
            let parts: Vec<&str> = line.split(' ').collect();
            let [unit, number, lane] = parts.as_slice() else { bail!("not a reading: {line}") };
            let number = u64::from_str_radix(number, 16).with_context(|| format!("not a number: {line}"))?;
            out.insert(unit.to_string(), (number, lane.to_string()));
        }
        Ok(Readings(out))
    }

    pub fn write(&self, edition: &Edition) -> Result<()> {
        let mut text = HEAD.to_string();
        for (unit, (number, lane)) in &self.0 {
            text += &format!("{unit} {number:016x} {lane}\n");
        }
        write(&edition.data.join("readings.txt"), &text)
    }

    /// Whether somebody has read the unit as it is.
    pub fn has(&self, unit: &str, number: u64) -> bool {
        self.0.get(unit).is_some_and(|(read, _)| *read == number)
    }

    pub fn add(&mut self, unit: &str, number: u64, lane: &str) {
        self.0.insert(unit.to_string(), (number, lane.to_string()));
    }

    /// What it has a reading of that is not there any more.
    pub fn gone(&self, there: &BTreeSet<String>) -> Vec<&str> {
        self.0.keys().filter(|unit| !there.contains(*unit)).map(String::as_str).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR12: a mark says what a sentence is tied to, and anything else is refused.
    #[test]
    fn marks_are_read() {
        let lean = |names: &[&str]| Mark::Lean(names.iter().map(|name| name.to_string()).collect());
        assert_eq!(Mark::read("Ecma.a, Ecma.B.c").expect("it is one"), lean(&["Ecma.a", "Ecma.B.c"]));
        assert_eq!(Mark::read("steps").expect("it is one"), Mark::Steps(vec![]));
        assert_eq!(Mark::read("data table-a").expect("it is one"), Mark::Data(vec!["table-a".to_string()]));
        assert_eq!(
            Mark::read("words the $x, or $y").expect("it is one"),
            Mark::Words("the $x, or $y".to_string())
        );
        assert_eq!(
            Mark::read("issue a, b").expect("it is one"),
            Mark::Issue(vec!["a".to_string(), "b".to_string()])
        );
        assert_eq!(Mark::read("reader").expect("it is one"), Mark::Reader);
        assert_eq!(marks("Ecma.a; data table-a").expect("they are two").len(), 2);
        for text in
            ["nothing", "reader of it", "out because", "Ecma.a and Ecma.b", "", "steps; reader", "issue"]
        {
            assert!(marks(text).is_err(), "{text}");
        }
    }

    /// spec 010 FR12: a mark can name a theorem, a definition, a constructor and a field by its whole name, and what a theorem says is
    /// its statement with its comment, not its proof.
    #[test]
    fn declarations_have_their_whole_names() {
        let mut lean = Declarations::default();
        lean.add(
            "/-!\n# A file\n-/\nnamespace A.B\n\n/-- One. -/\ninductive C where\n  /-- D. -/\n  | d (n : Nat)\n  | e\n\nsection\n\n\
             /-- It is\nso. -/\n@[simp]\ntheorem f (n : Nat) :\n    n = n := by\n  rfl\n\nend\n\n/-- `x` -/\nstructure G where\n  h : Nat\n\n\
             \x20 /-- It is\n  no field. -/\n  k : Nat\n\nend A.B\n\ndef top : Nat := 1\n",
        );
        for name in ["A.B.C", "A.B.C.d", "A.B.C.e", "A.B.f", "A.B.G", "A.B.G.h", "A.B.G.k", "top"] {
            assert!(lean.said(name).is_some(), "{name}");
        }
        assert_eq!(lean.said("A.B.f"), Some("/-- It is\nso. -/\n@[simp]\ntheorem f (n : Nat) :\n    n = n"));
        assert_eq!(lean.said("top"), Some("def top : Nat := 1"));
        // An argument by its name is no proof: the statement goes on after it.
        lean.add("theorem g (h : F (M := M) = ⟨1, by simp (config := {})⟩) :\n    F (M := M) = 2 := by\n  simp (config := {})\n");
        assert_eq!(
            lean.said("g"),
            Some("theorem g (h : F (M := M) = ⟨1, by simp (config := {})⟩) :\n    F (M := M) = 2")
        );
        // A field is itself with its comment, whatever stands beside it.
        assert_eq!(lean.said("A.B.G.h"), Some("structure G where\n  h : Nat"));
        assert_eq!(lean.said("A.B.G.k"), Some("structure G where\n  /-- It is\n  no field. -/\n  k : Nat"));
        assert_eq!(lean.said("A.B.G.no"), None);
        assert_eq!(lean.said("A.B.top"), None);
    }

    /// spec 010 FR12: what a mark names has to be there: Lean, a clause or a table, an entry of the open points, a page about the text, an
    /// input, words of the phrasebook. Its number changes with the words, the mark and the Lean.
    #[test]
    fn marks_name_what_there_is() {
        let other = std::env::temp_dir().join(format!("notation-marks-{}", std::process::id()));
        std::fs::create_dir_all(other.join("spec")).expect("a directory for a page");
        std::fs::write(other.join("spec/page.html"), "<h1 id=\"sec-x\">X</h1>").expect("it is written");
        // A section of another text is none of this one, whatever its row begins with, and neither is one in another column.
        let rows = "## Limits\n\n| §4.1.2 Something | see §4.1 |\n| Longest (§4.3) | … |\n\n## Fonts\n\nThose of `subprojects/fonts/`.\n\n\
                    | §4.1 A thing | … |\n| #5177 §4.1, `random` | … |\n\n## Dates\n\n| Annex B.2 A date | … |\n";
        let known = |lean_text: &str| {
            let mut lean = Declarations::default();
            lean.add(lean_text);
            let ids = [("sec-a", "4.1"), ("sec-b", "4.1.2"), ("table-c", "4.1")];
            Known {
                lean,
                ids: ids.map(|(id, number)| (id.to_string(), number.to_string())).into(),
                inputs: BTreeMap::from([("other".to_string(), other.clone())]),
                choices: sections_of_rows(rows),
                issues: BTreeSet::from(["a-page".to_string()]),
                words: BTreeMap::from([("the thing".to_string(), vec!["$x".to_string()])]),
            }
        };
        let first = known("theorem a : 1 = 1 := rfl\ndef A.b := 2\n");
        let says = |text: &str| first.check(&marks(text).expect("it is a mark"), "sec-a").is_ok();
        for text in [
            "A.b",
            "steps sec-b",
            "data table-c",
            "words the thing",
            "text other#sec-x",
            "choice sec-b",
            "steps; issue a-page",
            "reader",
        ] {
            assert!(says(text), "{text}");
        }
        for text in [
            "A.c",
            "A.b, A.c",
            "steps sec-c",
            "data table-d",
            "words a thing",
            "text another#sec-x",
            "text other#sec-y",
            "choice",
            "issue another-page",
            "steps; A.c",
        ] {
            assert!(!says(text), "{text}");
        }
        assert_eq!(sections_of_rows(rows), BTreeSet::from(["4.1.2", "4.3", "B.2"].map(str::to_string)));
        std::fs::remove_dir_all(&other).expect("it is there");
        let number = |known: &Known, says: &str, text: &str| {
            known.number(says, text, &marks(text).expect("it is a mark"))
        };
        let same = number(&first, "It is so.", "A.b");
        assert_eq!(same, number(&known("def A.b := 2\ndef c := 3\n"), "It is so.", "A.b"));
        assert_ne!(same, number(&known("def A.b := 3\n"), "It is so.", "A.b"));
        assert_ne!(same, number(&first, "It is not so.", "A.b"));
        assert_ne!(same, number(&first, "It is so.", "steps"));
    }
}
