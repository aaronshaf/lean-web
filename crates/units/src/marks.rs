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
//! | `reader` | It explains something to the person who reads: it asks for nothing and defines nothing that is used. |
//! | `head` | It introduces what stands under it, which has its own unit. |
//! | `out <reason>` | It is not to be done, for a reason that is one of `REASONS`. |
//!
//! What rests on several of these has them all, with `; ` between them: `Ecma.Machine.isRecordOf; data table-iterator-record-fields`.
//!
//! Sentences that mean the same wherever they stand have their mark in the phrasebook, under `[sentences]`.
//!
//! `gen --check` looks for everything that a mark names (`known.rs`). Whether it is the right mark is for a second agent to say, whose
//! reading `readings.txt` keeps with a number for the words, the mark and the Lean. When one of them changes, it has to be read again.
//!
//! Nothing here is about one text only: a sub-project's own document can have such marks, too.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context, Result, bail, ensure};

/// Why something that the text asks for is not to be done.
const REASONS: &[&str] = &[
    "how long something takes is not part of what a program does",
    "it says how standards are to be written",
    "it says what others may consider",
];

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

/// The definitions and theorems of the project's Lean by their whole names, each with its comment and what it states. The hypotheses that it
/// has from its sections stand in front.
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
    pub fn add(&mut self, text: &str) {
        let lines: Vec<&str> = text.lines().collect();
        // The namespaces and sections that are open; a section adds nothing to a name.
        let mut open: Vec<Scope> = vec![Scope::default()];
        // What `include … in` and `omit … in` say of the next declaration.
        let (mut included, mut omitted): (Vec<String>, Vec<String>) = (vec![], vec![]);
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
                    open.push(Scope { name: name.map(str::to_string), ..Scope::default() });
                    continue;
                }
                (Some("section" | "mutual"), _) => {
                    open.push(Scope::default());
                    continue;
                }
                (Some("end"), _) if line.starts_with("end") => {
                    open.pop();
                    continue;
                }
                (Some(first @ ("variable" | "include" | "omit")), _) if !line.starts_with(' ') => {
                    i += lines[i..].iter().take_while(|line| line.starts_with(' ')).count();
                    let said = lines[start..i].join("\n");
                    let said = said[first.len()..].trim();
                    let scope = open.last_mut().expect("the file itself is one");
                    let names = |said: &str| said.split_whitespace().map(str::to_string).collect::<Vec<_>>();
                    match (first, said.strip_suffix(" in")) {
                        ("variable", None) => scope.variables.extend(binders(said)),
                        ("include", None) => scope.included.extend(names(said)),
                        ("omit", None) => scope.omitted.extend(names(said)),
                        ("include", Some(said)) => included.extend(names(said)),
                        ("omit", Some(said)) => omitted.extend(names(said)),
                        _ => {}
                    }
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
            let prefix: String =
                open.iter().filter_map(|scope| scope.name.as_ref()).map(|name| format!("{name}.")).collect();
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
            // `include` is about theorems only: a definition has the variables that it names.
            if words[at] == "theorem" {
                included.extend(open.iter().flat_map(|scope| scope.included.iter().cloned()));
                omitted.extend(open.iter().flat_map(|scope| scope.omitted.iter().cloned()));
                included.retain(|name| !omitted.contains(name));
            } else {
                included.clear();
            }
            let variables: Vec<&Variable> = open.iter().flat_map(|scope| scope.variables.iter()).collect();
            let front = front(&variables, &included, &said[before..]);
            (included, omitted) = (vec![], vec![]);
            let said = format!("{front}{said}");
            // Constructors and fields have names of their own.
            if matches!(words[at], "structure" | "inductive" | "class") {
                for (name, said) in members(&lines[i..end]) {
                    self.by_name.insert(format!("{whole}.{name}"), format!("{front}{line}\n{said}"));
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

/// A namespace or a section that is open, with what it adds to the declarations in it.
#[derive(Default)]
struct Scope {
    name: Option<String>,
    variables: Vec<Variable>,
    included: Vec<String>,
    omitted: Vec<String>,
}

/// One of the brackets after `variable`: `{α β : Type}`, `(h : 0 < n)`, `[DecidableEq α]`.
struct Variable {
    names: Vec<String>,
    text: String,
}

/// The names in a piece of Lean.
fn words_of(text: &str) -> BTreeSet<&str> {
    text.split(|c: char| !c.is_alphanumeric() && !"_?!'".contains(c))
        .filter(|word| !word.is_empty())
        .collect()
}

/// The brackets of a line `variable …`. One without a type only says how a variable that is there is given.
fn binders(said: &str) -> Vec<Variable> {
    let (mut out, mut depth, mut start) = (Vec::new(), 0_usize, 0);
    for (i, c) in said.char_indices() {
        if "({[⦃".contains(c) {
            if depth == 0 {
                start = i;
            }
            depth += 1;
        } else if ")}]⦄".contains(c) {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                let text = &said[start..i + c.len_utf8()];
                let names = text.split_once(" : ").map(|(names, _)| words_of(names)).unwrap_or_default();
                if text.starts_with('[') || !names.is_empty() {
                    let names = names.into_iter().map(str::to_string).collect();
                    out.push(Variable { names, text: text.to_string() });
                }
            }
        }
    }
    out
}

/// What a declaration has from its sections and does not say itself, in a line of its own: what is included, the instances for what it
/// names, and what the types of these name. Another variable is in its statement by its name.
fn front(all: &[&Variable], included: &[String], statement: &str) -> String {
    // A variable hides those of its name before it.
    let is_hidden = |i: usize, name: &String| all[i + 1..].iter().any(|later| later.names.contains(name));
    let is_there = |i: usize| all[i].names.is_empty() || all[i].names.iter().any(|name| !is_hidden(i, name));
    let there: Vec<&Variable> = (0..all.len()).filter(|&i| is_there(i)).map(|i| all[i]).collect();
    let of_types = |variable: &Variable| -> Vec<String> {
        let words = words_of(&variable.text);
        there
            .iter()
            .flat_map(|other| &other.names)
            .filter(|name| words.contains(name.as_str()))
            .cloned()
            .collect()
    };
    // The names in the statement, and those that are asked for.
    let mut known: BTreeSet<String> = words_of(statement).into_iter().map(str::to_string).collect();
    let mut asked: BTreeSet<String> = included.iter().cloned().collect();
    let mut has = vec![false; there.len()];
    loop {
        let before = asked.len() + has.iter().filter(|has| **has).count();
        known.extend(asked.iter().cloned());
        for (has, variable) in has.iter_mut().zip(&there) {
            let is_instance =
                variable.text.starts_with('[') && of_types(variable).iter().all(|name| known.contains(name));
            if is_instance || variable.names.iter().any(|name| asked.contains(name)) {
                *has = true;
                asked.extend(of_types(variable));
            }
        }
        if asked.len() + has.iter().filter(|has| **has).count() == before {
            break;
        }
    }
    let texts: Vec<&str> =
        there.iter().zip(&has).filter(|(_, has)| **has).map(|(v, _)| v.text.as_str()).collect();
    if texts.is_empty() { String::new() } else { format!("variable {}\n", texts.join(" ")) }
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

/// A number for a text, which is another one when the text is (FNV-1a). A reading keeps that of what was read.
pub fn number_of(text: &str) -> u64 {
    text.bytes()
        .fold(0xCBF2_9CE4_8422_2325, |hash, byte| (hash ^ u64::from(byte)).wrapping_mul(0x100_0000_01B3))
}

/// The text of a file.
fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

/// Write a file.
fn write(path: &Path, text: &str) -> Result<()> {
    std::fs::write(path, text).with_context(|| format!("writing {}", path.display()))
}

/// Who has read which sentence: `sec-object-type/definition-1 0123456789abcdef machine`. One of the phrasebook has its line as its name
/// there, with `_` for a space.
#[derive(Default)]
pub struct Readings(BTreeMap<String, (u64, String)>);

/// The words at the top of `readings.txt`.
const HEAD: &str = "\
# The sentences outside of lists whose mark a second agent has read: the unit, the number of the words, the mark and the Lean that it
# named then, and the lane of the reader. `notation read --by <lane> <unit> …` writes it. When the number of a sentence changes, it has
# to be read again. A sentence of the phrasebook has its words as its name.
";

impl Readings {
    /// The readings in the directory of a text.
    pub fn at(data: &Path) -> Result<Readings> {
        let path = data.join("readings.txt");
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

    /// Write them into the directory of a text.
    pub fn write(&self, data: &Path) -> Result<()> {
        self.write_with(data, HEAD)
    }

    /// The same, with other words at the top.
    pub fn write_with(&self, data: &Path, head: &str) -> Result<()> {
        let mut text = head.to_string();
        for (unit, (number, lane)) in &self.0 {
            text += &format!("{unit} {number:016x} {lane}\n");
        }
        write(&data.join("readings.txt"), &text)
    }

    /// Whether somebody has read the unit as it is.
    pub fn has(&self, unit: &str, number: u64) -> bool {
        self.0.get(unit).is_some_and(|(read, _)| *read == number)
    }

    /// Whether somebody has read the unit when it said or meant something else.
    pub fn had(&self, unit: &str, number: u64) -> bool {
        self.0.get(unit).is_some_and(|(read, _)| *read != number)
    }

    /// Say that a lane has read the unit as it is.
    pub fn add(&mut self, unit: &str, number: u64, lane: &str) {
        self.0.insert(unit.to_string(), (number, lane.to_string()));
    }

    /// Take out what is not there any more.
    pub fn keep(&mut self, there: &BTreeSet<String>) {
        self.0.retain(|unit, _| there.contains(unit));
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

    /// spec 010 FR12: what a section adds to a declaration is in what it says, so that a hypothesis that changes has it read again: what is
    /// included, the instances for what it names, and what the types of these name.
    #[test]
    fn hypotheses_of_a_section_are_said() {
        let mut lean = Declarations::default();
        lean.add(
            "namespace A\n\nvariable {α β : Type} [Inhabited α] {n : Nat}\n\nsection\nvariable (h : 0 < n)\n  (h' : n < 9)\ninclude h\n\n\
             /-- Of `α`. -/\ntheorem f : True := trivial\n\nomit h in\ntheorem g : n = n := rfl\n\ntheorem k (a : α) : a = a := rfl\n\n\
             def d : Nat := n\n\nend\n\ntheorem l : True := trivial\n\nstructure S where\n  a : α\n\nend A\n",
        );
        let said = |name: &str| lean.said(name).expect("it is there").to_string();
        assert_eq!(said("A.f"), "variable {n : Nat} (h : 0 < n)\n/-- Of `α`. -/\ntheorem f : True");
        assert_eq!(said("A.g"), "theorem g : n = n");
        assert_eq!(
            said("A.k"),
            "variable {α β : Type} [Inhabited α] {n : Nat} (h : 0 < n)\ntheorem k (a : α) : a = a"
        );
        assert_eq!(said("A.d"), "def d : Nat := n");
        assert_eq!(said("A.l"), "theorem l : True");
        assert_eq!(said("A.S.a"), "variable {α β : Type} [Inhabited α]\nstructure S where\n  a : α");
    }

    /// spec 010 FR12: a reading is of the words, the mark and the Lean as they were, and is kept until they change.
    #[test]
    fn readings_are_of_what_was_read() {
        let data = std::env::temp_dir().join(format!("notation-readings-{}", std::process::id()));
        std::fs::create_dir_all(&data).expect("a directory for a text");
        assert!(!Readings::at(&data).expect("there are none").has("a/prose-1", 1));
        let mut readings = Readings::default();
        let number = number_of("It is so.");
        readings.add("a/prose-1", number, "machine");
        readings.add("b/prose-1", 2, "parser");
        readings.write(&data).expect("they are written");
        let mut back = Readings::at(&data).expect("they are read");
        assert!(back.has("a/prose-1", number) && !back.had("a/prose-1", number));
        let other = number_of("It is not so.");
        assert!(
            !back.has("a/prose-1", other) && back.had("a/prose-1", other) && !back.had("c/prose-1", other)
        );
        let there = BTreeSet::from(["a/prose-1".to_string()]);
        assert_eq!(back.gone(&there), ["b/prose-1"]);
        back.keep(&there);
        assert!(back.gone(&there).is_empty() && back.has("a/prose-1", number));
        std::fs::remove_dir_all(&data).expect("it is there");
    }
}
