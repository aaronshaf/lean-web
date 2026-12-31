//! The names of operations that the standard's text can mean. “the length of _s_” is not an
//! operation called `length`.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;

use crate::file::{self, Item};
use crate::phrase::Phrasebook;
use crate::spec::{self, Spec};
use crate::term::Term;

/// Operations by name.
#[derive(Debug, Default)]
pub struct Names {
    /// Called with arguments: `ToString(_x_)`.
    operations: BTreeSet<String>,
    /// Syntax-directed: `BoundNames of |BindingList|`.
    directed: BTreeSet<String>,
    /// `msPerDay`: what an equation of the text gives a value.
    constants: BTreeSet<String>,
    /// The clauses of the edition, when the text is one that changes it, each with its lines as one.
    pub edition: BTreeMap<String, String>,
}

/// The state components of execution contexts (§9.4).
const COMPONENTS: &[&str] = &[
    "Function",
    "Realm",
    "ScriptOrModule",
    "LexicalEnvironment",
    "VariableEnvironment",
    "PrivateEnvironment",
    "Generator",
    // Of the proposal about `caller` and `arguments`.
    "Arguments",
];

/// Syntax-directed operations that no clause declares with a header.
const WITHOUT_HEADER: &[&str] = &["MV"];

/// Some lines of a text as one, with one space between two words.
pub fn on_one_line(lines: &[String]) -> String {
    lines.iter().flat_map(|line| line.split_whitespace()).collect::<Vec<_>>().join(" ")
}

/// The words of a heading, with the tags of the link around them: a proposal's leads to the clause that it changes.
pub fn linked(text: &str) -> (&str, &str, &str) {
    let of_link = || {
        let (open, rest) = text.split_at(text.starts_with("<a ").then(|| text.find('>'))?? + 1);
        Some((open, &rest[..rest.find("</a>")?], &rest[rest.find("</a>")?..]))
    };
    of_link().filter(|(.., close)| *close == "</a>" || *close == "</a></h1>").unwrap_or(("", text, ""))
}

/// What defines a constant, `<emu-eqn id="eqn-msPerDay" aoid="msPerDay">msPerDay = *86400000*<sub>𝔽</sub> = …</emu-eqn>`, or the same
/// with a line for each tag. The equations of functions, `abs(_x_)`, stand in sentences.
pub struct Constant<'a> {
    pub name: &'a str,
    pub equation: &'a str,
    /// The line with the equation, from the first, and what stands around it there.
    pub line: usize,
    pub around: (&'a str, &'static str),
}

/// The constant whose equation starts on the first of these lines.
pub fn constant(lines: &[String]) -> Option<Constant<'_>> {
    let line = lines.first()?.trim();
    let tag = line.starts_with("<emu-eqn ").then(|| line.split_inclusive('>').next())??;
    let name = spec::attribute(tag, "aoid")?;
    let end = "</emu-eqn>";
    let found = match &line[tag.len()..] {
        "" if lines.get(2)?.trim() == end => {
            Constant { name, equation: lines[1].trim(), line: 1, around: ("", "") }
        }
        rest => Constant { name, equation: rest.strip_suffix(end)?, line: 0, around: (tag, end) },
    };
    found.equation.strip_prefix(name)?.starts_with(" = ").then_some(found)
}

/// A function that an equation of the text defines: `EpochTimeToDayNumber(_t_) = floor(_t_ / ℝ(msPerDay))`, or with a line for each
/// case, `= 365 if …`.
pub struct Equation {
    pub name: String,
    pub params: Vec<String>,
    /// What stands after each `=`.
    pub values: Vec<String>,
    /// Whether no space stands there.
    pub is_tight: bool,
    /// How many lines of the text it has.
    pub lines: usize,
}

/// The equation that starts on the first of these lines, when it is one of a function.
pub fn equation(lines: &[String]) -> Option<Equation> {
    let open = lines.first()?.trim();
    let tag = open.starts_with("<emu-eqn ").then(|| open.split_inclusive('>').next())??;
    let name = spec::attribute(tag, "aoid")?;
    let (head, values, lines) = match open[tag.len()..].strip_suffix("</emu-eqn>") {
        Some(equation) => {
            let (head, value) = equation.split_once(" =")?;
            (head, vec![value], 1)
        }
        None => {
            let end = lines.iter().position(|line| line.trim() == "</emu-eqn>")?;
            let values = lines.get(2..end)?.iter().map(|line| line.trim().strip_prefix('='));
            (lines[1].trim(), values.collect::<Option<Vec<_>>>()?, end + 1)
        }
    };
    let params = head.strip_prefix(name)?.strip_prefix('(')?.strip_suffix(')')?;
    let param = |text: &str| Some(text.trim().strip_prefix('_')?.strip_suffix('_')?.to_string());
    let is_tight = values.first().is_some_and(|value| !value.starts_with(' '));
    let one = |value: &&str| {
        if is_tight { Some(value.to_string()) } else { Some(value.strip_prefix(' ')?.to_string()) }
    };
    Some(Equation {
        name: name.to_string(),
        params: params.split(',').map(param).collect::<Option<_>>()?,
        values: values.iter().map(one).collect::<Option<Vec<_>>>().filter(|values| !values.is_empty())?,
        is_tight,
        lines,
    })
}

impl Names {
    /// The operations that the standard's clauses declare, and those of the phrasebook.
    pub fn new(spec: &Spec, book: &Phrasebook) -> Result<Names> {
        let mut names = Names::default();
        names.directed.extend(WITHOUT_HEADER.iter().map(|n| n.to_string()));
        for clause in spec.all() {
            let tag = &spec.lines[clause.start];
            let is_directed = spec::attribute(tag, "type") == Some("sdo");
            let heading = spec.lines[clause.start..].iter().take(6).find_map(|line| {
                let text = line.trim();
                let text = linked(text.strip_prefix("<h1>").unwrap_or(text)).1;
                let text = text.strip_prefix("Static Semantics: ").unwrap_or(text);
                let text = text.strip_prefix("Runtime Semantics: ").unwrap_or(text);
                // An operation whose heading has only its name: `<h1>Runtime Semantics: StringIntlMV</h1>`.
                let alone = text.strip_suffix("</h1>").filter(|name| is_directed && !name.contains(' '));
                text.split_once(" (").map(|(name, _)| name).or(alone).map(str::to_string)
            });
            let shorthand = spec::attribute(tag, "aoid");
            match (heading, spec::attribute(tag, "type")) {
                (Some(name), Some("sdo")) => names.directed.insert(name),
                (Some(name), Some(kind)) if kind != "built-in function" => names.operations.insert(name),
                (Some(name), None) if shorthand.is_some() => names.operations.insert(name),
                _ => false,
            };
        }
        let equations =
            (0..spec.lines.len()).filter(|&i| spec.lines[i].trim_start().starts_with("<emu-eqn "));
        for lines in equations.map(|i| &spec.lines[i..]) {
            names.constants.extend(constant(lines).map(|found| found.name.to_string()));
            names.operations.extend(equation(lines).map(|found| found.name));
        }
        for (_, line) in &book.host {
            names.operations.insert(file::header(line)?.name);
        }
        for item in book.operations.iter().flat_map(|clause| &clause.items) {
            if let Item::Algorithm(header, _) = item {
                names.operations.insert(header.name.clone());
            }
        }
        Ok(names)
    }

    /// These and those of another text.
    pub fn with(mut self, other: Names) -> Names {
        self.operations.extend(other.operations);
        self.directed.extend(other.directed);
        self.constants.extend(other.constants);
        self.edition.extend(other.edition);
        self
    }

    /// Only these operations.
    #[cfg(test)]
    pub fn of(operations: &[&str]) -> Names {
        let operations = operations.iter().map(|name| name.to_string()).collect();
        Names { operations, ..Names::default() }
    }

    /// Whether an operation has rules for productions.
    pub fn has_rules(&self, name: &str) -> bool {
        self.directed.contains(name)
    }

    /// Whether every operation the term calls exists.
    pub fn know(&self, term: &Term) -> bool {
        let parts = term.parts();
        let known = match term {
            Term::Node("call" | "expand", _) => self.operations.contains(parts[0].text()),
            Term::Node("sdo", _) => self.directed.contains(parts[0].text()),
            Term::Node("constant", _) => self.constants.contains(parts[0].text()),
            Term::Node("prim", _) if parts[0].text() == "component" => {
                COMPONENTS.contains(&parts[1].parts()[1].parts()[0].text())
            }
            _ => true,
        };
        known && parts.iter().all(|part| self.know(part))
    }
}
