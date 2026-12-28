//! The names of operations that the standard's text can mean. “the length of _s_” is not an
//! operation called `length`.

use std::collections::BTreeSet;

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
];

/// Syntax-directed operations that no clause declares with a header.
const WITHOUT_HEADER: &[&str] = &["MV"];

/// The equation of a line that defines a constant, `<emu-eqn id="eqn-msPerDay" aoid="msPerDay">msPerDay =
/// *86400000*<sub>𝔽</sub> = …</emu-eqn>`: its tag, the constant's name and the equation. The equations of
/// functions, `abs(_x_)`, stand in sentences.
pub fn constant(line: &str) -> Option<(&str, &str, &str)> {
    let line = line.trim();
    let open = line.starts_with("<emu-eqn ").then(|| line.find('>'))??;
    let (tag, rest) = line.split_at(open + 1);
    let equation = rest.strip_suffix("</emu-eqn>")?;
    let name = spec::attribute(tag, "aoid")?;
    equation.strip_prefix(name)?.starts_with(" = ").then_some((tag, name, equation))
}

impl Names {
    /// The operations that the standard's clauses declare, and those of the phrasebook.
    pub fn new(spec: &Spec, book: &Phrasebook) -> Result<Names> {
        let mut names = Names::default();
        names.directed.extend(WITHOUT_HEADER.iter().map(|n| n.to_string()));
        for clause in spec.all() {
            let tag = &spec.lines[clause.start];
            let heading = spec.lines[clause.start..].iter().take(6).find_map(|line| {
                let text = line.trim();
                let text = text.strip_prefix("<h1>").unwrap_or(text);
                let text = text.strip_prefix("Static Semantics: ").unwrap_or(text);
                let text = text.strip_prefix("Runtime Semantics: ").unwrap_or(text);
                text.split_once(" (").map(|(name, _)| name.to_string())
            });
            let shorthand = spec::attribute(tag, "aoid");
            match (heading, spec::attribute(tag, "type")) {
                (Some(name), Some("sdo")) => names.directed.insert(name),
                (Some(name), Some(kind)) if kind != "built-in function" => names.operations.insert(name),
                (Some(name), None) if shorthand.is_some() => names.operations.insert(name),
                _ => false,
            };
        }
        names
            .constants
            .extend(spec.lines.iter().filter_map(|line| constant(line)).map(|(_, name, _)| name.into()));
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
