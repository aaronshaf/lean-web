//! The names of operations that the standard's text can mean. “the length of _s_” is not an
//! operation called `length`.

use std::collections::BTreeSet;

use anyhow::Result;

use crate::file;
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
        for (_, line) in &book.host {
            names.operations.insert(file::header(line)?.name);
        }
        Ok(names)
    }

    /// Only these operations.
    #[cfg(test)]
    pub fn of(operations: &[&str]) -> Names {
        let operations = operations.iter().map(|name| name.to_string()).collect();
        Names { operations, ..Names::default() }
    }

    /// Whether every operation the term calls exists.
    pub fn know(&self, term: &Term) -> bool {
        let parts = term.parts();
        let known = match term {
            Term::Node("call" | "expand", _) => self.operations.contains(parts[0].text()),
            Term::Node("sdo", _) => self.directed.contains(parts[0].text()),
            Term::Node("prim", _) if parts[0].text() == "component" => {
                COMPONENTS.contains(&parts[1].parts()[1].parts()[0].text())
            }
            _ => true,
        };
        known && parts.iter().all(|part| self.know(part))
    }
}
