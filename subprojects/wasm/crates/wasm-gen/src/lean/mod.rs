//! The language of the source in Lean: types, functions, relations and grammars.

mod changes;
mod code;
mod complete;
mod con;
mod conditions;
mod constructors;
mod decl;
mod defining;
mod examples;
mod exp;
mod fun;
mod gram;
mod hand;
mod keywords;
mod mutants;
mod names;
mod opcodes;
mod parse;
mod pat;
mod rel;
mod terms;
#[cfg(test)]
mod tests;
mod types;
mod values;

pub use changes::Of;
pub use complete::Noticed;
pub use decl::{Generated, generate, language};
pub use defining::defining_type;
pub use examples::{Examples, show};
pub use hand::{Status, not_found};

use anyhow::Result;
use spectec::il::{DecD, DefK, Id};

use crate::source::Source;

/// Reads the source once more, for another thread.
pub type Again<'a> = &'a (dyn Fn() -> Result<Source> + Sync);

/// The stack of a thread that evaluates: it goes as deep as values are nested.
pub const STACK: usize = 512 << 20;

/// Whether a function without clauses is a choice that the semantics leaves to its parameters, which are generated:
/// constants, and what host functions do.
fn is_open(x: &Id, d: &DefK) -> bool {
    matches!(d, DecD(_, params, _, _) if params.is_empty()) || &*x.it == "hostcall"
}

/// The parameters of the semantics, which it leaves open: their names in the generated text, and their types.
fn parameter_type(p: &str) -> &'static str {
    match p {
        "H" => "Host",
        _ => "Choices",
    }
}
