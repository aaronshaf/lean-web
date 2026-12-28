#![forbid(unsafe_code)]
//! SpecTec, the language the WebAssembly Core Specification is written in (spec 016 FR1).
//!
//! A port of the parts of the official tool that say what a text means, read from the source of
//! the specification's own repository. What it makes of the whole source is compared with what
//! the official tool prints for it.

pub mod atom;
pub mod det;
pub mod dim;
pub mod el;
pub mod elab;
pub mod env;
pub mod eval;
pub mod il;
pub mod int;
pub mod lex;
pub mod lower;
pub mod num;
pub mod order;
pub mod parse;
pub mod print;
pub mod quant;
pub mod source;
pub mod subst;
#[cfg(test)]
mod tests;
