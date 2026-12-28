#![forbid(unsafe_code)]
//! The front end (spec 040): from a project to the input directory the Lean side reads (FR9).
//!
//! In M1 this is a stub: it takes JavaScript files that a page runs as classic scripts, in order,
//! and a scenario written as JSON, and passes both through. Everything else (TypeScript, modules,
//! types, source maps, bundlers) is refused by name, never skipped (spec 002 FR13).

pub mod input;
pub mod stub;
