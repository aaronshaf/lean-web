#![forbid(unsafe_code)]
//! Reads what the texts about codecs give formally (spec 068 FR21): syntax tables, pseudo-code and tables of numbers. `gen` of the program with
//! the same name makes Lean of them, and the suite `codecs/notation` holds the Lean to the texts again.

pub mod av1;
pub mod checks;
pub mod constants;
pub mod coverage;
pub mod lean;
pub mod markdown;
pub mod marks;
pub mod parse;
pub mod processes;
pub mod read;
pub mod readings;
pub mod scopes;
pub mod show;
pub mod signed;
pub mod signs;
pub mod sizes;
pub mod tree;
pub mod words;
