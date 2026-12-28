#![forbid(unsafe_code)]
//! The published test vectors of cryptography, as cases for the Lean runner (spec 063 FR6).
//!
//! `cavp` has NIST's response files, `wycheproof` Project Wycheproof's.

mod cavp;
mod files;
mod judge;
mod response;
mod wycheproof;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[&cavp::Cavp, &wycheproof::Wycheproof])
}
