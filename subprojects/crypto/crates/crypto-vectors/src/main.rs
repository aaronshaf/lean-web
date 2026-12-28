#![forbid(unsafe_code)]
//! The published test vectors of cryptography, as cases for the Lean runner (spec 063 FR6).
//!
//! `cavp` has NIST's response files, `acvp` its newer files, and `wycheproof` Project Wycheproof's.

mod acvp;
mod cavp;
mod files;
mod json;
mod judge;
mod response;
mod wycheproof;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[&acvp::Acvp, &cavp::Cavp, &wycheproof::Wycheproof])
}
