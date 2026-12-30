#![forbid(unsafe_code)]
//! The suites of PDF (spec 070 FR21): `cargo xtask conformance pdf/<suite>`.

mod encryption;
mod files;
mod objects;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[&encryption::Encryption, &files::Files])
}
