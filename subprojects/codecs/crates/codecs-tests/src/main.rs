#![forbid(unsafe_code)]
//! The suites of codecs: `cargo xtask conformance codecs/<suite>`.

mod notation;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[&notation::Notation])
}
