#![forbid(unsafe_code)]
//! The suites of fonts (spec 064 FR9, FR23): `cargo xtask conformance fonts/<suite>`.

mod structures;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[&structures::Structures, &structures::Values])
}
