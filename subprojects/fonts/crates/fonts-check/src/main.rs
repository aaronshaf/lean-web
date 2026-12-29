#![forbid(unsafe_code)]
//! The suites of fonts (spec 064 FR9, FR23): `cargo xtask conformance fonts/<suite>`.

mod corpus;
mod examples;
mod structures;
mod tables;

use std::process::ExitCode;

fn main() -> ExitCode {
    conformance::main(&[&examples::Examples, &structures::Structures, &structures::Values, &tables::Tables])
}
