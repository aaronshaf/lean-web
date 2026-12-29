#![forbid(unsafe_code)]
//! The suites of fonts (spec 064 FR9, FR23): `cargo xtask conformance fonts/<suite>`. And `coverage`, which counts the
//! units of the OpenType specification for `cargo xtask coverage` (spec 004 FR25).

mod corpus;
mod coverage;
mod examples;
mod structures;
mod tables;

use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if let Some(("coverage", rest)) = arguments.split_first().map(|(first, rest)| (first.as_str(), rest)) {
        return match coverage::print(rest) {
            Ok(()) => ExitCode::SUCCESS,
            Err(why) => {
                eprintln!("fonts-check: {why:#}");
                ExitCode::from(2)
            }
        };
    }
    conformance::main(&[&examples::Examples, &structures::Structures, &structures::Values, &tables::Tables])
}
