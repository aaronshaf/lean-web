#![forbid(unsafe_code)]
//! The suites of fonts (spec 064 FR9, FR23): `cargo xtask conformance fonts/<suite>`. And `coverage`, which counts the
//! units of the OpenType specification for `cargo xtask coverage` (spec 004 FR25), with `show` and `sign` for a second agent.

mod corpus;
mod coverage;
mod examples;
mod structures;
mod tables;

use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let of_text = match arguments.first().map(String::as_str) {
        Some("coverage") => Some(&arguments[1..]),
        Some("show" | "sign") => Some(&arguments[..]),
        _ => None,
    };
    if let Some(asked) = of_text {
        return match coverage::print(asked) {
            Ok(()) => ExitCode::SUCCESS,
            Err(why) => {
                eprintln!("fonts-check: {why:#}");
                ExitCode::from(2)
            }
        };
    }
    conformance::main(&[&examples::Examples, &structures::Structures, &structures::Values, &tables::Tables])
}
