#![forbid(unsafe_code)]
//! `rfc-text coverage --input rfc8032=<directory> … --input rfc-errata=<directory>`, from the root of the repository: a line of
//! JSON for every unit of these RFCs, and `rules` and `show` for the drafts whose words may not be here (spec 004 FR25; `units::run`).

use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match units::run("rfc-text", &arguments, |inputs, tree| rfc_text::coverage(inputs, tree)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("rfc-text: {why:#}");
            ExitCode::from(2)
        }
    }
}
