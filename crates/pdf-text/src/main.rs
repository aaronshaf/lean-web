#![forbid(unsafe_code)]
//! `pdf-text coverage --input x690=<directory> …`, from the root of the repository: a line of JSON for every unit of these texts, and
//! `rules` and `show` for those whose words may not be here (spec 004 FR25; `units::run`).

use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match units::run("pdf-text", &arguments, |inputs, tree| pdf_text::coverage(inputs, tree)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("pdf-text: {why:#}");
            ExitCode::from(2)
        }
    }
}
