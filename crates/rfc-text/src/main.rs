#![forbid(unsafe_code)]
//! `rfc-text coverage --input rfc8032=<directory> … --input rfc-errata=<directory>`, from the root of the repository: a line of
//! JSON for every unit of these RFCs (spec 004 FR25).

use std::io::Write as _;
use std::path::Path;
use std::process::ExitCode;

use anyhow::{Result, ensure};

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("rfc-text: {why:#}");
            ExitCode::from(2)
        }
    }
}

fn run(arguments: &[String]) -> Result<()> {
    let (inputs, others) = units::inputs(arguments)?;
    ensure!(others == ["coverage"], "the command is `rfc-text coverage --input <text>=<directory> …`");
    let mut out = std::io::stdout().lock();
    let found = rfc_text::coverage(Path::new("."), &inputs)?;
    for (text, file) in rfc_text::files(&inputs) {
        let count = found.iter().filter(|unit| unit.text == text).count();
        writeln!(out, "{}", units::read_line(text, &[(file, count)].into()))?;
    }
    for unit in found {
        writeln!(out, "{}", unit.line()?)?;
    }
    Ok(())
}
