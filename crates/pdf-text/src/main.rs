#![forbid(unsafe_code)]
//! `pdf-text coverage --input x690=<directory> …`, from the root of the repository: a line of JSON for every unit of these texts
//! (spec 004 FR25).

use std::collections::BTreeMap;
use std::io::Write as _;
use std::path::Path;
use std::process::ExitCode;

use anyhow::{Result, ensure};

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("pdf-text: {why:#}");
            ExitCode::from(2)
        }
    }
}

fn run(arguments: &[String]) -> Result<()> {
    let (inputs, others) = units::inputs(arguments)?;
    ensure!(others == ["coverage"], "the command is `pdf-text coverage --input <text>=<directory> …`");
    let mut out = std::io::stdout().lock();
    let counted = pdf_text::coverage(Path::new("."), &inputs)?;
    let mut read: BTreeMap<&str, BTreeMap<String, usize>> = BTreeMap::new();
    for pdf in &counted {
        read.entry(&pdf.text).or_default().insert(pdf.file.clone(), pdf.units.len());
    }
    for (text, files) in read {
        writeln!(out, "{}", units::read_line(text, &files))?;
    }
    for unit in counted.iter().flat_map(|pdf| &pdf.units) {
        writeln!(out, "{}", unit.line()?)?;
    }
    Ok(())
}
