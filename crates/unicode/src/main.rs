#![forbid(unsafe_code)]
//! `unicode gen [--check]`: the Lean tables of the Unicode Character Database (spec 012 FR6).

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Result, bail};
use versions::Versions;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("unicode: {e:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the checkout; `false` when it found something wrong.
fn run(args: &[String]) -> Result<bool> {
    let check = match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["gen"] => false,
        ["gen", "--check"] => true,
        _ => bail!("the command is `unicode gen [--check]`"),
    };
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set("latest")?;
    let (version, ucd) = (set.version_of_profiles("unicode")?, set.directory_of_profiles("unicode")?);
    let files = unicode::generate(&ucd, version)?;
    let lean = Path::new("lean");
    if check {
        let stale: Vec<_> = files
            .iter()
            .filter(|(name, text)| std::fs::read_to_string(lean.join(name)).ok().as_ref() != Some(text))
            .collect();
        for (name, _) in &stale {
            println!("lean/{} is not what Unicode {version} gives", name.display());
        }
        return Ok(stale.is_empty());
    }
    let changed = unicode::write(lean, &files)?;
    println!("Unicode {version}: {} Lean files, {changed} changed", files.len());
    Ok(true)
}
