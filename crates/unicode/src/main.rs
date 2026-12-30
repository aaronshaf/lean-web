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
    let directory = Path::new(unicode::DIRECTORY);
    if check {
        return generated::is_right(directory, &files);
    }
    println!("Unicode {version}: {}", generated::write(directory, &files)?);
    Ok(true)
}
