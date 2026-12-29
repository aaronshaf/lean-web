#![forbid(unsafe_code)]
//! `unicode-tables gen [--check]`: the Unicode Character Database as Lean tables, every version that `external.toml` keeps
//! (spec 061 FR1, FR7; spec 003 FR8).

mod data;
mod derive;
mod files;
mod lean;
mod names;
mod normalize;
mod sequences;
mod terms;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use versions::{DEFAULT_SET, Versions};

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("unicode-tables: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Where the files go, from the root of the repository.
const DIRECTORY: &str = "subprojects/unicode/lean/Unicode/Gen";

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    let is_check = match arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["gen"] => false,
        ["gen", "--check"] => true,
        _ => bail!("the command is `unicode-tables gen [--check]`"),
    };
    let known = Versions::load(Path::new("."))?;
    let mut versions = Vec::new();
    for (version, directory) in known.every("unicode")? {
        let files = files::Files::read(version, &directory)?;
        let read = || -> Result<data::Data> {
            let data = data::read(&files)?;
            // What is derived has to be what the others make of it. That takes longer than all the rest.
            if is_check {
                derive::check(&data)?;
            }
            Ok(data)
        };
        versions.push(read().with_context(|| format!("Unicode {version}"))?);
    }
    let set = known.set(DEFAULT_SET)?;
    let roles = [
        ("reference", set.version("unicode")?, "The version that the default set has."),
        (
            "ofProfiles",
            set.version_of_profiles("unicode")?,
            "The version that the engines of the default set have.",
        ),
    ];
    let modules = lean::modules(&versions, &roles)?;
    let paths = modules.iter().map(|(name, lean)| (Path::new(DIRECTORY).join(name), lean));
    let stale: Vec<(PathBuf, &String)> =
        paths.filter(|(path, lean)| !std::fs::read_to_string(path).is_ok_and(|old| old == **lean)).collect();
    if is_check {
        stale.iter().for_each(|(path, _)| println!("{} is not what the database gives", path.display()));
        return Ok(stale.is_empty());
    }
    for (path, lean) in &stale {
        std::fs::create_dir_all(path.parent().context("the file has a directory")?)?;
        std::fs::write(path, lean).with_context(|| format!("writing {}", path.display()))?;
    }
    println!("{DIRECTORY}: {} Lean files, {} changed", modules.len(), stale.len());
    Ok(true)
}
