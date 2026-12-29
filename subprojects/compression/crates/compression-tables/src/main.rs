#![forbid(unsafe_code)]
//! `compression-tables gen [--check]`: the tables that the standards of compressed formats print, as Lean, from their
//! pinned texts (spec 062 FR10, FR11; spec 003 FR8).

mod brotli;
mod coding;
mod deflate;
mod gzip;
mod layout;
mod lean;
mod ranges;
mod reasons;
mod zlib;
mod zstd;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use rfc_text::reading::Reading;
use versions::{DEFAULT_SET, Versions};

/// What reads a text and gives its files.
type Reader = fn(&mut Reading) -> Result<Vec<(String, String)>>;

/// The texts, by their names in `external.toml`.
const TEXTS: &[(&str, Reader)] = &[
    ("rfc7932", brotli::files),
    ("rfc8878", zstd::files),
    ("rfc9659", coding::files),
    ("rfc1950", zlib::files),
    ("rfc1951", deflate::files),
    ("rfc1952", gzip::files),
];

/// Where the files go, from the root of the repository.
const DIRECTORY: &str = "subprojects/compression/lean/Compression/Gen";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("compression-tables: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    let is_check = match arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["gen"] => false,
        ["gen", "--check"] => true,
        _ => bail!("the command is `compression-tables gen [--check]`"),
    };
    let versions = Versions::load(Path::new("."))?;
    let text = |rfc: &str| -> Result<String> {
        let path = versions.set(DEFAULT_SET)?.directory(rfc)?.join(format!("{rfc}.txt"));
        std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
    };
    let mut files = Vec::new();
    let mut open = Vec::new();
    for (name, read) in TEXTS {
        let mut rfc = Reading::new(&text(name)?);
        files.extend(
            read(&mut rfc)
                .and_then(|files| rfc.end().map(|()| files))
                .with_context(|| (*name).to_string())?,
        );
        open.push((name, rfc));
    }
    let deflate = Reading::new(&text("rfc1951")?);
    for (_, rfc) in open.iter_mut().filter(|(name, _)| **name == "rfc7932") {
        brotli::shared(rfc, &deflate).context("RFC 7932")?;
    }
    let paths = files.iter().map(|(name, lean)| (Path::new(DIRECTORY).join(name), lean));
    let stale: Vec<(PathBuf, &String)> =
        paths.filter(|(path, lean)| !std::fs::read_to_string(path).is_ok_and(|old| old == **lean)).collect();
    if is_check {
        stale.iter().for_each(|(path, _)| println!("{} is not what its standard gives", path.display()));
        // What the texts say besides, by what the library quotes.
        let tree = units::Tree::read(Path::new("."))?;
        let mut count = 0;
        for (name, rfc) in &open {
            for (section, sentence) in rfc.open(tree.quotations(name)) {
                println!("{name} {section}: {sentence}");
                count += 1;
            }
        }
        println!("{count} sentences are neither read, nor quoted by the library, nor left out with a reason");
        return Ok(stale.is_empty() && count == 0);
    }
    for (path, lean) in &stale {
        std::fs::create_dir_all(path.parent().context("the file has a directory")?)?;
        std::fs::write(path, lean).with_context(|| format!("writing {}", path.display()))?;
    }
    println!("{DIRECTORY}: {} Lean files, {} changed", files.len(), stale.len());
    Ok(true)
}
