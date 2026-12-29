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
mod zlib;
mod zstd;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use versions::{DEFAULT_SET, Versions};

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
    let mut files = brotli::files(&text("rfc7932")?).context("RFC 7932")?;
    files.extend(zstd::files(&text("rfc8878")?).context("RFC 8878")?);
    files.push(coding::file(&text("rfc9659")?).context("RFC 9659")?);
    files.extend(zlib::files(&text("rfc1950")?).context("RFC 1950")?);
    files.extend(deflate::files(&text("rfc1951")?).context("RFC 1951")?);
    files.extend(gzip::files(&text("rfc1952")?).context("RFC 1952")?);
    let paths = files.iter().map(|(name, lean)| (Path::new(DIRECTORY).join(name), lean));
    let stale: Vec<(PathBuf, &String)> =
        paths.filter(|(path, lean)| !std::fs::read_to_string(path).is_ok_and(|old| old == **lean)).collect();
    if is_check {
        stale.iter().for_each(|(path, _)| println!("{} is not what its standard gives", path.display()));
        return Ok(stale.is_empty());
    }
    for (path, lean) in &stale {
        std::fs::create_dir_all(path.parent().context("the file has a directory")?)?;
        std::fs::write(path, lean).with_context(|| format!("writing {}", path.display()))?;
    }
    println!("{DIRECTORY}: {} Lean files, {} changed", files.len(), stale.len());
    Ok(true)
}
