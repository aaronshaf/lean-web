#![forbid(unsafe_code)]
//! `words`, for `cargo xtask words`: what files have of the texts whose words are not to be there (spec 003 FR14).
//!
//! - `words keep <file>` reads these texts and all others, which `cargo xtask words` names as JSON, and keeps in the file what only these texts
//!   have. That takes ten seconds, for the texts have some 50 million words, and is done again when one of them changes.
//! - `words find <file>` looks for that in the files of the repository, which come as JSON too, and prints a line of JSON for each place.

use std::collections::BTreeMap;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use pdf_text::{Names, names};
use serde::Deserialize;
use serde::de::DeserializeOwned;
use words::{Own, Passes};

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Texts {
    /// The files of each text whose words are not to be there.
    texts: BTreeMap<String, Vec<PathBuf>>,
    /// The files of the others.
    others: Vec<PathBuf>,
    /// The inputs that say which characters the glyphs of a PDF are, by their names. None where no text is one.
    names: BTreeMap<String, PathBuf>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Files {
    /// Each with its path and what it says.
    files: Vec<(String, String)>,
    /// The names of texts, which anybody may say.
    names: Vec<String>,
    /// What anybody would write, though one of the texts has it.
    turns: Vec<String>,
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("words: {why:#}");
            ExitCode::from(2)
        }
    }
}

fn run(arguments: &[&str]) -> Result<()> {
    match arguments {
        ["keep", file] => keep(Path::new(file), &asked()?),
        ["find", file] => find(Path::new(file), &asked()?),
        _ => bail!("the commands are `words keep <file>` and `words find <file>`"),
    }
}

fn asked<T: DeserializeOwned>() -> Result<T> {
    let mut asked = String::new();
    std::io::stdin().read_to_string(&mut asked).context("reading what is asked")?;
    serde_json::from_str(&asked).context("reading what is asked")
}

fn keep(file: &Path, Texts { texts, others, names }: &Texts) -> Result<()> {
    let directory = |name: &str| names.get(name).with_context(|| format!("no `{name}` among the names"));
    let of_glyphs = match names.is_empty() {
        true => None,
        false => Some(Names::read(
            directory(names::GLYPHS)?,
            directory(names::METRICS)?,
            directory(names::ENCODINGS)?,
        )?),
    };
    let (own, unread) = Own::of(texts, others, |file| words::words_of(file, of_glyphs.as_ref()))?;
    for why in unread {
        println!("not known whether this text has some of it too: {why}");
    }
    // Two programs can do this at once.
    let part = file.with_extension(format!("part-{}", std::process::id()));
    std::fs::write(&part, own.bytes()).with_context(|| format!("writing {}", part.display()))?;
    std::fs::rename(&part, file).with_context(|| format!("writing {}", file.display()))
}

fn find(file: &Path, Files { files, names, turns }: &Files) -> Result<()> {
    let bytes = std::fs::read(file).with_context(|| format!("reading {}", file.display()))?;
    let own = Own::from_bytes(&bytes).with_context(|| format!("reading {}", file.display()))?;
    let mut out = std::io::stdout().lock();
    for found in own.found_in(files, &Passes::new(names, turns)) {
        writeln!(out, "{}", serde_json::to_string(&found)?)?;
    }
    Ok(())
}
