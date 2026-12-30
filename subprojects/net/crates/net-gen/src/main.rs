#![forbid(unsafe_code)]
//! `net-gen gen [--check]`: the messages of the network protocols as Lean, from the notations of their pinned texts (spec 069 FR1, FR2;
//! spec 003 FR8). `--check` holds the files to the texts, and the texts to the library: every change of what is read is noticed, and what
//! the library quotes is where it says.

mod codes;
mod examples;
mod lean;
mod tls;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use rfc_text::changes::unnoticed;
use rfc_text::reading::Reading;
use rfc_text::{corrections, errata};
use units::Tree;
use versions::{DEFAULT_SET, VersionSet, Versions};

/// Where the corrections of the texts are, `<text>/<version>/corrections.txt`, from the root of the repository.
const DATA: &str = "subprojects/net/spec-data";

/// Where the library is, from the root of the repository, and where the files go.
const LIBRARY: &str = "subprojects/net/lean/";
const DIRECTORY: &str = "subprojects/net/lean/Net/Gen";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("net-gen: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    let is_check = match arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["gen"] => false,
        ["gen", "--check"] => true,
        _ => bail!("the command is `net-gen gen [--check]`"),
    };
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let mut texts = Vec::new();
    let mut all = Vec::new();
    for source in &tls::SOURCES {
        let own = || source.text.to_string();
        let (mut text, errata) = reading(&set, source.text).with_context(own)?;
        all.push(tls::read(source, &mut text, &errata).with_context(own)?);
        texts.push((text, errata));
    }
    let (files, count) = tls::files(&all, None)?;
    println!("{count}");
    let mut is_all_noticed = true;
    if is_check {
        for (i, (source, (text, errata))) in tls::SOURCES.iter().zip(&texts).enumerate() {
            let read = |text: &mut Reading| {
                let mut all: Vec<&tls::Said> = all.iter().collect();
                let own = tls::read(source, text, errata)?;
                all[i] = &own;
                Ok(tls::files(&all, Some(&files))?.0)
            };
            let (unnoticed, count) = unnoticed(text, &files, read);
            unnoticed.iter().for_each(|change| println!("{} {change}: nobody would notice", source.text));
            println!(
                "{}: {} of {count} changes of what is read are noticed",
                source.text,
                count - unnoticed.len()
            );
            is_all_noticed &= unnoticed.is_empty();
        }
    }
    let paths = files.iter().map(|(name, lean)| (Path::new(DIRECTORY).join(name), lean));
    let stale: Vec<(PathBuf, &String)> =
        paths.filter(|(path, lean)| !std::fs::read_to_string(path).is_ok_and(|old| old == **lean)).collect();
    if is_check {
        stale.iter().for_each(|(path, _)| println!("{} is not what its text gives", path.display()));
        return Ok(stale.is_empty() && is_all_noticed & is_quoted_where_it_stands(&set)?);
    }
    for (path, lean) in &stale {
        std::fs::create_dir_all(path.parent().context("the file has a directory")?)?;
        std::fs::write(path, lean).with_context(|| format!("writing {}", path.display()))?;
    }
    println!("{DIRECTORY}: {} Lean files, {} changed", files.len(), stale.len());
    Ok(true)
}

/// Whether every sentence that the library quotes is in the section that it names. What is generated has its quotations from there.
fn is_quoted_where_it_stands(set: &VersionSet) -> Result<bool> {
    let tree = Tree::read(Path::new("."))?;
    let mut texts: BTreeMap<String, Reading> = BTreeMap::new();
    let (mut count, mut is_all_there) = (0, true);
    let is_by_hand = |at: &str| at.starts_with(LIBRARY) && !at.starts_with(DIRECTORY);
    for (at, quotation, places) in tree.placed.iter().filter(|(at, ..)| is_by_hand(at)) {
        let own: BTreeSet<&str> = places.iter().map(|place| place.text.as_str()).collect();
        for name in own {
            if !texts.contains_key(name) {
                // A draft is cited by all of its name, and pinned without what every one has.
                let input = name.strip_prefix("draft-ietf-").unwrap_or(name);
                let (text, _) = reading(set, input).with_context(|| format!("{at} quotes {name}"))?;
                texts.insert(name.to_string(), text);
            }
            count += 1;
            if !texts[name].has(name, quotation, places) {
                println!("{at}: \"{quotation}\" is not in the places that it names of {name}");
                is_all_there = false;
            }
        }
    }
    println!("{count} sentences of {} texts are quoted by the library", texts.len());
    Ok(is_all_there)
}

/// A text with its corrections, and the numbers of the errata among them.
fn reading(set: &VersionSet, name: &str) -> Result<(Reading, Vec<u32>)> {
    let file = if name.starts_with("rfc") { format!("{name}.txt") } else { "draft.txt".to_string() };
    let path = set.directory(name)?.join(file);
    let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let path = Path::new(DATA).join(name).join(set.version(name)?).join("corrections.txt");
    if !path.is_file() {
        return Ok((Reading::new(&text), vec![]));
    }
    let file = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let errata = errata::published(&set.directory(errata::INPUT)?, None, &[name])?;
    let corrections = corrections::parse(&file, name, &errata)
        .with_context(|| format!("the corrections in {}", path.display()))?;
    let errata = corrections.iter().filter_map(|one| one.erratum).collect();
    Ok((Reading::corrected(&text, &corrections)?, errata))
}
