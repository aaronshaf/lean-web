#![forbid(unsafe_code)]
//! `compression-tables gen [--check]`: the tables that the standards of compressed formats print, as Lean, from their
//! pinned texts (spec 062 FR10, FR11; spec 003 FR8). `--check` holds the files to the texts, and the texts to the library: every sentence is
//! read here, quoted there, or left out with a reason, and every change of what is read is noticed. What the pages and lists of `docs/` quote
//! is in the texts as well.
//!
//! `compression-tables left-out`: what is left out, with the reasons.

mod brotli;
mod coding;
mod deflate;
mod drawn;
mod gzip;
mod layout;
mod lean;
mod ranges;
mod reasons;
mod zlib;
mod zstd;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::changes::unnoticed;
use rfc_text::documents::{self, Documents};
use rfc_text::errata::Published;
use rfc_text::reading::Reading;
use rfc_text::{corrections, errata};
use units::citations::Citation;
use units::{Role, Tree};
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

/// Where the corrections of the texts are, `<text>/<version>/corrections.txt`, from the root of the repository.
const DATA: &str = "subprojects/compression/spec-data";

/// The pages and entries about them.
const DOCUMENTS: Documents = Documents { data: DATA, section: "Compression formats", named: documents::rfc };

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
    let (is_check, is_list) = match arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["gen"] => (false, false),
        ["gen", "--check"] => (true, false),
        ["left-out"] => (false, true),
        _ => bail!("the commands are `compression-tables gen [--check]` and `compression-tables left-out`"),
    };
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let names: Vec<&str> = TEXTS.iter().map(|(name, _)| *name).collect();
    // The RFC Editor changes the pages of the later errata in their places, so they may be gone. A build does without them, for nothing that
    // is generated depends on them, and `--check` holds it to that where they are here.
    let list = set.directory(errata::INPUT)?;
    let pages = set.if_there(errata::LATER)?;
    let of_the_list = errata::published(&list, None, &names)?;
    let errata = errata::published(&list, pages.as_deref(), &names)?;
    // A text with those of its corrections that are here, and the errata among the others.
    let reading = |rfc: &str, errata: &BTreeMap<u32, Published>| -> Result<(Reading, Vec<u32>)> {
        let path = set.directory(rfc)?.join(format!("{rfc}.txt"));
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let path = Path::new(DATA).join(rfc).join(set.version(rfc)?).join("corrections.txt");
        if !path.is_file() {
            return Ok((Reading::new(&text), Vec::new()));
        }
        let file = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let read = corrections::parse_what_is_here(&file, rfc, errata)
            .and_then(|(found, gone)| Ok((Reading::corrected(&text, &found)?, gone)));
        read.with_context(|| format!("the corrections in {}", path.display()))
    };
    let written = |name: &str, rfc: &mut Reading, read: &Reader| {
        read(rfc).and_then(|files| rfc.end().map(|()| files)).with_context(|| name.to_string())
    };
    let mut files = Vec::new();
    let mut open = Vec::new();
    let (mut is_all_noticed, mut is_same_without) = (true, true);
    for (name, read) in TEXTS {
        let (mut rfc, gone) = reading(name, &errata)?;
        ensure!(pages.is_none() || gone.is_empty(), "{name}: the errata {gone:?} are nowhere");
        let own = written(name, &mut rfc, read)?;
        if is_check && !gone.is_empty() {
            println!("{name}: NOT READ WITH the errata {gone:?}: their pages are not here");
        }
        if is_check && pages.is_some() && written(name, &mut reading(name, &of_the_list)?.0, read)? != own {
            println!("{name}: what is generated depends on errata whose pages may be gone");
            is_same_without = false;
        }
        if is_check {
            let (unnoticed, count) = unnoticed(&rfc, &own, read);
            unnoticed.iter().for_each(|change| println!("{name} {change}: nobody would notice"));
            println!("{name}: {} of {count} changes of what is read are noticed", count - unnoticed.len());
            is_all_noticed &= unnoticed.is_empty();
        }
        files.extend(own);
        open.push((name, rfc));
    }
    let (deflate, _) = reading("rfc1951", &errata)?;
    for (_, rfc) in open.iter_mut().filter(|(name, _)| **name == "rfc7932") {
        brotli::shared(rfc, &deflate).context("RFC 7932")?;
    }
    if is_list {
        for (name, rfc) in &open {
            for (section, why, what) in rfc.left_out() {
                println!("{name} {section}: {why}: {what}");
            }
        }
        return Ok(true);
    }
    let paths = files.iter().map(|(name, lean)| (Path::new(DIRECTORY).join(name), lean));
    let stale: Vec<(PathBuf, &String)> =
        paths.filter(|(path, lean)| !std::fs::read_to_string(path).is_ok_and(|old| old == **lean)).collect();
    if is_check {
        stale.iter().for_each(|(path, _)| println!("{} is not what its standard gives", path.display()));
        // What the texts say besides, by what the library quotes.
        let tree = Tree::read(Path::new("."))?;
        let mut count = 0;
        for (name, rfc) in &open {
            let is_cited =
                |number| tree.told_of_erratum(number).is_some_and(|told| told.is_by(Role::Library));
            for (section, sentence) in rfc.open(name, tree.quotations(name), is_cited) {
                println!("{name} {section}: {sentence}");
                count += 1;
            }
        }
        println!("{count} sentences are neither read, nor quoted by the library, nor left out with a reason");
        // And what the library quotes is where it says.
        let mut is_all_there = true;
        for (at, quotation, places) in &tree.placed {
            for (name, _) in open.iter().filter(|(name, rfc)| !rfc.has(name, quotation, places)) {
                println!("{at}: \"{quotation}\" is not in the places that it names of {name}");
                is_all_there = false;
            }
        }
        for page in DOCUMENTS.quoted(Path::new("."))? {
            for (name, rfc) in open.iter().filter(|(name, _)| **name == page.text) {
                let place = Citation { text: (*name).to_string(), section: None };
                for quotation in
                    page.quotations.iter().filter(|own| !rfc.has(name, own, std::slice::from_ref(&place)))
                {
                    println!("{}: \"{quotation}\" is not in {name}", page.at);
                    is_all_there = false;
                }
            }
        }
        return Ok(stale.is_empty() && count == 0 && is_all_noticed && is_same_without && is_all_there);
    }
    for (path, lean) in &stale {
        std::fs::create_dir_all(path.parent().context("the file has a directory")?)?;
        std::fs::write(path, lean).with_context(|| format!("writing {}", path.display()))?;
    }
    println!("{DIRECTORY}: {} Lean files, {} changed", files.len(), stale.len());
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR1, spec 002 FR1, spec 010 FR7: every correction has its page, its line in the list of the pages and its entry in
    /// `DIFFERENCES.md`, and no entry there is about another page.
    #[test]
    fn corrections_of_compression_have_a_page_and_an_entry() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        assert!(DOCUMENTS.corrections(&root).unwrap().len() > 10);
        assert_eq!(DOCUMENTS.missing(&root).unwrap(), Vec::<String>::new());
    }

    /// spec 062 FR1, spec 003 FR14, spec 004 FR26: the pages, the entries and the lists of departures and of open points quote these texts.
    #[test]
    fn documents_quote_their_texts() {
        let found = DOCUMENTS.quoted(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..")).unwrap();
        for (start, text) in [
            ("docs/spec-issues", "rfc8878"),
            ("DIFFERENCES.md", "rfc1951"),
            ("docs/disagreements.md", "rfc7932"),
            ("docs/open-points.md", "rfc1952"),
        ] {
            let is_one = |one: &&documents::Quoted| one.at.starts_with(start) && one.text == text;
            assert!(found.iter().filter(is_one).any(|one| !one.quotations.is_empty()), "{start} {text}");
        }
    }
}
