#![forbid(unsafe_code)]
//! `images-texts gen [--check]`: what the standards of image formats say formally, as Lean, from their pinned texts (spec 066 FR18; spec 003
//! FR8). `--check` holds the files to the texts, and the library to them: every change of what is read is noticed, and what the library and the
//! pages of `docs/` quote is in the text.
//!
//! `images-texts coverage --input png=<directory> …`: the units of these texts, and which of them the library has (spec 004 FR25).
//!
//! `images-texts left-out` and `images-texts open`: what is left out, with the reasons, and what nobody has read yet.

mod coverage;
mod fields;
mod formula;
mod html;
mod lean;
mod page;
mod png;
mod table;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::changes::unnoticed_by;
use rfc_text::corrections;
use rfc_text::documents::{self, Documents};
use rfc_text::reading::Reading;
use units::Tree;
use units::citations::Citation;
use versions::{DEFAULT_SET, Versions};

use crate::page::Page;

/// The Lean files of a text, by their names in the directory.
type Files = Vec<(String, String)>;

/// A text, by its name in `external.toml`.
struct Text {
    name: &'static str,
    file: &'static str,
    /// The folder of the modules that are written from it, below `LIBRARY`.
    library: &'static str,
    read: fn(&mut Reading) -> Result<Files>,
}

const TEXTS: &[Text] = &[Text { name: "png", file: "spec.html", library: "Png", read: png::files }];

/// Where the corrections of a text would be, `<text>/<version>/corrections.txt`, from the root of the repository. PNG has none: where it says a
/// thing twice, the place that defines it is read, and the other one is held to what it prints.
const DATA: &str = "subprojects/images/spec-data";

/// Where the library is, from there.
const LIBRARY: &str = "subprojects/images/lean/Images";

/// The pages and entries about the texts.
const DOCUMENTS: Documents = Documents { data: DATA, section: "Image formats", named };

/// The text that a title names.
fn named(title: &str) -> Option<String> {
    if title.contains("PNG 3") { Some("png".to_string()) } else { documents::rfc(title) }
}

/// Where the files go, from the root of the repository.
const DIRECTORY: &str = "subprojects/images/lean/Images/Gen";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("images-texts: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    let (inputs, others) = units::inputs(arguments)?;
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let directory = |text: &Text| -> Result<(PathBuf, String)> {
        let version = set.version(text.name)?.to_string();
        let given = inputs.iter().find(|(name, _)| name == text.name).map(|(_, directory)| directory.clone());
        Ok((given.map_or_else(|| set.directory(text.name), Ok)?, version))
    };
    match others.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["coverage"] => {
            for (name, _) in &inputs {
                ensure!(TEXTS.iter().any(|text| text.name == name), "nobody reads `{name}` here");
            }
            let tree = Tree::read(Path::new("."))?;
            for text in TEXTS.iter().filter(|text| inputs.iter().any(|(name, _)| name == text.name)) {
                let place = directory(text)?;
                // A checkout from before somebody read the text has nothing of it.
                let (page, reading) = if Path::new(LIBRARY).join(text.library).is_dir() {
                    let (page, reading, _) = text.read(&place)?;
                    (page, reading)
                } else {
                    let page = text.page(&place.0)?;
                    let reading = Reading::of_sections(page.text.clone(), &[])?;
                    (page, reading)
                };
                let units = coverage::units(text.name, &page, &reading, &tree);
                let files = BTreeMap::from([(text.file.to_string(), units.len())]);
                println!("{}", units::read_line(text.name, &files));
                for unit in units {
                    println!("{}", unit.line()?);
                }
            }
            Ok(true)
        }
        ["gen"] => {
            let mut files = Vec::new();
            for text in TEXTS {
                files.extend(text.read(&directory(text)?)?.2);
            }
            let stale = stale(&files);
            for (path, lean) in &stale {
                std::fs::create_dir_all(path.parent().context("the file has a directory")?)?;
                std::fs::write(path, lean).with_context(|| format!("writing {}", path.display()))?;
            }
            println!("{DIRECTORY}: {} Lean files, {} changed", files.len(), stale.len());
            Ok(true)
        }
        ["gen", "--check"] => {
            let missing = DOCUMENTS.missing(Path::new("."))?;
            missing.iter().for_each(|what| println!("{what}"));
            let mut is_right = missing.is_empty();
            for text in TEXTS {
                is_right &= text.check(&directory(text)?).with_context(|| text.name)?;
            }
            Ok(is_right)
        }
        ["left-out"] => {
            for text in TEXTS {
                for (section, why, what) in text.read(&directory(text)?)?.1.left_out() {
                    println!("{} {section}: {why}: {what}", text.name);
                }
            }
            Ok(true)
        }
        ["open"] => {
            let tree = Tree::read(Path::new("."))?;
            for text in TEXTS {
                let (page, reading, _) = text.read(&directory(text)?)?;
                for (unit, sentence) in coverage::open(text.name, &page, &reading, &tree) {
                    println!("{} {unit}: {sentence}", text.name);
                }
            }
            Ok(true)
        }
        _ => bail!(
            "the commands are `gen [--check]`, `coverage --input <text>=<directory>`, `left-out` and `open`"
        ),
    }
}

/// The files that are not there as they should be.
fn stale(files: &Files) -> Vec<(PathBuf, &String)> {
    let paths = files.iter().map(|(name, lean)| (Path::new(DIRECTORY).join(name), lean));
    paths.filter(|(path, lean)| !std::fs::read_to_string(path).is_ok_and(|old| old == **lean)).collect()
}

impl Text {
    /// The text itself.
    fn page(&self, directory: &Path) -> Result<Page> {
        let path = directory.join(self.file);
        let source = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        Page::read(&html::read(&source)?).with_context(|| path.display().to_string())
    }

    /// The text with its corrections, if it has any, after it was read, and its files.
    fn read(&self, (directory, version): &(PathBuf, String)) -> Result<(Page, Reading, Files)> {
        let page = self.page(directory)?;
        let path = Path::new(DATA).join(self.name).join(version).join("corrections.txt");
        let found = if path.is_file() {
            corrections::parse(&std::fs::read_to_string(&path)?, self.name, &BTreeMap::new())
                .with_context(|| format!("the corrections in {}", path.display()))?
        } else {
            Vec::new()
        };
        let mut reading = Reading::of_sections(page.text.clone(), &found)?;
        let files = (self.read)(&mut reading).with_context(|| self.name.to_string())?;
        Ok((page, reading, files))
    }

    /// Whether the files are those of the text, whether every change of what is read is noticed, and whether what is quoted is there.
    fn check(&self, place: &(PathBuf, String)) -> Result<bool> {
        let (page, reading, files) = self.read(place)?;
        let name = self.name;
        let stale = stale(&files);
        stale.iter().for_each(|(path, _)| println!("{} is not what its standard gives", path.display()));
        // A word that stands only in a comment changes nothing that is computed.
        let code = |files: &Files| -> Vec<String> {
            files.iter().map(|(_, lean)| lean::without_comments(lean)).collect()
        };
        let computed = code(&files);
        let ([missed, in_comments], count) = unnoticed_by(&reading, self.read, |own| {
            let is_same = *own == files;
            [is_same, is_same || code(own) == computed]
        });
        missed.iter().for_each(|change| println!("{name} {change}: nobody would notice"));
        println!(
            "{name}: {} of {count} changes of what is read are noticed, {} of them only in comments",
            count - missed.len(),
            in_comments.len() - missed.len()
        );
        let tree = Tree::read(Path::new("."))?;
        let mut is_all_there = true;
        for (at, quotation, places) in &tree.placed {
            if !reading.has(name, quotation, places) {
                println!("{at}: \"{quotation}\" is not in the places that it names of {name}");
                is_all_there = false;
            }
        }
        let whole = Citation { text: name.to_string(), section: None };
        for page in DOCUMENTS.quoted(Path::new("."))?.into_iter().filter(|page| page.text == name) {
            for own in
                page.quotations.iter().filter(|own| !reading.has(name, own, std::slice::from_ref(&whole)))
            {
                println!("{}: \"{own}\" is not in {name}", page.at);
                is_all_there = false;
            }
        }
        let units = coverage::units(name, &page, &reading, &tree);
        let is_done = |unit: &&units::Unit| unit.excluded.is_none() && unit.waits.is_empty();
        let left_out = units.iter().filter(|unit| unit.excluded.is_some()).count();
        println!(
            "{name}: {} units, {} done, {left_out} left out",
            units.len(),
            units.iter().filter(is_done).count()
        );
        Ok(stale.is_empty() && missed.is_empty() && is_all_there)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR18, spec 002 FR1, spec 010 FR7: every correction would have its page, its line in the list of the pages and its entry in
    /// `DIFFERENCES.md`. There is none, and the pages about what PNG prints otherwise are compared with it.
    #[test]
    fn corrections_of_images_have_a_page_and_an_entry() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        assert_eq!(DOCUMENTS.missing(&root).unwrap(), Vec::<String>::new());
        let found = DOCUMENTS.quoted(&root).unwrap();
        let of_png = found.iter().filter(|one| one.text == "png" && !one.quotations.is_empty());
        assert!(of_png.count() > 3);
    }

    /// spec 003 FR14: the text that a title names, by its name in `external.toml`.
    #[test]
    fn titles_name_their_text() {
        let named = |title: &str| named(title).unwrap_or_default();
        let titles = ["PNG 3 §8.2, passes", "RFC 9649 §2.7", "PNG images"];
        assert_eq!(titles.map(named), ["png", "rfc9649", ""]);
    }
}
