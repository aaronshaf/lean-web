//! What each text is made of (spec 016 FR4). A proposal's repository is a copy of WebAssembly's with its changes: its own pages are its text as a whole, and of the pages
//! that it has copied only the paragraphs that it changes. What it was copied from is not pinned, so it is compared with several: WebAssembly's newest pages, and
//! the copies of other proposals that are as old. A paragraph that none of them has in the same section is the proposal's, and one that all of them have there and it has
//! not is taken out by it. `[copies]` in `xtask/coverage.toml` names the same texts, for the pages in which nothing is changed.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use units::marked::PROSE;
use units::sentences::Passage;
use units::{Counted, Inputs, Said, Unit};
use versions::{DEFAULT_SET, VersionSet, Versions};

use crate::{Is, Paragraph, Section, page};

struct Text {
    /// The name of its input.
    name: &'static str,
    /// The directories and files that are its own.
    own: &'static [&'static str],
    /// The directories with pages that it changes, and the inputs that have them without its changes.
    changes: &'static [&'static str],
    of: &'static [&'static str],
}

const TEXTS: &[Text] = &[
    Text {
        name: "wasm-legacy",
        own: &["document/legacy/exceptions/core"],
        changes: &["document/legacy/exceptions/js-api"],
        of: &["wasm", "wasm-compilation-hints", "wasm-js-types", "wasm-threads"],
    },
    Text {
        name: "wasm-threads",
        own: &["proposals/threads"],
        changes: &["document/core", "document/js-api"],
        of: &["wasm", "wasm-compilation-hints", "wasm-js-types"],
    },
    Text {
        name: "wasm-js-promise-integration",
        own: &["proposals/js-promise-integration"],
        changes: &["document/js-api"],
        of: &["wasm", "wasm-compilation-hints", "wasm-custom-page-sizes"],
    },
    Text {
        name: "wasm-content-security-policy",
        own: &["proposals/CSP.md"],
        changes: &["document/js-api"],
        of: &["wasm", "wasm-custom-page-sizes"],
    },
    Text {
        name: "wasm-esm-integration",
        own: &["proposals/esm-integration"],
        changes: &["document/js-api"],
        of: &["wasm", "wasm-custom-page-sizes"],
    },
    Text {
        name: "wasm-wide-arithmetic",
        own: &["proposals/wide-arithmetic"],
        changes: &["document/core", "specification/wasm-latest"],
        of: &["wasm", "wasm-content-security-policy", "wasm-custom-page-sizes", "wasm-esm-integration"],
    },
    Text {
        name: "wasm-compact-import-section",
        own: &["proposals/compact-import-section"],
        changes: &["document/core", "specification/wasm-latest"],
        of: &["wasm", "wasm-content-security-policy", "wasm-custom-page-sizes", "wasm-esm-integration"],
    },
    Text {
        name: "wasm-extended-name-section",
        own: &["proposals/extended-name-section"],
        changes: &["document/core", "specification/wasm-latest"],
        of: &["wasm", "wasm-content-security-policy", "wasm-custom-page-sizes"],
    },
];

/// The program that makes the index of instructions, with a line for each.
const INDEX: &str = "index-instructions.py";

/// The texts that are given, page by page.
pub fn read(inputs: &Inputs) -> Result<Vec<Counted>> {
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let mut out = Vec::new();
    for (name, directory) in inputs {
        let text = TEXTS.iter().find(|text| text.name == name);
        let text = text.with_context(|| format!("no text is called {name}"))?;
        for place in text.own {
            for path in files(directory, place)?.into_iter().filter(|path| is_page(path)) {
                let own = read_page(&path)(&read_file(&directory.join(&path))?)?;
                out.push(counted(name, &path, whole(&path, own)));
            }
        }
        for place in text.changes {
            for path in files(directory, place)?.into_iter().filter(|path| is_page(path)) {
                out.push(counted(name, &path, changed(text, &set, directory, &path)?));
            }
        }
    }
    Ok(out)
}

/// Whether a file is a page that is read. The first page of a chapter only lists the others, and what stands beside the pages of a document says how it is built.
fn is_page(path: &str) -> bool {
    let file = path.rsplit('/').next().unwrap_or(path);
    let is_other = file == "index.rst"
        || path == "document/core/index.bs"
        || path.contains("/util/")
        || path.starts_with("document/") && file == "README.md";
    !is_other && (file == INDEX || [".rst", ".bs", ".md", ".spectec"].iter().any(|end| file.ends_with(end)))
}

fn read_file(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

/// The files of a directory of an input, or the one file, by their paths from the root of the input.
fn files(directory: &Path, place: &str) -> Result<Vec<String>> {
    if directory.join(place).is_file() {
        return Ok(vec![place.to_string()]);
    }
    let (mut found, mut open) = (Vec::new(), vec![place.to_string()]);
    while let Some(inside) = open.pop() {
        let folder = directory.join(&inside);
        for entry in std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))? {
            let entry = entry?;
            let path = format!("{inside}/{}", entry.file_name().to_string_lossy());
            let is_folder = entry.file_type()?.is_dir();
            if is_folder { &mut open } else { &mut found }.push(path);
        }
    }
    found.sort_unstable();
    ensure!(!found.is_empty(), "nothing is in {place}");
    Ok(found)
}

/// A page, or the lines of the index as one.
fn read_page(path: &str) -> impl Fn(&str) -> Result<Vec<Section>> {
    move |text| {
        if !path.ends_with(INDEX) {
            return page(path, text);
        }
        let lines = text.lines().filter(|line| line.contains("Instruction("));
        let paragraphs = lines.map(|line| Paragraph::new(Is::Table, line)).collect();
        Ok(vec![Section { name: "the index".to_string(), paragraphs }])
    }
}

/// What a page has that none of the others has, and what it takes out.
fn changed(text: &Text, set: &VersionSet, directory: &Path, path: &str) -> Result<Vec<Section>> {
    let read = read_page(path);
    let own = read(&read_file(&directory.join(path))?)?;
    // The legacy text has its own copy of the page beside the one that it was made from.
    let there = path.replace("document/legacy/exceptions/", "document/");
    let mut others = Vec::new();
    for input in text.of {
        let other = set.directory(input)?.join(&there);
        if other.is_file() {
            others.push(read(&read_file(&other)?).with_context(|| format!("in {input}"))?);
        }
    }
    Ok(whole(path, changes(own, &others)))
}

/// The index of instructions is one table, and any other page is what it was.
fn whole(path: &str, mut found: Vec<Section>) -> Vec<Section> {
    for section in found.iter_mut().filter(|_| path.ends_with(INDEX)) {
        let rows: Vec<String> = section.paragraphs.drain(..).map(|own| own.words).collect();
        section.paragraphs.push(Paragraph::new(Is::Table, &rows.join(" ")));
    }
    found
}

/// The paragraphs of a page that none of the others has in the section of the same name, and at the end of each section what all of them have there and this has not. A new
/// section can say again what another one says, and that is the proposal's too. What all of them have somewhere and this has nowhere is gone as well: a section can have
/// another name in an older copy.
fn changes(own: Vec<Section>, others: &[Vec<Section>]) -> Vec<Section> {
    let words = |page: &[Section]| {
        let mut words: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for section in page {
            let there = words.entry(section.name.clone()).or_default();
            there.extend(section.paragraphs.iter().map(|own| own.words.clone()));
        }
        words
    };
    let there: Vec<_> = others.iter().map(|page| words(page)).collect();
    let here = words(&own);
    let has = |page: &BTreeMap<String, BTreeSet<String>>, section: &str, own: &Paragraph| {
        page.get(section).is_some_and(|words| words.contains(&own.words))
    };
    let has_somewhere = |page: &BTreeMap<String, BTreeSet<String>>, own: &Paragraph| {
        page.values().any(|words| words.contains(&own.words))
    };
    let mut found = own;
    for Section { name, paragraphs } in &mut found {
        paragraphs.retain(|own| !there.iter().any(|other| has(other, name, own)));
    }
    for section in others.first().into_iter().flatten() {
        let is_gone = |own: &&Paragraph| {
            let name = &section.name;
            let from_here = !has(&here, name, own) && there.iter().all(|all| has(all, name, own));
            from_here || !has_somewhere(&here, own) && there.iter().all(|all| has_somewhere(all, own))
        };
        let gone: Vec<&str> =
            section.paragraphs.iter().filter(is_gone).map(|own| own.words.as_str()).collect();
        if gone.is_empty() {
            continue;
        }
        let gone = Paragraph::new(Is::TakenOut, &format!("It takes out: {}", gone.join(" / ")));
        match found.iter_mut().find(|own| own.name == section.name) {
            Some(own) => own.paragraphs.push(gone),
            None => found.push(Section { name: section.name.clone(), paragraphs: vec![gone] }),
        }
    }
    found.retain(|section| !section.paragraphs.is_empty());
    found
}

/// What a page is called in the names of its units: `core/exec/instructions`, `Overview`, `1.3-syntax.instructions`.
fn name_of(path: &str) -> &str {
    let name = path.rsplit_once('.').map_or(path, |(name, _)| name);
    let of_a_proposal = || {
        let rest = name.strip_prefix("proposals/")?;
        Some(rest.split_once('/').map_or(rest, |(_, page)| page))
    };
    let start = ["document/", "specification/wasm-latest/"].iter().find_map(|start| name.strip_prefix(start));
    start.or_else(of_a_proposal).unwrap_or(name)
}

fn counted(name: &str, path: &str, sections: Vec<Section>) -> Counted {
    let said = |section: Section| {
        let mut passage = Passage::default();
        let mut waits = BTreeSet::new();
        for Paragraph { is, words } in &section.paragraphs {
            passage.push(words, is.form());
            match is.construct() {
                Some((kind, what)) => {
                    passage.is_of(kind, what);
                    waits.insert(what.to_string());
                }
                // Prose is done when somebody has said what of it asks for something, and never by itself.
                None => drop(waits.insert(PROSE.to_string())),
            }
        }
        waits.extend(passage.sentences().iter().map(|(binding, _)| binding.waits().to_string()));
        let title = if section.name.is_empty() { "the beginning" } else { &section.name };
        let own = format!("{}: {title}", name_of(path));
        let waits = waits.into_iter().collect();
        let unit = Unit { text: name.to_string(), unit: own.clone(), waits, ..Unit::default() };
        Said { unit, section: own, passage, ..Said::default() }
    };
    let units = sections.into_iter().map(said).collect();
    Counted { text: name.to_string(), cited: name.to_string(), file: path.to_string(), units }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sections(page: &[(&str, &[&str])]) -> Vec<Section> {
        let of = |words: &&str| Paragraph::new(Is::Prose, words);
        let own = page.iter().map(|(name, words)| (name.to_string(), words.iter().map(of).collect()));
        own.map(|(name, paragraphs)| Section { name, paragraphs }).collect()
    }

    /// spec 016 FR4, spec 004 FR25: of a page that a proposal has copied counts what no other copy has, whether it is newer or as old, and what it takes out.
    #[test]
    fn a_copy_counts_by_what_it_changes() {
        let own = sections(&[("A", &["one", "two, shared", "old"]), ("B", &["three"]), ("D", &["new"])]);
        let newer = sections(&[("A", &["one", "two", "gone", "newer"]), ("B", &["three"]), ("C", &["left"])]);
        let older = sections(&[("A", &["one", "two", "old", "gone"]), ("C", &["left"])]);
        let shown = |found: Vec<Section>| -> Vec<String> {
            let of = |own: Section| {
                let words: Vec<String> = own.paragraphs.into_iter().map(|own| own.words).collect();
                format!("{}: {}", own.name, words.join(" | "))
            };
            found.into_iter().map(of).collect()
        };
        assert_eq!(
            shown(changes(own.clone(), &[newer, older])),
            ["A: two, shared | It takes out: two / gone", "D: new", "C: It takes out: left"]
        );
        assert_eq!(shown(changes(own.clone(), std::slice::from_ref(&own))), Vec::<String>::new());
        // A new section that says again what another one says, and one that says no more what another one still does.
        let own = sections(&[("A", &["one", "valid"]), ("B", &["two"]), ("New", &["valid", "three"])]);
        let other = sections(&[("A", &["one", "valid"]), ("B", &["two", "one"])]);
        assert_eq!(
            shown(changes(own.clone(), std::slice::from_ref(&other))),
            ["B: It takes out: one", "New: valid | three"]
        );
        // The older copy has the section by another name.
        let older = sections(&[("Before", &["one", "valid", "single"]), ("B", &["two", "one"])]);
        let newer = sections(&[("A", &["one", "valid", "single"]), ("B", &["two", "one"])]);
        let found = shown(changes(own, &[newer, older]));
        assert_eq!(found, ["A: It takes out: single", "B: It takes out: one", "New: valid | three"]);
    }

    /// spec 016 FR4: a unit is called by its page and its section.
    #[test]
    fn pages_have_short_names() {
        for (path, name) in [
            ("document/core/exec/instructions.rst", "core/exec/instructions"),
            ("document/js-api/index.bs", "js-api/index"),
            ("proposals/threads/Overview.md", "Overview"),
            ("proposals/CSP.md", "CSP"),
            ("specification/wasm-latest/1.3-syntax.instructions.spectec", "1.3-syntax.instructions"),
        ] {
            assert_eq!(name_of(path), name);
        }
    }
}
