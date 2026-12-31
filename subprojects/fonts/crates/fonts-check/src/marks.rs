//! What each sentence of the pages is here that a comment of the library does not cite (spec 004 FR25; `units::marks` says what a mark is).
//!
//! `spec-data/opentype/<version>/marks.txt` has a line for a section, for what it says as a whole, and one for each sentence in it that asks for
//! something, by its number there: the address, a number for the words, and the mark.
//!
//! ```text
//! base#baseline-values 0f3a9c21 Fonts.Base.Axis.baseline
//! hhea#:1 77b0c4de Fonts.Rules.boundsOfGlyphsWithContours
//! base#example-5-basecoordformat1-table 5d21c08a reader
//! ```
//!
//! A section with the mark `open` has been looked at, and says something that Lean still has to say: its unit waits for that.
//!
//! The words themselves are not in it: `fonts-check units <address>` prints them from the page. A unit with marks is done when `readings.txt`
//! has who has read all of them beside the one who wrote them, and one of which nothing has to be here has the reasons then.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use units::marks::{Declarations, Mark, Readings, marks, number_of};

const FILE: &str = "marks.txt";

const HEAD: &str = "\
# What makes true what the pages of the OpenType specification say outside of their tables: a section, or a sentence of it by its number, a number
# for its words, and the mark (docs/notation.md, \"Sentences outside the lists\"). `fonts-check mark <file>` writes it, from lines
# `<address> <mark>`, and `fonts-check units <address>` prints the words.
";

/// Whose definitions a mark can name: this library, and those that it uses.
const LEAN: [&str; 4] = [
    "subprojects/fonts/lean",
    "subprojects/raster/lean",
    "subprojects/unicode/lean",
    "subprojects/compression/lean",
];

/// The modules that are generated from the pages, with commands of the library in the place of Lean's own.
const GENERATED: &str = "subprojects/fonts/lean/Fonts/Gen";

/// A line of the file.
struct Line {
    number: u32,
    marks: Vec<Mark>,
    text: String,
}

/// What a section has whose Lean is still to be written.
const OPEN: &str = "open";

fn read(mark: &str) -> Result<Vec<Mark>> {
    if mark == OPEN { Ok(Vec::new()) } else { marks(mark) }
}

/// Everything that marks say, and everything that they can name.
#[derive(Default)]
pub struct Marks {
    lines: BTreeMap<String, Line>,
    lean: Declarations,
    readings: Readings,
    /// The section about fonts of `docs/open-points.md`.
    points: String,
    /// The pages of `docs/spec-issues/`.
    issues: BTreeSet<String>,
}

/// A number for some words, which is another one when they are.
pub fn number(words: &str) -> u32 {
    let line = words.split_whitespace().collect::<Vec<_>>().join(" ");
    number_of(&line) as u32
}

/// What a unit is by its marks.
pub struct Tied {
    /// The number of its words, the marks and the Lean that they name.
    pub number: u64,
    pub is_read: bool,
    /// What a second agent reads beside the words.
    pub says: String,
}

impl Marks {
    /// The marks of a version, or others in their place, with what they can name in the repository.
    pub fn read(root: &Path, version: &str, marked: Option<&str>, points: String) -> Result<Marks> {
        let data = directory(root, version);
        let text = marked.map_or_else(|| written(&data), |text| Ok(text.to_string()))?;
        let mut lean = Declarations::default();
        for library in LEAN {
            lean.read(&root.join(library))?;
        }
        for entry in std::fs::read_dir(root.join(GENERATED)).context(GENERATED)? {
            lean.add(&plain(&std::fs::read_to_string(entry?.path())?));
        }
        let mut issues = BTreeSet::new();
        for entry in std::fs::read_dir(root.join("docs/spec-issues")).context("docs/spec-issues")? {
            let name = entry?.file_name().to_string_lossy().into_owned();
            issues.extend(name.strip_suffix(".md").map(str::to_string));
        }
        let all = Marks { lines: lines(&text)?, lean, readings: Readings::at(&data)?, points, issues };
        for (address, line) in &all.lines {
            for mark in &line.marks {
                all.check(address, mark).with_context(|| format!("the mark of {address}"))?;
            }
        }
        Ok(all)
    }

    /// Fail unless a mark names what there is.
    fn check(&self, address: &str, mark: &Mark) -> Result<()> {
        match mark {
            Mark::Lean(names) => {
                for name in names {
                    ensure!(self.lean.said(name).is_some(), "no Lean is called `{name}`");
                }
            }
            Mark::Issue(pages) => {
                for page in pages {
                    ensure!(self.issues.contains(page), "docs/spec-issues has no page `{page}`");
                }
            }
            Mark::Choice(of) => {
                let section = address.rsplit_once(':').map_or(address, |(section, _)| section).to_string();
                for section in if of.is_empty() { std::slice::from_ref(&section) } else { of } {
                    ensure!(
                        self.points.contains(&format!("`{section}")),
                        "docs/open-points.md does not cite `{section}`"
                    );
                }
            }
            Mark::Data(_) | Mark::Words(_) | Mark::Steps(_) => {
                bail!("the pages of OpenType have no such marks")
            }
            Mark::Text(_) | Mark::Reader | Mark::Head | Mark::Out(_) => {}
        }
        Ok(())
    }

    /// Whether some words have a mark. It has to be of these words.
    pub fn has(&self, address: &str, words: &str) -> Result<bool> {
        let Some(line) = self.lines.get(address) else { return Ok(false) };
        let own = number(words);
        ensure!(
            line.number == own,
            "the words of {address} are others than those that its mark is about: {own:08x}"
        );
        Ok(!line.marks.is_empty())
    }

    /// Whether somebody has looked at a section whose Lean is still to be written.
    pub fn is_open(&self, address: &str) -> bool {
        self.lines.get(address).is_some_and(|line| line.marks.is_empty())
    }

    /// Why nothing of these addresses has to be here, if each has a mark that says so.
    pub fn left_out(&self, addresses: &BTreeSet<String>) -> Option<String> {
        let mut reasons = BTreeSet::new();
        for mark in addresses.iter().map(|address| self.lines.get(address)).collect::<Option<Vec<_>>>()? {
            for mark in &mark.marks {
                reasons.insert(match mark {
                    Mark::Reader => "it explains, and asks for nothing",
                    Mark::Head => "it only introduces what stands under it",
                    Mark::Out(why) => why,
                    _ => return None,
                });
            }
        }
        Some(reasons.into_iter().collect::<Vec<_>>().join("; ")).filter(|why| !why.is_empty())
    }

    /// What a unit with these words is by the marks of these addresses.
    pub fn tie(&self, unit: &str, words: &str, addresses: &BTreeSet<String>) -> Tied {
        let mut says = String::new();
        for (address, line) in
            addresses.iter().filter_map(|address| Some((address, self.lines.get(address)?)))
        {
            says += &format!("{address} {}\n", line.text);
            for name in
                line.marks.iter().flat_map(|mark| if let Mark::Lean(names) = mark { &names[..] } else { &[] })
            {
                says += self.lean.said(name).unwrap_or_default();
                says.push('\n');
            }
        }
        let number = number_of(&format!("{words}\n{says}"));
        Tied { number, is_read: self.readings.has(&reading(unit), number), says }
    }

    /// Fail if a mark is of something that the pages do not have.
    pub fn are_of(&self, addresses: &BTreeSet<&String>) -> Result<()> {
        let gone: Vec<&String> = self.lines.keys().filter(|address| !addresses.contains(address)).collect();
        ensure!(gone.is_empty(), "{FILE} has addresses that no page has: {gone:?}");
        Ok(())
    }
}

/// The name under which a second agent reads the marks of a unit, all together: what its comments account for has names of its own.
pub fn reading(unit: &str) -> String {
    format!("{unit}:marks")
}

fn directory(root: &Path, version: &str) -> std::path::PathBuf {
    root.join("subprojects/fonts/spec-data/opentype").join(version)
}

fn written(data: &Path) -> Result<String> {
    let path = data.join(FILE);
    if !path.is_file() {
        return Ok(String::new());
    }
    std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
}

/// The lines of the file. An address can have spaces in it, and the number behind it has eight digits.
fn lines(text: &str) -> Result<BTreeMap<String, Line>> {
    let mut out = BTreeMap::new();
    for line in text.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()) {
        let is_number = |word: &str| word.len() == 8 && word.chars().all(|c| c.is_ascii_hexdigit());
        let at = line
            .match_indices(' ')
            .map(|(at, _)| at)
            .find(|at| line[at + 1..].split(' ').next().is_some_and(is_number));
        let at = at.with_context(|| format!("no number in `{line}`"))?;
        let (address, number, mark) = (&line[..at], &line[at + 1..at + 9], line[at + 9..].trim_start());
        let own = Line {
            number: u32::from_str_radix(number, 16)?,
            marks: read(mark).with_context(|| address.to_string())?,
            text: mark.to_string(),
        };
        ensure!(out.insert(address.to_string(), own).is_none(), "{address} has two marks");
    }
    Ok(out)
}

/// The commands of `Fonts.Record` as Lean's own, for whoever looks for declarations.
fn plain(module: &str) -> String {
    let mut out = String::new();
    for line in module.lines() {
        let word = line.split(' ').next().unwrap_or_default();
        let own = match word {
            "record" | "table_of" => line.replacen(word, "structure", 1),
            "variants" => line.replacen(word, "inductive", 1),
            _ => line.to_string(),
        };
        out += &own;
        out.push('\n');
    }
    out
}

/// Put marks into the file, from lines `<address> <mark>`; `-` in the place of a mark takes one away, and `~` in a name of Lean stands for `Fonts.`.
/// `says` has the words of every address, in the order of the pages.
pub fn mark(root: &Path, version: &str, says: &[(String, String)], new: &str) -> Result<usize> {
    let data = directory(root, version);
    let mut all: BTreeMap<String, String> =
        lines(&written(&data)?)?.into_iter().map(|(address, line)| (address, line.text)).collect();
    let words: BTreeMap<&str, &str> =
        says.iter().map(|(address, says)| (address.as_str(), says.as_str())).collect();
    let mut count = 0;
    for line in new.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()) {
        // The longest address that the line begins with.
        let ends = line.match_indices(' ').map(|(at, _)| at).filter(|at| words.contains_key(&line[..*at]));
        let at = ends.max().with_context(|| format!("no page has the address of `{line}`"))?;
        let (address, text) = (&line[..at], line[at + 1..].trim().replace('~', "Fonts."));
        if text == "-" {
            all.remove(address);
        } else {
            read(&text).with_context(|| address.to_string())?;
            all.insert(address.to_string(), text);
        }
        count += 1;
    }
    let mut out = HEAD.to_string();
    for (address, words) in says {
        if let Some(mark) = all.get(address) {
            out += &format!("{address} {:08x} {mark}\n", number(words));
        }
    }
    // What the new ones name has to be there.
    Marks::read(root, version, Some(&out), crate::coverage::points(root)?)?;
    let path = data.join(FILE);
    std::fs::write(&path, out).with_context(|| format!("writing {}", path.display()))?;
    Ok(count)
}

/// Marks for a test, with what they can name.
#[cfg(test)]
pub fn of(text: &str, lean: &str) -> Result<Marks> {
    let mut all =
        Marks { lines: lines(text)?, points: "| `a#open:1` | It |".to_string(), ..Marks::default() };
    all.lean.add(&plain(lean));
    all.issues.insert("a-slip".to_string());
    for (address, line) in &all.lines {
        line.marks.iter().try_for_each(|mark| all.check(address, mark))?;
    }
    Ok(all)
}

#[cfg(test)]
mod tests {
    use super::*;

    const LEAN: &str = "namespace Fonts\n\n/-- One. -/\nrecord Head in \"head\" \"\" where\n  version : uint16\n\ntable_of Bits in \"head\" \"flags\" where\n  \
                        BOLD := 0x01\n\ndef f : Nat := 1\n\nend Fonts\n";

    /// spec 004 FR25, spec 064 FR23: a mark names what there is, its words are those of the page, and an address can have spaces.
    #[test]
    fn marks_of_pages_name_what_there_is() {
        let of = |text: &str| of(text, LEAN);
        let words = "It must be so.";
        let line = |mark: &str| format!("a/A header, 1.0:2 {:08x} {mark}\n", number(words));
        for mark in [
            "Fonts.f",
            "Fonts.Head, Fonts.Head.version",
            "Fonts.Bits.BOLD",
            "reader",
            "issue a-slip",
            "text rfc3986#5",
        ] {
            let all = of(&line(mark)).unwrap();
            assert!(all.has("a/A header, 1.0:2", "It  must be\nso.").unwrap(), "{mark}");
            assert!(
                all.has("a/A header, 1.0:2", "It must be so!").is_err() && !all.has("a#b", words).unwrap()
            );
        }
        for mark in ["Fonts.g", "issue another", "data", "because", "choice", "reader; Fonts.f", ""] {
            assert!(of(&line(mark)).is_err(), "{mark}");
        }
        assert!(of("a#open:1 00000000 choice\na#b 00000000 choice a#open\n").is_ok());
        let seen = of(&line("open")).unwrap();
        assert!(
            !seen.has("a/A header, 1.0:2", words).unwrap()
                && seen.is_open("a/A header, 1.0:2")
                && !seen.is_open("a#b")
        );
        assert!(of("a#b reader\n").is_err() && of("a#b 00000000 reader\na#b 00000000 head\n").is_err());
    }

    /// spec 004 FR25: what is left out has its reasons, only when nothing of the unit has to be here.
    #[test]
    fn what_is_left_out_has_its_reasons() {
        let all = of("a#b 00000000 head\na#b:1 00000000 reader\na#c 00000000 Fonts.f\n", LEAN).unwrap();
        let of = |addresses: &[&str]| all.left_out(&addresses.iter().map(|one| one.to_string()).collect());
        assert_eq!(
            of(&["a#b", "a#b:1"]).as_deref(),
            Some("it explains, and asks for nothing; it only introduces what stands under it")
        );
        assert!(of(&["a#b", "a#c"]).is_none() && of(&["a#b", "a#d"]).is_none() && of(&[]).is_none());
    }

    /// spec 004 FR25: a reading is of the words, the marks and the Lean that they name, and one that changes has to be read again.
    #[test]
    fn readings_are_of_words_marks_and_lean() {
        let addresses = BTreeSet::from(["a#b".to_string(), "a#b:1".to_string()]);
        let number = |text: &str, lean: &str, words: &str| {
            of(text, lean).unwrap().tie("a#b", words, &addresses).number
        };
        let text = "a#b 00000000 Fonts.f\n";
        let first = number(text, LEAN, "It is so.");
        assert_eq!(first, number(text, LEAN, "It is so."));
        assert_ne!(first, number(text, LEAN, "It is not so."));
        assert_ne!(first, number(text, &LEAN.replace("Nat := 1", "Nat := 2"), "It is so."));
        assert_ne!(first, number("a#b 00000000 Fonts.f\na#b:1 00000000 reader\n", LEAN, "It is so."));
    }
}
