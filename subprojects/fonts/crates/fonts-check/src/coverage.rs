//! `fonts-check coverage --input opentype=<directory>`: the units of the OpenType specification, a line of JSON for each
//! (spec 004 FR25). What they are is read from its pages, and which are done from the repository:
//!
//! - a structure, a table of numbers with a meaning or an example with its bytes, when its suite compares it and nothing of
//!   it differs, and every sentence in its cells that says what must be is quoted;
//! - a section, when a comment of the library cites its address, `gvar#processing`, and every sentence in it that says what
//!   must be is quoted there or in `docs/open-points.md`.
//!
//! What no word says that it asks for something counts apart, until the library cites it. A section or a sentence that no comment cites can
//! have a mark instead (`marks.rs`), and then it is done when somebody else has read that.
//!
//! A comment by hand says no more than that the Lean beside it does what a sentence asks for: a second agent reads the two, and `spec-data/opentype/<version>/readings.txt` keeps that (`units::beside`).
//! `show opentype [<unit> …]` has the words beside the Lean, all that waits for that agent without a unit, and `sign opentype <lane> [<unit> …]` the file with these. The marks of a unit are read together, as
//! `<unit>:marks`. What a generated module cites is read with its generator, and what a suite compares with the suite.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Expectations, Mode, Status};
use units::beside::{Accounted, Beside};
use units::lean;
use units::marked::HEAD_OF_READINGS;
use units::marks::{Readings, SECOND, SECOND_OF_NOTHING, Signed, Waiting};
use units::sentences::{Form, Passage};
use units::{Kind, Unit};
use versions::{DEFAULT_SET, Versions};

use crate::examples;
use crate::marks::{self, Marks};
use fonts_pages::{Block, Page, Section, pages, version, words};
use fonts_pages::{structures, values};

const TEXT: &str = "opentype";

/// The section with the types that every structure is made of.
const DATA_TYPES: &str = "otff#data-types";

/// What a unit waits for.
const PROSE: &str = "somebody to look at it";
const EXAMPLES: &str = "examples and test vectors";
const DEFINITION: &str = "a definition in words";

/// Print the units, one a line; with `--sentences` instead what is said there of what has to be and is cited nowhere; or what is asked of all that comments account for.
pub fn print(arguments: &[String]) -> Result<()> {
    use std::io::Write as _;
    let (inputs, others) = units::inputs(arguments)?;
    let is_of_sentences = others == ["--sentences"];
    let asked: Vec<&str> = others.iter().map(String::as_str).collect();
    let is_asked = matches!(asked[..], ["show" | "sign", TEXT, ..]);
    ensure!(is_of_sentences || is_asked || others.is_empty(), "no option {}", others.join(" "));
    let mut out = std::io::stdout().lock();
    for (name, directory) in inputs {
        ensure!(name == TEXT, "`{name}` is no text that this program reads");
        let known = Known::read(Path::new("."), &version(&directory)?)?;
        let pages = pages(&directory)?;
        if is_asked {
            let asked = [&[asked[0]], &asked[2..]].concat();
            write!(out, "{}", known.answer(&pages, &asked)?)?;
            continue;
        }
        let found = units(&pages, &known)?;
        if !is_of_sentences {
            let mut read: BTreeMap<_, _> =
                pages.iter().map(|page| (format!("{}.md", page.name), 0)).collect();
            for (Unit { unit, .. }, _) in &found {
                // `gvar#processing`, `gvar/'gvar' header`
                let page = unit.split(['#', '/']).next().unwrap_or_default();
                *read.get_mut(&format!("{page}.md")).with_context(|| format!("`{unit}` is of no page"))? += 1;
            }
            writeln!(out, "{}", units::read_line(TEXT, &read))?;
        }
        for (unit, open) in found {
            match is_of_sentences {
                true => open.open.iter().try_for_each(|sentence| writeln!(out, "{sentence}"))?,
                false => writeln!(out, "{}", unit.line()?)?,
            }
        }
    }
    Ok(())
}

/// The pinned pages, and what the repository has of them.
fn pinned() -> Result<(String, Vec<Page>)> {
    let versions = Versions::load(Path::new("."))?;
    let directory = versions.set(DEFAULT_SET)?.directory(TEXT)?;
    Ok((version(&directory)?, pages(&directory)?))
}

/// Whether a unit is one of some, or of one of the pages.
fn is_asked(unit: &str, names: &[String]) -> bool {
    names.is_empty()
        || names.iter().any(|name| unit == name || unit.split(['#', '/']).next() == Some(name.as_str()))
}

/// `units [<page or unit> …]`: what units say, each with the numbers of its sentences that ask for something, what it waits for, and what ties
/// it to the library.
pub fn show(names: &[String]) -> Result<()> {
    let (version, pages) = pinned()?;
    let known = Known::read(Path::new("."), &version)?;
    for (unit, own) in units(&pages, &known)?.iter().filter(|(unit, _)| is_asked(&unit.unit, names)) {
        let state = unit.excluded.as_ref().map_or_else(|| unit.waits.join("; "), |why| format!("({why})"));
        println!("== {}: {state}", unit.unit);
        let mut words = own.words.clone();
        for (place, sentence) in &own.all {
            let number = place.rsplit_once(':').map_or("", |(_, number)| number);
            words = words.replacen(sentence.as_str(), &format!("[{number}] {sentence}"), 1);
        }
        println!("{}", words.trim_end());
        if !own.marked.is_empty() {
            let says = known.marks.tie(&unit.unit, &own.words, &own.marked).says;
            println!("  → {}", says.trim_end().replace('\n', "\n    "));
        }
    }
    Ok(())
}

/// `mark <file>`: put marks into `marks.txt`, from lines `<address> <mark>`.
pub fn mark(file: &str) -> Result<()> {
    let (version, pages) = pinned()?;
    let root = Path::new(".");
    // The marks that are there may be wrong by now.
    let known = Known { version: version.clone(), ..Known::default() };
    let mut says: Vec<(String, String)> = Vec::new();
    for (unit, own) in units(&pages, &known)? {
        says.push((unit.unit, own.words));
        says.extend(own.all);
    }
    let new = text(Path::new(file))?;
    println!("{} marks", marks::mark(root, &version, &says, &new)?);
    Ok(())
}

/// Whether every place that a comment of the library cites is on the pages.
pub fn check(root: &Path, directory: &Path) -> Result<()> {
    units(&pages(directory)?, &Known::read(root, &version(directory)?)?).map(|_| ())
}

/// What the repository has of the specification.
#[derive(Default)]
struct Known {
    /// The addresses that comments of the library cite: `gvar#processing`.
    cited: BTreeSet<String>,
    /// Those that comments of tests cite: examples.
    tested: BTreeSet<String>,
    /// What the page of departures cites. It has to be there, and nothing is done by it.
    departed: Cited,
    /// The sentences that say what has to be and that the library or an open point cites, by their numbers in their unit:
    /// `gvar#processing:2`, and `gvar/'gvar' header:1` for one in a table.
    sentences: BTreeSet<String>,
    /// Where each address and each sentence is cited, `<path>:<line>`.
    places: BTreeMap<String, BTreeSet<String>>,
    /// The Lean beside the comments, and who has read what of it.
    beside: Beside,
    readings: Readings,
    /// What each suite is expected to say of the version of the pages.
    suites: BTreeMap<&'static str, Expectations>,
    /// What is said of sections and sentences in no comment.
    marks: Marks,
    version: String,
}

/// Addresses, and sentences by their numbers.
#[derive(Default)]
struct Cited {
    cited: BTreeSet<String>,
    sentences: BTreeSet<String>,
}

/// What a unit says: its words, and its sentences that say what has to be, each as it is cited.
#[derive(Debug, Default)]
struct Sentences {
    words: String,
    there: BTreeSet<String>,
    /// Those that nobody cites and that have no mark, with their words.
    open: Vec<String>,
    /// All of them with their words, by their addresses.
    all: Vec<(String, String)>,
    /// The addresses that have a mark, the unit's own among them.
    marked: BTreeSet<String>,
    /// The sentences that a comment cites or an open point.
    is_cited: bool,
    /// Those that comments cite, each with its words.
    cited: Vec<(String, String)>,
}

impl Known {
    /// Read the library, the open points, the marks and the expectations below the root of the repository.
    fn read(root: &Path, version: &str) -> Result<Known> {
        let own = root.join("subprojects/fonts");
        let mut known = Known {
            version: version.to_string(),
            beside: Beside::of(root),
            readings: Readings::at(&own.join("spec-data").join(TEXT).join(version))?,
            ..Known::default()
        };
        let generated = own.join("lean/Fonts/Gen/Index.lean");
        ensure!(
            generated.is_file(),
            "{} is not there: `cargo xtask gen` writes the modules that cite most of the text",
            generated.display()
        );
        known.modules(root, &own.join("lean"))?;
        known.open_points(&text(&root.join("docs/open-points.md"))?);
        known.marks = Marks::read(root, version, None, points(root)?)?;
        known.departures(&text(&root.join("docs/disagreements.md"))?);
        for suite in ["structures", "values", "examples"] {
            let path = own.join("tests/expectations").join(suite).join("latest.txt");
            let expected =
                Expectations::read(&text(&path)?).with_context(|| format!("{}", path.display()))?;
            known.suites.insert(suite, expected);
        }
        Ok(known)
    }

    /// The modules of a directory, but for the programs that run tests.
    fn modules(&mut self, root: &Path, directory: &Path) -> Result<()> {
        let entries = std::fs::read_dir(directory);
        for entry in entries.with_context(|| format!("reading {}", directory.display()))? {
            let path = entry?.path();
            let name = path.file_name().unwrap_or_default().to_string_lossy().into_owned();
            if path.is_dir() && name != "Run" {
                self.modules(root, &path)?;
            } else if name.ends_with("Test.lean") {
                self.tested.extend(places(&text(&path)?));
            } else if name.ends_with(".lean") {
                let place = path.strip_prefix(root).unwrap_or(&path).display().to_string();
                self.module(&place, &text(&path)?);
            }
        }
        Ok(())
    }

    fn module(&mut self, path: &str, source: &str) {
        for comment in lean::split(source).comments {
            self.cites(&comment.text, &format!("{path}:{}", comment.line));
        }
    }

    /// What a comment or a page cites that stands there: addresses in backquotes, with the numbers of sentences after them.
    fn cites(&mut self, text: &str, at: &str) {
        for cited in text
            .split('`')
            .skip(1)
            .step_by(2)
            .map(|cited| cited.split_whitespace().collect::<Vec<_>>().join(" "))
        {
            let (place, numbers) = cited.rsplit_once(':').unwrap_or((&cited, ""));
            let is_number = |number: &&str| !number.is_empty() && number.chars().all(|c| c.is_ascii_digit());
            let numbers: Vec<&str> = numbers.split(',').map(str::trim).filter(is_number).collect();
            let sentences: Vec<String> = numbers.iter().map(|number| format!("{place}:{number}")).collect();
            if place.contains('#') {
                self.cited.insert(place.to_string());
            }
            let of_section = place.contains('#').then(|| place.to_string());
            for name in of_section.iter().chain(&sentences) {
                self.places.entry(name.clone()).or_default().insert(at.to_string());
            }
            self.sentences.extend(sentences);
        }
    }

    /// What the section about fonts cites, line by line.
    fn open_points(&mut self, page: &str) {
        let start = page.find("\n## Fonts\n").map_or(page.len(), |at| at + 1);
        let end = page[start..].find("\n## ").map_or(page.len(), |at| start + at);
        let before = page[..start].matches('\n').count();
        for (i, line) in page[start..end].lines().enumerate() {
            self.cites(line, &format!("docs/open-points.md:{}", before + i + 1));
        }
    }

    /// The page has a section for each text, and only OpenType's names of pages are found in it.
    fn departures(&mut self, page: &str) {
        let mut own = Known::default();
        own.cites(page, "");
        self.departed = Cited { cited: own.cited, sentences: own.sentences };
    }

    /// The comments by hand that cite a section or a sentence: nothing where a generated module does, for that is read with its generator.
    fn by(&self, name: &str) -> BTreeSet<String> {
        let own = self.places.get(name).cloned().unwrap_or_default();
        if own.iter().any(|at| at.contains("/Gen/")) { BTreeSet::new() } else { own }
    }

    /// The sentences that comments cite, and the sections whose address one does, each with its words and where that is, in the order of the pages: a second agent reads these beside the Lean there. What a
    /// suite compares is no part of it.
    fn accounted(&self, pages: &[Page]) -> Result<Vec<Accounted>> {
        let mut found = Vec::new();
        for (_, sentences) in units(pages, self)? {
            found.extend(sentences.cited);
        }
        for page in pages.iter().filter(|page| page.name != CHANGES) {
            let own = page.sections.iter().map(|section| (place(page, section), says(page, section)));
            found.extend(own.filter(|(name, words)| self.cited.contains(name) && !words.is_empty()));
        }
        let own = found.into_iter().map(|(name, words)| Accounted { by: self.by(&name), name, words });
        Ok(own.filter(|own| !own.by.is_empty()).collect())
    }

    /// Whether a second agent has read what comments cite of this, if they do.
    fn is_read(&self, name: &str, words: &str) -> bool {
        let by = self.by(name);
        self.beside.is_read(&self.readings, name, words, by.iter().map(String::as_str))
    }

    /// Whether the suite of a table finds in the library what the page has; for an example it is enough that a test cites its section.
    fn compares(&self, page: &Page, table: &Tabular) -> bool {
        let has_it =
            |section: &&Section| table.tables.iter().any(|at| section.blocks.contains(&Block::Table(*at)));
        let is_tested = |section: &Section| self.tested.contains(&place(page, section));
        if table.kind == Kind::Data && page.sections.iter().filter(has_it).any(is_tested) {
            return true;
        }
        if table.kind == Kind::Data && !examples::is_compared(page) {
            return false;
        }
        let id = format!("{}/{}/{}", self.version, page.name, words(&table.caption));
        let passes = |expected: &Expectations| {
            let ends = expected.of(&(id.clone(), Mode::Only)).map_or(Status::Pass, |cause| cause.status);
            expected.runs(&self.version) && ends == Status::Pass
        };
        self.suites.get(table.suite()).is_some_and(passes)
    }

    /// The sentences of a unit that say what has to be, each with its number there, and what the unit waits for with those that are cited
    /// nowhere and have no mark.
    fn open(&self, unit: &str, passage: &Passage) -> Result<(Sentences, BTreeSet<&'static str>)> {
        let mut sentences: Vec<&str> = Vec::new();
        let mut waits = BTreeSet::new();
        let mut found = Sentences { words: passage.text().to_string(), ..Sentences::default() };
        for (binding, sentence) in passage.sentences() {
            // One sentence can have two words that bind.
            let number = sentences.iter().position(|one| *one == sentence).unwrap_or_else(|| {
                sentences.push(sentence);
                sentences.len() - 1
            }) + 1;
            let place = format!("{unit}:{number}");
            if self.sentences.contains(&place) {
                found.is_cited = true;
                if !self.is_read(&place, sentence) {
                    waits.insert(SECOND);
                }
                found.cited.push((place.clone(), sentence.to_string()));
            } else if self.marks.has(&place, sentence)? {
                found.marked.insert(place.clone());
            } else {
                waits.insert(binding.waits());
                found.open.push(format!("{place} {sentence}"));
            }
            if found.there.insert(place.clone()) {
                found.all.push((place, sentence.to_string()));
            }
        }
        found.open.dedup();
        found.cited.dedup();
        Ok((found, waits))
    }

    /// A unit that waits only for whoever reads its marks, or for nothing, as they say.
    fn by_marks(&self, mut unit: Unit, sentences: &Sentences) -> Unit {
        if !unit.waits.is_empty() || sentences.marked.is_empty() {
            return unit;
        }
        if !self.marks.tie(&unit.unit, &sentences.words, &sentences.marked).is_read {
            let is_out = !sentences.is_cited && self.marks.left_out(&sentences.marked).is_some();
            unit.waits = vec![if is_out { SECOND_OF_NOTHING } else { SECOND }.to_string()];
        } else if !sentences.is_cited {
            unit.excluded = self.marks.left_out(&sentences.marked);
        }
        unit
    }

    /// What is asked of all that a second agent reads: `show [<unit> …]` and `sign <lane> [<unit> …] [--but <unit> …]`, as `units::beside` has them for comments, and with the marks of each unit beside these.
    fn answer(&self, pages: &[Page], asked: &[&str]) -> Result<String> {
        fn is_named(own: &str, name: &str) -> bool {
            own.strip_prefix(name).is_some_and(|rest| rest.is_empty() || rest.starts_with(['/', '.', ':']))
        }
        let all = self.accounted(pages)?;
        let mut marked = Vec::new();
        for (unit, own) in units(pages, self)? {
            if !own.marked.is_empty() {
                let tied = self.marks.tie(&unit.unit, &own.words, &own.marked);
                marked.push((marks::reading(&unit.unit), own.words, tied));
            }
        }
        match asked {
            ["show", names @ ..] => {
                let mut out = self.beside.answer(self.readings.clone(), &all, asked)?;
                for (name, words, tied) in &marked {
                    if if names.is_empty() {
                        !tied.is_read
                    } else {
                        names.iter().any(|asked| is_named(name, asked))
                    } {
                        out += &format!(
                            "{name} ({})\n",
                            if tied.is_read { "read" } else { "waits for a second reader" }
                        );
                        words.lines().for_each(|line| out += &format!("  {line}\n"));
                        tied.says.lines().for_each(|line| out += &format!("      | {line}\n"));
                    }
                }
                Ok(out)
            }
            ["sign", lane, names @ ..] => {
                let signed = Signed::of(names)?;
                let of_comments = self.beside.unread(&self.readings, &all)?.into_iter();
                let mut waits: Vec<Waiting> =
                    of_comments.map(|(own, number)| (own.name.clone(), (own.name.clone(), number))).collect();
                waits.extend(
                    marked
                        .iter()
                        .filter(|(_, _, tied)| !tied.is_read)
                        .map(|(name, _, tied)| (name.clone(), (name.clone(), tied.number))),
                );
                waits.retain(|(own, _)| {
                    signed.names.is_empty() || signed.names.iter().any(|name| is_named(own, name))
                });
                for name in &signed.names {
                    ensure!(
                        waits.iter().any(|(own, _)| is_named(own, name)),
                        "nothing of `{name}` waits for a second reader"
                    );
                }
                let (read, _) = signed.of_waiting(&waits, is_named)?;
                let mut readings = self.readings.clone();
                readings.sign(read, lane);
                readings.keep(
                    &all.into_iter()
                        .map(|own| own.name)
                        .chain(marked.into_iter().map(|(name, ..)| name))
                        .collect(),
                );
                Ok(readings.show(HEAD_OF_READINGS))
            }
            _ => bail!("`show <text> [<unit> …]` and `sign <text> <lane> [<unit> …] [--but <unit> …]`"),
        }
    }
}

/// What a section says in words, a paragraph in a line of its own.
fn says(page: &Page, section: &Section) -> String {
    let of = |block: &Block| match block {
        Block::Text(words) | Block::Step(words) => words.text(),
        Block::Code { lines, .. } => lines.join("\n"),
        Block::Table(at) => {
            let table = &page.tables[*at];
            let rows = std::iter::once(&table.columns).chain(&table.rows);
            rows.map(|row| row.join(" | ")).collect::<Vec<_>>().join("\n")
        }
        Block::Heading(_) | Block::Caption(_) | Block::Figure(_) | Block::Empty(_) => String::new(),
    };
    section.blocks.iter().map(of).filter(|words| !words.is_empty()).collect::<Vec<_>>().join("\n")
}

/// The addresses in the comments of a module: `gvar#processing`.
fn places(source: &str) -> BTreeSet<String> {
    let is_of_one = |c: char| c.is_ascii_alphanumeric() || matches!(c, '#' | '-' | '_');
    let comments = lean::split(source).comments;
    let words = comments.iter().flat_map(|comment| comment.text.split(|c: char| !is_of_one(c)));
    words.filter(|word| word.contains('#')).map(str::to_string).collect()
}

/// The section about fonts of the open points.
pub fn points(root: &Path) -> Result<String> {
    let page = text(&root.join("docs/open-points.md"))?;
    Ok(page.split("\n## ").find(|section| section.starts_with("Fonts\n")).unwrap_or_default().to_string())
}

fn text(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

/// The units of all pages, each with the sentences that it waits for.
fn units(pages: &[Page], known: &Known) -> Result<Vec<(Unit, Sentences)>> {
    let names = Names::of(pages);
    let mut found = Vec::new();
    for page in pages {
        let own = tabular(page);
        for one in &own {
            found.push(table(page, one, known, &names)?);
        }
        let is_own: BTreeSet<usize> = own.iter().flat_map(|one| one.tables.iter().copied()).collect();
        for one in &page.sections {
            found.extend(section(page, one, &is_own, known, &names)?);
        }
    }
    // An address that no page has is a slip, or the page has changed.
    let there: BTreeSet<&String> = found.iter().flat_map(|(_, sentences)| &sentences.there).collect();
    let is_there = |place: &&String| names.sections.contains_key(*place);
    let is_one =
        |place: &&String| place.split_once('#').is_some_and(|(page, _)| names.pages.contains_key(page));
    let departed = &known.departed;
    let missing = known.cited.iter().chain(&departed.cited).filter(is_one).filter(|place| !is_there(place));
    // Nor has a unit a sentence with a number that none of its sentences has.
    let is_a_unit = |place: &&String| {
        place.rsplit_once(':').is_some_and(|(unit, _)| {
            found.iter().any(|(own, _)| own.unit == unit) || is_one(&&unit.to_string())
        })
    };
    let sentences = known.sentences.iter().chain(&departed.sentences);
    let missing: Vec<&String> =
        missing.chain(sentences.filter(is_a_unit).filter(|place| !there.contains(place))).collect();
    ensure!(missing.is_empty(), "comments cite places that no page has: {missing:?}");
    let own = found.iter().map(|(unit, _)| &unit.unit);
    known.marks.are_of(&own.chain(there.iter().copied()).collect())?;
    Ok(found)
}

fn unit(name: String, kind: Kind, mut waits: BTreeSet<&str>, mut uses: BTreeSet<String>) -> Unit {
    uses.remove(&name);
    // Whoever writes what is missing has all of it read then.
    if waits.len() > 1 {
        waits.remove(SECOND);
    }
    let waits = waits.into_iter().map(str::to_string).collect();
    Unit { text: TEXT.to_string(), unit: name, kind, waits, uses: uses.into_iter().collect(), excluded: None }
}

/// A unit that is a table of a page, or several with the same rows.
struct Tabular {
    /// `gsub/Ligature table`
    unit: String,
    caption: String,
    kind: Kind,
    tables: Vec<usize>,
}

impl Tabular {
    /// The suite that compares it.
    fn suite(&self) -> &'static str {
        match self.kind {
            Kind::Structure => "structures",
            Kind::Data => "examples",
            _ => "values",
        }
    }

    /// What it waits for as long as its suite does not find what the page has.
    fn waits(&self) -> &'static str {
        match self.kind {
            Kind::Structure => "a structure",
            Kind::Data => EXAMPLES,
            _ => "a table",
        }
    }
}

/// The tables of a page that are units: its structures, its numbers with a meaning, and its examples with their bytes.
fn tabular(page: &Page) -> Vec<Tabular> {
    let structures = structures(page).0.into_iter().map(|table| (Kind::Structure, table.name, table.tables));
    let values = values(page).0.into_iter().map(|table| (Kind::Table, table.name, table.tables));
    let of_example = |at: usize| (Kind::Data, page.tables[at].caption.clone(), vec![at]);
    let examples = examples::with_bytes(page).into_iter().map(of_example);
    let mut names = BTreeSet::new();
    let named = structures.chain(values).chain(examples).map(|(kind, caption, tables)| {
        let mut unit = format!("{}/{}", page.name, if caption.is_empty() { "table" } else { &caption });
        // A structure and the numbers that one of its fields can have stand under one heading.
        if !names.insert(unit.clone()) {
            unit += if kind == Kind::Table { " (values)" } else { " (example)" };
            names.insert(unit.clone());
        }
        Tabular { unit, caption, kind, tables }
    });
    named.collect()
}

/// The address of a section, with that of its page.
fn place(page: &Page, section: &Section) -> String {
    format!("{}#{}", page.name, section.address)
}

/// The unit of a table.
fn table(page: &Page, own: &Tabular, known: &Known, names: &Names) -> Result<(Unit, Sentences)> {
    let mut passage = Passage::default();
    let mut uses = BTreeSet::new();
    for row in own.tables.iter().flat_map(|at| &page.tables[*at].rows) {
        row.iter().for_each(|cell| passage.push(cell, Form::Notation));
        if own.kind == Kind::Structure {
            uses.extend(names.of_row(page, row));
        }
    }
    let (open, mut waits) =
        if own.kind == Kind::Data { Default::default() } else { known.open(&own.unit, &passage)? };
    if !known.compares(page, own) {
        waits.insert(own.waits());
    }
    Ok((known.by_marks(unit(own.unit.clone(), own.kind, waits, uses), &open), open))
}

/// What a section has besides the tables that are units of their own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Construct {
    Instruction,
    Feature,
    Steps,
    Code,
    Tags,
    Table,
}

impl Construct {
    fn waits(self) -> &'static str {
        match self {
            Construct::Instruction => "an instruction of TrueType",
            Construct::Feature => "a registered feature",
            Construct::Steps => "steps",
            Construct::Code => "a formula",
            Construct::Tags => "a table of tags",
            Construct::Table => "a table",
        }
    }
}

/// The page that only says what became of the others.
const CHANGES: &str = "changes";

/// The unit of a section; none for one that has nothing but tables that are units, and pictures.
fn section(
    page: &Page,
    section: &Section,
    is_own: &BTreeSet<usize>,
    known: &Known,
    names: &Names,
) -> Result<Option<(Unit, Sentences)>> {
    let mut passage = Passage::default();
    let mut constructs = BTreeSet::new();
    if section.title.starts_with("Tag: ") {
        constructs.insert(Construct::Feature);
    }
    for block in &section.blocks {
        match block {
            Block::Text(words) => passage.push(&words.text(), Form::Prose),
            Block::Step(words) => {
                passage.push(&words.text(), Form::Prose);
                constructs.insert(Construct::Steps);
            }
            Block::Code { lines, .. } => {
                passage.push(&lines.join("\n"), Form::Code);
                constructs.insert(Construct::Code);
            }
            Block::Table(at) if !is_own.contains(at) => {
                let table = &page.tables[*at];
                let rows = || std::iter::once(&table.columns).chain(&table.rows);
                rows().flatten().for_each(|cell| passage.push(cell, Form::Notation));
                let has = |word: &str| rows().any(|row| row.first().is_some_and(|cell| cell == word));
                let is_of_tags =
                    table.columns.iter().any(|name| name == "Tag" || name.to_lowercase().ends_with(" tag"));
                constructs.insert(match () {
                    () if has("Code Range") => Construct::Instruction,
                    () if is_of_tags => Construct::Tags,
                    () => Construct::Table,
                });
            }
            Block::Table(_) | Block::Heading(_) | Block::Caption(_) | Block::Figure(_) | Block::Empty(_) => {}
        }
    }
    if passage.is_empty() {
        return Ok(None);
    }
    let place = place(page, section);
    let (mut open, mut waits) = known.open(&place, &passage)?;
    let is_marked = known.marks.has(&place, passage.text())?;
    if is_marked {
        open.marked.insert(place.clone());
    }
    let is_cited = is_marked || known.cited.contains(&place);
    let is_prose = constructs.is_empty() && passage.sentences().is_empty();
    if !is_cited {
        waits.extend(constructs.iter().map(|construct| construct.waits()));
        if is_prose && !known.marks.is_open(&place) {
            waits.insert(PROSE);
        } else if waits.is_empty() {
            waits.insert(DEFINITION);
        }
    } else if !known.is_read(&place, &says(page, section)) {
        waits.insert(SECOND);
    }
    let has = |of: &[Construct]| of.iter().any(|construct| constructs.contains(construct));
    let kind = match () {
        () if has(&[Construct::Instruction, Construct::Steps, Construct::Code]) => Kind::Algorithm,
        () if has(&[Construct::Tags, Construct::Table]) => Kind::Table,
        () if is_prose && !is_cited && !known.marks.is_open(&place) => Kind::Prose,
        () if is_prose || has(&[Construct::Feature]) => Kind::Definition,
        () => Kind::Requirement,
    };
    let uses = section.links.iter().flat_map(|(target, words)| names.of_link(page, target, words)).collect();
    let mut unit = unit(place, kind, waits, uses);
    if page.name == CHANGES {
        unit.excluded = Some("what changed on the pages, which have it".to_string());
    } else {
        unit = known.by_marks(unit, &open);
    }
    Ok(Some((unit, open)))
}

/// Which units the names and links of the text mean.
struct Names {
    /// Structures by what cells call them, in small letters and without spaces: `coverage` is `CoverageFormat1 table` and
    /// `CoverageFormat2 table`.
    structures: BTreeMap<String, BTreeSet<String>>,
    /// The data types, such as `tag`.
    types: BTreeSet<String>,
    /// By the address of a section: the section, and the tables in it that are units.
    sections: BTreeMap<String, BTreeSet<String>>,
    /// The structures of each page.
    pages: BTreeMap<String, BTreeSet<String>>,
}

impl Names {
    fn of(pages: &[Page]) -> Names {
        let mut names = Names {
            structures: BTreeMap::new(),
            types: BTreeSet::new(),
            sections: BTreeMap::new(),
            pages: BTreeMap::new(),
        };
        for page in pages {
            let mut units: BTreeMap<usize, String> = BTreeMap::new();
            let mut own = BTreeSet::new();
            for table in tabular(page) {
                units.extend(table.tables.iter().map(|at| (*at, table.unit.clone())));
                if table.kind == Kind::Structure {
                    for name in names_of(&table.caption) {
                        names.structures.entry(name).or_default().insert(table.unit.clone());
                    }
                    own.insert(table.unit);
                }
            }
            names.pages.insert(page.name.clone(), own);
            for section in &page.sections {
                let place = place(page, section);
                if place == DATA_TYPES {
                    let tables = section.blocks.iter().filter_map(|block| match block {
                        Block::Table(at) => Some(&page.tables[*at]),
                        _ => None,
                    });
                    let cells = tables.flat_map(|table| &table.rows).filter_map(|row| row.first());
                    names.types.extend(cells.map(|cell| cell.to_lowercase()));
                }
                let is_unit = section.blocks.iter().any(|block| match block {
                    Block::Table(at) => !units.contains_key(at),
                    block => matches!(block, Block::Text(_) | Block::Step(_) | Block::Code { .. }),
                });
                let inside = section.blocks.iter().filter_map(|block| match block {
                    Block::Table(at) => units.get(at).cloned(),
                    _ => None,
                });
                let all = inside.chain(is_unit.then(|| place.clone())).collect();
                names.sections.insert(place, all);
            }
        }
        names
    }

    /// What a row of a structure leads to: the structure or the data types that it is made of, and the structures that an offset is said
    /// to lead to.
    fn of_row(&self, page: &Page, row: &[String]) -> BTreeSet<String> {
        let cell = |i: usize| row.get(i).map_or("", String::as_str);
        let kind = cell(0).split(['[', ' ']).next().unwrap_or_default().to_lowercase();
        if !self.types.contains(&kind)
            && let Some(found) = self.called(page, &kind)
        {
            return found;
        }
        let mut found = BTreeSet::from([DATA_TYPES.to_string()]);
        if kind.starts_with("offset") {
            found.extend(self.named(page, &without_origin(cell(2))));
        }
        found
    }

    /// The structures with a name: those of the page, or those of others.
    fn called(&self, page: &Page, name: &str) -> Option<BTreeSet<String>> {
        let all = self.structures.get(name)?;
        let start = format!("{}/", page.name);
        let own: BTreeSet<String> = all.iter().filter(|unit| unit.starts_with(&start)).cloned().collect();
        Some(if own.is_empty() { all.clone() } else { own })
    }

    /// The structures that some words name, with or without spaces: `Variation Index table`. The longest name counts, and the end of a
    /// word that is no name: `markCoverage table`. One small word is an ordinary one: `the data for this tag`.
    fn named(&self, page: &Page, about: &str) -> BTreeSet<String> {
        let words: Vec<&str> =
            about.split(|c: char| !c.is_alphanumeric()).filter(|word| !word.is_empty()).collect();
        let mut found = BTreeSet::new();
        let mut i = 0;
        while i < words.len() {
            let several = (i + 1..=words.len().min(i + 5)).rev();
            let mut names = several.map(|end| (end, words[i..end].concat().to_lowercase()));
            let is_name = |end: usize| end > i + 1 || words[i].contains(char::is_uppercase);
            let known =
                names.find_map(|(end, name)| Some((end, self.called(page, &name).filter(|_| is_name(end))?)));
            let tail = || {
                let at = words[i].rfind(char::is_uppercase).filter(|at| *at > 0)?;
                Some((i + 1, self.called(page, &words[i][at..].to_lowercase())?))
            };
            let (end, units) = known.or_else(tail).unwrap_or((i + 1, BTreeSet::new()));
            found.extend(units);
            i = end;
        }
        found
    }

    /// What a link leads to: a section with its tables, or the structures of a page. Some have addresses that the page had once, and
    /// then their words say which section is meant.
    fn of_link(&self, page: &Page, target: &str, words: &str) -> BTreeSet<String> {
        let (of, address) = target.split_once('#').unwrap_or((target, ""));
        let of = if of.is_empty() { &page.name } else { of };
        let whole = || self.pages.get(of).cloned().unwrap_or_default();
        if address.is_empty() {
            return whole();
        }
        let start = format!("{of}#{}", fonts_pages::address(words));
        let known = [format!("{of}#{address}"), format!("{of}#tag-{address}"), start.clone()];
        let found = known.iter().find_map(|place| self.sections.get(place)).cloned();
        let begins = || {
            let mut from =
                self.sections.range(start.clone()..).take_while(|(place, _)| place.starts_with(&start));
            from.next().filter(|_| !words.is_empty()).map(|(_, units)| units.clone())
        };
        found.or_else(begins).unwrap_or_else(whole)
    }
}

/// What a cell says of an offset, without where it counts from, which can stand before or behind where it leads: `Offset to A, from B` and
/// `Offset from B to A`.
fn without_origin(about: &str) -> String {
    let Some((before, after)) = about.split_once(" from ") else { return about.to_string() };
    let sentence = after.split(". ").next().unwrap_or_default();
    format!("{before} {}", sentence.split_once(" to ").map_or("", |(_, to)| to))
}

/// What the text calls a structure, by its caption: `PaintGlyph table (format 10)` is a `PaintGlyph` and a `Paint`, and
/// `CoverageFormat1 table` a `CoverageFormat1` and a `Coverage`.
fn names_of(caption: &str) -> BTreeSet<String> {
    const KINDS: [&str; 4] = ["table", "subtable", "record", "records"];
    let lower = caption.to_lowercase();
    let first = lower.split([',', '(', '—', ':']).next().unwrap_or_default();
    let mut words: Vec<&str> = first.split_whitespace().collect();
    while words.len() > 1 && words.last().is_some_and(|word| KINDS.contains(word)) {
        words.pop();
    }
    let whole: String = words.concat().chars().filter(|c| c.is_alphanumeric()).collect();
    let without = whole.trim_end_matches(|c: char| c.is_ascii_digit());
    let mut names = BTreeSet::from([whole.clone()]);
    names.extend(without.strip_suffix("format").map(str::to_string));
    if whole.starts_with("paint") && lower.contains("(format") {
        names.insert("paint".to_string());
    }
    names.remove("");
    names
}

#[cfg(test)]
mod tests {
    use super::*;
    use fonts_pages::page;

    const PAGE: &str = "---\ntitle: x\n---\n# aaaa — A table\n\nIt is one.\n\n## Overview\n\nMore words, and [others](bbbb).\n\n\
        ## Header\n\n*Header*\n\n| Type | Name | Description |\n|---|---|---|\n| uint16 | version | It must be 1. |\n\
        | Offset16 | setOffset | Offset to Set table, from beginning of header. |\n\n\
        *SetFormat1 table*\n\n| Type | Name | Description |\n|---|---|---|\n| uint16 | count | How many |\n\n\
        | Value | Name |\n|---|---|\n| 1 | ONE |\n\n\
        ## Processing\n\nThe sets should be in order.\n\n1. Take [one](#header).\n2. Give it back.\n\n\
        ## Tables\n\n| Tag | Name |\n|---|---|\n| 'aaaa' | This one |\n\n\
        ## Tags\n\n| Script | Script Tag |\n|---|---|\n| A script | 'abcd' |\n\n\
        ## Example 1\n\n| Hex Data | Source | Comments |\n|---|---|---|\n| 0001 | 1 | version |\n";

    /// The repository as it is with these modules, and with suites that say this.
    fn known(modules: &[&str], fails: &str) -> Known {
        let mut known = Known { version: "1".into(), ..Known::default() };
        modules.iter().for_each(|module| known.module("lean/Fonts/A.lean", module));
        for suite in ["structures", "values", "examples"] {
            known.suites.insert(suite, Expectations::read(&format!("run 1\n{fails}")).unwrap());
        }
        known
    }

    fn shown(known: &Known) -> Vec<String> {
        let units =
            units(&[page("aaaa", PAGE), page("changes", "# Changes\n\nIt must be 2 now.\n")], known).unwrap();
        let show = |(unit, _): &(Unit, Sentences)| {
            let left_out = unit.excluded.as_ref().map_or("", |_| " (left out)");
            let (waits, uses) = (unit.waits.join(" & "), unit.uses.join(" & "));
            format!("{} {:?} waits {waits} uses {uses}{left_out}", unit.unit, unit.kind)
        };
        units.iter().map(show).collect()
    }

    /// spec 004 FR25, spec 064 FR23: every table of a page is a unit, and so is every section that says something.
    #[test]
    fn a_page_gives_its_units() {
        let all = shown(&known(&[], ""));
        assert_eq!(
            all,
            [
                "aaaa/Header Structure waits a sentence that says what must be uses aaaa/SetFormat1 table & otff#data-types",
                "aaaa/SetFormat1 table Structure waits  uses otff#data-types",
                "aaaa/Header (values) Table waits  uses ",
                "aaaa/Tables Table waits  uses ",
                "aaaa/Example 1 Data waits  uses ",
                "aaaa# Prose waits somebody to look at it uses ",
                "aaaa#overview Prose waits somebody to look at it uses ",
                "aaaa#processing Algorithm waits a sentence that says what should be & steps uses aaaa/Header & aaaa/Header (values) & aaaa/SetFormat1 table",
                "aaaa#tags Table waits a table of tags uses ",
                "changes# Requirement waits a sentence that says what must be uses  (left out)",
            ]
        );
    }

    /// spec 004 FR25: a table is done when its suite finds nothing wrong with it, and a section when the library cites its address; and both
    /// only with every sentence cited by its number that says what has to be.
    #[test]
    fn units_are_done_by_the_repository() {
        let cited = "/-- `aaaa/Header:1` -/\ndef a := 1\n/-- The sets (OpenType, `aaaa#processing:1`). -/";
        let waits = |known: &Known| -> Vec<String> {
            let is_open = |line: &String| {
                ["waits  uses", "waits a second reader uses", "left out"]
                    .iter()
                    .all(|own| !line.contains(own))
            };
            let all = shown(known).into_iter().filter(is_open);
            all.map(|line| line.split(" uses ").next().unwrap_or_default().to_string()).collect()
        };
        assert_eq!(
            waits(&known(&[cited], "fail: it is another one\n  1/aaaa/Header\n")),
            [
                "aaaa/Header Structure waits a structure",
                "aaaa/Header (values) Table waits a table",
                "aaaa# Prose waits somebody to look at it",
                "aaaa#overview Prose waits somebody to look at it",
                "aaaa#tags Table waits a table of tags"
            ]
        );
        assert_eq!(
            waits(&known(&[cited, "/-! `aaaa#`, `aaaa#overview` and `aaaa#tags`, C# -/"], "")),
            Vec::<String>::new()
        );
        // The address alone says nothing of its sentences.
        let open = "aaaa#processing Algorithm waits a sentence that says what should be";
        assert!(waits(&known(&["/-- `aaaa#processing` -/"], "")).contains(&open.to_string()));
        for slip in ["/-- `aaaa#nothing` -/", "/-- `aaaa#processing:2` -/", "/-- `aaaa/Header:2` -/"] {
            let why = units(&[page("aaaa", PAGE)], &known(&[slip], "")).unwrap_err().to_string();
            assert!(why.contains("aaaa"), "{slip}: {why}");
        }
    }

    /// spec 004 FR25, spec 064 FR23: a section or a sentence with a mark waits for whoever reads that, and one of which nothing has to be here
    /// is left out once it is read.
    #[test]
    fn marks_wait_for_a_second_reader() {
        let words = |text: &str| marks::number(text);
        let text = format!(
            "aaaa# {:08x} reader\naaaa#processing {:08x} Fonts.f\naaaa#processing:1 {:08x} Fonts.f\n",
            words("It is one."),
            words("The sets should be in order.\nTake one.\nGive it back."),
            words("The sets should be in order.")
        );
        let mut known = known(&[], "");
        known.marks = marks::of(&text, "namespace Fonts\ndef f : Nat := 1\nend Fonts\n").unwrap();
        let of = |known: &Known, start: &str| {
            shown(known).into_iter().find(|line| line.starts_with(start)).unwrap()
        };
        assert!(of(&known, "aaaa# ").contains("waits a second reader "), "{}", of(&known, "aaaa# "));
        assert!(of(&known, "aaaa#processing ").contains("waits a second reader "));
        // A sentence without a mark is still open, whatever the section has.
        let part = text.lines().take(2).collect::<Vec<_>>().join("\n");
        known.marks = marks::of(&part, "namespace Fonts\ndef f : Nat := 1\nend Fonts\n").unwrap();
        assert!(of(&known, "aaaa#processing ").contains("waits a sentence that says what should be "));
        // One that somebody has looked at waits for its Lean.
        known.marks =
            marks::of(&text.replace("reader", "open"), "namespace Fonts\ndef f : Nat := 1\nend Fonts\n")
                .unwrap();
        assert!(
            of(&known, "aaaa# ").contains("Definition waits a definition in words "),
            "{}",
            of(&known, "aaaa# ")
        );
        known.marks = marks::of("aaaa#nothing 00000000 reader\n", "").unwrap();
        assert!(units(&[page("aaaa", PAGE)], &known).is_err());
    }

    /// spec 006 FR15, spec 004 FR25: what a comment by hand cites is read beside its Lean by a second agent, a sentence or all of a section, and again when that is another one. What a generated module cites
    /// is read with its generator.
    #[test]
    fn what_comments_cite_is_read_too() {
        let root = std::env::temp_dir().join(format!("lean-web-fonts-beside-{}", std::process::id()));
        std::fs::create_dir_all(root.join("lean/Fonts/Gen")).unwrap();
        let module = "/-- The sets (OpenType, `aaaa#processing:1`). -/\ndef sets := 1\n";
        let pages = || vec![page("aaaa", PAGE)];
        let of = |path: &str, module: &str, readings: &str| {
            std::fs::write(root.join(path), module).unwrap();
            std::fs::write(root.join("readings.txt"), readings).unwrap();
            let mut known = known(&[], "");
            known.module(path, module);
            (known.beside, known.readings) = (Beside::of(&root), Readings::at(&root).unwrap());
            let own = units(&pages(), &known).unwrap().into_iter().map(|(unit, _)| unit);
            let waits = own.filter(|unit| unit.unit == "aaaa#processing").map(|unit| unit.waits.join(" & "));
            (waits.collect::<String>(), known)
        };
        let (waits, known) = of("lean/Fonts/A.lean", module, "");
        assert_eq!(waits, SECOND);
        let all = known.accounted(&pages()).unwrap();
        let names: Vec<&str> = all.iter().map(|own| own.name.as_str()).collect();
        assert_eq!(names, ["aaaa#processing:1", "aaaa#processing"]);
        assert_eq!(all[1].words, "The sets should be in order.\nTake one.\nGive it back.");
        let sign = |asked: &[&str]| known.beside.answer(Readings::default(), &all, asked).unwrap();
        assert_eq!(of("lean/Fonts/A.lean", module, &sign(&["sign", "raster"])).0, "");
        assert_eq!(
            of("lean/Fonts/A.lean", module, &sign(&["sign", "raster", "aaaa#processing:1"])).0,
            SECOND
        );
        let other = module.replace("sets := 1", "sets := 2");
        assert_eq!(of("lean/Fonts/A.lean", &other, &sign(&["sign", "raster"])).0, SECOND);
        assert_eq!(of("lean/Fonts/Gen/A.lean", module, "").0, "");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 004 FR25: most of the text is cited in modules that are generated and in no repository, so nothing is counted without them.
    #[test]
    fn nothing_is_counted_without_the_generated_modules() {
        let root = std::env::temp_dir().join(format!("lean-web-fonts-coverage-{}", std::process::id()));
        std::fs::create_dir_all(root.join("subprojects/fonts/lean/Fonts")).unwrap();
        let why = Known::read(&root, "1").err().unwrap().to_string();
        std::fs::remove_dir_all(&root).unwrap();
        assert!(why.contains("Index.lean is not there: `cargo xtask gen` writes"), "{why}");
    }

    /// spec 004 FR26, spec 064 FR23: a departure names a place that is there, a section or a sentence, and nothing is done by it.
    #[test]
    fn departures_name_places_that_are_there() {
        let of = |page: &str| {
            let mut known = known(&[], "");
            known.departures(page);
            known
        };
        let page_of = "| – | what it says (`aaaa#processing:1`, `aaaa#tags`, `cbdt#`, §4.1) | `v8` |";
        assert_eq!(shown(&of(page_of)), shown(&known(&[], "")));
        for slip in ["`aaaa#nothing`", "`aaaa#processing:2`", "`aaaa/Header:2`"] {
            assert!(units(&[page("aaaa", PAGE)], &of(slip)).is_err(), "{slip}");
        }
    }

    /// spec 004 FR25: what an offset leads to is not where it counts from, and the longest name counts.
    #[test]
    fn offsets_lead_to_structures() {
        let own = page(
            "a",
            "# A\n\n*DeviceIndex table*\n\n| Type | Name |\n|---|---|\n| uint8 | a |\n\n*Index table*\n\n| Type | Name |\n|---|---|\n| uint8 | b |\n",
        );
        let other = page("b", "# B\n\n*Index table*\n\n| Type | Name |\n|---|---|\n| uint8 | b |\n");
        let names = Names::of(&[own, other]);
        let of = |about: &str| {
            let row = ["Offset16", "offset", about].map(str::to_string);
            names
                .of_row(&page("a", ""), &row)
                .into_iter()
                .filter(|name| name != DATA_TYPES)
                .collect::<Vec<_>>()
                .join(" ")
        };
        assert_eq!(
            of("Offset to Device Index table, from beginning of Index table (may be NULL)."),
            "a/DeviceIndex table"
        );
        assert_eq!(
            of("Offset from the start of the DeviceIndex table to the device index table. May be 0."),
            "a/DeviceIndex table"
        );
        assert_eq!(of("Offset to the index of the data."), "");
        assert_eq!(
            (of("Offset to the data."), of("Offset to baseIndex table.").as_str()),
            (String::new(), "a/Index table")
        );
        let row = |kind: &str| {
            names.of_row(&page("c", ""), &[kind.to_string()]).into_iter().collect::<Vec<_>>().join(" ")
        };
        assert_eq!(
            (row("Index"), row("uint8[4]")),
            ("a/Index table b/Index table".into(), DATA_TYPES.into())
        );
    }

    /// spec 004 FR25: what the text calls a structure.
    #[test]
    fn structures_have_names() {
        for (caption, names) in [
            ("CoverageFormat1 table", vec!["coverage", "coverageformat1"]),
            ("PaintGlyph table (format 10)", vec!["paint", "paintglyph"]),
            ("GSUB Header, version 1.1", vec!["gsubheader"]),
            ("VariationSelector Record", vec!["variationselector"]),
            ("'cmap' Subtable Format 14", vec!["cmapsubtable", "cmapsubtableformat14"]),
            ("BaseScript table", vec!["basescript"]),
            ("Header", vec!["header"]),
            ("", vec![]),
        ] {
            assert_eq!(names_of(caption).into_iter().collect::<Vec<_>>(), names, "{caption}");
        }
    }
}
