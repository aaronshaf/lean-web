//! `cargo xtask coverage` (spec 004 FR25): how much of every subsystem is done, counted from its texts. The crate that reads a kind
//! of text takes each apart into units, and a unit is transcribed when that crate finds nothing that it waits for. A text that no
//! crate reads yet has a unit for each of its sections, none of them done, so that nothing that is still to do is out of sight.
//!
//! A crate says in its `Cargo.toml` which texts it counts (`layout::Counts`). It is called once with all of them, at the root of the
//! checkout: `<package> coverage --input <text>=<directory> …`. It prints a line of JSON for each unit (`Unit`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::Status;
use serde::Deserialize;
use versions::{DEFAULT_SET, VersionSet, Versions};

use crate::cli::{Args, Verdict};
use crate::layout::{self, Counts};
use crate::map::{self, Row};
use crate::repo::{self, Repo};
use crate::tree::Tree;
use crate::{own_suites, suites, texts};

/// What the specs do not say.
const WHOSE: &str = "xtask/coverage.toml";

/// What a unit waits for that nobody but its writer has read.
const SECOND_READER: &str = "a second reader";

/// How many of the constructs are shown when no subsystem is named.
const SHOWN: usize = 25;

/// `xtask/coverage.toml`.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
struct Whose {
    /// Texts by their subsystem: an input, or `<input>/<path>` for a part of it.
    texts: BTreeMap<String, Vec<String>>,
    /// Inputs that are no texts, each with why.
    no_text: BTreeMap<String, String>,
    /// Texts that are left out, each with why.
    left_out: BTreeMap<String, String>,
    /// Texts that are not pinned on purpose, by their titles, each with why.
    not_pinned: BTreeMap<String, String>,
}

/// A text of a subsystem.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Text {
    /// The input, or `<input>/<path>` for a part of it.
    name: String,
    input: String,
    subsystem: String,
    /// Only what is there of the input.
    part: Option<String>,
    /// The parts that are texts of their own, for the input as a whole.
    without: Vec<String>,
    /// That of the input.
    directory: PathBuf,
}

impl Text {
    /// Where its reader finds it.
    fn place(&self) -> PathBuf {
        match &self.part {
            Some(part) if !part.contains('*') => self.directory.join(part),
            _ => self.directory.clone(),
        }
    }

    fn has(&self, path: &str) -> bool {
        let is_of_another = self.without.iter().any(|part| is_in(path, part));
        self.part.as_ref().is_none_or(|part| is_in(path, part)) && !is_of_another && !is_beside(path)
    }
}

/// The kinds of units.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Kind {
    Algorithm,
    Definition,
    Requirement,
    Table,
    Production,
    Structure,
    /// Examples and test vectors.
    Data,
    /// A paragraph in which no word says that it asks for something, and that nobody has looked at yet. It can still define
    /// something, as "The supported property names are…" does. These count apart.
    Prose,
}

/// A unit of a text, as its reader prints it.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct Unit {
    /// The input that has it.
    text: String,
    /// Its name in the text.
    unit: String,
    /// None for a section of a text that nobody reads yet, and it may be left out where the unit is given up.
    kind: Option<Kind>,
    /// What has to be there first, the same words for the same construct in every text. Nothing when it is transcribed.
    #[serde(default)]
    waits: Vec<String>,
    /// The units that it calls or refers to: `5.1.3` of its own text, `fips180-4:6.4` of another.
    #[serde(default)]
    uses: Vec<String>,
    /// Why it is not to do: the decision that gives it up, or what the text says.
    excluded: Option<String>,
    /// Whose it is, where a text has units of several subsystems.
    subsystem: Option<String>,
}

impl Unit {
    fn is_transcribed(&self) -> bool {
        self.excluded.is_none() && self.waits.is_empty()
    }

    fn is_read_once(&self) -> bool {
        self.excluded.is_none() && self.waits == [SECOND_READER]
    }
}

/// How many units there are, and how many of them are done.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Count {
    units: usize,
    /// Only a second reader is missing.
    read_once: usize,
    transcribed: usize,
    /// Those of them that call nothing that is not transcribed, and neither does what they call.
    closed: usize,
    /// Those of them whose reader does not say what a unit calls, so that nobody knows whether they are closed.
    unknown: usize,
    /// Not to do, with the reason: a decision gives it up, or the text says that it asks for nothing.
    left_out: usize,
    /// Sections of texts that no crate reads.
    unread: usize,
    /// Paragraphs that nobody has looked at. They are in none of the others.
    prose: usize,
}

impl Count {
    fn add(&mut self, other: Count) {
        self.units += other.units;
        self.read_once += other.read_once;
        self.transcribed += other.transcribed;
        self.closed += other.closed;
        self.unknown += other.unknown;
        self.left_out += other.left_out;
        self.unread += other.unread;
        self.prose += other.prose;
    }

    /// The cells of a table.
    fn cells(&self) -> String {
        let left = self.units - self.left_out;
        let percent = if left == 0 { 0.0 } else { 100.0 * self.transcribed as f64 / left as f64 };
        let closed = match (self.closed, self.unknown) {
            (closed, 0) => grouped(closed),
            (0, _) => "not known".to_string(),
            (closed, unknown) => format!("{}, {} not known", grouped(closed), grouped(unknown)),
        };
        format!(
            "{} | {} | {} ({percent:.1} %) | {closed} | {} | {} | {}",
            grouped(self.units),
            grouped(self.read_once),
            grouped(self.transcribed),
            grouped(self.left_out),
            grouped(self.unread),
            grouped(self.prose)
        )
    }
}

/// `12,345`.
fn grouped(number: usize) -> String {
    let digits = number.to_string();
    let mut shown = String::new();
    for (i, digit) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i) % 3 == 0 {
            shown.push(',');
        }
        shown.push(digit);
    }
    shown
}

/// What there is and what is done.
struct Counted {
    rows: Vec<Row>,
    /// Each with the name of its subsystem.
    units: Vec<(String, Unit)>,
    is_closed: Vec<bool>,
    /// The texts that no crate reads.
    unread: BTreeSet<String>,
    /// The texts whose reader does not say what a unit calls.
    without_calls: BTreeSet<String>,
}

pub fn coverage(repo: &Repo, args: &Args) -> Result<Verdict> {
    let tree = Tree::load(repo)?;
    let rows = map::rows(&tree)?;
    for name in &args.positional {
        let known = || rows.iter().map(|row| format!("`{}`", row.subsystem)).collect::<Vec<_>>().join(", ");
        ensure!(
            rows.iter().any(|row| row.subsystem == *name),
            "no subsystem `{name}`: there are {}",
            known()
        );
    }
    let versions = Versions::load(&repo.root)?;
    let set = versions.set(DEFAULT_SET)?;
    let about = texts::of_specs(repo)?;
    let whose = std::fs::read_to_string(repo.path(WHOSE)).with_context(|| format!("reading {WHOSE}"))?;
    let whose: Whose = toml::from_str(&whose).with_context(|| format!("reading {WHOSE}"))?;
    let texts = whose_is_each(&rows, &about, &versions, set, &whose)?;
    let (there, gone): (Vec<Text>, Vec<Text>) = texts.into_iter().partition(|text| text.directory.is_dir());
    let is_asked = |text: &&Text| args.positional.is_empty() || args.positional.contains(&text.subsystem);
    let needed: Vec<&str> = gone
        .iter()
        .filter(is_asked)
        .filter(|text| !may_be_gone(&versions, &text.input))
        .map(|text| text.input.as_str())
        .collect();
    ensure!(needed.is_empty(), "not here: `cargo xtask fetch {}`", needed.join(" "));
    let units = read(repo, &tree, set, &there)?;
    let counted = Counted::new(rows, units, &there, &whose)?;
    print!("{}", counted.show(&args.positional, &there));
    if !gone.is_empty() {
        let names: BTreeSet<&str> = gone.iter().map(|text| text.input.as_str()).collect();
        let names: Vec<&str> = names.into_iter().collect();
        println!(
            "\nNot here, and so not counted, and nothing that calls them is closed: `cargo xtask fetch {}`",
            names.join(" ")
        );
    }
    print!("{}", not_pinned(&counted.rows, &about, &whose, &args.positional));
    if args.positional.is_empty() {
        println!("\n{}", of_suites(repo, &tree, set)?);
    }
    Ok(Verdict::Pass)
}

/// The texts that nobody has pinned yet: they are not in the counts, and are named for that.
fn not_pinned(rows: &[Row], about: &BTreeMap<u16, texts::About>, whose: &Whose, named: &[String]) -> String {
    let mut out = "\nTexts that nobody has pinned yet, and that count as nothing above:\n".to_string();
    for row in rows.iter().filter(|row| named.is_empty() || named.contains(&row.subsystem)) {
        let written: Vec<&texts::About> = row.specs.iter().filter_map(|spec| about.get(spec)).collect();
        let missing: BTreeSet<&str> =
            written.iter().flat_map(|about| &about.missing).map(String::as_str).collect();
        let missing: Vec<&str> =
            missing.into_iter().filter(|name| !whose.not_pinned.contains_key(*name)).collect();
        if written.is_empty() {
            let _ = writeln!(out, "- {}: its spec is not written", row.subsystem);
        } else if !missing.is_empty() {
            let _ = writeln!(out, "- {}, {}: {}", row.subsystem, missing.len(), missing.join("; "));
        }
    }
    if named.is_empty() && !whose.not_pinned.is_empty() {
        out.push_str("\nTexts that are not pinned on purpose, and why:\n");
        for (name, why) in &whose.not_pinned {
            let _ = writeln!(out, "- {name}: {why}");
        }
    }
    out
}

/// Whether an input may be missing where everything is asked for: `fetch` does not bring what only people read, and a server may not
/// have kept the other.
fn may_be_gone(versions: &Versions, name: &str) -> bool {
    versions.inputs().any(|(input, of)| input == name && (of.read_by.is_some() || of.kept_for.is_some()))
}

/// Whose each text is: what `xtask/coverage.toml` says, or the one subsystem whose Scope names it, or, where none does, the one that
/// names it at all.
fn whose_is_each(
    rows: &[Row],
    about: &BTreeMap<u16, texts::About>,
    versions: &Versions,
    set: VersionSet<'_>,
    whose: &Whose,
) -> Result<Vec<Text>> {
    let inputs: BTreeSet<&str> = versions.inputs().map(|(name, _)| name).collect();
    // By their inputs: the subsystem, and the part that it is.
    let mut told: BTreeMap<&str, Vec<(&String, Option<&str>)>> = BTreeMap::new();
    for (subsystem, names) in &whose.texts {
        ensure!(rows.iter().any(|row| row.subsystem == *subsystem), "{WHOSE}: the map has no `{subsystem}`");
        for name in names {
            let (input, part) =
                name.split_once('/').map_or((&name[..], None), |(input, part)| (input, Some(part)));
            ensure!(inputs.contains(input), "{WHOSE}: external.toml has no `{input}`");
            let own = told.entry(input).or_default();
            ensure!(own.iter().all(|(_, other)| *other != part), "{WHOSE}: `{name}` is there twice");
            own.push((subsystem, part));
        }
    }
    let reasons = whose.no_text.iter().chain(&whose.left_out);
    for (name, why) in reasons.clone().chain(&whose.not_pinned) {
        ensure!(!why.trim().is_empty(), "{WHOSE}: `{name}` has no reason");
    }
    for (name, _) in reasons {
        ensure!(inputs.contains(&name[..]), "{WHOSE}: external.toml has no `{name}`");
        ensure!(
            !whose.no_text.contains_key(name) || !told.contains_key(&name[..]),
            "{WHOSE}: `{name}` is there twice"
        );
    }
    let named_by = |name: &str, has_scope: bool| -> BTreeSet<&String> {
        let names = |spec: &u16| {
            about.get(spec).is_some_and(|about| about.has_scope == has_scope && about.inputs.contains(name))
        };
        rows.iter().filter(|row| row.specs.iter().any(names)).map(|row| &row.subsystem).collect()
    };
    let (mut found, mut open) = (Vec::new(), Vec::new());
    for (name, input) in versions.inputs().filter(|(name, _)| !whose.no_text.contains_key(*name)) {
        let is_text =
            input.used_by.iter().any(|by| by == "gen" || by == "coverage") || input.read_by.is_some();
        let named: Vec<(String, Option<&str>)> = match told.get(name) {
            Some(own) => own.iter().map(|(subsystem, part)| (subsystem.to_string(), *part)).collect(),
            // What suites read can be a text all the same.
            None if !is_text => {
                open.push(format!("`{name}` (or it is no text)"));
                continue;
            }
            None => {
                let of_scopes = named_by(name, true);
                let named = if of_scopes.is_empty() { named_by(name, false) } else { of_scopes };
                match &named.into_iter().collect::<Vec<_>>()[..] {
                    [one] => vec![(one.to_string(), None)],
                    several => {
                        let several: Vec<&str> = several.iter().map(|name| name.as_str()).collect();
                        open.push(format!("`{name}` ({})", several.join("; ")));
                        continue;
                    }
                }
            }
        };
        let version = set.version(name)?;
        // One that is not here is named.
        let directory = versions.if_there(name, version)?.unwrap_or(versions.directory(name, version));
        let parts: Vec<String> = named.iter().filter_map(|(_, part)| part.map(str::to_string)).collect();
        found.extend(named.iter().map(|(subsystem, part)| Text {
            name: part.map_or(name.to_string(), |part| format!("{name}/{part}")),
            input: name.to_string(),
            subsystem: subsystem.clone(),
            part: part.map(str::to_string),
            without: if part.is_none() { parts.clone() } else { Vec::new() },
            directory: directory.clone(),
        }));
    }
    ensure!(
        open.is_empty(),
        "{WHOSE} has to say whose these texts are, for no spec names them or several do: {}",
        open.join(", ")
    );
    Ok(found)
}

/// A crate that counts units.
#[derive(Clone, Debug)]
struct Reader {
    package: String,
    counts: Counts,
}

/// Each crate with the texts that it reads.
type OfEach<'a> = Vec<(&'a Reader, Vec<&'a Text>)>;

/// Which crate reads which texts, and the texts that none reads.
fn readers<'a>(
    readers: &'a [Reader],
    texts: &'a [Text],
    files: impl Fn(&Text) -> Result<Vec<String>>,
) -> Result<(OfEach<'a>, Vec<&'a Text>)> {
    let mut of_each: OfEach<'_> = readers.iter().map(|reader| (reader, Vec::new())).collect();
    let mut unread = Vec::new();
    for text in texts {
        let mut own: Vec<usize> =
            (0..readers.len()).filter(|i| readers[*i].counts.inputs.contains(&text.name)).collect();
        // Who reads all of a kind reads a whole input, never a part of one.
        if own.is_empty()
            && text.part.is_none()
            && readers.iter().any(|reader| !reader.counts.every.is_empty())
        {
            let names = files(text)?;
            let has = |pattern: &String| names.iter().any(|name| matches(pattern, name));
            own = (0..readers.len()).filter(|i| readers[*i].counts.every.iter().any(has)).collect();
        }
        match own[..] {
            [] => unread.push(text),
            [one] => of_each[one].1.push(text),
            _ => {
                let names: Vec<&str> = own.iter().map(|i| readers[*i].package.as_str()).collect();
                bail!("{} is read by {}: one of them has to", text.name, names.join(" and "));
            }
        }
    }
    Ok((of_each, unread))
}

/// Whether a name is one of a pattern, in which `*` is any part of a name.
fn matches(pattern: &str, name: &str) -> bool {
    let mut parts = pattern.split('*');
    let first = parts.next().unwrap_or_default();
    let Some(mut rest) = name.strip_prefix(first) else { return false };
    let parts: Vec<&str> = parts.collect();
    let Some((last, middle)) = parts.split_last() else { return rest.is_empty() };
    for part in middle {
        match rest.find(part) {
            Some(at) => rest = &rest[at + part.len()..],
            None => return false,
        }
    }
    rest.len() >= last.len() && rest.ends_with(last)
}

/// The units of every text: from its reader, or else its sections.
fn read(repo: &Repo, tree: &Tree, set: VersionSet<'_>, texts: &[Text]) -> Result<Vec<Unit>> {
    let all: Vec<Reader> = layout::all_crates(tree)?
        .into_iter()
        .filter_map(|own| Some(Reader { package: own.name, counts: own.metadata.coverage? }))
        .collect();
    let files = |text: &Text| {
        let own = files(&text.directory)?.into_iter().filter(|path| text.has(path));
        Ok(own.map(|path| last(&path).to_string()).collect())
    };
    let (of_each, mut unread) = readers(&all, texts, files)?;
    let of_each: Vec<_> = of_each.into_iter().filter(|(_, own)| !own.is_empty()).collect();
    let all_lines: Vec<Result<String>> = std::thread::scope(|scope| {
        let ask = |(reader, own)| scope.spawn(move || ask(repo, set, reader, own));
        let asked: Vec<_> = of_each.iter().map(|(reader, own)| ask((*reader, &own[..]))).collect();
        asked.into_iter().map(|reader| reader.join().expect("no thread panicked")).collect()
    });
    let mut units = Vec::new();
    for ((Reader { package, .. }, own), lines) in of_each.into_iter().zip(all_lines) {
        let lines = lines.with_context(|| format!("{package} counts its texts"))?;
        let of_reader: Vec<Unit> = lines
            .lines()
            .map(|line| serde_json::from_str(line).with_context(|| format!("{package} prints `{line}`")))
            .collect::<Result<_>>()?;
        if let Some(unit) = of_reader.iter().find(|unit| unit.kind.is_none() && unit.excluded.is_none()) {
            bail!("{package} does not say what kind of unit `{}` of {} is", unit.unit, unit.text);
        }
        let read: BTreeSet<&str> = of_reader.iter().map(|unit| unit.text.as_str()).collect();
        if let Some(other) = read.iter().find(|name| own.iter().all(|text| text.name != **name)) {
            bail!("{package} counts `{other}`, which it was not given");
        }
        // It may be of the right kind, and written in a way that the crate does not know yet.
        unread.extend(own.iter().filter(|text| !read.contains(&text.name[..])));
        units.extend(of_reader);
    }
    for text in unread {
        units.extend(sections(text)?);
    }
    Ok(units)
}

/// What a reader prints about its texts.
fn ask(repo: &Repo, set: VersionSet<'_>, reader: &Reader, texts: &[&Text]) -> Result<String> {
    let mut command = repo::cargo(repo);
    command.args(["run", "--quiet", "--release", "--package", &reader.package, "--", "coverage"]);
    let mut given: Vec<(&str, PathBuf)> =
        texts.iter().map(|text| (text.name.as_str(), text.place())).collect();
    for name in &reader.counts.reads {
        given.push((name, set.directory(name)?));
    }
    for (name, directory) in given {
        command.arg("--input").arg(format!("{name}={}", directory.to_str().context("not UTF-8")?));
    }
    repo::output(&mut command)
}

/// The paths of the files of a directory, in their order.
fn files(directory: &Path) -> Result<Vec<String>> {
    let (mut found, mut open) = (Vec::new(), vec![String::new()]);
    while let Some(inside) = open.pop() {
        let place = directory.join(&inside);
        for entry in std::fs::read_dir(&place).with_context(|| format!("reading {}", place.display()))? {
            let entry = entry?;
            let path = format!("{inside}{}", entry.file_name().to_string_lossy());
            match entry.file_type()? {
                kind if kind.is_dir() => open.push(format!("{path}/")),
                kind if kind.is_file() => found.push(path),
                _ => {}
            }
        }
    }
    found.sort();
    Ok(found)
}

fn last(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

/// A text by the headings that are in it, for one that no crate reads: a unit for each, or one for a whole file that has none.
fn sections(text: &Text) -> Result<Vec<Unit>> {
    let mut units: Vec<Unit> = Vec::new();
    let mut names: BTreeMap<String, usize> = BTreeMap::new();
    for path in files(&text.directory)?.into_iter().filter(|path| text.has(path)) {
        let bytes = std::fs::read(text.directory.join(&path)).with_context(|| format!("reading {path}"))?;
        let (reader, found) = headings(&path, &String::from_utf8_lossy(&bytes));
        let found = if found.is_empty() { vec![String::new()] } else { found };
        for heading in found {
            let name = if heading.is_empty() { path.clone() } else { format!("{path}: {heading}") };
            let times = names.entry(name.clone()).or_default();
            *times += 1;
            units.push(Unit {
                text: text.name.clone(),
                unit: if *times == 1 { name } else { format!("{name} ({times})") },
                kind: None,
                waits: vec![format!("a reader of {reader}")],
                uses: Vec::new(),
                excluded: None,
                subsystem: None,
            });
        }
    }
    ensure!(!units.is_empty(), "nothing of {} is a text", text.name);
    Ok(units)
}

/// Whether a file is in a part of an input: a directory, a file, or a pattern.
fn is_in(path: &str, part: &str) -> bool {
    match part.contains('*') {
        true => matches(part, path),
        false => path.strip_prefix(part).is_some_and(|rest| rest.is_empty() || rest.starts_with('/')),
    }
}

/// Whether a file is beside a text: its license, what a repository says of itself, its pictures, and what a page is shown with.
fn is_beside(path: &str) -> bool {
    let name = last(path).to_lowercase();
    let is_license =
        ["license", "copying", "notice", "patents", "."].iter().any(|start| name.starts_with(start));
    let extension = name.rsplit_once('.').map_or("", |(_, extension)| extension);
    let is_shown = ["png", "jpg", "jpeg", "gif", "svg", "css", "js", "ico", "woff", "woff2", "ttf"];
    is_license || path.to_lowercase().starts_with("readme") || is_shown.contains(&extension)
}

/// What has to read such a file, and the headings that it has.
fn headings(path: &str, text: &str) -> (&'static str, Vec<String>) {
    let extension = last(path).rsplit_once('.').map_or("", |(_, extension)| extension);
    match extension {
        "html" | "htm" | "emu" => ("pages like this", in_order(of_tags(&without_code(text)))),
        "bs" | "md" => ("sources like this", in_order(of_source(text))),
        "txt" => ("plain texts like this", of_numbers(text)),
        "pdf" => ("PDFs", Vec::new()),
        "c" | "cc" | "cpp" | "h" | "hpp" => ("C++", Vec::new()),
        _ => ("data like this", Vec::new()),
    }
}

/// Where a tag ends: its `>` that is in no quotation marks.
fn end_of_tag(text: &str) -> Option<usize> {
    let mut quote = None;
    text.char_indices().find_map(|(at, c)| {
        match quote {
            Some(mark) if c == mark => quote = None,
            None if c == '"' || c == '\'' => quote = Some(c),
            None if c == '>' => return Some(at),
            _ => {}
        }
        None
    })
}

fn in_order(mut found: Vec<(usize, String)>) -> Vec<String> {
    found.sort();
    found.into_iter().map(|(_, heading)| heading).collect()
}

/// A page with spaces for its comments, scripts and styles.
fn without_code(page: &str) -> String {
    let lower = page.to_ascii_lowercase();
    let mut out = page.as_bytes().to_vec();
    for (start, end) in [("<!--", "-->"), ("<script", "</script>"), ("<style", "</style>")] {
        let mut at = 0;
        while let Some(from) = lower[at..].find(start).map(|found| at + found) {
            let to = lower[from..].find(end).map_or(lower.len(), |found| from + found + end.len());
            out[from..to].iter_mut().filter(|byte| **byte != b'\n').for_each(|byte| *byte = b' ');
            at = to;
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// The headings of a page, each with its place and without the tags in it. One that is not closed ends with its line.
fn of_tags(page: &str) -> Vec<(usize, String)> {
    let mut found = Vec::new();
    for (at, _) in page.match_indices("<h").chain(page.match_indices("<H")) {
        let rest = &page[at + 2..];
        let Some(level) = rest.chars().next().filter(|c| ('1'..='6').contains(c)) else { continue };
        if !rest[1..].starts_with(|c: char| c == '>' || c.is_whitespace()) {
            continue;
        }
        let inside = end_of_tag(rest).map_or("", |end| &rest[end + 1..]);
        let next = inside
            .find("<h")
            .into_iter()
            .chain(inside.find("<H"))
            .filter(|next| inside[next + 2..].starts_with(|c: char| ('1'..='6').contains(&c)));
        let next = next.min().unwrap_or(inside.len());
        let closed = [format!("</h{level}"), format!("</H{level}")];
        let end = closed.iter().filter_map(|close| inside[..next].find(close.as_str())).min();
        let end = end.or_else(|| inside.find('\n')).unwrap_or(inside.len());
        let mut shown = String::new();
        let mut is_tag = false;
        for c in inside[..end].chars() {
            match c {
                '<' => is_tag = true,
                '>' if is_tag => is_tag = false,
                _ if is_tag => {}
                _ => shown.push(c),
            }
        }
        let shown = shown.split_whitespace().collect::<Vec<_>>().join(" ");
        found.push((at, if shown.is_empty() { format!("h{level}") } else { shown }));
    }
    found
}

/// The headings of a source: `## Memory`, a line with `===` or `---` below it, and those of HTML. What stands before the text between
/// two `---`, and code, have none.
fn of_source(source: &str) -> Vec<(usize, String)> {
    let lines: Vec<&str> = source.lines().collect();
    let is_line = |line: &&str| line.trim() == "---";
    let mut start = 0;
    if lines.first().is_some_and(is_line) {
        start = lines.iter().skip(1).position(is_line).map_or(0, |end| end + 2);
    }
    let mut found = Vec::new();
    let mut prose = String::new();
    let mut is_code = false;
    for (i, line) in lines.iter().enumerate().skip(start) {
        let trimmed = line.trim();
        if trimmed.starts_with("```") {
            is_code = !is_code;
        }
        if is_code || trimmed.starts_with("```") {
            continue;
        }
        let marks = trimmed.bytes().take_while(|byte| *byte == b'#').count();
        let below = lines.get(i + 1).map_or("", |line| line.trim());
        let is_underlined =
            below.len() >= 3 && (below.bytes().all(|b| b == b'=') || below.bytes().all(|b| b == b'-'));
        let is_alone = i == start || lines[i - 1].trim().is_empty();
        let heading = if (1..=6).contains(&marks) && trimmed[marks..].starts_with(' ') {
            Some(&trimmed[marks..])
        } else {
            let is_text = trimmed.starts_with(char::is_alphanumeric) && !trimmed.contains('|');
            (is_underlined && is_alone && is_text).then_some(trimmed)
        };
        match heading {
            // `## Memory ## {#memory}`
            Some(heading) => {
                let heading = heading.split(" {#").next().unwrap_or_default();
                found.push((prose.len(), heading.trim().trim_end_matches('#').trim().to_string()));
            }
            None => prose.push_str(line),
        }
        prose.push('\n');
    }
    found.extend(of_tags(&without_code(&prose)));
    found
}

/// The numbered headings of a plain text, `3.1. Blocks`: a line by itself. Those of a table of contents and the items of a list have
/// others beside them.
fn of_numbers(text: &str) -> Vec<String> {
    let lines: Vec<&str> = text.lines().map(str::trim).collect();
    let is_empty = |at: Option<usize>| at.and_then(|at| lines.get(at)).is_none_or(|line| line.is_empty());
    let mut found = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let Some((number, title)) = line.split_once(' ') else { continue };
        let is_number = number.starts_with(|c: char| c.is_ascii_digit())
            && number.contains('.')
            && number.split('.').all(|part| part.len() < 3 && part.bytes().all(|byte| byte.is_ascii_digit()));
        let title = title.trim();
        if is_number
            && title.starts_with(char::is_uppercase)
            && is_empty(i.checked_sub(1))
            && is_empty(Some(i + 1))
        {
            found.push(format!("{} {title}", number.trim_end_matches('.')));
        }
    }
    found
}

impl Counted {
    fn new(rows: Vec<Row>, units: Vec<Unit>, texts: &[Text], whose: &Whose) -> Result<Counted> {
        let of_text: BTreeMap<&str, &str> =
            texts.iter().map(|text| (text.name.as_str(), text.subsystem.as_str())).collect();
        let mut found = Vec::new();
        let mut names = BTreeSet::new();
        let (mut unread, mut without_calls) = (BTreeSet::new(), BTreeSet::new());
        for mut unit in units {
            ensure!(!unit.unit.is_empty(), "a unit of {} has no name", unit.text);
            ensure!(
                names.insert((unit.text.clone(), unit.unit.clone())),
                "{} has two units called `{}`",
                unit.text,
                unit.unit
            );
            let own =
                of_text.get(&unit.text[..]).with_context(|| format!("no text is called `{}`", unit.text))?;
            let subsystem = unit.subsystem.clone().unwrap_or_else(|| own.to_string());
            ensure!(
                rows.iter().any(|row| row.subsystem == subsystem),
                "`{}` of {} is of `{subsystem}`, which the map does not have",
                unit.unit,
                unit.text
            );
            if let Some(why) = whose.left_out.get(&unit.text) {
                unit.excluded = Some(why.clone());
            }
            if unit.kind.is_none() && unit.excluded.is_none() {
                unread.insert(unit.text.clone());
            }
            without_calls.insert(unit.text.clone());
            found.push((subsystem, unit));
        }
        for (_, unit) in found.iter().filter(|(_, unit)| !unit.uses.is_empty()) {
            without_calls.remove(&unit.text);
        }
        let is_closed = closed(&found);
        Ok(Counted { rows, units: found, is_closed, unread, without_calls })
    }

    /// The counts of the units that this is true of.
    fn count(&self, is_in: impl Fn(&str, &Unit) -> bool) -> Count {
        let mut count = Count::default();
        for ((subsystem, unit), is_closed) in self.units.iter().zip(&self.is_closed) {
            if is_in(subsystem, unit) && unit.kind == Some(Kind::Prose) {
                count.prose += usize::from(unit.excluded.is_none());
            } else if is_in(subsystem, unit) {
                let is_known = !self.without_calls.contains(&unit.text);
                count.add(Count {
                    units: 1,
                    read_once: usize::from(unit.is_read_once()),
                    transcribed: usize::from(unit.is_transcribed()),
                    closed: usize::from(*is_closed && is_known),
                    unknown: usize::from(unit.is_transcribed() && !is_known),
                    left_out: usize::from(unit.excluded.is_some()),
                    unread: usize::from(unit.kind.is_none() && unit.excluded.is_none()),
                    prose: 0,
                });
            }
        }
        count
    }

    /// Every subsystem, or the texts of the named ones, and the constructs that hold the most back.
    fn show(&self, named: &[String], texts: &[Text]) -> String {
        let head = "Units | Read once | Transcribed | Closed | Left out | In texts without a reader | \
                    Paragraphs not looked at";
        let line = "|---|---|---|---|---|---|---|---|";
        let mut out = String::new();
        if named.is_empty() {
            let _ = writeln!(out, "| Subsystem | {head} |\n{line}");
            for row in &self.rows {
                let count = self.count(|subsystem, _| subsystem == row.subsystem);
                let _ = writeln!(out, "| {} | {} |", row.subsystem, count.cells());
            }
            let _ = writeln!(out, "| **All** | {} |", self.count(|_, _| true).cells());
        }
        for name in named {
            let _ = writeln!(out, "**{name}**\n\n| Text | {head} |\n{line}");
            let own: BTreeSet<&str> =
                self.units.iter().filter(|(of, _)| of == name).map(|(_, unit)| unit.text.as_str()).collect();
            for text in own {
                let count = self.count(|subsystem, unit| subsystem == name && unit.text == text);
                let _ = writeln!(out, "| {text} | {} |", count.cells());
            }
            let _ = writeln!(out, "| **All** | {} |\n", self.count(|subsystem, _| subsystem == name).cells());
        }
        let is_named = |subsystem: &str| named.is_empty() || named.iter().any(|name| name == subsystem);
        let constructs = self.constructs(is_named);
        let shown = if named.is_empty() { SHOWN } else { constructs.len() };
        let _ =
            writeln!(out, "\nWhat units wait for, with how many it holds back; a unit can wait for several:");
        for (construct, units) in constructs.iter().take(shown) {
            let _ = writeln!(out, "{:>8}  {construct}", grouped(*units));
        }
        if constructs.len() > shown {
            let _ = writeln!(out, "and {} more: name a subsystem to see its own", constructs.len() - shown);
        }
        let mut left_out: BTreeMap<&str, usize> = BTreeMap::new();
        for (_, unit) in self.units.iter().filter(|(of, _)| is_named(of)) {
            unit.excluded.iter().for_each(|why| *left_out.entry(why).or_default() += 1);
        }
        if !left_out.is_empty() {
            let _ = writeln!(out, "\nWhat is left out, and why:");
            for (why, units) in left_out {
                let _ = writeln!(out, "{:>8}  {why}", grouped(units));
            }
        }
        let unread =
            texts.iter().filter(|text| self.unread.contains(&text.name) && is_named(&text.subsystem));
        let _ = writeln!(
            out,
            "\n{} of {} texts have no reader yet: each of their sections is a unit, and a file without any is one.",
            unread.count(),
            texts.iter().filter(|text| is_named(&text.subsystem)).count()
        );
        out
    }

    /// What holds units back, the most first.
    fn constructs(&self, is_named: impl Fn(&str) -> bool) -> Vec<(&str, usize)> {
        let mut held: BTreeMap<&str, usize> = BTreeMap::new();
        let is_open = |unit: &Unit| unit.excluded.is_none() && unit.kind != Some(Kind::Prose);
        for (_, unit) in self.units.iter().filter(|(of, unit)| is_named(of) && is_open(unit)) {
            let own: BTreeSet<&str> = unit.waits.iter().map(String::as_str).collect();
            own.into_iter().for_each(|what| *held.entry(what).or_default() += 1);
        }
        let mut held: Vec<(&str, usize)> = held.into_iter().collect();
        held.sort_by_key(|(what, units)| (std::cmp::Reverse(*units), *what));
        held
    }
}

/// Which units are closed: transcribed, with everything that they call, and what that calls. The number of a section means what is
/// below it too. A name without a unit leaves the caller open, for nobody knows whether what it calls is there.
fn closed(units: &[(String, Unit)]) -> Vec<bool> {
    let places: BTreeMap<(&str, &str), usize> =
        units.iter().enumerate().map(|(i, (_, unit))| ((&unit.text[..], &unit.unit[..]), i)).collect();
    let texts: BTreeSet<&str> = units.iter().map(|(_, unit)| &unit.text[..]).collect();
    let mut is_closed: Vec<bool> = units.iter().map(|(_, unit)| unit.is_transcribed()).collect();
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); units.len()];
    for (i, (_, unit)) in units.iter().enumerate() {
        for used in &unit.uses {
            let other = used.split_once([':', '#']).filter(|(text, _)| texts.contains(text));
            let (text, name) = if places.contains_key(&(&unit.text[..], &used[..])) {
                (&unit.text[..], &used[..])
            } else {
                other.unwrap_or((&unit.text[..], &used[..]))
            };
            let mut called: Vec<usize> = places.get(&(text, name)).copied().into_iter().collect();
            if is_a_number(name) {
                let below = format!("{name}.");
                let sections = places.range((text, &below[..])..);
                let sections = sections.take_while(|((of, name), _)| *of == text && name.starts_with(&below));
                called.extend(sections.map(|(_, callee)| *callee));
            }
            is_closed[i] &= !called.is_empty();
            called.into_iter().for_each(|callee| callers[callee].push(i));
        }
    }
    let mut open: Vec<usize> = (0..units.len()).filter(|i| !is_closed[*i]).collect();
    while let Some(callee) = open.pop() {
        for caller in &callers[callee] {
            if is_closed[*caller] {
                is_closed[*caller] = false;
                open.push(*caller);
            }
        }
    }
    is_closed
}

/// Whether a name is that of a section of a numbered text: `5.1.7`, `A`, `B.2`.
fn is_a_number(name: &str) -> bool {
    let mut parts = name.split('.');
    let first = parts.next().unwrap_or_default();
    let is_digits =
        |part: &str| (1..=3).contains(&part.len()) && part.bytes().all(|byte| byte.is_ascii_digit());
    let is_letter = first.len() == 1 && first.bytes().all(|byte| byte.is_ascii_uppercase());
    (is_digits(first) || is_letter) && parts.all(is_digits)
}

/// The cases of every suite, by how the expectations say that they end: nothing is run.
fn of_suites(repo: &Repo, tree: &Tree, set: VersionSet<'_>) -> Result<String> {
    let mut out = "What the suites say, by their expectations:\n\n| Suite | Runs | Pass | Fail | Crash | Timeout | Skipped |\n|---|---|---|---|---|---|---|".to_string();
    let mut all = vec![("test262".to_string(), suites::expected(repo, set)?)];
    let versions = Versions::load(&repo.root)?;
    let mut without = String::new();
    for suite in own_suites::all(tree)? {
        match suite.without(&versions, set.name)? {
            Some(why) => without.push_str(&format!("\n{why}")),
            None => all.push((suite.name.clone(), suite.expected(repo, set)?)),
        }
    }
    for (name, counts) in all {
        let of = |status: Status| grouped(counts.get(&status).copied().unwrap_or(0));
        let _ = write!(
            out,
            "\n| {name} | {} | {} | {} | {} | {} | {} |",
            grouped(counts.values().sum()),
            of(Status::Pass),
            of(Status::Fail),
            of(Status::Crash),
            of(Status::Timeout),
            of(Status::Skip)
        );
    }
    Ok(out + &without)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rows() -> Vec<Row> {
        let row = |subsystem: &str, spec: u16| Row {
            subsystem: subsystem.to_string(),
            specs: [spec].into(),
            agent: String::new(),
            checkpoint: String::new(),
        };
        vec![row("Shapes", 1), row("Words", 2), row("Nothing yet", 3)]
    }

    fn text(name: &str, subsystem: &str) -> Text {
        Text {
            name: name.into(),
            input: name.into(),
            subsystem: subsystem.into(),
            part: None,
            without: Vec::new(),
            directory: PathBuf::new(),
        }
    }

    fn units(lines: &str) -> Vec<Unit> {
        lines.lines().map(|line| serde_json::from_str(line).unwrap()).collect()
    }

    /// Two texts: of `one` all calls are known, and `two` says of none what it calls.
    const LINES: &str = r#"{"text":"one","unit":"3.1","kind":"algorithm","waits":[],"uses":["3.2","4"]}
{"text":"one","unit":"3.2","kind":"definition","waits":[],"uses":["one:3.3"]}
{"text":"one","unit":"3.3","kind":"table","waits":["a second reader"],"uses":[]}
{"text":"one","unit":"4.1","kind":"production","waits":[],"uses":[]}
{"text":"one","unit":"4.2","kind":"structure","waits":["a table","a formula"],"uses":[],"subsystem":"Words"}
{"text":"one","unit":"5","kind":"requirement","waits":[],"uses":["4","9"]}
{"text":"one","unit":"6","excluded":"spec 001 DEC-3"}
{"text":"two","unit":"a","kind":"algorithm","waits":["a table"]}
{"text":"two","unit":"b","kind":"data","waits":[]}
{"text":"two","unit":"c","kind":"prose","waits":["somebody to look at it"]}"#;

    fn counted() -> Counted {
        Counted::new(rows(), units(LINES), &[text("one", "Shapes"), text("two", "Words")], &Whose::default())
            .unwrap()
    }

    /// spec 004 FR25: units count for the subsystem of their text, or for the one that they name; what waits is not transcribed, also
    /// when it waits only for a second reader; and what is left out counts for neither.
    #[test]
    fn coverage_counts_what_its_readers_say() {
        let counted = counted();
        let of = |name: &str| counted.count(|subsystem, _| subsystem == name);
        assert_eq!(
            of("Shapes"),
            Count { units: 6, read_once: 1, transcribed: 4, closed: 1, left_out: 1, ..Count::default() }
        );
        // A paragraph that nobody has looked at is in no other count.
        assert_eq!(of("Words"), Count { units: 3, transcribed: 1, unknown: 1, prose: 1, ..Count::default() });
        assert_eq!(of("Shapes").cells(), "6 | 1 | 4 (80.0 %) | 1 | 1 | 0 | 0");
        assert_eq!(of("Words").cells(), "3 | 0 | 1 (33.3 %) | not known | 0 | 0 | 1");
        assert_eq!(grouped(1_234_567) + &grouped(999), "1,234,567999");
        let refused = |lines: &str| {
            let texts = [text("one", "Shapes")];
            format!("{:#}", Counted::new(rows(), units(lines), &texts, &Whose::default()).err().unwrap())
        };
        let line = r#"{"text":"one","unit":"1","kind":"data"}"#;
        assert!(refused(&format!("{line}\n{line}")).contains("two units called `1`"));
        assert!(refused(r#"{"text":"three","unit":"1","kind":"data"}"#).contains("no text is called"));
        assert!(
            refused(r#"{"text":"one","unit":"1","subsystem":"Sounds"}"#)
                .contains("which the map does not have")
        );
        assert!(serde_json::from_str::<Unit>(r#"{"text":"one","unit":"1","kind":"rule"}"#).is_err());
    }

    /// spec 004 FR25: a unit is closed when everything that it calls is transcribed, and what that calls. The number of a section means
    /// what is below it too, and a name without a unit keeps its caller open, whatever it is.
    #[test]
    fn coverage_closed_needs_every_callee() {
        let of = |lines: &str| {
            let of_text = |unit: Unit| (String::new(), unit);
            closed(&units(lines).into_iter().map(of_text).collect::<Vec<_>>())
        };
        // 3.1 calls 3.2, which calls 3.3, which waits; 5 calls 4.2 by its section.
        assert_eq!(of(LINES), [false, false, false, true, false, false, false, false, true, false]);
        let calls = |name: &str| {
            let lines = format!(
                "{{\"text\":\"one\",\"unit\":\"a\",\"kind\":\"data\",\"uses\":[\"{name}\"]}}\n{{\"text\":\"one\",\"unit\":\"2\",\"kind\":\"data\"}}"
            );
            of(&lines)[0]
        };
        assert!(calls("2") && calls("one:2") && calls("one#2") && calls("a"));
        assert!(!calls("7.1") && !calls("B.2") && !calls("one:3") && !calls("2.1"));
        assert!(!calls("dfn-throw") && !calls("one:dfn-throw") && !calls("other:2") && !calls(""));
    }

    /// spec 004 FR25: the constructs come largest first, each with all the units that wait for it, and those of one subsystem alone when
    /// it is named.
    #[test]
    fn coverage_lists_constructs_largest_first() {
        let counted = counted();
        assert_eq!(counted.constructs(|_| true), [("a table", 2), ("a formula", 1), (SECOND_READER, 1)]);
        assert_eq!(counted.constructs(|name| name == "Shapes"), [(SECOND_READER, 1)]);
        let shown = counted.show(&["Words".to_string()], &[text("two", "Words")]);
        assert!(shown.contains("| two | 2 | 0 | 1 (50.0 %) | not known | 0 | 0 | 1 |"), "{shown}");
        assert!(!shown.contains("somebody to look at it"), "{shown}");
        assert!(!shown.contains(SECOND_READER), "{shown}");
    }

    /// spec 006 FR13: every subsystem of the map is there, also one that has no unit.
    #[test]
    fn coverage_prints_every_subsystem_of_the_map() {
        let shown = counted().show(&[], &[]);
        for row in rows() {
            assert!(shown.contains(&format!("\n| {} | ", row.subsystem)), "{}: {shown}", row.subsystem);
        }
        assert!(shown.contains("\n| Nothing yet | 0 | 0 | 0 (0.0 %) | 0 | 0 | 0 | 0 |\n"), "{shown}");
        assert!(shown.contains("\n       1  spec 001 DEC-3\n"), "{shown}");
    }

    /// spec 004 FR25: whose a text is comes from the Scopes, and a file says it only where several name it or none does. One that nobody
    /// answers for is refused, so that none is forgotten.
    #[test]
    fn a_text_is_of_one_subsystem() {
        let input = |name: &str, by: &str| {
            format!(
                "[{name}]\ntitle = \"x\"\n{by}\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.1]\n\
                 files = {{ a = \"https://example.com/{name}\" }}\nhash = \"sha256:{}\"\nlicense = \"MIT\"\n",
                "0".repeat(64)
            )
        };
        let coverage = "used-by = [\"coverage\"]";
        let external = [
            input("one", coverage),
            input("two", coverage),
            input("three", "read-by = \"people\""),
            input("suite", "used-by = [\"conformance x\"]"),
        ];
        let sets = "[latest]\none = \"1\"\ntwo = \"1\"\nthree = \"1\"\nsuite = \"1\"\n";
        let versions = Versions::parse(Path::new("/r"), &external.concat(), sets).unwrap();
        let about = |has_scope: bool, inputs: &[&str]| texts::About {
            has_scope,
            inputs: inputs.iter().map(|name| name.to_string()).collect(),
            missing: BTreeSet::new(),
        };
        let about: BTreeMap<u16, texts::About> =
            [(1, about(true, &["one"])), (2, about(true, &["two"])), (3, about(false, &["one", "two"]))]
                .into();
        let of = |whose: &str| -> Result<Vec<(String, String, Option<String>)>> {
            let whose: Whose = toml::from_str(whose)?;
            let set = versions.set("latest")?;
            let texts = whose_is_each(&rows(), &about, &versions, set, &whose)?;
            Ok(texts.into_iter().map(|text| (text.name, text.subsystem, text.part)).collect())
        };
        let empty = "[no-text]\n[left-out]\n[not-pinned]\n";
        let row = |name: &str, subsystem: &str, part: Option<&str>| {
            (name.to_string(), subsystem.to_string(), part.map(str::to_string))
        };
        // `three` is named by no spec, and what only a suite reads can be a text too.
        let error = of(&format!("[texts]\n{empty}")).unwrap_err().to_string();
        assert!(error.ends_with("several do: `suite` (or it is no text), `three` ()"), "{error}");
        let found = of(&format!(
            "[texts]\n\"Shapes\" = [\"three/a/b\", \"suite\"]\n\"Words\" = [\"one\", \"three\"]\n{empty}"
        ));
        assert_eq!(
            found.unwrap(),
            [
                row("one", "Words", None),
                row("suite", "Shapes", None),
                row("three/a/b", "Shapes", Some("a/b")),
                row("three", "Words", None),
                row("two", "Words", None)
            ]
        );
        let lists = "[no-text]\nsuite = \"tests\"\nthree = \"it is a list\"\n";
        let without = of(&format!("[texts]\n[left-out]\n[not-pinned]\n{lists}")).unwrap();
        assert_eq!(without, [row("one", "Shapes", None), row("two", "Words", None)]);
        for (wrong, why) in [
            ("[texts]\n\"Sounds\" = [\"three\"]\n", "the map has no `Sounds`"),
            ("[texts]\n\"Shapes\" = [\"four\"]\n", "external.toml has no `four`"),
            ("[texts]\n\"Shapes\" = [\"three\"]\n\"Words\" = [\"three\"]\n", "`three` is there twice"),
            ("[texts]\n\"Words\" = [\"three/a\", \"three/a\"]\n", "`three/a` is there twice"),
        ] {
            let error = of(&format!("{wrong}{empty}")).unwrap_err().to_string();
            assert!(error.contains(why), "{error}");
        }
        for table in [
            "[no-text]\nthree = \" \"\n[left-out]\n[not-pinned]\n",
            "[no-text]\n[left-out]\n[not-pinned]\nthree = \"\"\n",
        ] {
            let error = of(&format!("[texts]\n{table}")).unwrap_err().to_string();
            assert!(error.contains("`three` has no reason"), "{error}");
        }
        assert!(of(&format!("[texts]\n{empty}[more]\n")).is_err());
    }

    /// spec 004 FR25: whoever pins a text says whose it is, where the specs do not.
    #[test]
    fn every_pinned_text_is_of_a_subsystem() {
        let repo = Repo::find().unwrap();
        let versions = Versions::load(&repo.root).unwrap();
        // Without the W3C's list nobody can tell which texts the specs name.
        let Ok(about) = texts::of_specs(&repo) else { return };
        let rows = map::rows(&Tree::load(&repo).unwrap()).unwrap();
        let whose = toml::from_str(&std::fs::read_to_string(repo.path(WHOSE)).unwrap()).unwrap();
        let set = versions.set(DEFAULT_SET).unwrap();
        let found = whose_is_each(&rows, &about, &versions, set, &whose).unwrap();
        assert!(found.len() > 600, "{} texts", found.len());
        for row in rows.iter().filter(|row| row.subsystem != "PDF") {
            assert!(
                found.iter().any(|text| text.subsystem == row.subsystem),
                "{} has no text",
                row.subsystem
            );
        }
    }

    /// spec 004 FR25: a text that is not pinned is named with its subsystem, for it is in no count. So is a subsystem whose spec is not
    /// written.
    #[test]
    fn coverage_shows_texts_not_pinned() {
        let about = |missing: &[&str]| texts::About {
            has_scope: true,
            inputs: BTreeSet::new(),
            missing: missing.iter().map(|name| name.to_string()).collect(),
        };
        let about: BTreeMap<u16, texts::About> = [(1, about(&["RFC 1", "ISO 2"])), (2, about(&[]))].into();
        let mut whose = Whose::default();
        let shown = not_pinned(&rows(), &about, &whose, &[]);
        let lines: Vec<&str> = shown.lines().skip(2).collect();
        assert_eq!(lines, ["- Shapes, 2: ISO 2; RFC 1", "- Nothing yet: its spec is not written"]);
        assert_eq!(not_pinned(&rows(), &about, &whose, &["Words".to_string()]).lines().count(), 2);
        // One that is not pinned on purpose says why, apart from those that somebody still has to pin.
        whose.not_pinned.insert("ISO 2".to_string(), "sold".to_string());
        let shown = not_pinned(&rows(), &about, &whose, &[]);
        assert!(
            shown.contains("- Shapes, 1: RFC 1\n") && shown.ends_with("why:\n- ISO 2: sold\n"),
            "{shown}"
        );
    }

    /// spec 004 FR25: each text goes to the crate that names it, or to the one that reads all of its kind. No text has two.
    #[test]
    fn each_text_has_one_reader() {
        let reader = |package: &str, inputs: &[&str], every: &[&str]| Reader {
            package: package.to_string(),
            counts: Counts {
                inputs: inputs.iter().map(|name| name.to_string()).collect(),
                every: every.iter().map(|name| name.to_string()).collect(),
                reads: Vec::new(),
            },
        };
        let all = [reader("pages", &["odd"], &["*.html"]), reader("rfcs", &["memo"], &["rfc*.txt"])];
        let texts = ["page", "odd", "memo", "rfc", "book"].map(|name| text(name, "Shapes"));
        let files = |text: &Text| {
            let names: &[&str] = match text.name.as_str() {
                "page" => &["spec.html", "LICENSE"],
                "memo" => &["a.html"],
                "rfc" => &["rfc9110.txt"],
                _ => &["a.pdf"],
            };
            Ok(names.iter().map(|name| name.to_string()).collect())
        };
        let (of_each, unread) = readers(&all, &texts, files).unwrap();
        let names = |texts: &[&Text]| texts.iter().map(|text| text.name.clone()).collect::<Vec<_>>();
        assert_eq!(names(&of_each[0].1), ["page", "odd"]);
        assert_eq!(names(&of_each[1].1), ["memo", "rfc"]);
        assert_eq!(names(&unread), ["book"]);
        let two = [
            reader("pages", &[], &["*.html"]),
            reader("others", &["page"], &[]),
            reader("more", &["page"], &[]),
        ];
        let error = readers(&two, &texts, files).unwrap_err().to_string();
        assert_eq!(error, "page is read by others and more: one of them has to");
        // A part of an input is for its own reader.
        let part = [Text { part: Some("doc".into()), ..text("page", "Shapes") }];
        assert_eq!(names(&readers(&all, &part, files).unwrap().1), ["page"]);
        for (pattern, name, expected) in [
            ("*.html", "spec.html", true),
            ("*.html", ".html", true),
            ("rfc*.txt", "rfc9110.txt", true),
            ("rfc*.txt", "rfc9110.txt.html", false),
            ("draft-*-*.txt", "draft-a.txt", false),
            ("draft-*-*.txt", "draft-a-02.txt", true),
            ("a*a", "a", false),
            ("spec.html", "spec.html", true),
            ("spec.html", "aspec.html", false),
        ] {
            assert_eq!(matches(pattern, name), expected, "{pattern} {name}");
        }
    }

    /// spec 004 FR25: a text that no crate reads has a unit for each of its headings, in whatever form it is written, and a file without
    /// any is one. What is beside a text is none.
    #[test]
    fn a_text_without_a_reader_counts_by_its_sections() {
        let shown = |path: &str, text: &str| headings(path, text).1;
        let page = "<style>/* <h1>no</h1> */</style><!-- <h2>no</h2> -->\n<h1 title=\"a > b\">The <a href=x>text</a></h1><hr>\n\
                    <H2>1\n Words</H2>\n<h3 id=a>Not closed\n<p>more</p><script>\"<h2>no</h2>\"</script><header>x</header><h2></h2>";
        assert_eq!(shown("spec.html", page), ["The text", "1 Words", "Not closed", "h2"]);
        let source = "---\ntitle: no\nother: no\n---\n# One\n\nText\n====\n\n```\n# no\n```\n## Two ## {#two}\n<h3 id=c>\nThree</h3>\n\n\
                      | a | b |\n|---|---|\nsome words\n---\n\nFour\n---\n#no\n####### no\n";
        assert_eq!(shown("a.md", source), ["One", "Text", "Two", "Three", "Four"]);
        let plain = "1. INTRODUCTION\n\nTable\n1. Introduction ... 1\n2. Words ..... 3\n\n   1. Blocks.\n\n   text\n1. an item\n\n\
                     2.1 Words\n\n   10.2.3. More words\n\n   3. The rest is a sentence that\n   goes on.\n";
        assert_eq!(shown("a.txt", plain), ["1 INTRODUCTION", "1 Blocks.", "2.1 Words", "10.2.3 More words"]);
        assert_eq!(headings("a.pdf", ""), ("PDFs", vec![]));
        for (path, expected) in [
            ("README.md", true),
            ("doc/readme.md", false),
            ("LICENSE", true),
            ("a/style.css", true),
            ("a/b.png", true),
            (".gitignore", true),
            ("api/fs.md", false),
        ] {
            assert_eq!(is_beside(path), expected, "{path}");
        }
        assert!(is_in("doc/api/fs.md", "doc/api") && is_in("a.md", "*.md") && is_in("a/b", "a/b"));
        assert!(!is_in("doc/apis/fs.md", "doc/api") && !is_in("a.html", "*.md"));

        let place = std::env::temp_dir().join(format!("lean-web-coverage-{}", std::process::id()));
        std::fs::create_dir_all(place.join("doc")).unwrap();
        for (name, text) in [
            ("doc/a.md", "# One\n## Same\n## Same\n"),
            ("doc/b.dat", "x"),
            ("LICENSE", "x"),
            ("c.md", "# No\n"),
        ] {
            std::fs::write(place.join(name), text).unwrap();
        }
        let own = Text { part: Some("doc".into()), directory: place.clone(), ..text("own", "Shapes") };
        let units = sections(&own).unwrap();
        let names: Vec<&str> = units.iter().map(|unit| unit.unit.as_str()).collect();
        assert_eq!(names, ["doc/a.md: One", "doc/a.md: Same", "doc/a.md: Same (2)", "doc/b.dat"]);
        assert!(units.iter().all(|unit| unit.kind.is_none() && !unit.is_transcribed()));
        assert!(sections(&Text { part: Some("nowhere".into()), ..own.clone() }).is_err());
        // What of an input is a text of its own is not in the rest of it.
        let rest = Text { part: None, without: vec!["doc".into()], ..own };
        let names: Vec<String> = sections(&rest).unwrap().into_iter().map(|unit| unit.unit).collect();
        assert_eq!(names, ["c.md: No"]);
        std::fs::remove_dir_all(&place).unwrap();
    }
}
