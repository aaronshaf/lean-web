//! `cargo xtask coverage` (spec 004 FR25): how much of every subsystem is done, counted from its texts. The crate that reads a kind
//! of text takes each apart into units, and a unit is transcribed when that crate finds nothing that it waits for. A text that no
//! crate reads yet has a unit for each of its sections, none of them done, so that nothing that is still to do is out of sight.
//!
//! A crate says in its `Cargo.toml` which texts it counts (`layout::Counts`). It is called once with all of them, at the root of the
//! checkout: `<package> coverage --input <text>=<directory> …`. It prints a line of JSON for each unit (`Unit`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Cause, NO_EDITION, NO_TEST, Reason, Status, Summary};
use serde::{Deserialize, Serialize};
use versions::{DEFAULT_SET, VersionSet, Versions};

use crate::citations::{Citation, citations};
use crate::cli::{Args, Verdict};
use crate::layout::{self, Counts};
use crate::map::{self, Row};
use crate::repo::{self, Repo};
use crate::specs::{self, Entry, Spec};
use crate::tree::{self, Finding, Tree};
use crate::{commits, generate, own_suites, second_tree, suites, texts};

/// What the specs do not say.
const WHOSE: &str = "xtask/coverage.toml";

/// What a unit waits for that nobody but its writer has read.
const SECOND_READER: &str = "a second reader";

/// What a paragraph waits for that nobody has looked at.
const UNSEEN: &str = "somebody to look at it";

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
    /// Texts that are sold and of which there is a private copy, by their titles, each with what is read of it: nobody can fetch them, so
    /// they are not pinned, and they are to be done like the others.
    #[serde(default)]
    held: BTreeMap<String, String>,
    /// Runs of a suite that are for another subsystem than the suite's own, by what they say, `<suite>: <reason>`, each with that subsystem.
    /// A commit before this one has no such table, and `coverage --check` reads its file.
    #[serde(default)]
    runs: BTreeMap<String, String>,
    /// Units of a text that are for another subsystem than the text's own, by that subsystem and the text.
    #[serde(default)]
    units: BTreeMap<String, BTreeMap<String, Vec<String>>>,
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

    /// Whether it is a paragraph that nobody has looked at yet. One that somebody has is a unit like any other.
    fn is_unseen(&self) -> bool {
        self.excluded.is_none()
            && self.kind == Some(Kind::Prose)
            && self.waits.iter().any(|what| what == UNSEEN)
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
    /// The texts that `xtask/coverage.toml` leaves out as a whole.
    left_out: BTreeSet<String>,
}

pub fn coverage(repo: &Repo, args: &Args) -> Result<Verdict> {
    // Comments of generated modules count too, and git has none of them.
    generate::write_silently(repo)?;
    if let Some(file) = args.value("counts") {
        ensure!(args.positional.is_empty() && !args.flag("check"), "`--counts` is about every text");
        let known = Known::of(repo)?;
        let counted = known.count(repo, &|package| of_this_checkout(repo, package))?;
        write(Path::new(file), &Tally::of(&known, &counted)?)?;
        return Ok(Verdict::Pass);
    }
    if args.flag("check") {
        ensure!(args.positional.is_empty(), "`--check` is about every text");
        let base = args.value("base").map_or_else(|| repo.merge_base(), |rev| Ok(rev.to_string()))?;
        return check(repo, &base);
    }
    let known = Known::of(repo)?;
    for name in &args.positional {
        let is_one = known.rows.iter().any(|row| row.subsystem == *name);
        let all: Vec<String> = known.rows.iter().map(|row| format!("`{}`", row.subsystem)).collect();
        ensure!(is_one, "no subsystem `{name}`: there are {}", all.join(", "));
    }
    known.has_what_can_be_fetched(|text| {
        args.positional.is_empty() || args.positional.contains(&text.subsystem)
    })?;
    let counted = known.count(repo, &|package| of_this_checkout(repo, package))?;
    print!("{}", counted.show(&args.positional, &known.there));
    let set = known.versions.set(DEFAULT_SET)?;
    let specs = specs::read(&known.tree).0;
    let suites = expected(repo, &known, set, &args.positional)?;
    let left: Vec<Left> = known
        .rows
        .iter()
        .filter(|row| args.positional.is_empty() || args.positional.contains(&row.subsystem))
        .map(|row| Left::of(row, &counted, &known, &specs, &suites))
        .collect();
    print!("{}", what_is_left(left, !args.positional.is_empty()));
    for row in known.rows.iter().filter(|row| args.positional.contains(&row.subsystem)) {
        print!("{}", as_meant(&row.subsystem, &not_passing(row, &known.whose, &specs, &suites, true)));
    }
    if !known.gone.is_empty() {
        let names: BTreeSet<&str> = known.gone.iter().map(|text| text.input.as_str()).collect();
        let names: Vec<&str> = names.into_iter().collect();
        println!(
            "\nNot here, and so not counted, and nothing that calls them is closed: `cargo xtask fetch {}`",
            names.join(" ")
        );
    }
    print!("{}", not_pinned(&counted.rows, &known.about, &known.whose, &args.positional));
    if args.positional.is_empty() {
        println!("\n{}", of_suites(&suites));
    }
    Ok(Verdict::Pass)
}

/// What a checkout says of its texts, before anybody reads them.
struct Known {
    tree: Tree,
    rows: Vec<Row>,
    versions: Versions,
    about: BTreeMap<u16, texts::About>,
    whose: Whose,
    /// The texts that are here, and those that are not.
    there: Vec<Text>,
    gone: Vec<Text>,
}

impl Known {
    fn of(repo: &Repo) -> Result<Known> {
        let tree = Tree::load(repo)?;
        let rows = map::rows(&tree)?;
        let versions = Versions::load(&repo.root)?;
        let about = texts::of_specs(repo)?;
        let whose = std::fs::read_to_string(repo.path(WHOSE)).with_context(|| format!("reading {WHOSE}"))?;
        let whose: Whose = toml::from_str(&whose).with_context(|| format!("reading {WHOSE}"))?;
        let texts = whose_is_each(&rows, &about, &versions, versions.set(DEFAULT_SET)?, &whose)?;
        let (there, gone) = texts.into_iter().partition(|text: &Text| text.directory.is_dir());
        Ok(Known { tree, rows, versions, about, whose, there, gone })
    }

    /// An error when one of these texts is not here and `fetch` could bring it.
    fn has_what_can_be_fetched(&self, is_asked: impl Fn(&Text) -> bool) -> Result<()> {
        let needed =
            self.gone.iter().filter(|text| is_asked(text) && !may_be_gone(&self.versions, &text.input));
        let needed: Vec<&str> = needed.map(|text| text.input.as_str()).collect();
        ensure!(needed.is_empty(), "not here: `cargo xtask fetch {}`", needed.join(" "));
        Ok(())
    }

    /// The units of every text that is here, each by the program that `reader` starts for a crate.
    fn count(&self, repo: &Repo, reader: &Start<'_>) -> Result<Counted> {
        let units = read(&self.tree, self.versions.set(DEFAULT_SET)?, &self.there, reader)?;
        Counted::new(self.rows.clone(), units, &self.there, &self.whose)
            .with_context(|| format!("counting in {}", repo.root.display()))
    }
}

/// Starts the program of a crate, at the root of the checkout whose texts it counts.
type Start<'a> = dyn Fn(&str) -> Command + Sync + 'a;

fn of_this_checkout(repo: &Repo, package: &str) -> Command {
    let mut command = repo::cargo(repo);
    command.args(["run", "--quiet", "--release", "--package", package, "--"]);
    command
}

/// The units of a text that are done.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Done {
    /// All that its reader finds, the paragraphs that nobody has looked at among them; none for a text without a reader.
    units: BTreeSet<String>,
    transcribed: BTreeSet<String>,
    /// Those of them that are closed; none when the reader does not say what units call.
    closed: BTreeSet<String>,
}

impl Done {
    /// What another way to count makes of the same text and the same tree, or another version of the text: `units 20 -> 17 (3 gone),
    /// transcribed 3 -> 3, closed 3 -> 3`, with how many of the old ones are not among the new, by their names.
    fn change(&self, new: &Done) -> String {
        let of = |old: &BTreeSet<String>, new: &BTreeSet<String>| {
            let gone = old.difference(new).count();
            let gone = if gone > 0 { format!(" ({} gone)", grouped(gone)) } else { String::new() };
            format!("{} -> {}{gone}", grouped(old.len()), grouped(new.len()))
        };
        format!(
            "units {}, transcribed {}, closed {}",
            of(&self.units, &new.units),
            of(&self.transcribed, &new.transcribed),
            of(&self.closed, &new.closed)
        )
    }
}

/// What is done of each text, by its name and its pinned version: another version is another text.
type AllDone = BTreeMap<String, Done>;

/// What a commit has. Its own program writes it for the check of a later one (`--counts`), so that a field can only be added with a default,
/// and one that has another name now is still read under its old one: what this checkout does not know is refused, or a base would seem to have
/// nothing.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Tally {
    done: AllDone,
    /// The texts that were not there when it was counted, by the same names.
    gone: BTreeSet<String>,
}

impl Tally {
    fn of(known: &Known, counted: &Counted) -> Result<Tally> {
        let set = known.versions.set(DEFAULT_SET)?;
        let name = |text: &Text| Ok(format!("{} {}", text.name, set.version(&text.input)?));
        let gone = known.gone.iter().map(name).collect::<Result<_>>()?;
        Ok(Tally { done: counted.done(&known.versions)?, gone })
    }

    /// Every text, by its name and its version.
    fn names(&self) -> impl Iterator<Item = &String> {
        self.done.keys().chain(&self.gone)
    }
}

/// Where the counts of commits are kept, by the hashes of their trees.
const COUNTS: &str = "target/coverage/counts";

/// `coverage --check`: every unit that is transcribed or closed at the base still is, whatever else is done, and every reader finds all units
/// that it found. The base is counted in its own tree by its own program and its own readers, so that nothing of a change is held to itself. A
/// commit says which units were found wrong, `Undone: <text>:<unit>: <why>`, and a decision can give one up: such units are put back before
/// the two are compared, with what they take from others. `Recounted: <text>: <change>: <why>` is for a change of a reader, or of this program,
/// that counts in another way: then the base is counted by this checkout too, and what that changes, with everything else as it was, has to be
/// what the line says. It is also for another version of a text, whose units are held to those of the old one by their names: when one that
/// was done is not done there, the line has the two versions and what is between them.
pub fn check(repo: &Repo, base: &str) -> Result<Verdict> {
    let commit = format!("{base}^{{commit}}");
    let commit =
        repo::output(repo.command("git").args(["rev-parse", "--verify", &commit]))?.trim().to_string();
    let known = Known::of(repo)?;
    known.has_what_can_be_fetched(|_| true)?;
    let messages: Vec<String> =
        commits::since(repo, base)?.into_iter().map(|commit| commit.message).collect();
    let said = Said::read(&messages)?;
    let counted = known.count(repo, &|package| of_this_checkout(repo, package))?;
    let now = Tally::of(&known, &counted)?;
    keep(repo, &now)?;
    let at_base =
        at_base(repo, &commit, &|commit, tree, kept| by_itself(commit, tree, kept, &second_tree::cargo))?;
    let mut before = at_base.clone();
    let mut findings = Vec::new();
    let is_same =
        |name: &&String| newer(name, &now.done).is_none() && said.recounted.contains_key(text_of(name));
    let again = match before.names().any(|name| is_same(&name)) {
        true => by_ours(repo, &commit)?.done,
        false => AllDone::new(),
    };
    findings.extend(said.recount(&mut before, &now.done, &again));
    findings.extend(not_known(&before, &now));
    findings.extend(said.wrong(&before.done, &now.done));
    let put_back = counted.with(&said.undone, &before.done);
    findings.extend(fewer(&before.done, &Tally { done: put_back.done(&known.versions)?, ..now.clone() }));
    let verdict = tree::report("coverage --check", &mut findings);
    // What is shown is what the base has by itself, whatever a commit says of it.
    let before = at_base;
    for line in counted.given_up(&before.done).into_iter().chain(newer_ones(&before, &now.done)) {
        println!("{line}");
    }
    for name in before.done.keys().filter(|name| now.gone.contains(*name)) {
        println!("not here, and so not compared: {name}");
    }
    // What a text has is the same in both, so that the readers make the difference.
    for (name, old) in &before.done {
        if let Some(new) = now.done.get(name).filter(|new| new.units != old.units && !old.units.is_empty()) {
            println!("{name}: {}", old.change(new));
        }
    }
    let sum = |all: &AllDone| {
        let of = |count: fn(&Done) -> usize| grouped(all.values().map(count).sum());
        format!(
            "{} transcribed and {} closed",
            of(|done| done.transcribed.len()),
            of(|done| done.closed.len())
        )
    };
    println!("coverage --check: {} at {}, {} here", sum(&before.done), &commit[..10], sum(&now.done));
    Ok(verdict)
}

/// `rfc8032` of `rfc8032 2017-01`.
fn text_of(name: &str) -> &str {
    name.split(' ').next().unwrap_or(name)
}

/// The name of the version that has taken the place of this one.
fn newer<'a>(name: &str, now: &'a AllDone) -> Option<&'a String> {
    let is_other = |other: &&String| text_of(other) == text_of(name);
    (!now.contains_key(name)).then(|| now.keys().find(is_other)).flatten()
}

fn version_of(name: &str) -> &str {
    name.split_once(' ').map_or("", |(_, version)| version)
}

/// From one version of a text to another, as a commit has to say it: `es2026 -> es2027, units 20 -> 17 (3 gone), …`.
fn between(name: &str, old: Option<&Done>, other: &str, new: &Done) -> String {
    let change = old.map_or(NOT_KNOWN.to_string(), |old| old.change(new));
    format!("{} -> {}, {change}", version_of(name), version_of(other))
}

/// The texts in which something that was done is not any more, each with some of it, and those that have lost units. Another version of a text
/// has others, and what was done has to be done in it all the same. One that this machine does not have is not compared.
fn fewer(before: &AllDone, now: &Tally) -> Vec<Finding> {
    let mut findings = Vec::new();
    let nothing = Done::default();
    for (name, old) in before.iter().filter(|(name, _)| !now.gone.contains(*name)) {
        let mut find = |message: String| findings.push(Finding::new(text_of(name), 0, message));
        if let Some(other) = newer(name, &now.done) {
            let new = &now.done[other];
            let of = |old: &BTreeSet<String>, new: &BTreeSet<String>| old.difference(new).count();
            let (transcribed, closed) =
                (of(&old.transcribed, &new.transcribed), of(&old.closed, &new.closed));
            if transcribed + closed > 0 {
                find(format!(
                    "it is in another version now, in which {} units are not transcribed that were, and {} not closed. What is done stays \
                     done, unless a commit says `Recounted: {}: {}: <why>`, or names each as `Undone:` (spec 004 FR25)",
                    grouped(transcribed),
                    grouped(closed),
                    text_of(name),
                    between(name, Some(old), other, new)
                ));
            }
            continue;
        }
        let new = now.done.get(name).unwrap_or(&nothing);
        let lost = |old: &BTreeSet<String>, new: &BTreeSet<String>| {
            let lost: Vec<&str> = old.difference(new).map(String::as_str).collect();
            let some = lost[..lost.len().min(5)].join(", ");
            let more = if lost.len() > 5 { ", …" } else { "" };
            (!lost.is_empty()).then(|| (grouped(lost.len()), format!("{some}{more}")))
        };
        for (what, old, new) in
            [("transcribed", &old.transcribed, &new.transcribed), ("closed", &old.closed, &new.closed)]
        {
            if let Some((count, some)) = lost(old, new) {
                find(format!(
                    "{count} units are not {what} any more: {some}. What is done stays done, unless a commit says \
                     `Undone: <text>:<unit>: <why>` (spec 004 FR25)"
                ));
            }
        }
        if let Some((count, some)) = lost(&old.units, &new.units) {
            find(format!(
                "its reader does not find {count} units any more that it found at the base: {some}. If it is right not to, a commit says \
                 so: `Recounted: <text>: <change>: <why>` (spec 004 FR25)"
            ));
        }
    }
    findings
}

/// Every unit that is transcribed, by its text and its name.
fn transcribed(all: &AllDone) -> BTreeSet<(&str, &str)> {
    all.iter()
        .flat_map(|(name, done)| done.transcribed.iter().map(move |unit| (text_of(name), unit.as_str())))
        .collect()
}

/// The texts of which another version is here now, each with what is between the two.
fn newer_ones(before: &Tally, now: &AllDone) -> Vec<String> {
    let shown = before.names().filter_map(|name| {
        let other = newer(name, now)?;
        let change = between(name, before.done.get(name), other, &now[other]);
        Some(format!("another version of {}: {change}", text_of(name)))
    });
    shown.collect()
}

/// What a commit has to say of a text that the base pins with files that are not here.
const NOT_KNOWN: &str = "not known";

/// The texts that are here, or that nobody pins any more, and that could not be counted at the base, for the files that the base pins are not
/// here: a pin can get other files under the same version, and another version can come where the old one has never been.
fn not_known(before: &Tally, now: &Tally) -> Vec<Finding> {
    let of = |name: &String| {
        let change = newer(name, &now.done)
            .map_or(NOT_KNOWN.to_string(), |other| between(name, None, other, &now.done[other]));
        let message = format!(
            "nobody can say what was done of it at the base, for the files that the base pins are not here. Its counts are kept where the \
             check runs on the base while they are; or a commit says `Recounted: {}: {change}: <why>` (spec 004 FR25)",
            text_of(name)
        );
        Finding::new(text_of(name), 0, message)
    };
    before.gone.iter().filter(|name| !now.gone.contains(*name)).map(of).collect()
}

/// What the commits say of counts that fall.
#[derive(Debug, Default)]
struct Said {
    /// The units that were found wrong, by text and name, each with why.
    undone: BTreeMap<(String, String), String>,
    /// The texts that are counted in another way, each with what that changes and why.
    recounted: BTreeMap<String, (String, String)>,
}

impl Said {
    fn read(messages: &[String]) -> Result<Said> {
        let mut said = Said::default();
        for message in messages {
            for line in commits::labelled(message, "Undone:") {
                let parsed = line.split_once(':').and_then(|(text, rest)| {
                    let (unit, why) = rest.split_once(": ")?;
                    let is_whole = [text, unit, why].iter().all(|part| !part.trim().is_empty());
                    is_whole.then(|| ((text.trim().to_string(), unit.trim().to_string()), why.to_string()))
                });
                let (unit, why) = parsed
                    .with_context(|| format!("`Undone: {line}` is not `Undone: <text>:<unit>: <why>`"))?;
                said.undone.insert(unit, why);
            }
            for line in commits::labelled(message, "Recounted:") {
                let parsed = line.split_once(": ").and_then(|(text, rest)| {
                    let (change, why) = rest.split_once(": ")?;
                    let is_whole = [text, change, why].iter().all(|part| !part.trim().is_empty());
                    is_whole.then(|| (text.trim().to_string(), (change.trim().to_string(), why.to_string())))
                });
                let (text, change) = parsed.with_context(|| {
                    format!("`Recounted: {line}` is not `Recounted: <text>: <change>: <why>`; the check says what the change is")
                })?;
                said.recounted.insert(text, change);
            }
        }
        Ok(said)
    }

    /// Take what this checkout counts at the base for the texts that it counts in another way, and what is done of the new version for those that
    /// are in another one. What that changes is measured, so that a line for three units cannot cover thirty: one that says something else is
    /// refused.
    fn recount(&self, before: &mut Tally, now: &AllDone, again: &AllDone) -> Vec<Finding> {
        let mut findings = Vec::new();
        for (text, (said, _)) in &self.recounted {
            let names: Vec<String> = before.names().filter(|name| text_of(name) == text).cloned().collect();
            let mut find = |message: String| findings.push(Finding::new(text, 0, message));
            if names.is_empty() {
                find("is said to be recounted, and the base has no such text (spec 004 FR25)".to_string());
            }
            for name in names {
                let old = before.done.get(&name);
                let (new, change) = match newer(&name, now) {
                    Some(other) => (now[other].clone(), between(&name, old, other, &now[other])),
                    None => {
                        // One that is counted by its parts now has other names, and nothing under this one.
                        let new = again.get(&name).cloned().unwrap_or_default();
                        let change = old.map_or(NOT_KNOWN.to_string(), |old| old.change(&new));
                        (new, change)
                    }
                };
                if change != *said {
                    find(format!(
                        "is said to be recounted with the change `{said}`, and this checkout makes this one: `{change}` \
                         (spec 004 FR25)"
                    ));
                } else if !before.gone.remove(&name) {
                    before.done.insert(name, new);
                }
            }
        }
        findings
    }

    /// The units that a commit calls undone and that were not done at the base, or have lost nothing: one can have been corrected, and call
    /// something now that is open.
    fn wrong(&self, before: &AllDone, now: &AllDone) -> Vec<Finding> {
        // 0, or 1 for one that is transcribed, or 2 for one that is closed.
        let how_far = |all: &AllDone, (text, unit): &(String, String)| {
            let own = all.iter().filter(|(name, _)| text_of(name) == text).map(|(_, done)| {
                usize::from(done.transcribed.contains(unit)) + usize::from(done.closed.contains(unit))
            });
            own.max().unwrap_or(0)
        };
        let wrong = self.undone.keys().filter(|unit| how_far(before, unit) <= how_far(now, unit));
        let message =
            "is said to be undone, and was not done at the base, or is as far as it was (spec 004 FR25)";
        wrong.map(|(text, unit)| Finding::new(&format!("{text}:{unit}"), 0, message)).collect()
    }
}

/// Counts what a commit has, in its own tree, and may leave that in a file for the next time.
type Counting<'a> = dyn Fn(&str, &Repo, &Path) -> Result<Tally> + 'a;

/// What the base has. It is counted once, unless a text has come since that was not there.
fn at_base(repo: &Repo, commit: &str, count: &Counting<'_>) -> Result<Tally> {
    let kept = kept(repo, &format!("{commit}^{{tree}}"))?;
    if kept.is_file() {
        let counts = read_counts(&kept)?;
        if !has_come(repo, commit, &counts.gone)? {
            return Ok(counts);
        }
    }
    let tree = second_tree::open(repo, second_tree::BASE)?;
    second_tree::go_to(repo, &tree, commit)?;
    count(commit, &tree, &kept)
}

/// Whether one of these texts of a commit is here now, with the files that it pins.
fn has_come(repo: &Repo, commit: &str, gone: &BTreeSet<String>) -> Result<bool> {
    if gone.is_empty() {
        return Ok(false);
    }
    let own = |file: &str| repo::output(repo.command("git").args(["show", &format!("{commit}:{file}")]));
    let pins = Versions::parse(&repo.root, &own("external.toml")?, &own("versions.toml")?)?;
    let is_here = |name: &String| {
        let input = text_of(name).split('/').next().unwrap_or_default();
        matches!(pins.if_there(input, version_of(name)), Ok(Some(_)))
    };
    Ok(gone.iter().any(is_here))
}

/// The program of the base counts its texts: whatever a change makes of this one, or of what it is built from, nothing is held to the rules of
/// the change.
fn by_itself(commit: &str, tree: &Repo, kept: &Path, cargo: &dyn Fn(&Path) -> Command) -> Result<Tally> {
    std::fs::create_dir_all(kept.parent().context("a file is in a directory")?)?;
    let mut command = cargo(&tree.root);
    command.args(["run", "--quiet", "--package", "xtask", "--", "coverage", "--counts"]).arg(kept);
    repo::output(&mut command).with_context(|| format!("counting the texts of {}", &commit[..10]))?;
    read_counts(kept)
}

/// What this checkout makes of the base: this program, and the readers that were built when this checkout was counted.
fn by_ours(repo: &Repo, commit: &str) -> Result<Tally> {
    let tree = second_tree::open(repo, second_tree::BASE)?;
    second_tree::go_to(repo, &tree, commit)?;
    generate::write_quietly(&tree, &|| second_tree::cargo(&tree.root))?;
    let known = Known::of(&tree)?;
    let counted = known.count(&tree, &|package| {
        let mut command = Command::new(repo.path("target/release").join(package));
        command.current_dir(&tree.root);
        command
    })?;
    Tally::of(&known, &counted)
}

/// Where the counts of a tree of git are kept, which its own program has made: whatever decides them is in the tree.
fn kept(repo: &Repo, tree: &str) -> Result<PathBuf> {
    let hash = repo::output(repo.command("git").args(["rev-parse", "--verify", tree]))?;
    Ok(repo.path(COUNTS).join(format!("{}.json", hash.trim())))
}

fn read_counts(path: &Path) -> Result<Tally> {
    let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    serde_json::from_str(&text).with_context(|| format!("reading {}", path.display()))
}

fn write(path: &Path, counts: &Tally) -> Result<()> {
    std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
    std::fs::write(path, serde_json::to_string(counts)?)
        .with_context(|| format!("writing {}", path.display()))
}

/// Keep the counts of this commit, which is the base of the next one; not when something here is in no commit.
fn keep(repo: &Repo, counts: &Tally) -> Result<()> {
    if repo::output(repo.command("git").args(["status", "--porcelain"]))?.is_empty() {
        write(&kept(repo, "HEAD^{tree}")?, counts)?;
    }
    Ok(())
}

/// The texts that nobody has pinned yet: they are not in the counts, and are named for that.
fn not_pinned(rows: &[Row], about: &BTreeMap<u16, texts::About>, whose: &Whose, named: &[String]) -> String {
    let mut out = "\nTexts that nobody has pinned yet, and that count as nothing above:\n".to_string();
    for row in rows.iter().filter(|row| named.is_empty() || named.contains(&row.subsystem)) {
        let written: Vec<&texts::About> = row.specs.iter().filter_map(|spec| about.get(spec)).collect();
        let missing: BTreeSet<&str> =
            written.iter().flat_map(|about| &about.missing).map(String::as_str).collect();
        let missing: Vec<&str> = missing.into_iter().filter(|name| whose.has_no_reason(name)).collect();
        if written.is_empty() {
            let _ = writeln!(out, "- {}: its spec is not written", row.subsystem);
        } else if !missing.is_empty() {
            let _ = writeln!(out, "- {}, {}: {}", row.subsystem, missing.len(), missing.join("; "));
        }
    }
    for (what, names) in [
        (
            "Texts that are sold, of which there is a private copy, and whose units nobody counts yet",
            &whose.held,
        ),
        ("Texts that are not pinned on purpose, and why", &whose.not_pinned),
    ] {
        if named.is_empty() && !names.is_empty() {
            let _ = writeln!(out, "\n{what}:");
            for (name, why) in names {
                let _ = writeln!(out, "- {name}: {why}");
            }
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
    for (name, why) in reasons.clone().chain(&whose.not_pinned).chain(&whose.held) {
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
fn read(tree: &Tree, set: VersionSet<'_>, texts: &[Text], start: &Start<'_>) -> Result<Vec<Unit>> {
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
        let mut asked = Vec::new();
        for (reader, own) in &of_each {
            asked.push(scope.spawn(move || ask(start(&reader.package), set, reader, own)));
        }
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
fn ask(mut command: Command, set: VersionSet<'_>, reader: &Reader, texts: &[&Text]) -> Result<String> {
    command.arg("coverage");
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
        let mut elsewhere: BTreeMap<(String, String), &str> = BTreeMap::new();
        for (subsystem, texts) in &whose.units {
            for (text, units) in texts {
                let own =
                    of_text.get(&text[..]).with_context(|| format!("{WHOSE}: no text is called `{text}`"))?;
                ensure!(own != subsystem, "{WHOSE}: `{text}` is {subsystem}'s with all of its units");
                for unit in units {
                    let is_new = elsewhere.insert((text.clone(), unit.clone()), subsystem).is_none();
                    ensure!(is_new, "{WHOSE}: `{unit}` of `{text}` is named twice in `units`");
                }
            }
        }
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
            let named = elsewhere.remove(&(unit.text.clone(), unit.unit.clone())).map(str::to_string);
            let subsystem = named.or(unit.subsystem.clone()).unwrap_or_else(|| own.to_string());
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
        // Of a text that is not fetched there are none.
        let has_units = |text: &str| found.iter().any(|(_, unit)| unit.text == text);
        if let Some((text, unit)) = elsewhere.keys().find(|(text, _)| has_units(text)) {
            bail!("{WHOSE}: `{text}` has no unit `{unit}`");
        }
        let is_closed = closed(&found);
        let left_out = whose.left_out.keys().cloned().collect();
        Ok(Counted { rows, units: found, is_closed, unread, without_calls, left_out })
    }

    /// What is done, by text and version. A part of an input has the version of the input.
    fn done(&self, versions: &Versions) -> Result<AllDone> {
        let set = versions.set(DEFAULT_SET)?;
        let mut all = AllDone::new();
        for ((_, unit), is_closed) in self.units.iter().zip(&self.is_closed) {
            let input = unit.text.split('/').next().unwrap_or_default();
            let done = all.entry(format!("{} {}", unit.text, set.version(input)?)).or_default();
            if unit.kind.is_some() {
                done.units.insert(unit.unit.clone());
            }
            if unit.is_transcribed() {
                done.transcribed.insert(unit.unit.clone());
                if *is_closed && !self.without_calls.contains(&unit.text) {
                    done.closed.insert(unit.unit.clone());
                }
            }
        }
        Ok(all)
    }

    /// Whether a decision gives a unit up, which its reader has read there. A line that leaves a whole text out names a decision too, whatever
    /// that says of the text: it gives up nothing that was done.
    fn is_given_up(&self, unit: &Unit) -> bool {
        let is_by_a_decision =
            unit.excluded.as_ref().is_some_and(|why| why.starts_with("spec ") && why.contains(" DEC-"));
        is_by_a_decision && !self.left_out.contains(&unit.text)
    }

    /// The same with these units done, and those that a decision gives up: nothing that calls one of them waits for it then. Only what was
    /// done at the base is put back, or a unit that was given up long ago would make up for one that is lost.
    fn with(&self, undone: &BTreeMap<(String, String), String>, before: &AllDone) -> Counted {
        let had = transcribed(before);
        let mut units = self.units.clone();
        for (_, unit) in &mut units {
            let is_said = undone.contains_key(&(unit.text.clone(), unit.unit.clone()));
            if (is_said || self.is_given_up(unit)) && had.contains(&(unit.text.as_str(), unit.unit.as_str()))
            {
                (unit.excluded, unit.waits, unit.uses) = (None, Vec::new(), Vec::new());
            }
        }
        let is_closed = closed(&units);
        Counted {
            rows: self.rows.clone(),
            units,
            is_closed,
            unread: self.unread.clone(),
            without_calls: self.without_calls.clone(),
            left_out: self.left_out.clone(),
        }
    }

    /// The units that were done and that a decision gives up now, each with that.
    fn given_up(&self, before: &AllDone) -> Vec<String> {
        let had = transcribed(before);
        let is_lost =
            |unit: &&Unit| self.is_given_up(unit) && had.contains(&(unit.text.as_str(), unit.unit.as_str()));
        let lost = self.units.iter().map(|(_, unit)| unit).filter(is_lost);
        let why = |unit: &Unit| unit.excluded.clone().unwrap_or_default();
        lost.map(|unit| format!("done, and given up by {}: {}:{}", why(unit), unit.text, unit.unit)).collect()
    }

    /// The counts of the units that this is true of.
    fn count(&self, is_in: impl Fn(&str, &Unit) -> bool) -> Count {
        let mut count = Count::default();
        for ((subsystem, unit), is_closed) in self.units.iter().zip(&self.is_closed) {
            // A paragraph that turned out to ask for nothing is shown with why, and is no unit.
            let is_none = unit.kind == Some(Kind::Prose) && unit.excluded.is_some();
            if is_in(subsystem, unit) && unit.is_unseen() {
                count.prose += 1;
            } else if is_in(subsystem, unit) && !is_none {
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
        let is_open = |unit: &Unit| unit.excluded.is_none() && !unit.is_unseen();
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
/// below it too, and the name of a text all of it. A name without a unit leaves the caller open, for nobody knows whether what it calls is there.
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
            // `rfc6066` means all of that text that is to do.
            if called.is_empty() && texts.contains(&used[..]) {
                let all = places.range((&used[..], "")..).take_while(|((of, _), _)| *of == used);
                called.extend(all.map(|(_, unit)| *unit).filter(|unit| units[*unit].1.excluded.is_none()));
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

/// A subsystem, what runs for it say, and how many say so.
type Says<'a> = (&'a str, String, usize);

/// A suite that is there, with what its expectations say of its runs: nothing is run.
struct Expected {
    /// `test262`, `crypto/cavp`.
    name: String,
    subsystem: String,
    /// Without what it reads, nobody knows.
    said: Result<Summary, String>,
}

impl Expected {
    /// The runs that do not pass, those that are as they are meant to be apart from the others: by what they say, each with the subsystem that
    /// they are for, and how many they are. A suite of which nobody knows what it says has one that is not.
    fn not_passing<'a>(
        &'a self,
        whose: &'a Whose,
        specs: &BTreeMap<u16, Spec>,
        is_meant: bool,
    ) -> Vec<Says<'a>> {
        let said = match &self.said {
            Ok(said) => said,
            Err(_) if is_meant => return Vec::new(),
            Err(why) => return vec![(&self.subsystem, why.clone(), 1)],
        };
        let own = said.reasons.iter().filter(|reason| is_explained(&reason.cause, specs) == is_meant);
        let of = |reason: &'a Reason| {
            let own = whose.runs.get(&self.says(&reason.cause)).unwrap_or(&self.subsystem);
            (own.as_str(), format!("{}, {}", self.name, reason.cause), reason.runs)
        };
        own.map(of).collect()
    }

    /// What such a run says, as `xtask/coverage.toml` names it.
    fn says(&self, cause: &Cause) -> String {
        format!("{}: {}", self.name, cause.why)
    }
}

/// Whether a run that does not pass is as it is meant to be, by what explains it and never by what it says: a decision or a requirement that is
/// there and leaves something out by its title, `spec 063 DEC-3`; that no edition has it; that it is no test; or the page of the disagreements.
fn is_explained(cause: &Cause, specs: &BTreeMap<u16, Spec>) -> bool {
    let Some(explained) = &cause.explained else { return false };
    let leaves_out = |Citation { spec, item, .. }: Citation| {
        let title = specs.get(&spec).zip(item).and_then(|(spec, item)| spec.titles.get(&item));
        title.is_some_and(|title| title.ends_with("left out"))
    };
    [NO_EDITION, NO_TEST, "docs/disagreements.md"].contains(&explained.as_str())
        || citations(explained).into_iter().any(leaves_out)
}

/// Every suite of the project; with names, those that say something about these subsystems.
fn expected(repo: &Repo, known: &Known, set: VersionSet<'_>, named: &[String]) -> Result<Vec<Expected>> {
    let is_asked = |suite: &str, own: &str| {
        let start = format!("{suite}: ");
        let others = known.whose.runs.iter().filter(|(runs, _)| runs.starts_with(&start));
        let mut of = others.map(|(_, subsystem)| subsystem.as_str()).chain([own]);
        named.is_empty() || of.any(|subsystem| named.iter().any(|name| name == subsystem))
    };
    let mut all = Vec::new();
    if is_asked("test262", "ECMA-262") {
        let said = Ok(suites::expected(repo, set)?);
        all.push(Expected { name: "test262".to_string(), subsystem: "ECMA-262".to_string(), said });
    }
    for suite in own_suites::all(&known.tree)? {
        // The spec of its sub-project says whose it is: `subprojects/crypto/specs/063-cryptography`.
        let folder = format!("{}specs/", layout::folder(suite.name.split('/').next().unwrap_or_default()));
        let number = |path: &String| path.strip_prefix(&folder)?.split('-').next()?.parse::<u16>().ok();
        let specs: BTreeSet<u16> = known.tree.files.keys().filter_map(number).collect();
        let row = known.rows.iter().find(|row| row.specs.iter().any(|spec| specs.contains(spec)));
        let row = row.with_context(|| format!("the map has no subsystem for the suite {}", suite.name))?;
        if !is_asked(&suite.name, &row.subsystem) {
            continue;
        }
        let said = match suite.without(&known.versions, set.name)? {
            Some(why) => Err(why),
            None => Ok(suite.expected(repo, set)?),
        };
        all.push(Expected { name: suite.name, subsystem: row.subsystem.clone(), said });
    }
    if named.is_empty() {
        known.whose.check_runs(&known.rows, &all)?;
    }
    Ok(all)
}

impl Whose {
    /// Whether nothing says why this text is not pinned.
    fn has_no_reason(&self, title: &str) -> bool {
        !self.not_pinned.contains_key(title) && !self.held.contains_key(title)
    }

    /// What says that runs are for another subsystem is about runs that there are, and about a subsystem of the map.
    fn check_runs(&self, rows: &[Row], suites: &[Expected]) -> Result<()> {
        for (runs, subsystem) in &self.runs {
            let is_there = rows.iter().any(|row| row.subsystem == *subsystem);
            ensure!(is_there, "{WHOSE}: the map has no `{subsystem}`");
            let says = |suite: &Expected| match &suite.said {
                Ok(said) => said.reasons.iter().any(|reason| suite.says(&reason.cause) == *runs),
                // Nobody knows.
                Err(_) => runs.starts_with(&format!("{}: ", suite.name)),
            };
            ensure!(suites.iter().any(says), "{WHOSE}: no run says `{runs}`");
        }
        Ok(())
    }
}

/// The cases of every suite.
fn of_suites(suites: &[Expected]) -> String {
    let mut out = "What the suites say, by their expectations:\n\n| Suite | Runs | Pass | Fail | Crash | Timeout | Skipped |\n|---|---|---|---|---|---|---|".to_string();
    let mut without = String::new();
    for Expected { name, said, .. } in suites {
        let counts = match said {
            Ok(said) => &said.counts,
            Err(why) => {
                without.push_str(&format!("\n{why}"));
                continue;
            }
        };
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
    out + &without
}

/// What keeps a subsystem from being complete (spec 006, Milestones): every text of its Scope is pinned and has a reader, every unit is
/// transcribed and closed with no paragraph left that nobody has looked at, and its suites and comparisons are complete.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Left {
    subsystem: String,
    is_written: bool,
    /// Texts of its Scope that are not pinned, or not here, and that `xtask/coverage.toml` has no reason for.
    not_pinned: BTreeSet<String>,
    /// Texts whose sections stand in for units, and those of which there is only a private copy, whose units nobody knows here.
    without_reader: BTreeSet<String>,
    /// Units that are not transcribed, those that are and are not known to be closed, and paragraphs that nobody has looked at.
    open: usize,
    not_closed: usize,
    prose: usize,
    /// What runs say that do not pass, each with how many they are, the most first.
    runs: Vec<(String, usize)>,
    /// The suites and comparisons that its specs name and that are still to be built. What several subsystems have in one spec counts for each.
    to_be_built: BTreeSet<String>,
    /// The other tests, theorems and commands that are. They are shown, and are no part of what spec 006 calls complete.
    others_to_be_built: BTreeSet<String>,
}

/// What runs for a subsystem say that do not pass, the most first: those that are as they are meant to be, or the others.
fn not_passing(
    row: &Row,
    whose: &Whose,
    specs: &BTreeMap<u16, Spec>,
    suites: &[Expected],
    is_meant: bool,
) -> Vec<(String, usize)> {
    let all = suites.iter().flat_map(|suite| suite.not_passing(whose, specs, is_meant));
    let own = all.filter(|(subsystem, ..)| *subsystem == row.subsystem);
    let mut runs: Vec<(String, usize)> = own.map(|(_, said, runs)| (said, runs)).collect();
    runs.sort_by_key(|(said, runs)| (std::cmp::Reverse(*runs), said.clone()));
    runs
}

impl Left {
    fn of(
        row: &Row,
        counted: &Counted,
        known: &Known,
        specs: &BTreeMap<u16, Spec>,
        suites: &[Expected],
    ) -> Left {
        let written: Vec<&texts::About> = row.specs.iter().filter_map(|spec| known.about.get(spec)).collect();
        let missing = || written.iter().flat_map(|about| &about.missing);
        let held = missing().filter(|name| known.whose.held.contains_key(*name));
        let held = held.map(|name| format!("{name} (a private copy)"));
        let own = |texts: &[Text], is_it: &dyn Fn(&Text) -> bool| -> BTreeSet<String> {
            let own = texts.iter().filter(|text| text.subsystem == row.subsystem && is_it(text));
            own.map(|text| text.name.clone()).collect()
        };
        let count = counted.count(|subsystem, _| subsystem == row.subsystem);
        let runs = not_passing(row, &known.whose, specs, suites, false);
        let plans = row.specs.iter().filter_map(|spec| specs.get(spec)).flat_map(|spec| &spec.rows);
        let todo = plans.flat_map(|plan| {
            let entries = plan.entries.iter().chain(&plan.explained);
            entries.filter_map(move |entry| match entry {
                Entry::Todo(what) => Some((what.clone(), is_a_comparison(what, plan))),
                _ => None,
            })
        });
        let (to_be_built, others): (Vec<_>, Vec<_>) = todo.partition(|(_, is_one)| *is_one);
        let names = |all: Vec<(String, bool)>| all.into_iter().map(|(what, _)| what).collect();
        Left {
            subsystem: row.subsystem.clone(),
            is_written: !written.is_empty(),
            not_pinned: missing()
                .filter(|name| known.whose.has_no_reason(name))
                .cloned()
                .chain(own(&known.gone, &|_| true))
                .collect(),
            without_reader: held
                .chain(own(&known.there, &|text| counted.unread.contains(&text.name)))
                .collect(),
            open: count.units - count.left_out - count.transcribed,
            not_closed: count.transcribed - count.closed,
            prose: count.prose,
            runs,
            to_be_built: names(to_be_built),
            others_to_be_built: names(others),
        }
    }

    /// Whether nothing is left but what spec 006 does not ask for.
    fn is_complete(&self) -> bool {
        let (subsystem, others_to_be_built) = (self.subsystem.clone(), self.others_to_be_built.clone());
        *self == Left { subsystem, is_written: true, others_to_be_built, ..Left::default() }
    }

    /// How much there is to do in its texts: what decides which one is nearest to complete. A subsystem whose spec is not written can have any
    /// number of units.
    fn distance(&self) -> (bool, usize) {
        (!self.is_written, self.open + self.not_closed + self.prose)
    }
}

/// The runs that do not pass and that nothing is left of, with what explains each: so that whoever reads that a subsystem is complete sees
/// what it was excused.
fn as_meant(subsystem: &str, runs: &[(String, usize)]) -> String {
    let mut out = String::new();
    if !runs.is_empty() {
        let _ = writeln!(out, "\nWhat runs for {subsystem} say that do not pass and are not meant to:");
    }
    for (said, runs) in runs {
        let _ = writeln!(out, "{:>8}  {said}", grouped(*runs));
    }
    out
}

/// What a verification plan has as a run of a suite, or as a comparison with something else. A comparison can be a test, and then the type of its
/// row says so. Such a row can have other tests too, and nothing says which: all of them count.
fn is_a_comparison(what: &str, plan: &specs::Row) -> bool {
    let words =
        ["suite ", "xtask differential", "xtask conformance", "xtask profiles", "xtask check-browser"];
    words.iter().any(|start| what.starts_with(start)) || plan.is_differential && !what.starts_with("theorem ")
}

/// Whether each subsystem is complete, and what is left of it, the nearest to complete first; with `is_named`, also what the runs say that do
/// not pass, and what is to be built.
fn what_is_left(mut all: Vec<Left>, is_named: bool) -> String {
    all.sort_by_key(Left::distance);
    let complete = all.iter().filter(|left| left.is_complete()).count();
    let mut out = format!(
        "\n{complete} of {} subsystems are complete (spec 006, Milestones). What is left, the nearest first:\n\n",
        all.len()
    );
    out.push_str("| Subsystem | Complete | Units open | Transcribed, not closed | Paragraphs not looked at | Texts not pinned | Texts without a reader | Runs that do not pass | Suites and comparisons to be built | Other checks to be built |\n|---|---|---|---|---|---|---|---|---|---|\n");
    let mut more = String::new();
    for left in all {
        let name = &left.subsystem;
        if !left.is_written {
            let _ = writeln!(out, "| {name} | no: its spec is not written | | | | | | | | |");
            continue;
        }
        let numbers = [
            left.open,
            left.not_closed,
            left.prose,
            left.not_pinned.len(),
            left.without_reader.len(),
            left.runs.iter().map(|(_, runs)| runs).sum(),
            left.to_be_built.len(),
            left.others_to_be_built.len(),
        ];
        let numbers = numbers.map(grouped).join(" | ");
        let is_complete = if left.is_complete() { "**yes**" } else { "no" };
        let _ = writeln!(out, "| {name} | {is_complete} | {numbers} |");
        if !is_named {
            continue;
        }
        if !left.runs.is_empty() {
            let _ = writeln!(more, "\nWhat runs for {name} say that do not pass:");
            for (said, runs) in &left.runs {
                let _ = writeln!(more, "{:>8}  {said}", grouped(*runs));
            }
        }
        for (what, names) in [
            ("Texts that are not pinned", &left.not_pinned),
            ("Texts without a reader", &left.without_reader),
            ("Suites and comparisons to be built", &left.to_be_built),
            ("Other tests, theorems and commands to be built", &left.others_to_be_built),
        ] {
            if !names.is_empty() {
                let names: Vec<&str> = names.iter().map(String::as_str).collect();
                let _ = writeln!(more, "\n{what}, for {name}: {}", names.join("; "));
            }
        }
    }
    out + &more
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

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

    /// The spec of `Words`, which has 002: its decision 3 leaves something out.
    const SPEC_OF_WORDS: &str = "# Spec\n\n**Status**: Active | **Lane**: a\n\n- **FR1 — A.** A MUST b.\n\n\
        ## Verification plan\n\n| FR | Verification | Type |\n|---|---|---|\n| FR1 | PLAN | unit |\n\n\
        ## Decision log\n\n### DEC-3 — What is left out\n\nEd448.\n\n### DEC-4 — What is taken\n\nEd25519.\n";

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
        // One that somebody has looked at is a unit: read once, transcribed, or none, with the reason.
        let seen = |said: &str| {
            let lines = LINES.replace(r#""waits":["somebody to look at it"]"#, said);
            let texts = [text("one", "Shapes"), text("two", "Words")];
            Counted::new(rows(), units(&lines), &texts, &Whose::default())
                .unwrap()
                .count(|name, _| name == "Words")
        };
        let two = Count { units: 3, transcribed: 1, unknown: 1, ..Count::default() };
        assert_eq!(seen(r#""waits":["a second reader"]"#), Count { units: 4, read_once: 1, ..two });
        assert_eq!(seen(r#""waits":[]"#), Count { units: 4, transcribed: 2, unknown: 2, ..two });
        assert_eq!(seen(r#""excluded":"it only tells what the section is about""#), two);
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
        // A whole text, which has another unit that waits, or none.
        let of_all = |waits: &str| {
            let caller = "{\"text\":\"one\",\"unit\":\"a\",\"kind\":\"data\",\"uses\":[\"two\"]}";
            let two = format!(
                "{{\"text\":\"two\",\"unit\":\"1\",\"kind\":\"data\"}}\n{{\"text\":\"two\",\"unit\":\"2\",\"kind\":\"data\"{waits}}}"
            );
            of(&format!("{caller}\n{two}"))[0]
        };
        assert!(of_all("") && of_all(",\"excluded\":\"thanks\"") && !of_all(",\"waits\":[\"a table\"]"));
        assert!(!calls("dfn-throw") && !calls("one:dfn-throw") && !calls("other:2") && !calls(""));
    }

    /// Two texts by `LINES` with these changes, and their pins.
    fn changed(changes: &[(&str, &str)]) -> (Counted, Versions) {
        let mut lines = LINES.replace("[\"4\",\"9\"]", "[\"4.1\"]");
        for (from, to) in changes {
            assert!(lines.contains(from), "{from}");
            lines = lines.replace(from, to);
        }
        let texts = [text("one", "Shapes"), text("two", "Words")];
        let counted = Counted::new(rows(), units(&lines), &texts, &Whose::default()).unwrap();
        let input = |name: &str| {
            format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"coverage\"]\nlatest = {{ fixed = \"it is old\" }}\n[{name}.versions.1]\n\
                 files = {{ a = \"https://example.com/a\" }}\nhash = \"sha256:{}\"\nlicense = \"MIT\"\n",
                "0".repeat(64)
            )
        };
        let sets = "[latest]\none = \"1\"\ntwo = \"1\"\n";
        let versions = Versions::parse(Path::new(""), &(input("one") + &input("two")), sets).unwrap();
        (counted, versions)
    }

    /// spec 004 FR25, spec 002 FR18: a landing with fewer units transcribed or closed in a text than at the base is refused, also when another
    /// text has more, but for a unit that a commit calls undone, with those that call it, and for one that a decision gives up.
    #[test]
    fn coverage_check_refuses_fewer_done_units() {
        let (counted, versions) = changed(&[]);
        let before = counted.done(&versions).unwrap();
        assert_eq!(before["one 1"].transcribed.len(), 4);
        assert_eq!(before["one 1"].closed, ["4.1", "5"].map(str::to_string).into());
        let refused = |now: &AllDone| fewer(&before, &Tally { done: now.clone(), ..Tally::default() }).len();
        assert_eq!(refused(&before), 0);
        // One that waits again, which closes nothing that calls it: both counts fall.
        let waits = (
            r#""unit":"4.1","kind":"production","waits":[]"#,
            r#""unit":"4.1","kind":"production","waits":["a table"]"#,
        );
        let more = (
            r#""unit":"a","kind":"algorithm","waits":["a table"]"#,
            r#""unit":"a","kind":"algorithm","waits":[]"#,
        );
        let (counted, _) = changed(&[waits, more]);
        let now = counted.done(&versions).unwrap();
        assert_eq!(refused(&now), 2);
        // Another unit of the same text that is done now makes up for nothing.
        let done_now = (r#""waits":["a second reader"]"#, r#""waits":[]"#);
        assert_eq!(refused(&changed(&[waits, done_now]).0.done(&versions).unwrap()), 2);
        assert_eq!(refused(&changed(&[done_now]).0.done(&versions).unwrap()), 0);
        let with = |counted: &Counted, undone: &BTreeMap<_, _>| {
            counted.with(undone, &before).done(&versions).unwrap()
        };
        let said = |message: &str| Said::read(&[message.to_string()]);
        let undone = said("A fix\n\nUndone: one:4.1: it left out a step").unwrap();
        assert_eq!(refused(&with(&counted, &undone.undone)), 0);
        assert!(undone.wrong(&before, &now).is_empty());
        // What is said has to be so.
        assert_eq!(undone.wrong(&before, &before).len(), 1);
        assert_eq!(said("Undone: one:3.3: it is wrong").unwrap().wrong(&before, &now).len(), 1);
        // One that was corrected, and calls something open now: it is transcribed as before, and not closed.
        let (corrected, _) = changed(&[(r#""uses":["4.1"]"#, r#""uses":["4.1","3.3"]"#)]);
        let calls = corrected.done(&versions).unwrap();
        assert_eq!(refused(&calls), 1);
        let undone = said("Undone: one:5: it calls 3.3 too").unwrap();
        assert_eq!((refused(&with(&corrected, &undone.undone)), undone.wrong(&before, &calls).len()), (0, 0));
        for wrong in [
            "Undone: one:4.1",
            "Undone: one: it is wrong",
            "Undone: one:4.1: ",
            "Recounted: one: notes do not count",
        ] {
            assert!(said(wrong).is_err(), "{wrong}");
        }
        // A decision gives a unit up, and is named; what the text says of itself is no decision. `6` is given up at the base already, and makes
        // up for nothing.
        for (why, expected) in [("spec 001 DEC-9", 0), ("its section is informative", 2)] {
            let left_out =
                format!("\"unit\":\"4.1\",\"excluded\":\"{why}\",\"kind\":\"production\",\"waits\":[]");
            let (counted, _) = changed(&[(r#""unit":"4.1","kind":"production","waits":[]"#, &left_out)]);
            assert_eq!(refused(&with(&counted, &BTreeMap::new())), expected, "{why}");
            let given_up = ["done, and given up by spec 001 DEC-9: one:4.1".to_string()];
            assert_eq!(counted.given_up(&before), given_up[..1 - expected / 2], "{why}");
        }
        // A line that leaves out a whole text names a decision that may say nothing of it: what was done there has to be named.
        let left_out = [("one".to_string(), "spec 001 DEC-9 gives it up".to_string())].into();
        let whose = Whose { left_out, ..Whose::default() };
        let texts = [text("one", "Shapes"), text("two", "Words")];
        let all = Counted::new(rows(), units(LINES), &texts, &whose).unwrap();
        assert_eq!((refused(&with(&all, &BTreeMap::new())), all.given_up(&before).len()), (2, 0));
        let undone = ["3.1", "3.2", "4.1", "5"].map(|unit| format!("Undone: one:{unit}: it was wrong\n"));
        assert_eq!(refused(&with(&all, &said(&undone.concat()).unwrap().undone)), 0);
        // `5` calls `6` now, which was given up long ago and never done: that is no reason for `5` to count as closed.
        let (calls, _) = changed(&[(r#""uses":["4.1"]"#, r#""uses":["4.1","6"]"#)]);
        assert_eq!(refused(&with(&calls, &BTreeMap::new())), 1);
        // A reader finds the units that it found, by their names, though none was done; a text without one has none that can be lost.
        let (mut less, _) = changed(&[]);
        less.units.retain(|(_, unit)| unit.unit != "c");
        assert_eq!(refused(&less.done(&versions).unwrap()), 1);
        let (renamed, _) = changed(&[(r#""unit":"c""#, r#""unit":"C""#)]);
        assert_eq!(refused(&renamed.done(&versions).unwrap()), 1);
    }

    /// spec 004 FR25: who counts in another way says what that changes, as it is measured, and hides nothing else. A text that nobody could
    /// count at the base is named too, and one that is in another version, or not on this machine, is not compared.
    #[test]
    fn coverage_check_measures_another_way_to_count() {
        let (counted, versions) = changed(&[]);
        let before = Tally { done: counted.done(&versions).unwrap(), ..Tally::default() };
        let (mut other, _) = changed(&[]);
        other.units.retain(|(_, unit)| unit.unit != "4.1");
        other.is_closed = closed(&other.units);
        let again = other.done(&versions).unwrap();
        let said = |message: &str| Said::read(&[message.to_string()]).unwrap();
        let recount = |before: &Tally, change: &str| {
            let mut base = before.clone();
            let said = said(&format!("Recounted: one: {change}: a title is no unit"));
            let found = said.recount(&mut base, &before.done, &again);
            (found.len(), base)
        };
        let change = "units 6 -> 5 (1 gone), transcribed 4 -> 3 (1 gone), closed 2 -> 0 (2 gone)";
        assert_eq!(recount(&before, change), (0, Tally { done: again.clone(), ..Tally::default() }));
        for wrong in ["units 6 -> 5, transcribed 4 -> 4, closed 2 -> 2", "not known"] {
            assert_eq!(recount(&before, wrong), (1, before.clone()), "{wrong}");
        }
        let now = |done: &AllDone| Tally { done: done.clone(), ..Tally::default() };
        assert!(fewer(&recount(&before, change).1.done, &now(&again)).is_empty());
        // Beside that, this checkout has lost `3.1`.
        let mut lost = again.clone();
        assert!(lost.get_mut("one 1").unwrap().transcribed.remove("3.1"));
        assert_eq!(fewer(&recount(&before, change).1.done, &now(&lost)).len(), 1);
        let unknown =
            said("Recounted: three: units 1 -> 0: x").recount(&mut before.clone(), &before.done, &again);
        assert_eq!(unknown.len(), 1);
        let of = |names: &[&str]| -> AllDone {
            let own = |name: &&str| (name.to_string(), before.done.get(*name).cloned().unwrap_or_default());
            names.iter().map(own).collect()
        };
        // One that nobody has pinned any more is gone with what was done; one that is only not on this machine is not.
        assert_eq!(fewer(&before.done, &now(&of(&["two 1"]))).len(), 3);
        let absent = Tally { done: of(&["two 1"]), gone: ["one 1".to_string()].into() };
        assert_eq!((fewer(&before.done, &absent).len(), not_known(&before, &absent).len()), (0, 0));
        // At the base the files of `one` were not there: what was done of it is not known, which has to be said.
        assert_eq!(not_known(&absent, &before).len(), 1);
        assert_eq!(recount(&absent, "not known"), (0, Tally { gone: BTreeSet::new(), ..absent.clone() }));
        assert_eq!(recount(&absent, change), (1, absent.clone()));
        assert_eq!(not_known(&absent, &absent).len(), 0);
    }

    /// spec 004 FR25: what was done of a text is done in its next version too, or a commit says what is not, with the two versions and the
    /// measured difference. A unit is the same one by its name.
    #[test]
    fn coverage_check_holds_another_version_to_the_old_one() {
        let (counted, versions) = changed(&[]);
        let before = Tally { done: counted.done(&versions).unwrap(), ..Tally::default() };
        let done = &before.done["one 1"];
        let mut next = done.clone();
        next.units.insert("7".to_string());
        let with = |next: &Done| -> AllDone {
            [("one 2".to_string(), next.clone()), ("two 1".into(), before.done["two 1"].clone())].into()
        };
        let refused = |before: &Tally, next: &Done| {
            let found = fewer(&before.done, &Tally { done: with(next), ..Tally::default() });
            found.into_iter().map(|finding| finding.message).collect::<Vec<_>>()
        };
        // A new version may have other units, as long as everything that was done is.
        assert_eq!(refused(&before, &next), [""; 0]);
        assert!(next.units.remove("4.2") && refused(&before, &next).is_empty());
        let change = "1 -> 2, units 6 -> 6 (1 gone), transcribed 4 -> 4, closed 2 -> 2";
        assert_eq!(newer_ones(&before, &with(&next)), [format!("another version of one: {change}")]);
        assert!(next.transcribed.remove("5") && next.closed.remove("5") && next.closed.remove("4.1"));
        let change = "1 -> 2, units 6 -> 6 (1 gone), transcribed 4 -> 3 (1 gone), closed 2 -> 0 (2 gone)";
        let found = refused(&before, &next);
        assert!(
            found.len() == 1 && found[0].contains(&format!("`Recounted: one: {change}: <why>`")),
            "{found:?}"
        );
        // What is said is measured, between these two versions.
        let said = |change: &str| Said::read(&[format!("Recounted: one: {change}: it is ES2027")]).unwrap();
        let recount = |base: &Tally, change: &str| {
            let mut base = base.clone();
            let found = said(change).recount(&mut base, &with(&next), &AllDone::new());
            (found.len(), refused(&base, &next).len(), not_known(&base, &Tally::default()).len())
        };
        assert_eq!(recount(&before, change), (0, 0, 0));
        for wrong in
            [change.split_once(", ").unwrap().1, &change.replace("1 -> 2, ", "1 -> 3, "), "not known"]
        {
            assert_eq!(recount(&before, wrong), (1, 1, 0), "{wrong}");
        }
        // The old one was not there when the base was counted.
        let absent = Tally { done: [].into(), gone: ["one 1".to_string()].into() };
        let now = Tally { done: with(&next), ..Tally::default() };
        assert!(not_known(&absent, &now)[0].message.contains("`Recounted: one: 1 -> 2, not known: <why>`"));
        assert_eq!(recount(&absent, "1 -> 2, not known"), (0, 0, 0));
        assert_eq!(recount(&absent, "not known"), (1, 0, 1));
        // Each unit can be named by itself as well.
        let undone =
            ["5", "4.1"].map(|unit| format!("Undone: one:{unit}: it says something else now\n")).concat();
        let undone = Said::read(&[undone]).unwrap();
        assert_eq!(undone.wrong(&before.done, &with(&next)).len(), 0);
    }

    /// spec 004 FR25: the base is counted by its own program, so that no rule of a change counts for what it is held to. What was counted is
    /// kept, and counted again when a text has come that was not there.
    #[test]
    fn coverage_counts_the_base_by_itself() {
        let scratch = Scratch::new("coverage-base");
        std::fs::create_dir_all(scratch.0.path("xtask/src")).unwrap();
        let pins = "[one]\ntitle = \"x\"\nused-by = [\"coverage\"]\nlatest = { fixed = \"it is one\" }\n[one.versions.1]\n\
                    files = { a = \"https://example.com/a\" }\nhash = \"sha256:HASH\"\nlicense = \"MIT\"\n";
        let pins = pins.replace("HASH", &"0".repeat(64));
        let files = [
            ("external.toml", Some(&pins[..])),
            ("versions.toml", Some("[latest]\none = \"1\"\n")),
            ("xtask/src/main.rs", Some("x")),
        ];
        scratch.commit(&files, "x");
        let commit = scratch.git(&["rev-parse", "HEAD"]).trim().to_string();
        let repo = &scratch.0;
        let asked = std::cell::Cell::new(0);
        let gone = Tally { gone: ["one 1".to_string()].into(), ..Tally::default() };
        let count = |_: &str, tree: &Repo, kept: &Path| -> Result<Tally> {
            asked.set(asked.get() + 1);
            assert!(tree.path("xtask/src/main.rs").is_file());
            write(kept, &gone)?;
            Ok(gone.clone())
        };
        let at_base = || at_base(repo, &commit, &count).unwrap();
        assert_eq!((at_base(), at_base(), asked.get()), (gone.clone(), gone.clone(), 1));
        // The text is there, but with other files than those that the commit pins.
        let place = repo.path("external/one/1");
        std::fs::create_dir_all(&place).unwrap();
        let stamp =
            |hash: &str| std::fs::write(versions::stamp_path(&place), format!("sha256:{hash}\n")).unwrap();
        stamp(&"1".repeat(64));
        at_base();
        assert_eq!(asked.get(), 1);
        stamp(&"0".repeat(64));
        at_base();
        assert_eq!(asked.get(), 2);
        // Its own program is asked, with a file to write to, and what that says counts.
        let kept = repo.path("counts/a.json");
        let own = |_: &Path| {
            let mut command = Command::new("sh");
            command.args(["-c", "shift 7; echo '{\"done\":{},\"gone\":[\"two 1\"]}' > \"$1\"", "cargo"]);
            command
        };
        let said = by_itself(&commit, repo, &kept, &own).unwrap();
        assert_eq!(said, Tally { gone: ["two 1".to_string()].into(), ..Tally::default() });
        let fails = |_: &Path| Command::new("false");
        assert!(by_itself(&commit, repo, &kept, &fails).is_err());
        // What it writes under names that this program does not have is refused, and so is what lacks one: that would be a base with nothing.
        let whole = Tally { done: [("one 1".to_string(), Done::default())].into(), ..gone.clone() };
        write(&kept, &whole).unwrap();
        assert_eq!(read_counts(&kept).unwrap(), whole);
        let text = std::fs::read_to_string(&kept).unwrap();
        for name in ["done", "gone", "units", "transcribed", "closed"] {
            for other in [text.replace(name, "others"), text.replace('{', "{\"others\":{},")] {
                assert!(other != text && serde_json::from_str::<Tally>(&other).is_err(), "{other}");
            }
        }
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

    /// spec 004 FR25, spec 006 FR1, FR13: a subsystem is complete when nothing of its texts and of its suites is left, and what is left is shown with
    /// the nearest to complete first. A run that a decision explains is not left, and neither is a known disagreement.
    #[test]
    fn a_subsystem_is_complete_when_nothing_is_left() {
        let cause = |status, why: &str, explained: Option<&str>| Cause {
            status,
            why: why.to_string(),
            explained: explained.map(str::to_string),
        };
        let suite = |subsystem: &str, causes: Vec<Cause>| {
            let reason = |cause| Reason { cause, runs: 3, test: "a".to_string() };
            let said = Summary { reasons: causes.into_iter().map(reason).collect(), ..Summary::default() };
            Expected { name: format!("{subsystem}/a"), subsystem: subsystem.to_string(), said: Ok(said) }
        };
        // `Words` has the text `two` for itself, all of which is done here but for what each case says.
        let whose = |held: &[&str]| Whose {
            held: held.iter().map(|name| (name.to_string(), "all of it".to_string())).collect(),
            not_pinned: [("ISO 9".to_string(), "sold".to_string())].into(),
            ..Whose::default()
        };
        let of = |unit_c: &str, missing: &[&str], causes: Vec<Cause>, plan: &str| {
            let done = LINES.replace(r#""waits":["a table"]}"#, r#""waits":[],"uses":["b"]}"#);
            let done = done.replace(r#""kind":"data","waits":[]}"#, r#""kind":"data","waits":[],"uses":[]}"#);
            let done = done.replace(r#","subsystem":"Words""#, "");
            let done = done.replace(r#""kind":"prose","waits":["somebody to look at it"]}"#, unit_c);
            let texts = vec![text("one", "Shapes"), text("two", "Words")];
            let counted = Counted::new(rows(), units(&done), &texts, &Whose::default()).unwrap();
            let row = rows().into_iter().find(|row| row.subsystem == "Words").unwrap();
            let number = *row.specs.first().unwrap();
            let about = texts::About {
                has_scope: true,
                inputs: BTreeSet::new(),
                missing: missing.iter().map(|name| name.to_string()).collect(),
            };
            let known = Known {
                tree: Tree::default(),
                rows: rows(),
                versions: changed(&[]).1,
                about: [(number, about)].into(),
                whose: whose(&["ISO 3"]),
                there: texts,
                gone: Vec::new(),
            };
            let path = format!("specs/{number:03}-a/spec.md");
            let (plan, level) = plan.split_once(" | ").unwrap_or((plan, "unit"));
            let spec = SPEC_OF_WORDS.replace("PLAN | unit", &format!("{plan} | {level}"));
            let (specs, _) = specs::read(&Tree::of(&[(&path, &spec)]));
            Left::of(
                &row,
                &counted,
                &known,
                &specs,
                &[suite("Words", causes), suite("Shapes", vec![cause(Status::Fail, "x", None)])],
            )
        };
        let done = r#""kind":"prose","waits":[],"uses":[]}"#;
        // Some of these are not there, and `spec-check` reads this file too.
        let by = |what: &str| {
            cause(Status::Skip, "unsupported: Ed448", Some(what.replace('§', "spec")).as_deref())
        };
        let complete = of(done, &[], Vec::new(), "`xtask coverage`");
        assert!(complete.is_complete(), "{complete:?}");
        let explained = vec![
            by("§ 002 DEC-3"),
            cause(Status::Skip, "decorators is a proposal", Some(NO_EDITION)),
            cause(Status::Skip, "it is the license", Some(NO_TEST)),
            cause(Status::Fail, "another answer", Some("docs/disagreements.md")),
        ];
        assert!(of(done, &[], explained.clone(), "`TODO theorem A.b`").is_complete());
        // They are shown with what explains them, apart from those that are left.
        let (specs, _) = specs::read(&Tree::of(&[("specs/002-a/spec.md", SPEC_OF_WORDS)]));
        let row = rows().into_iter().find(|row| row.subsystem == "Words").unwrap();
        let all = [suite("Words", [explained, vec![cause(Status::Fail, "x", None)]].concat())];
        let runs = |is_meant| not_passing(&row, &Whose::default(), &specs, &all, is_meant);
        assert_eq!(runs(false), [("Words/a, fail: x".to_string(), 3)]);
        assert_eq!(as_meant("Words", &[]), "");
        assert_eq!(
            as_meant("Words", &runs(true)),
            "\nWhat runs for Words say that do not pass and are not meant to:\n       \
             3  Words/a, fail (docs/disagreements.md): another answer\n       \
             3  Words/a, skip (no test): it is the license\n       \
             3  Words/a, skip (spec 002 DEC-3): unsupported: Ed448\n       \
             3  Words/a, skip (spec 004 FR16): decorators is a proposal\n"
        );
        for (left, what) in [
            (of(r#""kind":"prose","waits":["somebody to look at it"]}"#, &[], Vec::new(), ""), "a paragraph"),
            (of(r#""kind":"prose","waits":["a second reader"]}"#, &[], Vec::new(), ""), "a unit read once"),
            (of(r#""kind":"prose","waits":[],"uses":["d"]}"#, &[], Vec::new(), ""), "one that is not closed"),
            (of(done, &["ISO 1"], Vec::new(), ""), "a text that nobody has pinned"),
            (of(done, &[], vec![cause(Status::Skip, "unsupported: Ed448", None)], ""), "unsupported"),
            (
                of(done, &[], vec![cause(Status::Skip, "Ed448 (its spec's DEC-3)", None)], ""),
                "only its words",
            ),
            (of(done, &[], vec![cause(Status::Skip, "no edition has it", None)], ""), "only its words"),
            (of(done, &[], vec![by("§ 002 DEC-4")], ""), "a decision that leaves nothing out"),
            (of(done, &[], vec![by("§ 002 FR1")], ""), "a requirement that leaves nothing out"),
            (of(done, &[], vec![by("§ 002 DEC-33")], ""), "one that is not there"),
            (of(done, &[], vec![by("§ 999 DEC-3")], ""), "of a spec that is not there"),
            (of(done, &[], vec![by("§ 002")], ""), "a spec, and nothing in it"),
            (of(done, &[], vec![cause(Status::Timeout, "out of steps", None)], ""), "a timeout"),
            (of(done, &[], vec![cause(Status::Fail, "x", Some("docs/open-points.md"))], ""), "an open point"),
            (of(done, &[], Vec::new(), "`TODO suite words/a`"), "a suite to be built"),
            (of(done, &[], Vec::new(), "`TODO words_match` | differential"), "a comparison that is a test"),
        ] {
            assert!(!left.is_complete(), "{what}: {left:?}");
        }
        // Spec 006 does not ask for other tests and theorems, which are only shown.
        for plan in ["`TODO words_cases`", "`TODO theorem A.b` | proof, differential"] {
            let left = of(done, &[], Vec::new(), plan);
            assert!(left.is_complete() && left.others_to_be_built.len() == 1, "{plan}: {left:?}");
        }
        // What is not pinned on purpose is not left; what somebody holds a private copy of is.
        assert!(of(done, &["ISO 9"], Vec::new(), "").is_complete());
        let held = of(done, &["ISO 3"], Vec::new(), "");
        assert!(!held.is_complete() && held.not_pinned.is_empty(), "{held:?}");
        assert_eq!(held.without_reader, ["ISO 3 (a private copy)".to_string()].into());
        // A text without a reader is named, although its sections are open units too.
        let unread = of(r#""waits":["a reader"]}"#, &[], Vec::new(), "");
        assert_eq!((unread.open, unread.without_reader), (1, ["two".to_string()].into()));
        let far = Left { open: 7, ..complete.clone() };
        let near = Left { prose: 1, runs: vec![("words/a, fail: x".into(), 3)], ..complete.clone() };
        let shown = what_is_left(vec![Left::default(), far, near, complete], true);
        let lines: Vec<&str> = shown.lines().filter(|line| line.starts_with("| ")).skip(1).collect();
        assert_eq!(
            lines,
            [
                "| Words | **yes** | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |",
                "| Words | no | 0 | 0 | 1 | 0 | 0 | 3 | 0 | 0 |",
                "| Words | no | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |",
                "|  | no: its spec is not written | | | | | | | | |",
            ]
        );
        assert!(
            shown.starts_with("\n1 of 4 subsystems are complete")
                && shown.contains("\n       3  words/a, fail: x\n"),
            "{shown}"
        );
    }

    /// spec 004 FR25: units of a text can be for another subsystem than the text's own: the frames that a document on a compression defines are
    /// the network's. A unit that the text does not have, and one that is the text's own subsystem's anyway, are refused.
    #[test]
    fn units_are_for_the_subsystem_that_is_named() {
        let texts = [text("one", "Shapes"), text("two", "Words")];
        let count = |named: &[(&str, &str, &[&str])]| {
            let mut whose = Whose::default();
            for (subsystem, text, units) in named {
                let units = units.iter().map(|unit| unit.to_string()).collect();
                whose.units.entry(subsystem.to_string()).or_default().insert(text.to_string(), units);
            }
            Counted::new(rows(), units(LINES), &texts, &whose)
        };
        let of = |counted: &Counted, subsystem: &str| -> Vec<String> {
            let own = counted.units.iter().filter(|(of, _)| of == subsystem);
            own.map(|(_, unit)| format!("{} {}", unit.text, unit.unit)).collect()
        };
        let before = count(&[]).unwrap();
        let after = count(&[("Words", "one", &["3.1", "3.2"])]).unwrap();
        assert!(of(&before, "Shapes").contains(&"one 3.1".to_string()));
        assert_eq!(of(&after, "Shapes").len() + 2, of(&before, "Shapes").len());
        assert!(["one 3.1", "one 3.2"].iter().all(|unit| of(&after, "Words").contains(&unit.to_string())));
        for wrong in [
            &[("Words", "one", &["3.1", "77"][..])][..],
            &[("Shapes", "one", &["3.1"])],
            &[("Words", "one", &["3.1", "3.1"])],
            &[("Words", "three", &["1"])],
            &[("Numbers", "one", &["3.1"])],
        ] {
            assert!(count(wrong).is_err(), "{wrong:?}");
        }
    }

    /// spec 004 FR25: runs of a suite can be for another subsystem than the suite's own, by what they say: Temporal's in test262.
    #[test]
    fn runs_are_for_the_subsystem_that_they_need() {
        let says = |why: &str| Cause { status: Status::Skip, why: why.to_string(), explained: None };
        let reason = |why: &str, runs| Reason { cause: says(why), runs, test: "a".to_string() };
        let said =
            Summary { reasons: vec![reason("x is in es2027", 5), reason("a line", 2)], ..Summary::default() };
        let all = [Expected { name: "test262".into(), subsystem: "Shapes".into(), said: Ok(said) }];
        let whose = |runs: &str, subsystem: &str| Whose {
            runs: [(runs.to_string(), subsystem.to_string())].into(),
            ..Whose::default()
        };
        let own = whose("test262: x is in es2027", "Words");
        assert!(own.check_runs(&rows(), &all).is_ok());
        let of = |is_meant| -> Vec<(&str, usize)> {
            let all = all[0].not_passing(&own, &BTreeMap::new(), is_meant).into_iter();
            all.map(|(subsystem, _, runs)| (subsystem, runs)).collect()
        };
        assert_eq!((of(false), of(true)), (vec![("Words", 5), ("Shapes", 2)], vec![]));
        // What no run says any more, and what the map does not have.
        assert!(whose("test262: x is in es2028", "Words").check_runs(&rows(), &all).is_err());
        assert!(whose("test262: x is in es2027", "Numbers").check_runs(&rows(), &all).is_err());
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
        // One that somebody has bought is to be done, and nobody can fetch it.
        whose.not_pinned.clear();
        whose.held.insert("ISO 2".to_string(), "all of it".to_string());
        let shown = not_pinned(&rows(), &about, &whose, &[]);
        assert!(
            shown.contains("- Shapes, 1: RFC 1\n") && shown.ends_with("counts yet:\n- ISO 2: all of it\n"),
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
