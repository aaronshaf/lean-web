//! The units of ECMA-262 (spec 004 FR25): the algorithms, productions, tables, definitions and requirements of each clause, what each
//! waits for, and what it calls.
//!
//! What the transcription has is a hole in the layout, and `gen --check` compares it with the text byte for byte. So a part of a clause
//! is data when the layout has a hole there, and what stands in the hole says what the part calls. What its words mean is in the text's
//! definitions: a part uses those of the terms that it has, too.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context, Result, ensure};
use versions::Versions;

use crate::edition::{Edition, Transcribed};
use crate::file::{Clause, Item, Kind};
use crate::layout::{Filler, Held, MARK, all_steps, without_mark};
use crate::marks::{Known, Mark, Readings, marks};
use crate::phrase::Phrasebook;
use crate::spec::{self, Spec};
use crate::term::Term;
use notation::library::in_parallel;

use crate::coverage::{PROSE, SECOND, SENTENCE, Unit, asks};
use crate::terms::{Terms, without_tags};

/// What a unit can define and another one call.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Sort {
    Operation,
    /// A syntax-directed operation, which is what all its rules say.
    Directed,
    /// A method of Records, by whatever schema.
    Method,
    /// An internal method, of whatever kind of object.
    Internal,
    Table,
    Constant,
    /// `%Array.prototype%`, `%Array.prototype.values%`, `%Symbol.iterator%`
    Intrinsic,
    Production,
}

type Name = (Sort, String);

/// Why a part of the text is not to be done.
const INFORMATIVE: &str = "the text says that the section is not normative";
const READER: &str = "it only tells the reader something";
const HEAD: &str = "it only introduces what stands under it";

/// The lines of a clause that are in no clause inside it, each with its place in the file.
type Own = Vec<(usize, String)>;

/// A part of a clause.
struct Part {
    kind: &'static str,
    /// The place of its first line in the file.
    first: usize,
    text: String,
    /// Whether it is data in the layout, and the numbers of the holes that are there for it (`numbered`).
    is_data: bool,
    holes: Vec<usize>,
    mark: Option<String>,
}

/// The tags that start a part, what the part is, and what ends it.
const STARTS: &[(&str, &str, &str)] = &[
    ("<emu-alg", "algorithm", "</emu-alg>"),
    ("<emu-grammar type=\"definition\"", "production", "</emu-grammar>"),
    ("<emu-table", "table", "</emu-table>"),
    ("<p>", "requirement", "</p>"),
    ("<li>", "requirement", "</li>"),
    ("<dt", "requirement", "</dt>"),
    ("<dd>", "requirement", "</dd>"),
    ("<emu-eqn", "definition", "</emu-eqn>"),
];

/// The parts of a clause's own lines, in order, without notes and examples.
fn parts(lines: &Own) -> Vec<Part> {
    let mut out: Vec<Part> = Vec::new();
    let mut note = false;
    // The part that is open, and the tag that ends it.
    let mut open: Option<(Part, &'static str)> = None;
    for (place, line) in lines {
        let (line, mark) = without_mark(line);
        let tag = line.trim();
        if note {
            note = !tag.contains("</emu-note>");
            continue;
        }
        if tag.starts_with("<emu-note") {
            note = !tag.contains("</emu-note>");
            continue;
        }
        if open.is_none() {
            // `<emu-alg example>`; a paragraph can have the word.
            let is_example = tag.split('>').next().is_some_and(|tag| spec::has_flag(tag, "example"));
            let Some((_, kind, end)) =
                STARTS.iter().find(|(start, ..)| tag.starts_with(start)).filter(|_| !is_example)
            else {
                continue;
            };
            let part =
                Part { kind, first: *place, text: String::new(), is_data: false, holes: vec![], mark: None };
            open = Some((part, end));
        }
        let Some((part, end)) = &mut open else { continue };
        part.is_data |= tag.contains("{{");
        part.holes.extend(number_of_hole(tag));
        part.mark = part.mark.take().or(mark.map(str::to_string));
        part.text.push_str(tag);
        part.text.push('\n');
        if tag.contains(*end) || *end == "</li>" && tag.starts_with("<ul") {
            // `<dd></dd>`: a description that has no words says nothing.
            let part = open.take().map(|(part, _)| part);
            out.extend(part.filter(|part| part.is_data || !is_empty(part)));
        }
    }
    out
}

/// Whether nothing stands between the tags of a paragraph, an item or a label.
fn is_empty(part: &Part) -> bool {
    matches!(part.kind, "requirement") && words(&part.text).is_empty()
}

/// The lines of the layouts with a number in the place of what each hole is, in the order of what stands in them.
fn numbered(transcribed: &[Transcribed]) -> Vec<String> {
    let mut n = 0;
    let mut out = Vec::new();
    for line in transcribed.iter().flat_map(|part| part.layout.lines()) {
        // One that has a mark is no data.
        let hole = line.split_once("{{").filter(|(_, rest)| !rest.starts_with("= "));
        match hole.and_then(|(before, rest)| Some((before, rest.split_once("}}")?))) {
            Some((before, (inside, after))) if !inside.starts_with("clause ") => {
                out.push(format!("{before}{{{{{n}}}}}{after}"));
                n += 1;
            }
            _ => out.push(line.to_string()),
        }
    }
    out
}

fn number_of_hole(line: &str) -> Option<usize> {
    line.split_once("{{")?.1.split_once("}}")?.0.parse().ok()
}

/// How many productions a block of grammar defines: `Name[Yield] :`, `Name ::`, `Name :::`.
fn productions(text: &str) -> usize {
    let is_name = |word: &str| {
        word.starts_with(|c: char| c.is_ascii_uppercase())
            && word.chars().all(|c| c.is_ascii_alphanumeric() || "[],?~+_".contains(c))
    };
    let words: Vec<&str> = text.split_whitespace().collect();
    // `Name[Yield, Await] :` has its parameters in several words.
    let starts = words.iter().enumerate().filter(|(i, word)| {
        matches!(**word, ":" | "::" | ":::") && *i > 0 && {
            let before = words[..*i].iter().rev().take(6).copied().collect::<Vec<_>>();
            is_name(before[0]) || before[0].ends_with(']')
        }
    });
    starts.count().max(1)
}

/// The sentence of the phrasebook that a part is, with its mark.
pub fn general_of<'a>(book: &'a Phrasebook, says: &str) -> Option<&'a (String, String)> {
    let said = words(says).replace('\n', " ");
    book.sentences.iter().find(|(_, words)| is_sentence(&said, words))
}

/// What `readings.txt` calls a sentence of the phrasebook: its words, in one.
pub fn name_of_sentence(words: &str) -> String {
    words.replace(' ', "_")
}

/// Whether a text is what a sentence of the phrasebook says: `{x}` is a reference, and `…` any text without a tag.
fn is_sentence(text: &str, pattern: &str) -> bool {
    if let Some(rest) = pattern.strip_prefix("{x}") {
        let reference = text.strip_prefix("<emu-xref href=\"#").and_then(|t| t.split_once("></emu-xref>"));
        return reference.is_some_and(|(_, after)| is_sentence(after, rest));
    }
    if let Some(rest) = pattern.strip_prefix('…') {
        let end = text.find('<').unwrap_or(text.len());
        let places = text.char_indices().map(|(i, _)| i).chain([text.len()]);
        return places.take_while(|i| *i <= end).any(|i| is_sentence(&text[i..], rest));
    }
    match (pattern.chars().next(), text.chars().next()) {
        (None, None) => true,
        (Some(p), Some(t)) if p == t => is_sentence(&text[t.len_utf8()..], &pattern[p.len_utf8()..]),
        _ => false,
    }
}

/// The words of a part without the tags around them.
fn words(text: &str) -> &str {
    let mut text = text.trim();
    for tag in ["li", "p", "dt", "dd", "p"] {
        if let Some(inner) = text.strip_prefix(&format!("<{tag}>")) {
            let inner = inner.trim_start();
            text = inner.strip_suffix(&format!("</{tag}>")).unwrap_or(inner).trim_end();
        }
    }
    text.strip_suffix("<ul>").unwrap_or(text).trim_end()
}

/// Fail unless what a sentence introduces stands under it: another part of its clause, or a clause inside it (`has_more`). Where it says
/// "the following steps", that has to be an algorithm, and one that is data.
fn introduces(text: &[Part], i: usize, data: &[Part], has_more: bool) -> Result<()> {
    let next = text.get(i + 1);
    match text[i].text.contains("the following steps") {
        true => ensure!(
            next.is_some_and(|next| next.kind == "algorithm")
                && data.get(i + 1).is_some_and(|next| next.is_data),
            "no steps come after `{}`",
            words(&text[i].text)
        ),
        false => ensure!(next.is_some() || has_more, "nothing comes after `{}`", words(&text[i].text)),
    }
    Ok(())
}

/// Fail when a mark names steps or data, and the clause that it means has none.
fn is_there(mark: &Mark, own: &spec::Clause, clauses: &BTreeMap<&str, &Clause>, spec: &Spec) -> Result<()> {
    let has_steps = |item: &Item| match item {
        Item::Algorithm(_, steps) | Item::Rule(_, steps) | Item::Property(_, _, steps) => !steps.is_empty(),
        Item::Errors(..) => true,
        _ => false,
    };
    let (what, ids, is_it): (_, _, &dyn Fn(&Item) -> bool) = match mark {
        Mark::Steps(ids) => ("steps", ids, &has_steps),
        Mark::Data(ids) => ("data", ids, &|_| true),
        _ => return Ok(()),
    };
    let own = [own.id.clone()];
    for id in if ids.is_empty() { &own[..] } else { ids } {
        // The id of a table is that of its clause's data.
        let of_table = |clause: &&spec::Clause| {
            let lines = &spec.lines[clause.start..clause.end];
            lines.iter().any(|line| line.contains("<emu-table") && spec::attribute(line, "id") == Some(id))
        };
        let all = spec.all();
        let clause = clauses.get(id.as_str()).copied().or_else(|| {
            let holder = all.iter().rev().copied().find(of_table)?;
            clauses.get(holder.id.as_str()).copied()
        });
        let found = clause.is_some_and(|clause| clause.items.iter().any(is_it));
        ensure!(found, "`{id}` has no {what} here");
    }
    Ok(())
}

/// What `docs`, the Lean and the inputs have that a mark can name, and who has read which.
pub struct Library {
    pub known: Known,
    pub readings: Readings,
}

impl Library {
    pub fn of(versions: &Versions, edition: &Edition) -> Result<Library> {
        let spec = Spec::read(&edition.source.join("spec.html"))?;
        let inputs = versions.inputs().map(|(name, _)| name.to_string()).collect();
        let known = Known::new(Path::new("."), &spec, &edition.phrasebook()?, inputs)?;
        Ok(Library { known, readings: Readings::of(edition)? })
    }
}

/// The units of an edition.
pub fn units(edition: &Edition, library: &Library) -> Result<Vec<Unit>> {
    let transcribed: Vec<Transcribed> = edition.read()?;
    let spec = Spec::read(&edition.source.join("spec.html"))?;
    let book = edition.phrasebook()?;
    let held = in_parallel(&transcribed, |part| {
        Filler { book: &book, words: &part.words }
            .held(&part.clauses, &part.layout)
            .with_context(|| format!("in {}", part.id))
    });
    let held: Vec<Held> = held.into_iter().collect::<Result<Vec<_>>>()?.concat();
    let clauses: BTreeMap<&str, &Clause> = transcribed
        .iter()
        .flat_map(|part| &part.clauses)
        .map(|clause| (clause.id.as_str(), clause))
        .collect();
    let own = own_lines(spec.lines.iter().cloned());
    let layout = own_lines(numbered(&transcribed).into_iter());
    let missing: BTreeMap<String, usize> = crate::check::missing(&spec, &transcribed).into_iter().collect();
    let informative = informative(&spec);
    let mut out: Vec<Unit> = Vec::new();
    // What every unit calls, and which units define what.
    let mut calls: Vec<BTreeSet<Name>> = Vec::new();
    let mut defined: BTreeMap<Name, BTreeSet<String>> = BTreeMap::new();
    // The text of each unit, for the terms in it, and which units define those.
    let mut texts: Vec<String> = Vec::new();
    let mut terms = Terms::default();
    // The units of a clause that are data.
    let mut data_of: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let all = spec.all();
    for clause in all.iter().copied() {
        let parts_of = own.get(&clause.id).map(parts).unwrap_or_default();
        let has_more = all.iter().any(|inner| inner.start > clause.start && inner.end < clause.end);
        // A clause without a layout has nothing that is data.
        let data = layout.get(&clause.id).map(parts).unwrap_or_default();
        let names_of_parts = names_of(&clause.id, &parts_of, &data)?;
        let first = out.len();
        for (i, part) in parts_of.iter().enumerate() {
            let own: Vec<_> = names_of_parts.iter().filter(|(.., of)| *of == i).collect();
            let kind = own[0].1;
            let holes: Vec<&Held> =
                data.get(i).into_iter().flat_map(|part| &part.holes).map(|&n| &held[n]).collect();
            // The mark of its own, or the one that the sentence has wherever it stands.
            let own_mark = data.get(i).and_then(|part| part.mark.clone());
            let marked = match own_mark {
                Some(text) => Some((marks(&text)?, text, None)),
                None => match general_of(&book, &part.text).filter(|_| holes.is_empty()) {
                    Some((text, words)) => Some((marks(text)?, text.clone(), Some(words))),
                    None => None,
                },
            };
            // Somebody else has to read what a mark says: that of the sentence here, or once that of the phrasebook.
            let is_read = |unit: &str| match &marked {
                None => false,
                Some((marks, text, None)) => {
                    library.readings.has(unit, library.known.number(part.text.trim(), text, marks))
                }
                Some((marks, text, Some(words))) => {
                    library.readings.has(&name_of_sentence(words), library.known.number(words, text, marks))
                }
            };
            let waits = match kind {
                _ if !holes.is_empty() => None,
                "algorithm" => Some("an algorithm that is no data yet"),
                "production" => Some("a production that is no data yet"),
                "table" => Some("a table"),
                "prose" => Some(PROSE),
                _ => Some(SENTENCE),
            };
            // A block of grammar has a unit for each of its productions.
            let grammar: Vec<&crate::grammar::Production> = holes
                .iter()
                .filter(|hole| hole.defines)
                .filter_map(|hole| match &clauses.get(clause.id.as_str())?.items[hole.item] {
                    Item::Grammar(productions) | Item::Extension(_, productions) => Some(productions),
                    _ => None,
                })
                .flatten()
                .collect();
            ensure!(
                grammar.is_empty() || grammar.len() == own.len(),
                "{} productions of {} are counted as {}",
                grammar.len(),
                clause.id,
                own.len()
            );
            for (j, (unit, ..)) in own.iter().enumerate() {
                let unit = unit.clone();
                let waits = match &marked {
                    Some(_) if is_read(&unit) => None,
                    Some(_) => Some(SECOND),
                    None => waits,
                };
                let mut called = BTreeSet::new();
                match grammar.get(j) {
                    Some(production) => {
                        let name = (Sort::Production, production.name.clone());
                        defined.entry(name).or_default().insert(unit.clone());
                        symbols(production, &mut called);
                    }
                    None => {
                        for hole in &holes {
                            let clause = clauses[hole.clause.as_str()];
                            for name in if hole.defines { names(clause, hole)? } else { vec![] } {
                                defined.entry(name).or_default().insert(unit.clone());
                            }
                            hole.terms.iter().for_each(|term| names_in(term, &mut called));
                        }
                    }
                }
                if !informative.contains(&clause.id) {
                    terms.define(&part.text, &unit);
                }
                calls.push(called);
                texts.push(if kind == "production" { String::new() } else { part.text.clone() });
                if !holes.is_empty() {
                    data_of.entry(clause.id.clone()).or_default().insert(unit.clone());
                }
                let mut new = Unit { says: part.text.trim().to_string(), ..one(unit, kind, waits) };
                if let Some((marks, text, _)) = &marked {
                    let known = library.known.check(marks, &clause.id);
                    let there = known.and_then(|()| {
                        marks.iter().try_for_each(|mark| is_there(mark, clause, &clauses, &spec))
                    });
                    let there = there.and_then(|()| match marks[0] {
                        Mark::Head => introduces(&parts_of, i, &data, has_more),
                        _ => Ok(()),
                    });
                    there.with_context(|| format!("the mark of {}", new.unit))?;
                    // It is only left out when somebody else says so, too.
                    new.excluded = match marks[0] {
                        _ if !new.waits.is_empty() => None,
                        Mark::Reader => Some(READER),
                        Mark::Head => Some(HEAD),
                        Mark::Out(why) => Some(why),
                        _ => None,
                    };
                    // Somebody has looked at it.
                    if kind == "prose" && new.excluded.is_none() {
                        new.kind = "requirement";
                    }
                    for mark in marks {
                        // What is open uses nothing. Steps and data without a name are those of the clause.
                        let own = [clause.id.clone()];
                        let ids = match mark {
                            Mark::Steps(ids) | Mark::Data(ids) if ids.is_empty() => &own[..],
                            Mark::Steps(ids) | Mark::Data(ids) => ids,
                            _ => &[],
                        };
                        new.uses.extend(ids.iter().map(|id| format!("#{id}")));
                        if let Mark::Text(section) = mark {
                            new.uses.insert(section.replacen('#', ":", 1));
                        }
                    }
                    new.mark = Some(text.clone());
                }
                out.push(new);
            }
        }
        // A function that the text has only sentences about, such as `Set.prototype.keys`, which is another function.
        let is_function = !parts_of.iter().any(|part| part.kind == "algorithm")
            && spec.lines[clause.start].contains(" type=\"");
        if is_function {
            let waits = missing.contains_key(&clause.id).then_some("a function that sentences define");
            calls.push(BTreeSet::new());
            texts.push(String::new());
            out.push(one(clause.id.clone(), "algorithm", waits));
        }
        // An operation without steps, which the host has, and a function without any here: the clause is about it.
        for item in clauses.get(clause.id.as_str()).into_iter().flat_map(|clause| &clause.items) {
            if let Item::Algorithm(header, _) = item
                && header.kind != Kind::Sdo
                && let own = defined.entry(named(header.kind, &header.name)).or_default()
                && !own.iter().any(|unit| out[first..].iter().any(|own| own.unit == *unit))
            {
                let unit = out[first..].iter().find(|unit| unit.unit == clause.id);
                let unit = unit.with_context(|| format!("no unit defines {}", header.name))?;
                own.insert(unit.unit.clone());
            }
        }
        if let Some(why) = informative.contains(&clause.id).then_some(INFORMATIVE) {
            out[first..].iter_mut().for_each(|unit| unit.excluded = Some(why));
        }
    }
    let is_called = |sort: &Sort| matches!(sort, Sort::Operation | Sort::Directed | Sort::Method);
    for ((_, name), units) in defined.iter().filter(|((sort, _), _)| is_called(sort)) {
        terms.define_operation(name, units);
    }
    for (unit, text) in out.iter_mut().zip(&texts) {
        // What a mark names is an id of the text.
        for id in unit.uses.iter().filter(|used| used.starts_with('#')).cloned().collect::<Vec<_>>() {
            unit.uses.remove(&id);
            let of_clause = data_of.get(&id[1..]).cloned();
            let named = of_clause.or_else(|| Some(BTreeSet::from([terms.with_id(&id[1..])?.clone()])));
            let named = named.with_context(|| format!("no unit has `{id}`, which {} names", unit.unit))?;
            let others = named.into_iter().filter(|named| *named != unit.unit);
            unit.uses.extend(others.map(|named| format!("ecma262:{named}")));
        }
        let used = terms.used(text);
        unit.uses
            .extend(used.into_iter().filter(|used| *used != unit.unit).map(|used| format!("ecma262:{used}")));
    }
    uses(&book, &transcribed, &defined, &calls, &mut out)?;
    // What `gen --check` says is missing (`missing.txt`) has a unit here that waits.
    let waiting: BTreeSet<&str> = out
        .iter()
        .filter(|unit| !unit.waits.is_empty())
        .filter_map(|unit| unit.unit.split('/').next())
        .collect();
    let unseen: Vec<Unit> = missing
        .keys()
        .filter(|id| !waiting.contains(id.as_str()))
        .map(|id| one(format!("{id}/part-1"), "requirement", Some("a part of a clause that is no data yet")))
        .collect();
    out.extend(unseen);
    Ok(out)
}

fn one(unit: String, kind: &'static str, waits: Option<&str>) -> Unit {
    Unit {
        text: "ecma262".to_string(),
        unit,
        kind,
        waits: waits.into_iter().map(str::to_string).collect(),
        uses: BTreeSet::new(),
        excluded: None,
        subsystem: None,
        says: String::new(),
        mark: None,
    }
}

/// What a part is. What it says is data in the transcription when the layout has a hole in it.
fn kind_of(part: &Part, is_data: bool) -> &'static str {
    match part.kind {
        "requirement" if part.text.contains("<dfn") => "definition",
        "requirement" if is_data => "requirement",
        "requirement" if asks(&without_tags(&part.text)) || part.text.contains("Syntax Error") => {
            "requirement"
        }
        "requirement" => "prose",
        kind => kind,
    }
}

/// A new layout with the marks that the old one has at the same lines. What a line is, is told by the lines after it, too: many are
/// nothing but `<li>`.
pub fn keep_marks(old: &str, new: &str) -> String {
    let named = |lines: &[String], i: usize| {
        let own = &lines[i];
        let is_whole = own.trim_end().ends_with('>') && own.matches('<').count() < 2;
        let next = lines.get(i + 1).filter(|_| is_whole).map_or("", String::as_str);
        format!("{own}\n{next}")
    };
    let mut marks: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    let (plain, found): (Vec<String>, Vec<Option<&str>>) = old.lines().map(without_mark).unzip();
    for (i, mark) in found.iter().enumerate().rev() {
        marks.entry(named(&plain, i)).or_default().extend(mark);
    }
    let lines: Vec<String> = new.lines().map(str::to_string).collect();
    let mut out = String::new();
    for (i, line) in lines.iter().enumerate() {
        let mark = marks.get_mut(&named(&lines, i)).and_then(Vec::pop);
        match (mark, line.find('>')) {
            (Some(mark), Some(at)) => {
                out += &format!("{}{MARK}{mark}}}}}{}\n", &line[..=at], &line[at + 1..]);
            }
            _ => out += &format!("{line}\n"),
        }
    }
    out
}

/// A layout with the marks of the units that are named, instead of those that it has for them; what it takes is no longer in `wanted`.
pub fn with_marks(spec: &Spec, layout: &str, wanted: &mut BTreeMap<String, String>) -> Result<String> {
    let mut lines: Vec<String> = layout.lines().map(str::to_string).collect();
    let texts = own_lines(spec.lines.iter().cloned());
    for (clause, own) in own_lines(layout.lines().map(str::to_string)) {
        let (text, data) =
            (parts(texts.get(&clause).with_context(|| format!("no clause {clause}"))?), parts(&own));
        for (unit, _, i) in names_of(&clause, &text, &data)? {
            let Some(mark) = wanted.remove(&unit) else { continue };
            ensure!(!data[i].is_data, "{unit} is data and needs no mark");
            let line = &mut lines[data[i].first];
            *line = without_mark(line).0;
            let at = line.find('>').with_context(|| format!("{unit} starts without a tag"))? + 1;
            line.insert_str(at, &format!("{MARK}{mark}}}}}"));
        }
    }
    Ok(lines.iter().map(|line| format!("{line}\n")).collect())
}

/// The units that the parts of a clause are, by its text and its layout, in order: the name of each, its kind, and which part it is of. A
/// block of grammar has one for each of its productions. A clause without a layout has nothing that is data.
fn names_of(clause: &str, text: &[Part], data: &[Part]) -> Result<Vec<(String, &'static str, usize)>> {
    let kinds = |parts: &[Part]| parts.iter().map(|part| part.kind).collect::<Vec<_>>();
    ensure!(
        data.is_empty() || kinds(text) == kinds(data),
        "the layout of {clause} has other parts than its text"
    );
    let mut count: BTreeMap<&str, usize> = BTreeMap::new();
    let mut out = Vec::new();
    for (i, part) in text.iter().enumerate() {
        let kind = kind_of(part, data.get(i).is_some_and(|part| part.is_data));
        let several = if kind == "production" { productions(&part.text) } else { 1 };
        for _ in 0..several {
            let n = count.entry(kind).or_default();
            *n += 1;
            let name = if (kind, *n) == ("algorithm", 1) {
                clause.to_string()
            } else {
                format!("{clause}/{kind}-{n}")
            };
            out.push((name, kind, i));
        }
    }
    Ok(out)
}

/// Say of each unit which others it calls. A name that no unit defines is an error, but for the operations that the text asks of the
/// host in passing (`[host]` of the phrasebook). What our own operations call (`[operations]`), their callers call.
fn uses(
    book: &Phrasebook,
    transcribed: &[Transcribed],
    defined: &BTreeMap<Name, BTreeSet<String>>,
    calls: &[BTreeSet<Name>],
    out: &mut [Unit],
) -> Result<()> {
    let mut ours: BTreeMap<Name, BTreeSet<Name>> = BTreeMap::new();
    for item in book.operations.iter().flat_map(|clause| &clause.items) {
        if let Item::Algorithm(header, steps) = item {
            let mut terms = Vec::new();
            all_steps(steps, &mut terms);
            let mut called = BTreeSet::new();
            terms.iter().for_each(|term| names_in(term, &mut called));
            ours.insert(named(header.kind, &header.name), called);
        }
    }
    for (_, line) in &book.host {
        let header = crate::file::header(line)?;
        ours.insert(named(header.kind, &header.name), BTreeSet::new());
    }
    let families = families(transcribed);
    let mut unknown = BTreeSet::new();
    for (unit, called) in out.iter_mut().zip(calls) {
        let mut open: Vec<Name> = called.iter().cloned().collect();
        let mut seen: BTreeSet<Name> = called.clone();
        while let Some(name) = open.pop() {
            if let Some(units) = defined.get(&name) {
                let used = units.iter().filter(|used| **used != unit.unit);
                unit.uses.extend(used.map(|used| format!("ecma262:{used}")));
            } else if let Some(more) = ours.get(&name) {
                open.extend(more.iter().filter(|name| seen.insert((*name).clone())).cloned());
            } else if let Some(general) = families.iter().find_map(|(one, all)| general(&name, one, all))
                && seen.insert(general.clone())
            {
                open.push(general);
            } else {
                unknown.insert(format!("{} calls {name:?}", unit.unit));
            }
        }
    }
    let unknown: Vec<String> = unknown.into_iter().collect();
    ensure!(unknown.is_empty(), "what no unit defines:\n{}", unknown.join("\n"));
    Ok(())
}

/// The native errors and the constructors of TypedArrays, which the text describes once for all of them.
fn families(transcribed: &[Transcribed]) -> Vec<(&'static str, BTreeSet<String>)> {
    let mut errors = BTreeSet::new();
    let mut arrays = BTreeSet::new();
    for item in transcribed.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
        match item {
            Item::Object(name, facts) if facts.iter().any(|f| f.parts()[0].text() == "nativeError") => {
                errors.insert(name.clone());
            }
            Item::Table(table) if table.id == "table-the-typedarray-constructors" => {
                arrays.extend(table.rows.iter().map(|row| row.parts()[0].parts()[0].text().to_string()));
            }
            _ => {}
        }
    }
    vec![("_NativeError_", errors), ("_TypedArray_", arrays)]
}

/// `%_NativeError_.prototype%` for `%TypeError.prototype%`.
fn general(name: &Name, one: &str, all: &BTreeSet<String>) -> Option<Name> {
    let (first, rest) = name.1.split_once('.').map_or((name.1.as_str(), ""), |(first, rest)| (first, rest));
    (name.0 == Sort::Intrinsic && all.contains(first))
        .then(|| (Sort::Intrinsic, if rest.is_empty() { one.to_string() } else { format!("{one}.{rest}") }))
}

/// What an algorithm is called by.
fn named(kind: Kind, name: &str) -> Name {
    match kind {
        Kind::Sdo => (Sort::Directed, name.to_string()),
        Kind::Method => (Sort::Method, name.to_string()),
        Kind::Internal => (Sort::Internal, name.trim_matches(['[', ']']).to_string()),
        Kind::Function => (Sort::Intrinsic, name.replace('%', "")),
        _ => (Sort::Operation, name.to_string()),
    }
}

/// What a hole that defines something defines.
fn names(clause: &Clause, hole: &Held) -> Result<Vec<Name>> {
    let intrinsic =
        |term: &Term| term.is("intrinsic").then(|| (Sort::Intrinsic, term.parts()[0].text().to_string()));
    Ok(match &clause.items[hole.item] {
        // Its steps for each type are in the cells of a table.
        Item::Algorithm(_, steps) if hole.is_case => {
            let table = steps.iter().find(|line| line.step.is("bytype")).map(|line| &line.step.parts()[1]);
            table.map(|table| (Sort::Table, table.parts()[0].text().to_string())).into_iter().collect()
        }
        Item::Algorithm(header, _) => vec![named(header.kind, &header.name)],
        Item::Rule(..) => {
            let mut before = clause.items[..hole.item].iter().rev();
            let operation = before.find_map(|item| match item {
                Item::Rules(name, _) => Some(name),
                Item::Algorithm(header, _) if header.kind == Kind::Sdo => Some(&header.name),
                _ => None,
            });
            vec![(Sort::Directed, operation.context("a rule of no operation")?.clone())]
        }
        Item::Table(table) => {
            let rows = table.rows.iter().filter_map(|row| intrinsic(&row.parts()[0]));
            [(Sort::Table, table.id.clone())].into_iter().chain(rows).collect()
        }
        Item::Object(name, _) | Item::Property(name, ..) => vec![(Sort::Intrinsic, name.replace('%', ""))],
        Item::Constants(_) => {
            let constants = hole.terms.iter().flat_map(|fact| fact.parts()[1].parts().first());
            constants.map(|c| (Sort::Constant, c.parts()[0].text().to_string())).collect()
        }
        _ => vec![],
    })
}

/// The nonterminals that a production has in its alternatives.
fn symbols(production: &crate::grammar::Production, out: &mut BTreeSet<Name>) {
    use crate::grammar::{Lookahead, Symbol};
    fn one(symbol: &Symbol, out: &mut BTreeSet<Name>) {
        match symbol {
            Symbol::Nonterminal(name, _) | Symbol::Lookahead(_, Lookahead::Nonterminal(name)) => {
                out.insert((Sort::Production, name.clone()));
            }
            Symbol::Optional(inner) => one(inner, out),
            Symbol::ButNot(inner, not, _) => {
                one(inner, out);
                not.iter().for_each(|symbol| one(symbol, out));
            }
            Symbol::Lookahead(_, Lookahead::Sequence(symbols)) => symbols.iter().for_each(|s| one(s, out)),
            Symbol::Lookahead(_, Lookahead::Set(all)) => all.iter().flatten().for_each(|s| one(s, out)),
            _ => {}
        }
    }
    production.each().iter().flat_map(|alternative| &alternative.symbols).for_each(|s| one(s, out));
}

/// The nonterminal of an alternative: `ArrowFunction[In] : …`.
fn left_side(alternative: &str) -> String {
    alternative.split([' ', '[']).next().unwrap_or_default().to_string()
}

/// What a term calls or refers to.
fn names_in(term: &Term, out: &mut BTreeSet<Name>) {
    let parts = term.parts();
    let text = |i: usize| parts.get(i).map_or("", Term::text).to_string();
    let first = |i: usize| parts.get(i).and_then(|part| part.parts().first()).map(|part| part.parts());
    let mut add = |sort: Sort, name: String| {
        out.insert((sort, name));
    };
    if let Term::Node(head, _) = term {
        match *head {
            "call" | "expand" => add(Sort::Operation, text(0)),
            // `arguments exotic object.[[Get]]`
            "algorithm" => match text(0).split_once(".[[") {
                Some((_, method)) => add(Sort::Internal, method.trim_matches(']').to_string()),
                None => add(Sort::Operation, text(0)),
            },
            "sdo" => add(Sort::Directed, text(0)),
            "method" => add(Sort::Method, text(1)),
            "internal" | "hasmethod" => add(Sort::Internal, text(1)),
            "constant" => add(Sort::Constant, text(0)),
            "intrinsic" => add(Sort::Intrinsic, text(0)),
            "symbol" | "child" | "thisnode" | "tnode" => add(Sort::Production, left_side(&text(0))),
            "mustcover" => add(Sort::Production, left_side(&text(1))),
            "alternative" | "rulesof" => add(Sort::Production, left_side(&text(0))),
            "derives" => {
                let all = parts.get(1).map(Term::parts).unwrap_or_default();
                all.iter().for_each(|alternative| add(Sort::Production, left_side(alternative.text())));
            }
            "prim" if matches!(text(0).as_str(), "tableValue" | "isInTable") => {
                if let Some([Term::Word(id)]) = first(1) {
                    add(Sort::Table, id.clone());
                }
            }
            "bytype" => {
                if let Some(Term::Word(id)) = parts.get(1).and_then(|table| table.parts().first()) {
                    add(Sort::Table, id.clone());
                }
            }
            _ => {}
        }
    }
    parts.iter().for_each(|part| names_in(part, out));
}

/// The clauses that the text itself calls informative: the annexes that are not marked as normative, and the sections that say so in
/// their first sentence, each with what is in it.
pub fn informative(spec: &Spec) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut open: Vec<bool> = Vec::new();
    for clause in spec.all() {
        let tag = spec.lines[clause.start].trim();
        let depth = clause.number.split('.').count();
        open.truncate(depth - 1);
        let is_inside = open.last().is_some_and(|is_informative| *is_informative);
        let is_annex = depth == 1 && tag.starts_with("<emu-annex") && !spec::has_flag(tag, "normative");
        let says = spec.lines[clause.start + 1..clause.end]
            .iter()
            .map(|line| line.trim())
            .skip_while(|line| !line.contains("</h1>") && *line != ")")
            .find(|line| line.starts_with("<p") || line.starts_with("<em>"))
            .is_some_and(|line| {
                ["This section is non-normative.", "This non-normative section "]
                    .iter()
                    .any(|says| line.contains(says))
            });
        open.push(is_inside || is_annex || says);
        if is_inside || is_annex || says {
            out.insert(clause.id.clone());
        }
    }
    out
}

/// The lines of each clause that are in no clause inside it.
fn own_lines(lines: impl Iterator<Item = String>) -> BTreeMap<String, Own> {
    let mut out: BTreeMap<String, Own> = BTreeMap::new();
    let mut open: Vec<String> = Vec::new();
    for (place, line) in lines.enumerate() {
        let tag = line.trim_start();
        if tag.starts_with("<emu-clause") || tag.starts_with("<emu-annex") {
            open.push(crate::spec::attribute(tag, "id").unwrap_or_default().to_string());
            continue;
        }
        if matches!(tag, "</emu-clause>" | "</emu-annex>") {
            open.pop();
            continue;
        }
        if let Some(id) = open.last() {
            out.entry(id.clone()).or_default().push((place, line));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: the units of a clause are its algorithms, productions, tables, and the paragraphs that ask for something, without
    /// notes; one that is data in the layout is another one than one that is there as it was.
    #[test]
    fn coverage_counts_units_of_a_clause() {
        let lines = |text: &str| text.lines().map(str::to_string).enumerate().collect::<Vec<_>>();
        let found = parts(&lines(
            "<p>It must be so.</p>\n<p>It is so, for example here.</p>\n<emu-note>\n<p>It must not.</p>\n</emu-note>\n<emu-alg>\n1. Return.\n</emu-alg>\n\
             <emu-grammar type=\"definition\">\nA[Yield, Await] :\n`a`\nB ::\n`b`\n</emu-grammar>\n<emu-alg example>\n1. No.\n</emu-alg>\n<emu-alg>\n{{7}}\n</emu-alg>",
        ));
        let shown: Vec<(&str, &[usize])> = found.iter().map(|part| (part.kind, &part.holes[..])).collect();
        assert_eq!(
            shown,
            [
                ("requirement", &[][..]),
                ("requirement", &[]),
                ("algorithm", &[]),
                ("production", &[]),
                ("algorithm", &[7])
            ]
        );
        assert_eq!(productions(&found[3].text), 2);
        assert!(asks(&found[0].text) && !asks(&found[1].text));
    }

    /// spec 010 FR12: a new draft of a clause has the marks of the old one, each on its own line, and none on a line that is new.
    #[test]
    fn marks_stay_when_a_clause_is_drafted_again() {
        let old = "<p>{{= reader}}One.</p>\n<p>Two.</p>\n<li>{{= steps}}Same.</li>\n<li>{{= head}}Same.</li>\n<p>{{= data}}Gone.</p>\n";
        let new = "<p>One.</p>\n<p>New.</p>\n<p>Two.</p>\n<li>Same.</li>\n<li>Same.</li>\n<li>Same.</li>\n";
        let kept = "<p>{{= reader}}One.</p>\n<p>New.</p>\n<p>Two.</p>\n<li>{{= steps}}Same.</li>\n<li>{{= head}}Same.</li>\n<li>Same.</li>\n";
        assert_eq!(keep_marks(old, new), kept);
        // A tag that has its line for itself is told by what comes after it.
        let old = "<li>\n  One.\n</li>\n<li>{{= steps}}\n  Two.\n</li>\n";
        assert_eq!(keep_marks(old, &old.replace("{{= steps}}", "")), old);
        assert_eq!(keep_marks(old, "<li>\n  {{data}}\n</li>\n"), "<li>\n  {{data}}\n</li>\n");
    }

    /// spec 004 FR25: a description without words is no unit, and one with words is.
    #[test]
    fn a_label_without_words_is_no_unit() {
        let own = |text: &str| parts(&text.lines().map(str::to_string).enumerate().collect());
        let kinds =
            |text: &str| own(text).iter().map(|part| part.text.trim().to_string()).collect::<Vec<_>>();
        assert_eq!(kinds("<dt>description</dt>\n<dd></dd>"), ["<dt>description</dt>"]);
        assert_eq!(kinds("<dd>It adds.</dd>\n<p></p>\n<li>\n</li>"), ["<dd>It adds.</dd>"]);
        // Data can have a hole for its words.
        assert_eq!(kinds("<dd>{{0}}</dd>"), ["<dd>{{0}}</dd>"]);
    }

    /// spec 010 FR12: a sentence that is said to introduce something has it under it, and steps that are data when it says so.
    #[test]
    fn what_a_sentence_introduces_is_there() {
        let own = |text: &str| parts(&text.lines().map(str::to_string).enumerate().collect());
        let says = |text: &str, layout: &str, has_more: bool| {
            introduces(&own(text), 0, &own(layout), has_more).is_ok()
        };
        let steps = "<p>It performs the following steps when called:</p>\n<emu-alg>\n1. Return.\n</emu-alg>";
        assert!(says(steps, &steps.replace("1. Return.", "{{0}}"), false));
        assert!(!says(steps, steps, true));
        assert!(!says("<p>It performs the following steps when called:</p>\n<p>None.</p>", "", true));
        assert!(says("<li>has the following properties:</li>", "", true));
        assert!(says("<p>It has:</p>\n<li>One.</li>", "", false));
        assert!(!says("<li>has the following properties:</li>", "", false));
    }

    /// spec 010 FR12: steps and data that a mark names have to be there, those of its own clause as well.
    #[test]
    fn steps_and_data_of_a_mark_are_there() {
        let spec = Spec::parse(
            "<emu-clause id=\"sec-a\">\n<h1>A</h1>\n<emu-table id=\"table-a\">\n</emu-table>\n</emu-clause>\n\
             <emu-clause id=\"sec-b\">\n<h1>B</h1>\n</emu-clause>\n",
        );
        let spec = spec.expect("it has clauses");
        let read = crate::file::parse("clause sec-a\n\n  fields A Record\n    [[B]]: String\n");
        let read = read.expect("it is notation");
        let clauses: BTreeMap<&str, &Clause> =
            read.iter().map(|clause| (clause.id.as_str(), clause)).collect();
        let is_there = |text: &str, own: usize| {
            let marks = marks(text).expect("it is a mark");
            marks.iter().all(|mark| super::is_there(mark, &spec.clauses[own], &clauses, &spec).is_ok())
        };
        assert!(is_there("data", 0) && is_there("data table-a", 1) && is_there("data sec-a", 1));
        assert!(!is_there("steps", 0) && !is_there("data", 1) && !is_there("data sec-b", 0));
        assert!(!is_there("steps sec-a", 1));
    }

    /// spec 010 FR12: a sentence of the phrasebook is a whole sentence of the text, with a reference for `{x}` and any words for `…`.
    #[test]
    fn sentences_of_the_phrasebook_are_whole() {
        let says = |text: &str, pattern: &str| is_sentence(text, pattern);
        assert!(says("It has them.", "It has them."));
        assert!(!says("It has them. It must.", "It has them."));
        assert!(says("See <emu-xref href=\"#a\"></emu-xref>.", "See {x}."));
        assert!(says("The `a b` prototype object:", "The … prototype object:"));
        assert!(!says("The <dfn>a</dfn> prototype object:", "The … prototype object:"));
        assert_eq!(words("<li>\n<p>It has them.</p>\n</li>"), "It has them.");
        assert_eq!(words("<li>It has: <ul>"), "It has:");
    }

    /// spec 004 FR25: a unit uses every operation, method, table, constant, intrinsic and production that its steps name, wherever they
    /// stand in them.
    #[test]
    fn coverage_says_what_steps_call() {
        let text = "clause sec-a\n\n  operation A(x: language value): anything\n\
                    \x20   let y = ? B(C(x), @msPerDay)\n\
                    \x20   if x.[[Get]](%Array.prototype%) is y then return Evaluation of |Statement|\n\
                    \x20   for each z in all a in y satisfying (IsStrict(a) is true)\n\
                    \x20     perform z.HasBinding(#tableValue(~table-x~, y))\n\
                    \x20   return algorithm \"D\"\n";
        let clauses = crate::file::parse(text).expect("it is notation");
        let Item::Algorithm(_, steps) = &clauses[0].items[0] else { panic!("an operation") };
        let (mut terms, mut found) = (vec![], BTreeSet::new());
        all_steps(steps, &mut terms);
        terms.iter().for_each(|term| names_in(term, &mut found));
        let expected = [
            (Sort::Operation, "B"),
            (Sort::Operation, "C"),
            (Sort::Operation, "D"),
            (Sort::Operation, "IsStrict"),
            (Sort::Directed, "Evaluation"),
            (Sort::Method, "HasBinding"),
            (Sort::Internal, "Get"),
            (Sort::Table, "table-x"),
            (Sort::Constant, "msPerDay"),
            (Sort::Intrinsic, "Array.prototype"),
            (Sort::Production, "Statement"),
        ];
        assert_eq!(found, expected.map(|(sort, name)| (sort, name.to_string())).into());
    }

    /// spec 004 FR25: a production uses the nonterminals of its alternatives, also those that it only looks ahead for or excludes.
    #[test]
    fn coverage_says_what_productions_use() {
        let lines = ["A[Yield] :", "  `a` B[?Yield]? [lookahead != C]", "  D but not one of E or F"];
        let [production] = &crate::grammar::productions(&lines).expect("a grammar")[..] else {
            panic!("one production")
        };
        let mut found = BTreeSet::new();
        symbols(production, &mut found);
        let names: Vec<&str> = found.iter().map(|(_, name)| name.as_str()).collect();
        assert_eq!(names, ["B", "C", "D", "E", "F"]);
    }

    /// spec 004 FR25: a clause is not to be done when the text calls it informative, with everything in it; an annex is, unless it is
    /// marked as normative.
    #[test]
    fn coverage_leaves_out_what_the_text_calls_informative() {
        let spec = Spec::parse(
            "<emu-clause id=\"one\">\n<h1>One</h1>\n<p>It must be so.</p>\n<emu-clause id=\"two\">\n<h1>Two</h1>\n\
             <em>This section is non-normative.</em>\n<emu-clause id=\"three\">\n<h1>Three</h1>\n</emu-clause>\n</emu-clause>\n\
             <emu-clause id=\"four\">\n<h1>Four</h1>\n</emu-clause>\n</emu-clause>\n\
             <emu-annex id=\"five\">\n<h1>Five</h1>\n<emu-annex id=\"six\">\n<h1>Six</h1>\n</emu-annex>\n</emu-annex>\n\
             <emu-annex id=\"seven\" normative>\n<h1>Seven</h1>\n<emu-annex id=\"eight\">\n<h1>Eight</h1>\n</emu-annex>\n</emu-annex>",
        )
        .expect("a text");
        assert_eq!(informative(&spec), ["two", "three", "five", "six"].map(str::to_string).into());
    }
}
