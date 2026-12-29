//! The units of ECMA-262 (spec 004 FR25): the algorithms, productions, tables, definitions and requirements of each clause, what each
//! waits for, and what it calls.
//!
//! What the transcription has is a hole in the layout, and `gen --check` compares it with the text byte for byte. So a part of a clause
//! is data when the layout has a hole there, and what stands in the hole says what the part calls. What its words mean is in the text's
//! definitions: a part uses those of the terms that it has, too.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, ensure};

use crate::edition::{Edition, Transcribed};
use crate::file::{Clause, Item, Kind};
use crate::layout::{Filler, Held, all_steps};
use crate::phrase::Phrasebook;
use crate::spec::{self, Spec};
use crate::term::Term;
use notation::library::in_parallel;

use crate::coverage::{PROSE, SENTENCE, Unit, asks};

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

/// A part of a clause: what it is, its lines, and the numbers of the holes that the layout has in it.
struct Part {
    kind: &'static str,
    text: String,
    holes: Vec<usize>,
}

/// The parts of a clause's own lines, in order, without notes and examples.
fn parts(lines: &[String]) -> Vec<Part> {
    let mut out: Vec<Part> = Vec::new();
    let mut note = false;
    // The part that is open, and the tag that ends it.
    let mut open: Option<(Part, &'static str)> = None;
    for line in lines {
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
            let started = [
                ("<emu-alg", "algorithm", "</emu-alg>"),
                ("<emu-grammar type=\"definition\"", "production", "</emu-grammar>"),
                ("<emu-table", "table", "</emu-table>"),
                ("<p>", "requirement", "</p>"),
                ("<li>", "requirement", "</li>"),
                ("<dt", "requirement", "</dt>"),
                ("<dd>", "requirement", "</dd>"),
                ("<emu-eqn", "definition", "</emu-eqn>"),
            ];
            let Some((_, kind, end)) =
                started.iter().find(|(start, ..)| tag.starts_with(start)).filter(|_| !is_example)
            else {
                continue;
            };
            open = Some((Part { kind, text: String::new(), holes: vec![] }, end));
        }
        let Some((part, end)) = &mut open else { continue };
        part.holes.extend(number_of_hole(tag));
        part.text.push_str(tag);
        part.text.push('\n');
        if tag.contains(*end) || *end == "</li>" && tag.starts_with("<ul") {
            out.extend(open.take().map(|(part, _)| part));
        }
    }
    out
}

/// The lines of the layouts with a number in the place of what each hole is, in the order of what stands in them.
fn numbered(transcribed: &[Transcribed]) -> Vec<String> {
    let mut n = 0;
    let mut out = Vec::new();
    for line in transcribed.iter().flat_map(|part| part.layout.lines()) {
        match line.split_once("{{").and_then(|(before, rest)| Some((before, rest.split_once("}}")?))) {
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

/// The units of an edition.
pub fn units(edition: &Edition) -> Result<Vec<Unit>> {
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
    let mut out = Vec::new();
    // What every unit calls, and which units define what.
    let mut calls: Vec<BTreeSet<Name>> = Vec::new();
    let mut defined: BTreeMap<Name, BTreeSet<String>> = BTreeMap::new();
    // The text of each unit, for the terms in it, and which units define those.
    let mut texts: Vec<String> = Vec::new();
    let mut terms = Terms::default();
    for clause in spec.all() {
        let text = own.get(&clause.id).map(|lines| parts(lines)).unwrap_or_default();
        // A clause without a layout has nothing that is data.
        let data = layout.get(&clause.id).map(|lines| parts(lines)).unwrap_or_default();
        let kinds = |parts: &[Part]| parts.iter().map(|part| part.kind).collect::<Vec<_>>();
        ensure!(
            data.is_empty() || kinds(&text) == kinds(&data),
            "the layout of {} has other parts than its text",
            clause.id
        );
        let mut count: BTreeMap<&str, usize> = BTreeMap::new();
        let first = out.len();
        for (i, part) in text.iter().enumerate() {
            let holes: Vec<&Held> =
                data.get(i).into_iter().flat_map(|part| &part.holes).map(|&n| &held[n]).collect();
            let kind = match part.kind {
                "requirement" if part.text.contains("<dfn") => "definition",
                // What it says is data in the transcription.
                "requirement" if !holes.is_empty() => "requirement",
                "requirement" if asks(&without_tags(&part.text)) || part.text.contains("Syntax Error") => {
                    "requirement"
                }
                "requirement" => "prose",
                kind => kind,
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
            let several = if kind == "production" { productions(&part.text) } else { 1 };
            ensure!(
                grammar.is_empty() || grammar.len() == several,
                "{} productions of {} are counted as {several}",
                grammar.len(),
                clause.id
            );
            for j in 0..several {
                let n = count.entry(kind).or_default();
                *n += 1;
                let unit = match (kind, *n) {
                    ("algorithm", 1) => clause.id.clone(),
                    (kind, n) => format!("{}/{kind}-{n}", clause.id),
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
                out.push(one(unit, kind, waits));
            }
        }
        // A function that the text has only sentences about, such as `Set.prototype.keys`, which is another function.
        let is_function = !text.iter().any(|part| part.kind == "algorithm")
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
    terms.define_operations(&defined);
    for (unit, text) in out.iter_mut().zip(&texts) {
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
    }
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

/// The words that mean a definition of the text: the terms that it defines with `<dfn>`, in all their forms, the names of its operations
/// in front of their arguments, and what has an id.
#[derive(Default)]
struct Terms {
    /// The units that define a term, by the term. A small letter at its start can also be a capital one.
    words: BTreeMap<String, BTreeSet<String>>,
    /// The terms that start with a word, the longest first.
    by_start: BTreeMap<String, Vec<String>>,
    /// The operations, which stand in front of `(`.
    operations: BTreeMap<String, BTreeSet<String>>,
    /// The unit that has an id: `table-tobigint`, `step-arraysetlength-newlen`.
    ids: BTreeMap<String, String>,
}

/// What stands in the place of something in a text that is no prose. No term has it.
const GAP: char = '\u{1}';

impl Terms {
    /// The terms and ids that a unit defines.
    fn define(&mut self, text: &str, unit: &str) {
        for (at, _) in text.match_indices("<dfn") {
            let Some((tag, rest)) = text[at..].split_once('>') else { continue };
            let Some((term, _)) = rest.split_once("</dfn>") else { continue };
            let forms = spec::attribute(tag, "variants").into_iter().flat_map(|forms| forms.split(','));
            for form in forms.map(str::to_string).chain([without_tags(term)]) {
                let form = form.trim().to_string();
                let start = first_word(&form).to_lowercase();
                self.words.entry(form.clone()).or_default().insert(unit.to_string());
                let of_start = self.by_start.entry(start).or_default();
                if !of_start.contains(&form) {
                    of_start.push(form);
                    of_start.sort_by_key(|form| std::cmp::Reverse(form.len()));
                }
            }
        }
        for (at, _) in text.match_indices(" id=\"").chain(text.match_indices("[id=\"")) {
            if let Some((id, _)) = text[at + 5..].split_once('"') {
                self.ids.entry(id.to_string()).or_insert_with(|| unit.to_string());
            }
        }
        // A clause is its algorithm.
        self.ids.entry(unit.to_string()).or_insert_with(|| unit.to_string());
    }

    fn define_operations(&mut self, defined: &BTreeMap<Name, BTreeSet<String>>) {
        let is_called = |sort: Sort| matches!(sort, Sort::Operation | Sort::Directed | Sort::Method);
        for ((sort, name), units) in defined.iter().filter(|((sort, _), _)| is_called(*sort)) {
            debug_assert!(is_called(*sort));
            self.operations.entry(name.clone()).or_default().extend(units.iter().cloned());
        }
    }

    /// The units whose definitions the words of a text mean, and those that it refers to.
    fn used(&self, text: &str) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for (at, _) in text.match_indices("href=\"#") {
            let id = text[at + 7..].split_once('"').map_or("", |(id, _)| id);
            out.extend(self.ids.get(id).cloned());
        }
        let prose = prose(text);
        let mut before = ' ';
        let mut rest = prose.as_str();
        while let Some(first) = rest.chars().next() {
            let mut len = first.len_utf8();
            if !before.is_alphanumeric() && (first.is_alphanumeric() || first == '[') {
                let word = first_word(rest);
                let forms = self.by_start.get(&word.to_lowercase()).into_iter().flatten();
                let found = forms.into_iter().find(|form| is_at_start(rest, form));
                if let Some(form) = found {
                    out.extend(self.words[form].iter().cloned());
                    len = form.len();
                } else {
                    let is_call = rest[word.len()..].starts_with('(');
                    out.extend(self.operations.get(word).filter(|_| is_call).into_iter().flatten().cloned());
                    // A field is no term, whatever it is called.
                    len = word.len().max(1);
                }
            }
            before = rest[..len].chars().last().unwrap_or(' ');
            rest = &rest[len..];
        }
        out
    }
}

/// The first word of a text, `Number::add` as one, or its first field.
fn first_word(text: &str) -> &str {
    if let Some(end) = text.strip_prefix("[[").and_then(|rest| rest.find("]]")) {
        return &text[..end + 4];
    }
    let word = |text: &str| text.find(|c: char| !c.is_alphanumeric()).unwrap_or(text.len());
    let first = word(text);
    match text[first..].strip_prefix("::") {
        Some(rest) if word(rest) > 0 => &text[..first + 2 + word(rest)],
        _ => &text[..first],
    }
}

/// Whether a text starts with a term, as a whole word.
fn is_at_start(text: &str, term: &str) -> bool {
    let (Some(first), Some(other)) = (term.chars().next(), text.chars().next()) else { return false };
    let is_same = first == other || first.is_lowercase() && other.to_lowercase().eq([first]);
    is_same
        && text[other.len_utf8()..]
            .strip_prefix(&term[first.len_utf8()..])
            .is_some_and(|rest| !rest.starts_with(char::is_alphanumeric))
}

/// The prose of a part: without notes, tags and what the text says is no reference, and with a gap for each value and each name in marks.
fn prose(text: &str) -> String {
    let is_note = |line: &str| {
        let step = line.strip_prefix("1. ").unwrap_or(line);
        let step =
            step.strip_prefix("[id=\"").and_then(|rest| rest.split_once("] ")).map_or(step, |(_, step)| step);
        step.starts_with("NOTE: ")
    };
    let lines: Vec<&str> = text.lines().filter(|line| !is_note(line)).collect();
    let text = lines.join(" ");
    let mut out = String::new();
    let mut rest = text.as_str();
    while let Some(first) = rest.chars().next() {
        // How long the name or the value in marks is, when one starts here.
        let marked = |open: &str, close: &str| {
            let inner = rest.strip_prefix(open)?;
            let end = inner.find(close)?;
            let is_name = close == "`" || close == "\"*" || !inner[..end].contains(' ');
            (end > 0 && is_name).then_some(open.len() + end + close.len())
        };
        let element = |name: &str| {
            let inner = rest.strip_prefix('<')?.strip_prefix(name)?;
            let close = format!("</{name}>");
            Some(rest.len() - inner.len() + inner.find(&close)? + close.len())
        };
        let len = match first {
            '<' => element("emu-not-ref").or_else(|| element("emu-grammar")),
            '`' => marked("`", "`"),
            '*' => marked("*\"", "\"*").or_else(|| marked("*", "*")),
            '_' => marked("_", "_"),
            '|' => marked("|", "|"),
            '~' => marked("~", "~"),
            '%' => marked("%", "%"),
            _ => None,
        };
        let len = match (len, first) {
            (Some(len), _) => {
                out.push(GAP);
                len
            }
            (None, '<') if rest[1..].starts_with(|c: char| c.is_ascii_alphabetic() || c == '/') => {
                rest.find('>').map_or(1, |end| end + 1)
            }
            _ => {
                out.push(first);
                first.len_utf8()
            }
        };
        rest = &rest[len..];
    }
    // `a  b` over the end of a line.
    out.split(' ').filter(|word| !word.is_empty()).collect::<Vec<_>>().join(" ")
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
fn informative(spec: &Spec) -> BTreeSet<String> {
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

/// A text without its tags.
fn without_tags(text: &str) -> String {
    let mut out = String::new();
    let mut inside = false;
    for c in text.chars() {
        match c {
            '<' => inside = true,
            '>' => inside = false,
            _ if !inside => out.push(c),
            _ => {}
        }
    }
    out
}

/// The lines of each clause that are in no clause inside it.
fn own_lines(lines: impl Iterator<Item = String>) -> BTreeMap<String, Vec<String>> {
    let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut open: Vec<String> = Vec::new();
    for line in lines {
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
            out.entry(id.clone()).or_default().push(line);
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
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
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

    /// spec 004 FR25: a unit uses the definition of every term that it has, in any of its forms, the longest one that stands there, and
    /// every operation that is called in its words; not what stands in a value, a field or a note.
    #[test]
    fn coverage_says_which_terms_are_used() {
        let mut terms = Terms::default();
        let define = [
            ("<p>A <dfn variants=\"Lists\">List</dfn> is one.</p>", "list"),
            ("<p>A <dfn>List of Strings</dfn> is one.</p>", "strings"),
            ("<p>The <dfn variants=\"is an Object,is not an Object\">Object type</dfn>.</p>", "object"),
            ("<p><dfn>execution context</dfn></p>", "context"),
            ("<p><dfn>running execution context</dfn></p>", "running"),
            ("<p><dfn>Assert</dfn></p>", "assert"),
            ("<emu-table id=\"table-x\">", "table"),
        ];
        define.iter().for_each(|(text, unit)| terms.define(text, unit));
        terms.define_operations(
            &[((Sort::Operation, "Call".to_string()), ["call".to_string()].into())].into(),
        );
        let used = |text: &str| terms.used(text).into_iter().collect::<Vec<_>>().join(" ");
        assert_eq!(used("1. Let _x_ be a List of Strings.\n1. Return two Lists."), "list strings");
        assert_eq!(
            used("1. If _x_ is not an Object, use _y_.[[List]], ~List~, *\"a List\"* or |List|."),
            "object"
        );
        assert_eq!(used("1. Set the running\n  execution context to the ListOfThem."), "running");
        assert_eq!(
            used("1. Assert: Execution contexts are the execution context of *true* and *false*."),
            "assert context"
        );
        assert_eq!(
            used(
                "1. [id=\"step-x\"] NOTE: A List.\n1. Do as Call(_f_) does, see <emu-xref href=\"#table-x\"></emu-xref>."
            ),
            "call table"
        );
        assert_eq!(
            used(
                "1. Add the MV of <emu-grammar>List :: a</emu-grammar> × 10 to the <emu-not-ref>List</emu-not-ref>."
            ),
            ""
        );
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
