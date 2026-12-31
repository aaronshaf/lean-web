//! Layouts: the text of the clauses around what is transcribed.
//!
//! A layout is the clauses' own text from `spec.html`, with a hole where a transcribed piece goes:
//! `{{header}}`, `{{for}}`, `{{skip}}`, `{{steps}}`, `{{prose}}`, `{{grammar}}`, `{{rules}}`, `{{rule}}`,
//! `{{error}}`. Beside it, the words file says where a line is not worded in the usual way: one line
//! per case, with the clause, the number of the item in the clause, the place in the item, and the
//! labels of the wordings used.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};
use notation::grammar::{self, Production};

use crate::file::{Clause, Header, Item, Kind, Members, is_accessor};
use crate::phrase::{Choices, Phrasebook};
use crate::spec::attribute;
use crate::term::{Line, Term, UNTRANSCRIBED, untranscribed};

/// What is said about the wording of one line.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Wording {
    /// The labels of the phrases that are not the usual ones.
    pub choices: Choices,
    /// The attributes of a step other than its id: `declared="mark"`.
    pub attributes: Option<String>,
    /// What the line says after the step and before its end, for the reader only: ` (see §9.1).`.
    pub aside: Option<String>,
    /// How the table under a step is written: `tbody` when its rows are in one.
    pub style: Option<String>,
}

/// The sentence of a line, ended with a period, and what follows it for the reader only: a text that
/// is one of the phrasebook's `[asides]` as a whole. Anything else has to be read.
pub fn split_aside(text: &str, asides: &[String]) -> (String, Option<String>) {
    let found = text.char_indices().skip(1).find(|(at, _)| asides.iter().any(|a| is_aside(&text[*at..], a)));
    match found {
        Some((at, _)) if !text.starts_with("NOTE: ") => {
            (format!("{}.", &text[..at]), Some(text[at..].to_string()))
        }
        _ => (text.to_string(), None),
    }
}

/// Whether a text is what the pattern of an aside says: `{x}` is a reference to a clause, `*` a text
/// without a tag.
fn is_aside(text: &str, pattern: &str) -> bool {
    if let Some(rest) = pattern.strip_prefix("{x}") {
        let reference = text.strip_prefix("<emu-xref href=\"#").and_then(|t| t.split_once("\"></emu-xref>"));
        return reference.is_some_and(|(id, after)| !id.contains('"') && is_aside(after, rest));
    }
    if let Some(rest) = pattern.strip_prefix('*') {
        let end = text.find('<').unwrap_or(text.len());
        return text
            .char_indices()
            .map(|(i, _)| i)
            .chain([text.len()])
            .any(|i| i <= end && is_aside(&text[i..], rest));
    }
    match (pattern.chars().next(), text.chars().next()) {
        (None, None) => true,
        (Some(p), Some(t)) if p == t => is_aside(&text[t.len_utf8()..], &pattern[p.len_utf8()..]),
        _ => false,
    }
}

/// The place of a line: the clause, the number of its item from 1, and the place in the item.
pub type Place = (String, usize, String);

/// The wordings of a file's lines.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Words(pub BTreeMap<Place, Wording>);

impl Words {
    /// Read a words file.
    pub fn parse(text: &str) -> Result<Words> {
        let mut words = BTreeMap::new();
        for (i, line) in text.lines().enumerate() {
            let at = || format!("words line {}: `{line}`", i + 1);
            let (line, aside) = match line.split_once(" ~") {
                Some((line, aside)) => (line, Some(aside.to_string())),
                None => (line, None),
            };
            let (line, attributes) = match line.split_once(" @") {
                Some((line, attributes)) => (line, Some(attributes.to_string())),
                None => (line, None),
            };
            let (line, style) = match line.split_once(" %") {
                Some((line, style)) => (line, Some(style.to_string())),
                None => (line, None),
            };

            let mut parts = line.split(' ');
            let mut next = || parts.next().filter(|p| !p.is_empty()).with_context(at);
            let place = (next()?.to_string(), next()?.parse().with_context(at)?, next()?.to_string());
            let mut choices = Vec::new();
            for part in parts {
                let (number, label) = part.split_once('=').with_context(at)?;
                choices.push((number.parse().with_context(at)?, label.to_string()));
            }
            let wording = Wording { choices, attributes, aside, style };
            ensure!(words.insert(place, wording).is_none(), "twice: {}", at());
        }
        Ok(Words(words))
    }

    /// Write a words file.
    pub fn show(&self) -> String {
        let mut out = String::new();
        for ((clause, item, place), wording) in &self.0 {
            out += &format!("{clause} {item} {place}");
            for (number, label) in &wording.choices {
                out += &format!(" {number}={label}");
            }
            if let Some(style) = &wording.style {
                out += &format!(" %{style}");
            }
            if let Some(attributes) = &wording.attributes {
                out += &format!(" @{attributes}");
            }
            if let Some(aside) = &wording.aside {
                out += &format!(" ~{aside}");
            }
            out.push('\n');
        }
        out
    }
}

/// The parts of an item that a layout must show, each once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shown {
    Header,
    For,
    Param,
    Skip,
    Use,
    Steps,
    Grammar,
    Rules,
    Rule,
    Error(usize),
    Fact(usize),
    Property,
    Table,
    /// The row and the column of a cell.
    Cell(usize, usize),
}

/// The number of the first cell of a member that is there for lookups, behind its name, what it is for, its type and its default value.
const OTHERS: usize = 4;

fn to_show(item: &Item) -> Vec<Shown> {
    match item {
        Item::Grammar(_) => vec![Shown::Grammar],
        Item::Extension(facts, _) => (0..facts.len()).map(Shown::Fact).chain([Shown::Grammar]).collect(),
        Item::Rules(_, facts) => {
            [Shown::Rules].into_iter().chain((0..facts.len()).map(Shown::Fact)).collect()
        }
        Item::Defaults(facts) | Item::Constants(facts) | Item::Object(_, facts) => {
            (0..facts.len()).map(Shown::Fact).collect()
        }
        Item::Property(_, facts, steps) => {
            let steps = (!steps.is_empty()).then_some(Shown::Steps);
            [Shown::Property].into_iter().chain((0..facts.len()).map(Shown::Fact)).chain(steps).collect()
        }
        Item::Table(table) => {
            let cells = table.rows.iter().enumerate();
            let cells = cells.flat_map(|(i, row)| (0..row.parts().len()).map(move |j| Shown::Cell(i, j)));
            [Shown::Table].into_iter().chain(cells).collect()
        }
        Item::Members(members) => {
            let has_only = members.all.iter().any(|member| !member.parts()[2].parts().is_empty());
            let columns: &[usize] = match (members.kind, has_only) {
                ("components", _) => &[0],
                ("attributes", _) => &[0, 1, 2, 3],
                _ if members.all.iter().all(|member| member.parts()[1].is("tany")) => &[0],
                (_, true) => &[0, 1, 2],
                (_, false) => &[0, 2],
            };
            let others = members.table.as_ref().map_or(0, |table| table.columns.len().saturating_sub(1));
            let columns: Vec<usize> = columns.iter().copied().chain(OTHERS..OTHERS + others).collect();
            let cells = (0..members.all.len()).flat_map(|i| columns.iter().map(move |j| Shown::Cell(i, *j)));
            [Shown::Table].into_iter().chain(cells).collect()
        }
        Item::Closure(_) => vec![Shown::Table],
        Item::Abstract(_, methods) => {
            // The table of internal methods has a column for their names and one for the rest.
            let columns = |method: &Header| if method.kind == Kind::Internal { 2 } else { 1 };
            let cells = methods.iter().enumerate();
            let cells = cells.flat_map(|(i, method)| (0..columns(method)).map(move |j| Shown::Cell(i, j)));
            [Shown::Table].into_iter().chain(cells).collect()
        }
        Item::Rule(_, steps) => match untranscribed(steps) {
            true => vec![Shown::Rule],
            false => vec![Shown::Rule, Shown::Steps],
        },
        Item::Errors(_, errors) => {
            let known = (0..errors.len()).filter(|&i| !errors[i].is(UNTRANSCRIBED));
            [Shown::Rule].into_iter().chain(known.map(Shown::Error)).collect()
        }
        Item::Algorithm(header, steps) => {
            let mut parts = if header.is_in_sentences() { vec![] } else { vec![Shown::Header] };
            if header.receiver.is_some() {
                parts.push(Shown::For);
            }
            if is_accessor(&header.name) && !header.params.is_empty() {
                parts.push(Shown::Param);
            }
            if header.skip_return_checks {
                parts.push(Shown::Skip);
            }
            if header.kind == Kind::Shorthand {
                parts.push(Shown::Use);
            }
            if !steps.is_empty() && !untranscribed(steps) {
                parts.push(Shown::Steps);
            }
            parts.extend((0..header.facts.len()).map(Shown::Fact));
            if let Some((_, cases)) = cases(steps) {
                parts.extend((0..cases.len()).flat_map(|i| [Shown::Cell(i, 0), Shown::Cell(i, 1)]));
            }
            parts
        }
    }
}

/// What stands in a hole of a layout.
#[derive(Clone, Debug)]
pub struct Held {
    pub clause: String,
    /// The number of the item in the clause, from 0.
    pub item: usize,
    /// Whether what stands there is what defines the item: its steps, its rows, its productions.
    pub defines: bool,
    /// Whether it is a cell of the table with the cases of an algorithm.
    pub is_case: bool,
    /// The terms that are printed there.
    pub terms: Vec<Term>,
}

/// The terms of some steps and of those under them.
pub fn all_steps(lines: &[Line], out: &mut Vec<Term>) {
    for line in lines {
        out.push(line.step.clone());
        all_steps(&line.body, out);
    }
}

fn held(clause: &str, item: usize, of: &Item, shown: &[Shown]) -> Held {
    let mut held = Held { clause: clause.to_string(), item, defines: false, is_case: false, terms: vec![] };
    let symbols = |productions: &[Production]| {
        productions.iter().map(|p| Term::node("symbol", vec![Term::word(&p.name)])).collect::<Vec<_>>()
    };
    for part in shown {
        held.defines |= matches!(part, Shown::Steps | Shown::Table | Shown::Grammar);
        match (part, of) {
            (Shown::Steps, Item::Algorithm(_, steps) | Item::Property(_, _, steps)) => {
                all_steps(steps, &mut held.terms);
            }
            (Shown::Steps, Item::Rule(productions, steps)) => {
                held.terms.extend(symbols(productions));
                all_steps(steps, &mut held.terms);
            }
            (Shown::Error(i), Item::Errors(productions, errors)) => {
                held.terms.extend(symbols(productions));
                held.terms.push(errors[*i].clone());
            }
            (
                Shown::Fact(i),
                Item::Object(_, facts) | Item::Constants(facts) | Item::Property(_, facts, _),
            ) => {
                held.defines = true;
                held.terms.push(facts[*i].clone());
            }
            (Shown::Fact(i), Item::Defaults(facts) | Item::Extension(facts, _) | Item::Rules(_, facts)) => {
                held.terms.push(facts[*i].clone());
            }
            (Shown::Fact(i), Item::Algorithm(header, _)) => held.terms.push(header.facts[*i].clone()),
            (Shown::Cell(i, j), Item::Table(table)) => held.terms.push(table.rows[*i].parts()[*j].clone()),
            (Shown::Cell(i, 2), Item::Members(members)) => {
                held.terms.push(members.all[*i].parts()[1].clone())
            }
            (Shown::Cell(i, j), Item::Members(Members { table: Some(table), .. })) if *j >= OTHERS => {
                held.terms.push(table.rows[*i].parts()[j - OTHERS + 1].clone())
            }
            (Shown::Cell(i, _), Item::Algorithm(_, steps)) => {
                (held.defines, held.is_case) = (true, true);
                if let Some((_, cases)) = cases(steps) {
                    all_steps(&cases[*i].body, &mut held.terms);
                }
            }
            _ => {}
        }
    }
    held
}

/// The cases of an algorithm that does something else for each type, which the text has in a table under
/// it: the place of the step with them, and a line for each.
fn cases(steps: &[Line]) -> Option<(usize, &[Line])> {
    let at = steps.iter().position(|line| line.step.is("bytype"))?;
    Some((at + 1, &steps[at].body))
}

/// Prints transcribed clauses into their layout.
pub struct Filler<'a> {
    pub book: &'a Phrasebook,
    pub words: &'a Words,
}

/// Where the filler is in one clause.
struct Position<'a> {
    clause: &'a Clause,
    /// The number of the current item, from 1; 0 before the first.
    item: usize,
    /// What the current item still has to show.
    left: Vec<Shown>,
    /// The lines of a text of several lines that are not shown yet.
    more: Vec<String>,
    /// What the holes have shown since somebody asked.
    seen: Vec<Shown>,
}

impl<'a> Position<'a> {
    fn current(&self) -> Result<&'a Item> {
        ensure!(self.item > 0, "a hole of clause {} comes before its item", self.clause.id);
        Ok(&self.clause.items[self.item - 1])
    }

    /// Go to the next item, which must start with `part`.
    fn next(&mut self, part: Shown) -> Result<&'a Item> {
        self.done()?;
        let item = self.clause.items.get(self.item).with_context(|| {
            format!("the layout of {} has more holes than the clause items", self.clause.id)
        })?;
        self.item += 1;
        self.left = to_show(item);
        self.show(part)?;
        Ok(item)
    }

    /// Show one more part of the current item.
    fn show(&mut self, part: Shown) -> Result<()> {
        let at = self.left.iter().position(|p| *p == part).with_context(|| {
            format!(
                "the layout of {} shows {part:?} where item {} has {:?}",
                self.clause.id, self.item, self.left
            )
        })?;
        self.left.remove(at);
        self.seen.push(part);
        Ok(())
    }

    /// The operation the rules before the current item belong to.
    fn operation(&self) -> Result<&'a str> {
        let before = self.clause.items[..self.item].iter().rev();
        let mut names = before.filter_map(|item| match item {
            Item::Rules(name, _) => Some(name.as_str()),
            Item::Algorithm(header, _) if header.kind == Kind::Sdo => Some(header.name.as_str()),
            _ => None,
        });
        names.next().context("a rule of no operation")
    }

    fn done(&self) -> Result<()> {
        ensure!(self.more.is_empty(), "the layout of {} has no line for {:?}", self.clause.id, self.more);
        ensure!(
            self.left.is_empty(),
            "the layout of {} does not show {:?} of item {}",
            self.clause.id,
            self.left,
            self.item
        );
        Ok(())
    }

    fn finish(&self) -> Result<()> {
        self.done()?;
        ensure!(
            self.item == self.clause.items.len(),
            "the layout of {} shows {} of its {} items",
            self.clause.id,
            self.item,
            self.clause.items.len()
        );
        Ok(())
    }
}

/// A line of a layout without its mark, and the mark: `{{= steps}}` says what makes a sentence true here (`marks.rs`).
pub fn without_mark(line: &str) -> (String, Option<&str>) {
    let found = line.split_once(MARK).and_then(|(before, rest)| Some((before, rest.split_once("}}")?)));
    match found {
        Some((before, (mark, after))) => (format!("{before}{after}"), Some(mark)),
        None => (line.to_string(), None),
    }
}

/// How a mark starts.
pub const MARK: &str = "{{= ";

/// The hole of a sentence that says which clause of the edition this one takes the place of, and the place of its words.
pub const INSTEAD: &str = "instead";

/// The hole of a line: what stands before it, its kind and options, what stands after it.
fn hole(line: &str) -> Option<(&str, &str, &str, &str)> {
    let (before, rest) = line.split_once("{{")?;
    let (inside, after) = rest.split_once("}}")?;
    let (kind, options) = inside.split_once(' ').unwrap_or((inside, ""));
    Some((before, kind, options, after))
}

impl Filler<'_> {
    /// The text of a layout with its holes filled.
    pub fn fill(&self, clauses: &[Clause], layout: &str) -> Result<Vec<String>> {
        Ok(self.walk(clauses, layout)?.0)
    }

    /// What stands in each hole of a layout, in their order.
    pub fn held(&self, clauses: &[Clause], layout: &str) -> Result<Vec<Held>> {
        Ok(self.walk(clauses, layout)?.1)
    }

    fn walk(&self, clauses: &[Clause], layout: &str) -> Result<(Vec<String>, Vec<Held>)> {
        let mut out = Vec::new();
        let mut holes = Vec::new();
        let mut open: Vec<Option<Position>> = Vec::new();
        let mut seen = 0;
        for (i, line) in layout.lines().enumerate() {
            let (line, _) = without_mark(line);
            let line = line.as_str();
            let tag = line.trim_start();
            if tag.starts_with("<emu-clause") || tag.starts_with("<emu-annex") {
                let id = attribute(tag, "id").context("a clause without id")?;
                let clause = clauses.iter().find(|c| c.id == id);
                seen += usize::from(clause.is_some());
                let start = |clause| Position { clause, item: 0, left: vec![], more: vec![], seen: vec![] };
                open.push(clause.map(start));
            }
            match hole(line) {
                // A clause that has files of its own.
                None | Some((_, "clause", ..)) => out.push(line.to_string()),
                Some((before, INSTEAD, _, after)) => {
                    let clause =
                        open.last().and_then(Option::as_ref).context("a clause without items")?.clause;
                    let of = clause.of.as_ref().context("a clause in the place of none")?;
                    let instead = Term::node("enum", vec![Term::word(&of.clause)]);
                    let fact = Term::node("fact", vec![Term::word("supersedes"), Term::List(vec![instead])]);
                    // Its words are those of the clause, before the first item.
                    let whole = Position { clause, item: 0, left: vec![], more: vec![], seen: vec![] };
                    out.push(format!("{before}{}{after}", self.print(&whole, INSTEAD, &fact, "fact")?));
                    let (clause, terms) = (clause.id.clone(), vec![fact]);
                    holes.push(Held { clause, item: 0, defines: false, is_case: false, terms });
                }
                Some((before, kind, options, after)) => {
                    let position = open.last_mut().and_then(Option::as_mut);
                    let position = position.with_context(|| {
                        format!("layout line {}: a hole in a clause without items", i + 1)
                    })?;
                    // A hole with the rest of its line for itself can take several lines.
                    let alone = after.is_empty() && !before.contains('<');
                    let filled = self
                        .hole(position, kind, options, alone)
                        .with_context(|| format!("layout line {}: `{}`", i + 1, line.trim()))?;
                    // The id of a table that has members stands in the tag, or in the one above the caption.
                    if let ("members", Item::Members(Members { table: Some(table), .. })) =
                        (kind, position.current()?)
                    {
                        let id = format!("id=\"{}\"", table.id);
                        let above = out.last().is_some_and(|line: &String| line.contains(&id));
                        ensure!(before.contains(&id) || above, "layout line {}: not {}", i + 1, table.id);
                    }
                    let shown = std::mem::take(&mut position.seen);
                    holes.push(held(&position.clause.id, position.item - 1, position.current()?, &shown));
                    match alone {
                        true => {
                            let indent = &before[..before.len() - before.trim_start().len()];
                            out.extend(filled.iter().enumerate().map(|(i, l)| match (i, l.is_empty()) {
                                (_, true) => String::new(),
                                (0, _) => format!("{before}{l}"),
                                _ => format!("{indent}{l}"),
                            }));
                        }
                        false => {
                            let [text] = filled.as_slice() else { bail!("{} lines in one", filled.len()) };
                            out.push(format!("{before}{text}{after}"));
                        }
                    }
                }
            }
            if matches!(tag, "</emu-clause>" | "</emu-annex>")
                && let Some(Some(position)) = open.pop()
            {
                position.finish()?;
            }
        }
        ensure!(seen == clauses.len(), "the layout has {seen} of the {} clauses of the file", clauses.len());
        Ok((out, holes))
    }

    /// The lines that fill a hole. `alone` when the hole has its line for itself.
    fn hole(&self, at: &mut Position, kind: &str, options: &str, alone: bool) -> Result<Vec<String>> {
        match kind {
            "header" => {
                let Item::Algorithm(header, _) = at.next(Shown::Header)? else { bail!("no header here") };
                if let Some(named) = options.strip_prefix("names") {
                    return Ok(vec![names_of(header, Some(named.trim()).filter(|named| !named.is_empty()))]);
                }
                // `line`: it has a line for itself, and is in one.
                if options == "line" {
                    return self.header(at, header, "", false);
                }
                self.header(at, header, options, alone)
            }
            // `EpochTimeToDayNumber(_t_) = floor(…)`, or the head of an equation and a line for each case.
            "equation" => {
                let Item::Algorithm(header, steps) = at.next(Shown::Header)? else {
                    bail!("no equation here")
                };
                at.show(Shown::Steps)?;
                let params: Vec<String> =
                    header.params.iter().map(|p| format!("_{}_", p.parts()[1].text())).collect();
                let head = format!("{}({})", header.name, params.join(", "));
                let equals = match options {
                    "" => "= ",
                    "tight" => "=",
                    _ => bail!("no option `{options}`"),
                };
                let value = |(i, line): (usize, &Line)| {
                    ensure!(line.is_plain(), "a value of an equation is one step");
                    Ok(format!("{equals}{}", self.print(at, &show_path(&[i + 1]), &line.step, "equation")?))
                };
                let values = steps.iter().enumerate().map(value).collect::<Result<Vec<_>>>()?;
                match (alone, values.as_slice()) {
                    (false, [value]) => Ok(vec![format!("{head} {value}")]),
                    (false, _) => bail!("an equation with cases on one line"),
                    (true, _) => Ok([head]
                        .into_iter()
                        .chain(values.iter().map(|value| format!("  {value}")))
                        .collect()),
                }
            }
            "for" => {
                at.show(Shown::For)?;
                let Item::Algorithm(header, _) = at.current()? else { bail!("no header here") };
                let (of, alias) = header.receiver.as_ref().expect("the item has a receiver");
                let words = self.print(at, "for", of, "type")?;
                Ok(vec![match alias {
                    Some(alias) => format!("{words} _{alias}_"),
                    None => words,
                }])
            }
            "param" => {
                at.show(Shown::Param)?;
                let Item::Algorithm(header, _) = at.current()? else { bail!("no header here") };
                let [param] = header.params.as_slice() else { bail!("a setter has one parameter") };
                Ok(vec![param.parts()[1].text().to_string()])
            }
            "skip" => {
                at.show(Shown::Skip)?;
                Ok(vec!["true".to_string()])
            }
            "use" => {
                at.show(Shown::Use)?;
                let Item::Algorithm(header, _) = at.current()? else { bail!("no header here") };
                let names: Vec<String> =
                    header.params.iter().map(|p| format!("_{}_", p.parts()[1].text())).collect();
                Ok(vec![format!("1. {}({}).", header.name, names.join(", "))])
            }
            "steps" => {
                at.show(Shown::Steps)?;
                let steps = match at.current()? {
                    Item::Algorithm(_, steps) | Item::Rule(_, steps) | Item::Property(_, _, steps) => steps,
                    _ => bail!("no steps here"),
                };
                let mut out = Vec::new();
                self.steps(at, steps, &mut vec![], &mut out)?;
                Ok(out)
            }
            // The steps of a function that the text states in a paragraph.
            "prose" => {
                at.show(Shown::Steps)?;
                let Item::Algorithm(_, steps) = at.current()? else { bail!("no function here") };
                ensure!(steps.iter().all(Line::is_plain), "steps in prose have no labels and no blocks");
                let steps: Vec<Term> = steps.iter().map(|line| line.step.clone()).collect();
                let step = match <[Term; 1]>::try_from(steps) {
                    Ok([step]) => step,
                    Err(steps) => Term::node("steps", vec![Term::List(steps)]),
                };
                Ok(vec![self.print(at, "p", &step, "prose")?])
            }
            "grammar" => {
                // What the text says about an extension comes first.
                let started = at.left.contains(&Shown::Grammar);
                let item = if started { at.current()? } else { at.next(Shown::Grammar)? };
                if started {
                    at.show(Shown::Grammar)?;
                }
                match item {
                    Item::Grammar(productions) | Item::Extension(_, productions) => {
                        grammar_text(productions, options)
                    }
                    _ => bail!("no grammar here"),
                }
            }
            "rules" => match at.next(Shown::Rules)? {
                Item::Rules(name, _) => Ok(vec![name.clone()]),
                _ => bail!("no rules here"),
            },
            "rule" => {
                let productions = match at.next(Shown::Rule)? {
                    Item::Rule(productions, _) | Item::Errors(productions, _) => productions,
                    _ => bail!("no rule here"),
                };
                rule_text(productions, options)
            }
            "error" => {
                let Item::Errors(_, errors) = at.current()? else { bail!("no early errors here") };
                let next = at.left.iter().find_map(|p| if let Shown::Error(i) = p { Some(*i) } else { None });
                let i = next.context("no early error is left")?;
                at.show(Shown::Error(i))?;
                let place = format!("e{}", i + 1);
                let text = self.with_aside(at, &place, self.print(at, &place, &errors[i], "error")?)?;
                let mut lines = text.split(" ¶ ").map(str::to_string);
                let first = lines.next().expect("a first line");
                at.more = lines.collect();
                Ok(vec![first])
            }
            "more" => {
                ensure!(!at.more.is_empty(), "no line is left");
                Ok(vec![at.more.remove(0)])
            }
            // `The MV of <emu-grammar>A :: b</emu-grammar> is 1.`
            "value" => {
                let Item::Rule(productions, steps) = at.next(Shown::Rule)? else { bail!("no rule here") };
                at.show(Shown::Steps)?;
                let [line] = steps.as_slice() else { bail!("a value is one step") };
                let of: Vec<String> = rule_text(productions, options)?
                    .iter()
                    .map(|p| format!("of <emu-grammar>{p}</emu-grammar>"))
                    .collect();
                let value = self.print(at, "1", &line.step, "value")?;
                Ok(vec![format!("The {} {} {value}", at.operation()?, of.join(" or "))])
            }
            "property" => {
                let Item::Property(path, ..) = at.next(Shown::Property)? else { bail!("no property here") };
                Ok(vec![path.clone()])
            }
            "fact" => {
                // The first fact of an object starts it.
                let next = at.left.iter().find_map(|p| if let Shown::Fact(i) = p { Some(*i) } else { None });
                let i = match next {
                    Some(i) => {
                        at.show(Shown::Fact(i))?;
                        i
                    }
                    None => {
                        at.next(Shown::Fact(0))?;
                        0
                    }
                };
                let facts = match at.current()? {
                    Item::Defaults(facts) | Item::Constants(facts) | Item::Object(_, facts) => facts,
                    Item::Property(_, facts, _) | Item::Extension(facts, _) | Item::Rules(_, facts) => facts,
                    Item::Algorithm(header, _) => &header.facts,
                    _ => bail!("no facts here"),
                };
                let place = format!("f{}", i + 1);
                let text = self.with_aside(at, &place, self.print(at, &place, &facts[i], "fact")?)?;
                // `{{fact 7}}`: seven words are on the first line, and the rest is on the next.
                let mut words = text.split(' ');
                let mut out = Vec::new();
                for width in options.split_whitespace() {
                    let line: Vec<&str> = words.by_ref().take(width.parse()?).collect();
                    out.push(line.join(" "));
                }
                out.push(words.collect::<Vec<_>>().join(" "));
                Ok(out)
            }
            "table" => {
                let Item::Table(table) = at.next(Shown::Table)? else { bail!("no table here") };
                Ok(vec![table.id.clone()])
            }
            // What a table lists the members of, in its caption: `{{members Additional Fields of *s}}`.
            "members" => {
                let Item::Members(members) = at.next(Shown::Table)? else { bail!("no members here") };
                if let Some(caption) = options.strip_prefix("= ") {
                    let of = format!("{} {}", members.kind, members.of);
                    let is_known =
                        self.book.captions.iter().any(|known| (&known.0, known.1.as_str()) == (&of, caption));
                    ensure!(is_known, "the phrasebook has no such caption for {of}");
                    return Ok(vec![caption.to_string()]);
                }
                ensure!(options.contains('*'), "a caption without a place for the name");
                Ok(vec![options.replacen('*', &in_caption(members.kind, &members.of), 1)])
            }
            // What a sentence says that the closures of a kind take and return.
            "closure" => {
                let Item::Closure(kind) = at.next(Shown::Table)? else { bail!("no closure here") };
                Ok(vec![self.print(at, "closure", kind, "closure")?])
            }
            // The same in a sentence.
            "record" => {
                let Item::Members(members) = at.next(Shown::Table)? else { bail!("no fields here") };
                while !at.left.is_empty() {
                    at.show(at.left[0])?;
                }
                let field = |member: &Term| {
                    let [name, of, _] = member.parts() else { unreachable!("a member has three parts") };
                    Term::node("tfield", vec![name.parts()[0].clone(), of.clone()])
                };
                let fields = Term::List(members.all.iter().map(field).collect());
                let words = self.print(at, "record", &Term::node("trecord", vec![fields]), "record")?;
                let of = format!(">{}</dfn>", members.of);
                ensure!(words.contains(&of), "the words are about something else than {}", members.of);
                Ok(vec![words])
            }
            "name" | "only" | "type" | "default" => {
                let columns = ["name", "only", "type", "default"];
                let column = columns.iter().position(|name| *name == kind).expect("one of them");
                let next = at.left.first().copied();
                let Some(Shown::Cell(i, j)) = next else { bail!("no member is left") };
                ensure!(j == column, "`{kind}` where column {j} of member {i} comes");
                at.show(Shown::Cell(i, j))?;
                let members = match at.current()? {
                    Item::Members(members) => members,
                    Item::Abstract(_, methods) => return Ok(vec![methods[i].name.clone()]),
                    _ => bail!("no members here"),
                };
                let [name, of, only] = members.all[i].parts() else { bail!("not a member") };
                let place = format!("m{}", i + 1);
                let (of, first) = match of {
                    Term::Node("tdefault", parts) if members.kind == "attributes" => {
                        (&parts[0], Some(&parts[1]))
                    }
                    _ => (of, None),
                };
                // The cell above this one, which has the type, is as high as both.
                if options == "same" {
                    let above = i.checked_sub(1).map(|above| &members.all[above].parts()[1]);
                    ensure!(above == Some(of), "the type of member {i} is not the one above it");
                    at.show(Shown::Cell(i, 2))?;
                }
                let print = |place: &str, term: &Term, category: &str| self.print(at, place, term, category);
                Ok(vec![match kind {
                    "name" => member_name(name)?,
                    "only" => only_text(members.kind, only.parts())?,
                    "type" => print(&place, of, type_of(members.kind))?,
                    _ => print(
                        &format!("{place}d"),
                        first.context("an attribute without a default value")?,
                        "atom",
                    )?,
                }])
            }
            "abstract" => {
                let Item::Abstract(of, _) = at.next(Shown::Table)? else { bail!("no abstract methods here") };
                Ok(vec![of.clone()])
            }
            "method" => {
                let next = at.left.first().copied();
                let Some(Shown::Cell(i, 0)) = next else { bail!("no method is left") };
                at.show(Shown::Cell(i, 0))?;
                let Item::Abstract(_, methods) = at.current()? else { bail!("no abstract methods here") };
                // As the phrasebook has it, where the text says no types.
                if options == "named" {
                    let known = self.book.headers.iter().find(|(known, _)| *known == methods[i]);
                    let named = known.and_then(|(_, named)| named.clone());
                    return Ok(vec![named.with_context(|| format!("no name for {}", methods[i].name))?]);
                }
                self.header_at(at, &methods[i], &format!("h{}", i + 1), "", alone)
            }
            // `{{internal}}` is the caption of the table with the essential internal methods.
            "internal" => {
                let Item::Abstract(of, _) = at.next(Shown::Table)? else { bail!("no internal methods here") };
                Ok(vec![internal_caption(of)])
            }
            "signature" => {
                let next = at.left.first().copied();
                let Some(Shown::Cell(i, 1)) = next else { bail!("no signature is left") };
                at.show(Shown::Cell(i, 1))?;
                let Item::Abstract(_, methods) = at.current()? else { bail!("no internal methods here") };
                let print = |term: &Term| self.print(at, &format!("h{}", i + 1), term, "signature");
                Ok(vec![signature_text(&methods[i], print)?])
            }
            // The first cell of a row is its key. `same` is for the cells after this one that the text
            // does not write again, because one of the row before is as high as both, and `under=2` for the two before it.
            // `wide` is for a cell that is in the next column, too.
            "key" | "cell" => {
                let next = at.left.first().copied();
                let Some(Shown::Cell(i, mut j)) = next else { bail!("no cell is left") };
                let options = match options.strip_prefix("under=") {
                    Some(rest) => {
                        let (count, rest) = rest.split_once(' ').unwrap_or((rest, ""));
                        let Item::Table(table) = at.current()? else { bail!("no table here") };
                        let rows =
                            i.checked_sub(1).map(|above| (table.rows[above].parts(), table.rows[i].parts()));
                        for _ in 0..count.parse::<usize>()? {
                            let is_same = rows.is_some_and(|(above, row)| above.get(j) == row.get(j));
                            ensure!(is_same, "cell {j} of row {i} is not the one above it");
                            at.show(Shown::Cell(i, j))?;
                            j += 1;
                        }
                        rest
                    }
                    None => options,
                };
                ensure!((kind == "key") == (j == 0), "a {kind} where cell {j} of row {i} comes");
                at.show(Shown::Cell(i, j))?;
                let (table, j) = match at.current()? {
                    Item::Table(table) => (table, j),
                    Item::Members(Members { table: Some(table), .. }) if j >= OTHERS => {
                        (table, j - OTHERS + 1)
                    }
                    Item::Algorithm(_, steps) => return self.case(at, steps, i, j, options),
                    _ => bail!("no table here"),
                };
                let row = table.rows[i].parts();
                // `words`: a calculation, not a value. `sentence`: what the phrasebook has for cells only.
                let categories = [("words", "expr"), ("sentence", "cell")];
                if let Some((_, category)) = categories.iter().find(|(option, _)| *option == options) {
                    return Ok(vec![self.print(at, &cell_place(i, j), &row[j], category)?]);
                }
                if options == "nothing" {
                    ensure!(
                        row[j] == Term::node("enum", vec![Term::word("empty")]),
                        "a cell with {:?}",
                        row[j]
                    );
                    return Ok(vec![String::new()]);
                }
                if options.starts_with("code points") {
                    return Ok(vec![code_points_text(row[j].parts()[0].text(), options)]);
                }
                if options == "same" {
                    for (k, cell) in row.iter().enumerate().skip(j + 1) {
                        let above = i.checked_sub(1).and_then(|above| table.rows[above].parts().get(k));
                        ensure!(above == Some(cell), "cell {k} of row {i} is not the one above it");
                        at.show(Shown::Cell(i, k))?;
                    }
                }
                // `wide`: the cell is in the next column, too.
                if options == "wide" {
                    ensure!(
                        row.get(j + 1) == Some(&row[j]),
                        "cell {} of row {i} is not the one before it",
                        j + 1
                    );
                    at.show(Shown::Cell(i, j + 1))?;
                }
                // `empty`: nothing is in the next cell.
                if options == "empty" {
                    let next = row.get(j + 1).with_context(|| format!("no cell after {j}"))?;
                    ensure!(*next == Term::node("enum", vec![Term::word("empty")]), "a cell with {next:?}");
                    at.show(Shown::Cell(i, j + 1))?;
                }
                Ok(vec![cell_text(&row[j])?])
            }
            _ => bail!("no hole `{kind}`"),
        }
    }

    /// A cell of the table with the cases of an algorithm: the name of the type, or the steps for it, which
    /// are a sentence, or an algorithm with the option `steps`.
    fn case(&self, at: &Position, steps: &[Line], i: usize, j: usize, options: &str) -> Result<Vec<String>> {
        let (place, cases) = cases(steps).context("no step with cases")?;
        let case = &cases[i];
        if j == 0 {
            return Ok(vec![case.step.parts()[0].text().to_string()]);
        }
        let mut path = vec![place, i + 1];
        match (options, case.body.as_slice()) {
            ("steps", body) => {
                let mut out = Vec::new();
                self.steps(at, body, &mut path, &mut out)?;
                // The steps start at the margin here.
                Ok(out.iter().map(|line| line.strip_prefix("    ").unwrap_or(line).to_string()).collect())
            }
            ("", [line]) if line.is_plain() => {
                path.push(1);
                Ok(vec![self.print(at, &show_path(&path), &line.step, "line")?])
            }
            _ => bail!("steps where a sentence is expected"),
        }
    }

    fn wording(&self, at: &Position, place: &str) -> Wording {
        let place = (at.clause.id.clone(), at.item, place.to_string());
        self.words.0.get(&place).cloned().unwrap_or_default()
    }

    fn print(&self, at: &Position, place: &str, term: &Term, category: &str) -> Result<String> {
        self.book
            .print(term, category, &self.wording(at, place).choices)
            .with_context(|| format!("{} item {} at {place}", at.clause.id, at.item))
    }

    /// The words of a step or an early error with what follows them for the reader only.
    fn with_aside(&self, at: &Position, place: &str, text: String) -> Result<String> {
        match self.wording(at, place).aside {
            Some(aside) => {
                ensure!(self.book.asides.iter().any(|a| is_aside(&aside, a)), "not an aside: {aside}");
                let step = text.strip_suffix('.').context("an aside after a text without period")?;
                Ok(format!("{step}{aside}"))
            }
            None => Ok(text),
        }
    }

    /// A header: on one line, or with a line for each parameter when it has its lines for itself. Options for these: `flat`, when they
    /// are no deeper than the name, and `open`, when the last one has no comma.
    fn header(&self, at: &Position, header: &Header, options: &str, alone: bool) -> Result<Vec<String>> {
        self.header_at(at, header, "", options, alone)
    }

    /// The same for one of several headers of an item, with `place` in front of the places of its words.
    fn header_at(
        &self,
        at: &Position,
        header: &Header,
        place: &str,
        options: &str,
        alone: bool,
    ) -> Result<Vec<String>> {
        let options: Vec<&str> = options.split_whitespace().collect();
        if let Some(unknown) = options.iter().find(|o| !["flat", "open"].contains(o) || !alone) {
            bail!("no option `{unknown}`");
        }
        let returns = match &header.returns {
            Some(returns) => format!(": {}", self.print(at, &format!("{place}returns"), returns, "type")?),
            None => String::new(),
        };
        let params = header
            .params
            .iter()
            .enumerate()
            .map(|(i, param)| self.print(at, &format!("{place}p{}", i + 1), param, params_of(header.kind)))
            .collect::<Result<Vec<_>>>()?;
        if alone {
            let mut out = vec![format!("{} (", header.name)];
            let deeper = if options.contains(&"flat") { "" } else { "  " };
            out.extend(params.iter().map(|p| format!("{deeper}{p},")));
            if options.contains(&"open") {
                let last = out.last_mut().filter(|_| !params.is_empty()).context("no parameter")?;
                last.pop();
            }
            out.push(format!("){returns}"));
            return Ok(out);
        }
        if header.kind == Kind::Function && is_accessor(&header.name) {
            return Ok(vec![header.name.clone()]);
        }
        let mut list = String::new();
        let mut brackets = 0;
        for (i, param) in params.iter().enumerate() {
            let optional = header.params[i].parts()[0].text() == "optional" && header.kind == Kind::Function;
            if optional {
                // `( _a_ [ , _b_ [ , _c_ ] ] )`
                list += if i == 0 { "[ " } else { " [ , " };
                brackets += 1;
            } else if i > 0 {
                list += ", ";
            }
            list += param;
        }
        list += &" ]".repeat(brackets);
        let list = if list.is_empty() { " ".to_string() } else { format!(" {list} ") };
        Ok(vec![format!("{} ({list}){returns}", header.name)])
    }

    /// The lines of an algorithm, without the indentation of its place.
    fn steps(
        &self,
        at: &Position,
        steps: &[Line],
        path: &mut Vec<usize>,
        out: &mut Vec<String>,
    ) -> Result<()> {
        for (i, line) in steps.iter().enumerate() {
            path.push(i + 1);
            let place = show_path(path);
            let wording = self.wording(at, &place);
            let id = line.label.as_ref().map(|label| format!("id=\"{label}\""));
            let attributes: Vec<String> = id.into_iter().chain(wording.attributes.clone()).collect();
            let attributes = match attributes.is_empty() {
                true => String::new(),
                false => format!("[{}] ", attributes.join(", ")),
            };
            let text = self.with_aside(at, &place, self.print(at, &place, &line.step, "line")?)?;
            let indent = "  ".repeat(path.len() - 1);
            if let Some(rows) = wording.style.as_deref().and_then(Rows::read) {
                let (first, fields) = rows.cut(&text)?;
                out.push(format!("{indent}1. {attributes}{first}"));
                out.extend(fields.iter().map(|line| format!("{indent}{line}")));
                ensure!(line.body.is_empty(), "steps under a Record");
                path.pop();
                continue;
            }
            let mut rows = text.split(" ¶ ");
            let mut parts = rows.next().expect("a first part").split(" • ");
            out.push(format!("{indent}1. {attributes}{}", parts.next().expect("a first part")));
            out.extend(parts.map(|part| format!("{indent}  * {part}")));
            let rows: Vec<&str> = rows.collect();
            if !rows.is_empty() {
                let figure = figure(&rows, wording.style.as_deref().unwrap_or(""))?;
                out.extend(figure.iter().map(|line| format!("{indent}  {line}")));
            }
            // The cases are in the table.
            if !line.step.is("bytype") {
                self.steps(at, &line.body, path, out)?;
            }
            path.pop();
        }
        Ok(())
    }
}

/// How a Record is written that has a line for each of its fields: how much deeper these are than the step, how much the one that ends it,
/// and whether the last field has a comma too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rows {
    fields: usize,
    close: usize,
    has_comma: bool,
}

impl Rows {
    /// From the lines after the first, without the indentation of the step.
    pub fn of(lines: &[&str]) -> Option<Rows> {
        let depth = |line: &str| line.len() - line.trim_start().len();
        let (close, fields) = lines.split_last()?;
        let last = fields.last()?;
        let rows = Rows { fields: depth(last), close: depth(close), has_comma: last.ends_with(',') };
        let is_field = |line: &&str| depth(line) == rows.fields && line.trim_start().starts_with("[[");
        let is_whole = fields[..fields.len() - 1].iter().all(|line| line.ends_with(','));
        (is_whole && fields.iter().all(is_field)).then_some(rows)
    }

    /// The fields and the end as they would stand on the line of the step.
    pub fn joined(&self, lines: &[&str]) -> String {
        let text: String = lines.iter().map(|line| format!(" {}", line.trim_start())).collect();
        if self.has_comma { text.replacen(", }", " }", 1) } else { text }
    }

    /// As the words file has it: `rows=4,2`, `rows=2,2,comma`.
    pub fn show(&self) -> String {
        let comma = if self.has_comma { ",comma" } else { "" };
        format!("rows={},{}{comma}", self.fields, self.close)
    }

    pub fn read(text: &str) -> Option<Rows> {
        let (fields, rest) = text.strip_prefix("rows=")?.split_once(',')?;
        let (close, has_comma) = rest.strip_suffix(",comma").map_or((rest, false), |close| (close, true));
        Some(Rows { fields: fields.parse().ok()?, close: close.parse().ok()?, has_comma })
    }

    /// The first line of a step that ends with a Record, and those of its fields and its end.
    fn cut(&self, text: &str) -> Result<(String, Vec<String>)> {
        let mut depth = 0_i32;
        let mut open = None;
        let mut fields: Vec<&str> = Vec::new();
        let mut start = 0;
        let mut close = None;
        for (at, c) in text.char_indices() {
            match c {
                '{' if depth == 0 => (open, start) = (Some(at), at + 2),
                '}' if depth == 1 => {
                    fields.push(text[start..at].trim_end());
                    close = Some(at);
                }
                ',' if depth == 1 && text[at..].starts_with(", [[") => {
                    fields.push(&text[start..at]);
                    start = at + 2;
                }
                _ => {}
            }
            depth += match c {
                '(' | '{' | '«' => 1,
                ')' | '}' | '»' => -1,
                _ => 0,
            };
        }
        let (Some(open), Some(close)) = (open, close) else { bail!("no Record in `{text}`") };
        let last = fields.len() - 1;
        let comma = |i: usize| if i < last || self.has_comma { "," } else { "" };
        let field = |(i, field): (usize, &&str)| format!("{}{field}{}", " ".repeat(self.fields), comma(i));
        let mut lines: Vec<String> = fields.iter().enumerate().map(field).collect();
        lines.push(format!("{}{}", " ".repeat(self.close), &text[close..]));
        Ok((text[..=open].to_string(), lines))
    }
}

/// The table under a step, from its rows `key ⇒ value`, the first of which is its heading. Every
/// column is as wide as its widest cell. The style `tbody` puts the rows in one.
pub fn figure(rows: &[&str], style: &str) -> Result<Vec<String>> {
    ensure!(["", "tbody"].contains(&style), "no style `{style}`");
    let rows = rows
        .iter()
        .map(|row| {
            let cells: Vec<String> = row.split(" ⇒ ").map(|cell| cell.replace('>', "&gt;")).collect();
            <[String; 2]>::try_from(cells).map_err(|_| anyhow::anyhow!("not a row: {row}"))
        })
        .collect::<Result<Vec<_>>>()?;
    let width = |i: usize| rows.iter().map(|row| row[i].chars().count()).max().unwrap_or(0);
    let widths = [width(0), width(1)];
    let line = |tag: &str, row: &[String; 2]| {
        let cells: String = (0..2)
            .map(|i| format!("<{tag}> {}{} </{tag}>", row[i], " ".repeat(widths[i] - row[i].chars().count())))
            .collect();
        format!("<tr>{cells}</tr>")
    };
    let (body, deeper) = if style == "tbody" { (true, "      ") } else { (false, "    ") };
    let mut out: Vec<String> =
        ["<figure>", "  <!-- emu-format ignore -->", "  <table class=\"lightweight-table\">"]
            .map(str::to_string)
            .to_vec();
    out.push("    <thead>".to_string());
    out.push(format!("      {}", line("th", &rows[0])));
    out.push("    </thead>".to_string());
    if body {
        out.push("    <tbody>".to_string());
    }
    out.extend(rows[1..].iter().map(|row| format!("{deeper}{}", line("td", row))));
    if body {
        out.push("    </tbody>".to_string());
    }
    out.push("  </table>".to_string());
    out.push("</figure>".to_string());
    Ok(out)
}

/// What a table's cell says of a term, without the marks its column puts around it. The standard writes
/// a backslash twice there.
pub fn cell_text(term: &Term) -> Result<String> {
    match term {
        Term::Node("text", parts) => {
            Ok(parts[0].text().replace('\\', "\\\\").replace('&', "&amp;").replace('<', "&lt;"))
        }
        Term::Node(
            "math" | "intrinsic" | "codepoint" | "number" | "enum" | "algorithm" | "fieldname",
            parts,
        ) => Ok(parts[0].text().to_string()),
        Term::Node("string", parts) => Ok(parts[0].text().replace('\\', "\\\\")),
        // What stands in `<code>`, and a backslash that the text writes once, is as it is.
        Term::Node("terminal", parts) => Ok(parts[0].text().to_string()),
        _ => bail!("not in a table: {term:?}"),
    }
}

/// The characters that a cell names: `U+0660 to U+0669`, `U+3007, U+4E00, U+4E8C`, or `U+006E U+0075`.
pub fn code_points_of(cell: &str) -> Option<String> {
    let one = |text: &str| u32::from_str_radix(text.strip_prefix("U+")?, 16).ok();
    let all: Vec<u32> = match cell.split_once(" to ") {
        Some((first, last)) => (one(first)?..=one(last)?).collect(),
        None if cell.contains(' ') => cell.split(between(cell)).map(one).collect::<Option<_>>()?,
        None => return None,
    };
    all.into_iter().map(char::from_u32).collect()
}

/// What stands between the characters that a cell names one by one.
fn between(cell: &str) -> &'static str {
    if cell.contains(", ") { ", " } else { " " }
}

/// The hole for a cell with code points: `{{cell code points}}`, or `{{cell code points apart}}` where nothing but a space is between them.
pub fn code_points_hole(cell: &str) -> &'static str {
    if cell.contains(' ') && !cell.contains(" to ") && between(cell) == " " {
        "code points apart"
    } else {
        "code points"
    }
}

/// How a cell names these characters, the other way round.
fn code_points_text(characters: &str, options: &str) -> String {
    let all: Vec<u32> = characters.chars().map(u32::from).collect();
    let one = |c: &u32| format!("U+{c:04X}");
    let is_range = all.windows(2).all(|pair| pair[0] + 1 == pair[1]);
    match all.as_slice() {
        _ if options.ends_with(" apart") => all.iter().map(one).collect::<Vec<_>>().join(" "),
        [first, .., last] if is_range => format!("{} to {}", one(first), one(last)),
        _ => all.iter().map(one).collect::<Vec<_>>().join(", "),
    }
}

/// What a table lists the members of, as its caption has it: with capitals, but for an attribute's property.
pub fn in_caption(kind: &str, of: &str) -> String {
    if kind == "attributes" {
        return of.to_string();
    }
    let words = of.split(' ').map(|word| {
        let mut letters = word.chars();
        letters.next().into_iter().flat_map(char::to_uppercase).chain(letters).collect::<String>()
    });
    words.collect::<Vec<_>>().join(" ")
}

/// The caption of the table with the essential internal methods of `object`, or with what a `function object` has beside them.
pub fn internal_caption(of: &str) -> String {
    match of {
        "object" => "Essential Internal Methods".to_string(),
        _ => format!("Additional Essential Internal Methods of {}s", in_caption("", of)),
    }
}

/// What a type is read as in a table.
pub fn type_of(kind: &str) -> &'static str {
    if kind == "results" { "signature" } else { "type" }
}

/// The signature of an internal method (§6.1.7.2): `(_propertyKey_, _value_) <b>→</b> Boolean`, `(Object | Null) <b>→</b> Boolean`.
fn signature_text(header: &Header, print: impl Fn(&Term) -> Result<String>) -> Result<String> {
    let kinds = |kind: &Term| match kind {
        Term::Node("teither", parts) => {
            Ok(parts[0].parts().iter().map(&print).collect::<Result<Vec<_>>>()?.join(" | "))
        }
        _ => print(kind),
    };
    let one = |param: &Term| match param.parts()[1].text() {
        "_" => kinds(&param.parts()[2]),
        named => Ok(format!("_{named}_")),
    };
    let params = header.params.iter().map(one).collect::<Result<Vec<_>>>()?.join(", ");
    let params = if params.is_empty() { " ".to_string() } else { params };
    Ok(format!("({params}) <b>→</b> {}", kinds(header.returns.as_ref().context("no result")?)?))
}

/// The name of a member in its table.
pub fn member_name(name: &Term) -> Result<String> {
    let [text] = name.parts() else { bail!("not the name of a member: {name:?}") };
    Ok(match name {
        Term::Node("fieldname", _) => format!("[[{}]]", text.text()),
        Term::Node("string", _) => format!("*\"{}\"*", text.text()),
        Term::Node("intrinsic", _) => format!("`%{}%`", text.text()),
        Term::Node("enum" | "algorithm", _) => text.text().to_string(),
        _ => bail!("not the name of a member: {name:?}"),
    })
}

/// What a member is there for, in the column that says so.
pub fn only_text(kind: &str, only: &[Term]) -> Result<String> {
    let one = |term: &Term| match term {
        Term::Node("enum", parts) if kind != "attributes" => Ok(format!("~{}~", parts[0].text())),
        Term::Node("var", parts) if kind == "attributes" => Ok(format!("{} property", parts[0].text())),
        _ => bail!("not what a member is for: {term:?}"),
    };
    if only.is_empty() {
        return Ok("All".to_string());
    }
    let word = if kind == "attributes" { " or " } else { " and " };
    Ok(only.iter().map(one).collect::<Result<Vec<_>>>()?.join(word))
}

/// The category of the parameters of a header: those of a built-in function have no types.
pub fn params_of(kind: Kind) -> &'static str {
    match kind {
        Kind::Function | Kind::Shorthand | Kind::Redefinition => "argument",
        _ => "param",
    }
}

/// A header as a heading has it that says no types: `RegExpAlloc ( _newTarget_ )`.
/// The heading can have another name for it, `RegExpBuiltInExec`.
pub fn names_of(header: &Header, named: Option<&str>) -> String {
    let params: Vec<String> =
        header.params.iter().map(|param| format!("_{}_", param.parts()[1].text())).collect();
    format!("{} ( {} )", named.unwrap_or(&header.name), params.join(", "))
}

/// The place of a cell in the words file: `c3.5`.
pub fn cell_place(row: usize, column: usize) -> String {
    format!("c{}.{}", row + 1, column + 1)
}

/// The place of a step in the words file: `3.1.2`.
pub fn show_path(path: &[usize]) -> String {
    path.iter().map(usize::to_string).collect::<Vec<_>>().join(".")
}

/// The text of a grammar. Options: `keep=A,B`, the productions the formatter must leave alone;
/// `bare`, when `>` is not written as an entity.
fn grammar_text(productions: &[Production], options: &str) -> Result<Vec<String>> {
    let mut keep: Vec<&str> = Vec::new();
    let mut bare = false;
    for option in options.split_whitespace() {
        match option.split_once('=') {
            Some(("keep", names)) => keep.extend(names.split(',')),
            None if option == "bare" => bare = true,
            _ => bail!("no option `{option}`"),
        }
    }
    let mut out: Vec<String> = Vec::new();
    for production in productions {
        if !out.is_empty() {
            out.push(String::new());
        }
        if keep.contains(&production.name.as_str()) {
            out.push(grammar::KEEP_FORMAT.to_string());
        }
        for line in grammar::show_productions(std::slice::from_ref(production)) {
            let text = grammar::to_html(&line);
            out.push(if bare { text.replace("&gt;", ">") } else { text });
        }
    }
    Ok(out)
}

/// The productions a rule is for: `A : b` on one line each; with the option `lines`, with an empty
/// line between them; with the option `block`, as a grammar.
pub fn rule_text(productions: &[Production], options: &str) -> Result<Vec<String>> {
    let options: Vec<&str> = options.split_whitespace().collect();
    if let Some(unknown) = options.iter().find(|o| !["block", "lines", "bare"].contains(o)) {
        bail!("no option `{unknown}`");
    }
    let bare = options.contains(&"bare");
    if options.contains(&"block") {
        return grammar_text(&join_alternatives(productions), if bare { "bare" } else { "" });
    }
    let mut out: Vec<String> = Vec::new();
    for line in productions.iter().flat_map(grammar::show_lines) {
        if options.contains(&"lines") && !out.is_empty() {
            out.push(String::new());
        }
        let text = grammar::to_html(&line);
        out.push(if bare { text.replace("&gt;", ">") } else { text });
    }
    Ok(out)
}

/// Alternatives of one nonterminal after each other, as one production.
fn join_alternatives(productions: &[Production]) -> Vec<Production> {
    let mut out: Vec<Production> = Vec::new();
    for production in productions {
        match out.last_mut() {
            Some(last) if last.name == production.name => {
                if let (grammar::Alternatives::Lines(a), grammar::Alternatives::Lines(b)) =
                    (&mut last.alternatives, &production.alternatives)
                {
                    a.extend(b.iter().cloned());
                }
            }
            _ => out.push(production.clone()),
        }
    }
    out
}
