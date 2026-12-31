//! A first transcription of a clause: its text read with the phrasebook.
//!
//! The result is a draft to look at and correct. What `gen` uses is the notation that is committed,
//! and `check.rs` compares what it prints with the standard (spec 010 DEC-2).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};
use notation::grammar::{self, Production};

use crate::file::{self, Clause, Header, Item, KINDS, Kind, MEMBERS, Members, Of};
use crate::layout::{
    INSTEAD, Place, Rows, Wording, Words, cell_place, code_points_hole, code_points_of, figure, in_caption,
    internal_caption, params_of, rule_text, show_path, split_aside, type_of,
};
use crate::names::{self, Equation, Names, on_one_line};
use crate::phrase::{Looked, Phrasebook};
use crate::print;
use crate::read;
use crate::spec::{self, At};
use crate::term::{Line, Term, UNTRANSCRIBED};

/// Something the draft could not do, or that needs a look.
#[derive(Debug)]
pub struct Problem {
    /// Where it is in the text.
    pub place: At,
    pub message: String,
}

/// The draft of a part of the standard.
pub struct Draft {
    pub clauses: Vec<Clause>,
    pub layout: Vec<String>,
    pub words: Words,
    /// What was left as text: it has no reading, or several.
    pub problems: Vec<Problem>,
}

/// Lines of the text, from one to before another, and what the layout has in their place.
type Hole = (usize, usize, Vec<String>);

/// An item being drafted.
struct Drafted {
    item: Item,
    holes: Vec<Hole>,
    words: BTreeMap<String, Wording>,
    /// Whether everything in it was read.
    whole: bool,
}

impl Drafted {
    fn new(item: Item) -> Drafted {
        Drafted { item, holes: vec![], words: BTreeMap::new(), whole: true }
    }
}

struct Drafter<'a> {
    /// The text being read.
    lines: Vec<String>,
    /// Where each line is.
    places: Vec<At>,
    book: &'a Phrasebook,
    names: &'a Names,
    /// The productions of the rule being read, whose symbols its steps name.
    productions: Vec<Production>,
    /// The tests that hold where a step is read: this Parse Node is an instance of that production.
    tested: Vec<(Term, Production)>,
    /// The symbols that the rule being read has asked to be present or not.
    asked: RefCell<BTreeSet<String>>,
    /// The line of the heading of the clause being read.
    heading: usize,
    /// The id of that clause.
    clause: String,
    /// What a clause says that it takes the place of, with the sentence's line in the layout and its words.
    superseded: BTreeMap<String, (String, Hole, Option<Wording>)>,
    /// The constructor that the clause around it is about.
    constructor: Option<String>,
    /// The clause of the edition that it adds to.
    adds_to: Option<String>,
    problems: Vec<Problem>,
}

/// Draft a text of the standard, given as its lines with their numbers.
pub fn draft(book: &Phrasebook, names: &Names, text: Vec<(At, String)>) -> Draft {
    let (places, lines): (Vec<At>, Vec<String>) = text.into_iter().unzip();
    let end = lines.len();
    let mut drafter = Drafter {
        lines,
        places,
        book,
        names,
        productions: vec![],
        tested: vec![],
        asked: RefCell::default(),
        heading: 0,
        clause: String::new(),
        superseded: BTreeMap::new(),
        constructor: None,
        adds_to: None,
        problems: vec![],
    };
    let mut open: Vec<(String, String, Vec<Drafted>)> = Vec::new();
    let mut done: Vec<(usize, String, Vec<Drafted>)> = Vec::new();
    let mut i = 0;
    while i < end {
        let line = drafter.lines[i].clone();
        let tag = line.trim_start();
        if tag.starts_with("<emu-clause") || tag.starts_with("<emu-annex") {
            let id = spec::attribute(tag, "id").unwrap_or_default().to_string();
            drafter.constructor = open.last().and_then(|(_, _, items)| constructor_of(items));
            let of = drafter.of_edition(i, &id).ok().flatten();
            drafter.adds_to = of.filter(|of| of.adds).map(|of| of.clause);
            open.push((id, tag.to_string(), vec![]));
            done.push((i, String::new(), vec![]));
        } else if matches!(tag, "</emu-clause>" | "</emu-annex>") {
            if let Some((id, _, mut items)) = open.pop() {
                // The realm has the function all the same, and a call of it stops as unsupported.
                for item in items.iter_mut().filter(|item| item.is_only_a_header()) {
                    if let Item::Algorithm(header, steps) = &mut item.item
                        && header.kind == Kind::Function
                    {
                        *steps = missing();
                        drafter.problem(i, format!("no steps for the function {}", header.name));
                    }
                }
                // Keep the order in which the clauses open.
                let at =
                    done.iter().rposition(|(_, name, _)| name.is_empty()).expect("the clause was opened");
                done[at] = (done[at].0, id, items);
            }
        } else if let Some((_, clause_tag, items)) = open.last_mut() {
            i = drafter.element(i, clause_tag, items);
            continue;
        }
        i += 1;
    }
    let mut clauses = Vec::new();
    let mut words = Words::default();
    let mut holes: BTreeMap<usize, (usize, Vec<String>)> = BTreeMap::new();
    for (start, id, mut items) in done {
        // A heading for rules none of which was read stays text.
        for i in 0..items.len() {
            if let Item::Rules(_, facts) = &items[i].item {
                items[i].whole = !facts.is_empty() || items[i + 1..].iter().any(|item| item.whole);
            }
        }
        let mut whole = Vec::new();
        let mut operation = false;
        for item in items.into_iter().filter(|item| item.whole && !item.is_only_a_header()) {
            match &item.item {
                Item::Rules(..) => operation = true,
                Item::Algorithm(header, _) => operation = header.kind == Kind::Sdo,
                // Rules of an operation whose header was not read stay text with it.
                Item::Rule(..) if !operation => continue,
                _ => {}
            }
            whole.push(item.item);
            for (start, end, lines) in item.holes {
                holes.insert(start, (end, lines));
            }
            for (place, wording) in item.words {
                let place: Place = (id.clone(), whole.len(), place);
                words.0.insert(place, wording);
            }
        }
        if !whole.is_empty() {
            let of = drafter.of_edition(start, &id).unwrap_or_else(|e| {
                drafter.problem(start, format!("{e:#}"));
                None
            });
            if let Some((_, (start, end, lines), wording)) = drafter.superseded.remove(&id) {
                holes.insert(start, (end, lines));
                words.0.extend(wording.map(|wording| ((id.clone(), 0, INSTEAD.to_string()), wording)));
            }
            clauses.push(Clause { id, of, items: whole });
        }
    }
    let mut layout = Vec::new();
    let mut i = 0;
    while i < end {
        match holes.remove(&i) {
            Some((end, lines)) => {
                layout.extend(lines);
                i = end;
            }
            None => {
                layout.push(drafter.lines[i].clone());
                i += 1;
            }
        }
    }
    Draft { clauses, layout, words, problems: drafter.problems }
}

/// The tests that a condition makes for sure: `|Statement| derives ⟨Statement : LabelledStatement⟩`.
fn tests_in(condition: &Term, out: &mut Vec<(Term, Production)>) -> Result<()> {
    match condition {
        Term::Node("derives", parts) => {
            if let [production] = parts[1].parts() {
                let [production] = grammar::productions(&[production.text()])?
                    .try_into()
                    .map_err(|_| anyhow::anyhow!("not one production: {}", parts[1].parts()[0].text()))?;
                out.push((parts[0].clone(), production));
            }
        }
        Term::Node("and", parts) => parts[0].parts().iter().try_for_each(|c| tests_in(c, out))?,
        _ => {}
    }
    Ok(())
}

/// Words of a sentence that says something about an object, a function or a property, or in another way more than a program can
/// overlook.
const TELLING: &[&str] = &[
    "initial value of",
    "has the attributes {",
    "with attributes {",
    "property of this function",
    "property of this method",
    "</dfn> intrinsic object",
    " substituted for |",
    " are to be interpreted as meaning ",
];

/// The operation that a sentence of Annex B gives more rules for.
fn augmented(tag: &str) -> Option<&str> {
    let start = ["<p>The static semantics of ", "<p>The runtime semantics of "];
    let rest = start.iter().find_map(|s| tag.strip_prefix(s))?;
    let (name, _) =
        rest.strip_suffix(" are augmented with the following:</p>")?.split_once(" in <emu-xref ")?;
    Some(name)
}

/// The constructor that the items of a clause say something about.
fn constructor_of(items: &[Drafted]) -> Option<String> {
    items.iter().rev().find_map(|item| match &item.item {
        Item::Object(name, facts) if facts.iter().any(|fact| fact.parts()[0].text() == "constructor") => {
            Some(name.clone())
        }
        _ => None,
    })
}

/// The indentation of a line.
fn indent(line: &str) -> &str {
    &line[..line.len() - line.trim_start().len()]
}

/// Steps that are not transcribed.
fn missing() -> Vec<Line> {
    vec![Line::of(Term::node(UNTRANSCRIBED, vec![]))]
}

impl Drafted {
    /// Whether it is a header without an algorithm, where there must be one: the text says in
    /// prose what the function is.
    fn is_only_a_header(&self) -> bool {
        match &self.item {
            Item::Algorithm(header, steps) => {
                let declared = matches!(header.kind, Kind::Host | Kind::Implementation | Kind::Sdo);
                steps.is_empty() && !declared
            }
            _ => false,
        }
    }
}

impl Drafter<'_> {
    fn problem(&mut self, line: usize, message: impl Into<String>) {
        let place = self.places.get(line).cloned().unwrap_or_default();
        self.problems.push(Problem { place, message: message.into() });
    }

    /// The line after the one that closes `tag`, from line `i` on.
    fn end_of(&self, i: usize, close: &str) -> usize {
        (i..self.lines.len()).find(|&j| self.lines[j].contains(close)).map_or(i + 1, |j| j + 1)
    }

    /// The line after the closing tag that is as deep as line `i`.
    fn end_at_depth(&self, i: usize, close: &str) -> usize {
        let close = format!("{}{close}", indent(&self.lines[i]));
        (i..self.lines.len()).find(|&j| self.lines[j] == close).map_or(i + 1, |j| j + 1)
    }

    /// Read what starts at line `i`, and give the line after it.
    fn element(&mut self, i: usize, clause_tag: &str, items: &mut Vec<Drafted>) -> usize {
        let line = self.lines[i].clone();
        let tag = line.trim_start();
        self.productions = match items.last().map(|item| &item.item) {
            Some(Item::Rule(productions, _)) => productions.clone(),
            _ => vec![],
        };
        if tag.starts_with("<h1>") {
            self.heading = i;
            let end = self.end_of(i, "</h1>");
            self.heading(i, end, clause_tag, items);
            return end;
        }
        self.clause = spec::attribute(clause_tag, "id").unwrap_or_default().to_string();
        let clause = format!("#{}", self.clause);
        if let Some(name) = augmented(tag) {
            // “The static semantics of VarDeclaredNames in … are augmented with the following:”
            let mut item = Drafted::new(Item::Rules(name.to_string(), vec![]));
            item.holes.push((i, i + 1, vec![line.replacen(name, "{{rules}}", 1)]));
            items.push(item);
            return i + 1;
        }
        if (tag.starts_with("<p") || tag.starts_with("<li"))
            && let Some((open, rest)) = tag.split_once('>')
            && let close = format!("</{}>", open[1..].split(' ').next().unwrap_or_default())
            && ["</p>", "</li>"].contains(&close.as_str())
            && let Some(text) = rest.strip_suffix(&close)
            && !self.book.remarks.contains(&clause)
        {
            self.sentence((i, i + 1), &format!("{open}>"), text, &close, items);
        }
        // A paragraph over several lines, which break where a space is.
        if tag == "<p>" {
            let end = self.end_of(i, "</p>");
            let text =
                self.lines[i + 1..end - 1].iter().map(|line| line.trim()).collect::<Vec<_>>().join(" ");
            if TELLING.iter().any(|words| text.contains(words)) {
                self.sentence((i + 1, end - 1), "", &text, "", items);
                return end;
            }
        }
        // The description of an operation can have all that there is of it.
        let said = [("<p>", "</p>", Kind::Function), ("<dd>", "</dd>", Kind::Operation)];
        let said = said.iter().find_map(|(open, close, of)| {
            Some((open, tag.strip_prefix(open)?.strip_suffix(close)?, close, *of))
        });
        if let Some((open, text, close, of)) = said
            && let Some(phrase) = self.book.exact("prose", text)
        {
            match items.last_mut() {
                Some(Drafted { item: Item::Algorithm(header, steps), holes, words, .. })
                    if header.kind == of && steps.is_empty() =>
                {
                    // Two sentences can mean the same steps.
                    if let Some(choices) = self.book.solve(&phrase.pattern, "prose", text)
                        && !choices.is_empty()
                    {
                        words.insert("p".to_string(), Wording { choices, ..Wording::default() });
                    }
                    *steps = phrase.pattern.several().iter().cloned().map(Line::of).collect();
                    holes.push((i, i + 1, vec![format!("{}{open}{{{{prose}}}}{close}", indent(&line))]));
                }
                _ => self.problem(i, "steps in prose of nothing"),
            }
            return i + 1;
        }
        if let Some(constant) = names::constant(&self.lines[i..]) {
            let (at, equation) = (i + constant.line, constant.equation.to_string());
            let (open, close) = (constant.around.0.to_string(), constant.around.1);
            self.sentence((at, at + 1), &open, &equation, close, items);
        }
        if let Some(equation) = names::equation(&self.lines[i..]) {
            let end = i + equation.lines;
            match self.equation(i, &equation) {
                Ok(item) => items.push(item),
                Err(e) => self.problem(i, format!("{e:#}")),
            }
            return end;
        }
        if tag.starts_with("<p>")
            && let Some((_, rest)) = tag.split_once(" takes an argument _")
            && let Some((param, _)) = rest.split_once('_')
            && let Some(Drafted { item: Item::Algorithm(header, _), holes, .. }) = items.last_mut()
            && header.name.starts_with("set ")
        {
            // The heading of a setter does not show its parameter.
            let param_type = Term::node("tany", vec![]);
            header.params =
                vec![Term::node("param", vec![Term::word("required"), Term::word(param), param_type])];
            let line = line.replacen(&format!(" argument _{param}_"), " argument _{{param}}_", 1);
            holes.push((i, i + 1, vec![line]));
            return i + 1;
        }
        if tag == "<dt>for</dt>" {
            let next = self.lines[i + 1].clone();
            let text = next.trim().strip_prefix("<dd>").and_then(|t| t.strip_suffix("</dd>")).unwrap_or("");
            // `a built-in function object _F_ (when the method is present)`
            let (text, more) = match text.find(" (") {
                Some(at) => text.split_at(at),
                None => (text, ""),
            };
            let read = self.receiver(text);
            match (read, items.last_mut()) {
                (
                    Ok((of, alias, wording)),
                    Some(Drafted { item: Item::Algorithm(header, _), holes, words, .. }),
                ) => {
                    header.receiver = Some((of, alias));
                    holes.push((i + 1, i + 2, vec![format!("{}<dd>{{{{for}}}}{more}</dd>", indent(&next))]));
                    if wording != Wording::default() {
                        words.insert("for".to_string(), wording);
                    }
                }
                (Err(e), Some(item)) => {
                    item.whole = false;
                    self.problem(i + 1, format!("{e:#}"));
                }
                _ => self.problem(i + 1, "a receiver without a header"),
            }
            return i + 2;
        }
        if tag == "<dt>skip return checks</dt>" {
            if let Some(Drafted { item: Item::Algorithm(header, _), holes, .. }) = items.last_mut()
                && self.lines[i + 1].trim() == "<dd>true</dd>"
            {
                header.skip_return_checks = true;
                holes.push((i + 1, i + 2, vec![self.lines[i + 1].replace("true", "{{skip}}")]));
            } else {
                self.problem(i, "return checks to skip without a header");
            }
            return i + 2;
        }
        if tag == "<emu-note>" || tag.starts_with("<emu-note ") {
            // Notes are for the reader: an algorithm in one is an example or an alternative.
            return self.end_of(i, "</emu-note>");
        }
        if tag == "<emu-grammar type=\"definition\">" {
            let end = self.end_of(i, "</emu-grammar>");
            match self.productions(i + 1, end - 1, "  ") {
                Ok((productions, options)) => {
                    let hole = format!("{}  {{{{grammar{options}}}}}", indent(&line));
                    let hole = (i + 1, end - 1, vec![hole]);
                    match items.last_mut() {
                        Some(Drafted { item: Item::Extension(_, new), holes, .. }) if new.is_empty() => {
                            *new = productions;
                            holes.push(hole);
                        }
                        _ => {
                            let mut item = Drafted::new(Item::Grammar(productions));
                            item.holes.push(hole);
                            items.push(item);
                        }
                    }
                }
                Err(e) => self.problem(i, format!("{e:#}")),
            }
            return end;
        }
        if tag.starts_with("<emu-grammar>") {
            let end = self.end_of(i, "</emu-grammar>");
            let next = (end..self.lines.len()).find(|&j| !self.lines[j].trim().is_empty());
            let next = next.map_or("", |j| self.lines[j].trim());
            let errors = next == "<ul>";
            if !errors && !next.starts_with("<emu-alg") {
                return end;
            }
            match self.rule(i, end) {
                Ok((productions, hole)) => {
                    self.productions = productions.clone();
                    self.asked.borrow_mut().clear();
                    let mut item = Drafted::new(match errors {
                        true => Item::Errors(productions, vec![]),
                        false => Item::Rule(productions, vec![]),
                    });
                    item.holes.push((i, end, hole));
                    items.push(item);
                    if errors {
                        return self.errors(end, items);
                    }
                }
                Err(e) => {
                    self.problem(i, format!("{e:#}"));
                    return self.end_of(end, if errors { "</ul>" } else { "</emu-alg>" });
                }
            }
            return end;
        }
        if tag.starts_with("<emu-alg") && !tag.starts_with("<emu-alg example") {
            let end = self.end_of(i, "</emu-alg>");
            self.algorithm(i, end, items);
            return end;
        }
        if tag == "<ul>"
            && let Some(operation) = self.lines[i + 2].trim_start().strip_prefix("The ")
            && let Some((operation, _)) = operation.split_once(" of <emu-grammar>")
        {
            let operation = operation.to_string();
            let end = self.end_of(i, "</ul>");
            self.values(i + 1, end - 1, &operation, items);
            return end;
        }
        if let Some(id) = spec::attribute(tag, "id").filter(|_| tag.starts_with("<emu-table"))
            && let Some(Drafted { item: Item::Algorithm(_, steps), .. }) = items.last()
            && let Some(Line { step: Term::Node("bytype", parts), body, .. }) = steps.last()
            && parts[1].parts()[0].text() == id
            && body.is_empty()
        {
            let end = self.end_of(i, "</emu-table>");
            let item = items.last_mut().expect("just seen");
            if let Err(e) = self.cases(i, end, item) {
                item.whole = false;
                self.problem(i, format!("{e:#}"));
            }
            return end;
        }
        if let Some(id) = spec::attribute(tag, "id").filter(|_| tag.starts_with("<emu-table"))
            && let Some(table) = self.book.tables.iter().find(|table| table.id == id)
            && self.lists_members(i).is_none()
        {
            let end = self.end_of(i, "</emu-table>");
            match self.table(i, end, table) {
                Ok(item) => items.push(item),
                Err(e) => self.problem(i, format!("{e:#}")),
            }
            return end;
        }
        // `A <dfn>Matcher</dfn> is an Abstract Closure that takes two arguments …`, alone on its line or with its tags.
        let (before, inside, after) = match tag.strip_prefix("<p>").and_then(|rest| rest.strip_suffix("</p>"))
        {
            Some(inside) => ("<p>", inside, "</p>"),
            None => ("", tag, ""),
        };
        if let Some(phrase) = self.book.exact("closure", inside) {
            let mut item = Drafted::new(Item::Closure(phrase.pattern.clone()));
            item.holes.push((i, i + 1, vec![format!("{}{before}{{{{closure}}}}{after}", indent(&line))]));
            items.push(item);
            return i + 1;
        }
        // `A <dfn>CaptureRange</dfn> is a Record { [[StartIndex]], [[EndIndex]] } …`: a sentence that says what a table says of others.
        if let Some(phrase) = self.book.exact("record", tag)
            && let Term::Node("trecord", fields) = &phrase.pattern
            && let Some((_, name)) = tag.split_once("<dfn").and_then(|(_, rest)| rest.split_once('>'))
            && let Some((name, _)) = name.split_once("</dfn>")
        {
            let member = |field: &Term| {
                let [name, of] = field.parts() else { unreachable!("a field has a name and a type") };
                let name = Term::node("fieldname", vec![name.clone()]);
                Term::node("member", vec![name, of.clone(), Term::List(vec![])])
            };
            let all = fields[0].parts().iter().map(member).collect();
            let mut item = Drafted::new(Item::Members(Members {
                kind: "fields",
                of: name.to_string(),
                all,
                table: None,
            }));
            item.holes.push((i, i + 1, vec![format!("{}{{{{record}}}}", indent(&line))]));
            items.push(item);
            return i + 1;
        }
        if tag.starts_with("<emu-table") {
            let end = self.end_of(i, "</emu-table>");
            let of_objects =
                INTERNAL.iter().find(|of| spec::attribute(tag, "caption") == Some(&internal_caption(of)));
            let item = match (spec::attribute(tag, "type"), of_objects) {
                (Some("abstract methods"), _) => self.abstract_methods(i, end).map(Some),
                _ if self.lists_methods(i).is_some() => self.named_methods(i, end).map(Some),
                (_, Some(of)) => self.internal_methods(i, end, of).map(Some),
                _ => self.members(i, end),
            };
            match item {
                Ok(item) => items.extend(item),
                Err(e) => self.problem(i, format!("{e:#}")),
            }
            return end;
        }
        if tag.starts_with("<emu-alg example") || tag.starts_with("<emu-grammar") {
            return self.end_of(i, if tag.starts_with("<emu-alg") { "</emu-alg>" } else { "</emu-grammar>" });
        }
        i + 1
    }

    /// A sentence of the text, which may say something about an intrinsic object, a built-in
    /// function or a property: its lines, from the first to the one after the last, and what stands around it there.
    fn sentence(
        &mut self,
        (i, end): (usize, usize),
        open: &str,
        text: &str,
        close: &str,
        items: &mut Vec<Drafted>,
    ) {
        // In a clause that adds to another one, a sentence that is there already only shows where the changes are.
        let is_there = |clause: &String| {
            self.names
                .edition
                .get(clause)
                .is_some_and(|there| there.contains(&on_one_line(&self.lines[i..end])))
        };
        if self.adds_to.as_ref().is_some_and(is_there) {
            return;
        }
        let mut words = BTreeMap::new();
        let (sentence, aside) = split_aside(text, &self.book.asides);
        let fact = match self.words("f", &sentence, "fact", &mut words) {
            Ok(fact) => {
                if aside.is_some() {
                    words.entry("f".to_string()).or_default().aside = aside;
                }
                fact
            }
            Err(e) => {
                // What the phrasebook knows to be a remark is one. In the list of what an object is,
                // every sentence has to be a fact or a remark.
                let remark = self.book.remarks.iter().any(|start| text.starts_with(start.as_str()));
                let is_slot = |fact: &Term| fact.parts()[0].text().starts_with("slot");
                // The list under a sentence about internal slots says what their values are like.
                let listed = close == "</li>"
                    && matches!(items.last(), Some(Drafted { item: Item::Object(_, facts), .. }) if !facts.iter().all(is_slot));
                if !remark && (listed || TELLING.iter().any(|words| text.contains(words))) {
                    self.problem(i, format!("{e:#}"));
                }
                return;
            }
        };
        let (kind, args) = (fact.parts()[0].text(), fact.parts()[1].parts());
        if let ("supersedes", [Term::Node("enum", clause)]) = (kind, args) {
            let hole = (i, end, vec![format!("{}{open}{{{{{INSTEAD}}}}}{close}", indent(&self.lines[i]))]);
            let said = (clause[0].text().to_string(), hole, words.into_values().next());
            self.superseded.insert(self.clause.clone(), said);
            return;
        }
        let named = args.first().filter(|a| a.is("intrinsic")).map(|a| a.parts()[0].text().to_string());
        match (kind, named) {
            ("functionPrototype" | "objectPrototype" | "dataAttributes" | "accessorAttributes", _) => {
                if !matches!(items.last(), Some(Drafted { item: Item::Defaults(_), .. })) {
                    items.push(Drafted::new(Item::Defaults(vec![])));
                }
            }
            ("augments" | "extends", _) => items.push(Drafted::new(Item::Extension(vec![], vec![]))),
            ("meansAlso", _) => items.push(Drafted::new(Item::Defaults(vec![]))),
            ("constant", _) => {
                if !matches!(items.last(), Some(Drafted { item: Item::Constants(_), .. })) {
                    items.push(Drafted::new(Item::Constants(vec![])));
                }
            }
            ("constructor" | "object" | "is" | "nativeError", Some(name)) => {
                let same = matches!(items.last(), Some(Drafted { item: Item::Object(..), .. }));
                if !(same && kind == "is") {
                    items.push(Drafted::new(Item::Object(name, vec![])));
                }
            }
            // “Internal slots”: the clause is about those of the constructor that the one around it is about (ECMA-402).
            ("slot" | "slots", _) if items.is_empty() => {
                items.extend(self.constructor.clone().map(|name| Drafted::new(Item::Object(name, vec![]))));
            }
            ("anonymousFunction", _) => {
                let header = Header {
                    kind: Kind::Function,
                    name: args[0].parts()[0].text().to_string(),
                    params: vec![],
                    returns: None,
                    receiver: None,
                    skip_return_checks: false,
                    facts: vec![],
                };
                items.push(Drafted::new(Item::Algorithm(header, vec![])));
            }
            ("called", _) => {
                if let Some(Drafted { item: Item::Algorithm(header, _), .. }) = items.last_mut() {
                    header.params = file::called_with(args);
                }
            }
            ("value" | "see" | "accessor" | "steps", _) => {
                // The heading is the property's path; some are written as if it were a function's.
                let line = self.lines[self.heading].clone();
                let Some(title) = line.trim().strip_prefix("<h1>").and_then(|t| t.strip_suffix("</h1>"))
                else {
                    self.problem(i, "a property without a heading");
                    return;
                };
                let (path, end) = title.split_at(title.find(" (").unwrap_or(title.len()));
                let path = path.to_string();
                if kind == "see" && !path.chars().all(|c| c.is_ascii_alphanumeric() || c == '.') {
                    // “See §22.2.” in a clause about something else.
                    return;
                }
                if items.last().is_some_and(Drafted::is_only_a_header) {
                    items.pop();
                }
                let mut item = Drafted::new(Item::Property(path, vec![], vec![]));
                let heading = format!("{}<h1>{{{{property}}}}{end}</h1>", indent(&line));
                item.holes.push((self.heading, self.heading + 1, vec![heading]));
                items.push(item);
            }
            _ => {}
        }
        let Some(item) = items.last_mut() else {
            self.problem(i, format!("nothing to say it about: {text}"));
            return;
        };
        let facts = match &mut item.item {
            Item::Defaults(facts) | Item::Constants(facts) | Item::Object(_, facts) => facts,
            Item::Property(_, facts, _) | Item::Extension(facts, _) | Item::Rules(_, facts) => facts,
            Item::Algorithm(header, _) if header.kind == Kind::Function => &mut header.facts,
            _ => {
                self.problem(i, format!("nothing to say it about: {text}"));
                return;
            }
        };
        facts.push(fact);
        let place = format!("f{}", facts.len());
        item.words.extend(words.into_values().map(|wording| (place.clone(), wording)));
        // Over several lines: how many words each of them has, but for the last.
        let widths =
            self.lines[i..end - 1].iter().map(|line| format!(" {}", line.split_whitespace().count()));
        let hole =
            format!("{}{open}{{{{fact{}}}}}{close}", indent(&self.lines[i]), widths.collect::<String>());
        item.holes.push((i, end, vec![hole]));
    }

    /// A function that the text defines by an equation: a step for the value, or one for each case.
    fn equation(&mut self, start: usize, equation: &Equation) -> Result<Drafted> {
        let mut words = BTreeMap::new();
        let mut steps = Vec::new();
        for (i, value) in equation.values.iter().enumerate() {
            let place = show_path(&[i + 1]);
            let line = Line::of(self.words(&place, value, "equation", &mut words)?);
            self.reads_back(&line)?;
            steps.push(line);
        }
        let param = |name: &String| {
            Term::node("param", vec![Term::word("required"), Term::word(name), Term::node("tany", vec![])])
        };
        let header = Header {
            kind: Kind::Equation,
            name: equation.name.clone(),
            params: equation.params.iter().map(param).collect(),
            returns: None,
            receiver: None,
            skip_return_checks: false,
            facts: vec![],
        };
        let mut item = Drafted::new(Item::Algorithm(header, steps));
        item.words = words;
        let tight = if equation.is_tight { " tight" } else { "" };
        item.holes.push(match equation.lines {
            1 => {
                let line = &self.lines[start];
                let tag = line.split_inclusive('>').next().unwrap_or_default();
                (start, start + 1, vec![format!("{tag}{{{{equation{tight}}}}}</emu-eqn>")])
            }
            lines => {
                let hole = format!("{}{{{{equation{tight}}}}}", indent(&self.lines[start + 1]));
                (start + 1, start + lines - 1, vec![hole])
            }
        });
        Ok(item)
    }

    /// Productions from lines of the text, and the options of their hole.
    fn productions(&mut self, start: usize, end: usize, _deeper: &str) -> Result<(Vec<Production>, String)> {
        let first = &self.lines[start];
        let depth = first.len() - first.trim_start().len();
        let texts: Vec<String> =
            self.lines[start..end].iter().map(|l| grammar::from_html(l.get(depth..).unwrap_or(""))).collect();
        let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
        let productions = grammar::productions(&texts)?;
        let mut options = String::new();
        let kept: Vec<String> = texts
            .windows(2)
            .filter(|pair| pair[0] == grammar::KEEP_FORMAT)
            .filter_map(|pair| pair[1].split([' ', '[']).next().map(str::to_string))
            .collect();
        if !kept.is_empty() {
            options += &format!(" keep={}", kept.join(","));
        }
        // `=>` of an arrow function, and `&lt;U+0009>`.
        if self.lines[start..end].iter().any(|l| l.contains("`=>`") || l.trim().ends_with(">")) {
            options += " bare";
        }
        Ok((productions, options))
    }

    /// The productions of a rule, and its lines in the layout.
    fn rule(&mut self, start: usize, end: usize) -> Result<(Vec<Production>, Vec<String>)> {
        let line = &self.lines[start].clone();
        if end == start + 1 {
            let text = line
                .trim()
                .strip_prefix("<emu-grammar>")
                .and_then(|t| t.strip_suffix("</emu-grammar>"))
                .context("a grammar that shares its line")?;
            let productions = grammar::productions(&[&grammar::from_html(text)])?;
            let bare = if text.contains("`=>`") { " bare" } else { "" };
            return Ok((
                productions,
                vec![format!("{}<emu-grammar>{{{{rule{bare}}}}}</emu-grammar>", indent(line))],
            ));
        }
        ensure!(line.trim() == "<emu-grammar>", "a grammar that starts on its tag's line");
        let (productions, _) = self.productions(start + 1, end - 1, "  ")?;
        // In the notation, a rule has a line for each alternative.
        let productions: Vec<Production> = productions.into_iter().flat_map(Production::apart).collect();
        let depth = indent(&self.lines[start + 1]).len();
        let text: Vec<&str> =
            self.lines[start + 1..end - 1].iter().map(|l| l.get(depth..).unwrap_or("")).collect();
        let styles = ["", "lines", "block", "bare", "lines bare", "block bare"];
        let style =
            styles.iter().find(|style| rule_text(&productions, style).is_ok_and(|shown| shown == text));
        let hole = match style.context("a grammar in a shape no style prints")? {
            &"" => "{{rule}}".to_string(),
            style => format!("{{{{rule {style}}}}}"),
        };
        Ok((
            productions,
            vec![line.clone(), format!("{}  {hole}", indent(line)), self.lines[end - 1].clone()],
        ))
    }

    /// The heading of a clause: the header of an algorithm, or a title.
    fn heading(&mut self, start: usize, end: usize, clause_tag: &str, items: &mut Vec<Drafted>) {
        let line = self.lines[start].clone();
        let Some(kind) = spec::attribute(clause_tag, "type") else {
            let shorthand =
                self.lines.get(end).is_some_and(|l| l.contains(" is a shorthand for a sequence of "));
            if shorthand {
                match self.header(start, end, Kind::Shorthand) {
                    Ok(item) => items.push(item),
                    Err(e) => self.problem(start, format!("{e:#}")),
                }
                return;
            }
            // `JSON.rawJSON ( _text_ )` has no type, but it has steps, and so has `%ErrorCaptureStackTraceGetter% ( )`.
            let title = names::linked(line.trim().trim_start_matches("<h1>").trim_end_matches("</h1>")).1;
            let is_clause = |l: &&String| {
                let tags = ["<emu-clause", "</emu-clause", "<emu-annex", "</emu-annex"];
                tags.iter().any(|tag| l.trim().starts_with(tag))
            };
            let mut own = self.lines[end..].iter().take_while(|l| !is_clause(l));
            if (title.contains('.') || title.starts_with('%'))
                && (title.ends_with(" )") || file::is_accessor(title))
                && own.any(|l| l.trim() == "<emu-alg>")
            {
                match self.header(start, end, Kind::Function) {
                    Ok(item) => items.push(item),
                    Err(e) => self.problem(start, format!("{e:#}")),
                }
                return;
            }
            let Some((_, name)) = title.split_once(" Semantics: ") else { return };
            let in_annex = clause_tag.starts_with("<emu-annex");
            let has_rules = own.any(|l| l.trim() == "<emu-alg>" || l.contains(" substituted for |"));
            if in_annex && name.ends_with(" )") && has_rules {
                // Other steps for an operation of the main text.
                match self.header(start, end, Kind::Redefinition) {
                    Ok(item) => items.push(item),
                    Err(e) => self.problem(start, format!("{e:#}")),
                }
            } else if ["Evaluation", "MV"].contains(&name)
                || (in_annex && has_rules && self.names.has_rules(name))
            {
                // More rules of an operation that another clause declares.
                let mut item = Drafted::new(Item::Rules(name.to_string(), vec![]));
                let line = line.replace(&format!(" {name}</h1>"), " {{rules}}</h1>");
                item.holes.push((start, end, vec![line]));
                items.push(item);
            }
            return;
        };
        // `sdo` is short for what a text can also write out.
        let kind = if kind == "syntax-directed operation" { "sdo" } else { kind };
        let Some((kind, ..)) = KINDS.iter().find(|(_, _, name)| *name == kind) else {
            self.problem(start, format!("no clause type `{kind}`"));
            return;
        };
        match self.header(start, end, *kind) {
            Ok(item) => items.push(item),
            Err(e) => self.problem(start, format!("{e:#}")),
        }
    }

    fn header(&mut self, start: usize, end: usize, kind: Kind) -> Result<Drafted> {
        let line = self.lines[start].clone();
        // A heading can also have its one line between the lines of its tags.
        let is_apart = end == start + 3 && line.trim() == "<h1>";
        let one_line = end == start + 1 || is_apart;
        let second = self.lines[start + 1].clone();
        let last = self.lines[end.saturating_sub(2)].clone();
        let text = match one_line && !is_apart {
            true => {
                line.trim().strip_prefix("<h1>").and_then(|t| t.strip_suffix("</h1>")).context("a heading")?
            }
            false => second.trim(),
        };
        let (link, text, end_of_link) = names::linked(text);
        let of = ["Static Semantics: ", "Runtime Semantics: "].into_iter().find(|p| text.starts_with(p));
        let of = of.unwrap_or("");
        let (prefix, text) = (format!("{link}{of}"), &text[of.len()..]);
        if kind == Kind::Sdo && one_line && !text.contains('(') {
            // More rules for an operation defined elsewhere.
            let mut item = Drafted::new(Item::Rules(text.to_string(), vec![]));
            let hole = format!("{}<h1>{prefix}{{{{rules}}}}{end_of_link}</h1>", indent(&line));
            item.holes.push((start, end, vec![hole]));
            return Ok(item);
        }
        // The phrasebook knows the types of an operation whose heading has none.
        if one_line
            && let Some(known) = self.book.headers.iter().find(|(known, named)| {
                known.kind == kind && text == crate::layout::names_of(known, named.as_deref())
            })
        {
            let (known, named) = known;
            let mut item = Drafted::new(Item::Algorithm(known.clone(), vec![]));
            let named = named.as_ref().map(|named| format!(" {named}")).unwrap_or_default();
            let hole = format!("{}<h1>{prefix}{{{{header names{named}}}}}{end_of_link}</h1>", indent(&line));
            item.holes.push((start, end, vec![hole]));
            return Ok(item);
        }
        let category = params_of(kind);
        let mut words = BTreeMap::new();
        let mut params = Vec::new();
        let mut options = String::new();
        let name;
        let returns;
        if one_line && kind == Kind::Function && file::is_accessor(text) {
            name = text.to_string();
            returns = "";
        } else if one_line {
            let open = text.find('(').context("no parameters")?;
            // The type of the result can have parentheses too.
            let close = text.find("): ").or_else(|| text.rfind(')')).context("no parameters")?;
            name = text[..open].trim_end().to_string();
            let mut optional = false;
            for (i, param) in text[open + 1..close].split(',').enumerate() {
                // `( _a_ [ , _b_ [ , _c_ ] ] )`, `( [ _a_ ] )`
                let param = param.trim();
                optional |= param.starts_with('[');
                let param = param.trim_matches(['[', ']', ' ']);
                if !param.is_empty() {
                    let place = format!("p{}", i + 1);
                    let mut term = self.words(&place, param, category, &mut words)?;
                    ensure!(
                        category != "param" || term.parts().len() > 2,
                        "{param} has no type: `[headers]` of the phrasebook can say it"
                    );
                    if optional && let Term::Node(_, parts) = &mut term {
                        parts[0] = Term::word("optional");
                    }
                    params.push(term);
                }
                // What stands after a `[` at the end of the piece before is optional.
                optional = optional
                    || text[open + 1..close].split(',').nth(i).is_some_and(|p| p.trim_end().ends_with('['));
            }
            returns = &text[close + 1..];
        } else {
            name = text.strip_suffix(" (").context("no parameters")?.to_string();
            for (i, j) in (start + 2..end - 2).enumerate() {
                let line = self.lines[j].clone();
                let param = match line.trim().strip_suffix(',') {
                    Some(param) => param,
                    None if j + 3 == end => {
                        options += " open";
                        line.trim()
                    }
                    None => bail!("a parameter without comma"),
                };
                params.push(self.words(&format!("p{}", i + 1), param, category, &mut words)?);
            }
            if !params.is_empty() && indent(&self.lines[start + 2]) == indent(&second) {
                options += " flat";
            }
            returns = last.trim().strip_prefix(')').context("no end of the parameters")?;
        }
        let returns = match returns.strip_prefix(": ") {
            Some(text) => Some(self.words("returns", text, "type", &mut words)?),
            None => {
                ensure!(returns.is_empty(), "after the parameters: `{returns}`");
                None
            }
        };
        let header =
            Header { kind, name, params, returns, receiver: None, skip_return_checks: false, facts: vec![] };

        // The notation must be able to say it.
        ensure!(file::header(&file::show_header(&header))? == header, "a header the notation can not say");
        let mut item = Drafted::new(Item::Algorithm(header, vec![]));
        item.words = words;
        item.holes.push(match one_line {
            _ if is_apart => {
                (start + 1, end - 1, vec![format!("{}{prefix}{{{{header line}}}}", indent(&second))])
            }
            true => {
                let hole = format!("{}<h1>{prefix}{{{{header}}}}{end_of_link}</h1>", indent(&line));
                (start, end, vec![hole])
            }
            false => {
                (start + 1, end - 1, vec![format!("{}  {prefix}{{{{header{options}}}}}", indent(&line))])
            }
        });
        Ok(item)
    }

    fn receiver(&self, text: &str) -> Result<(Term, Option<String>, Wording)> {
        let (text, alias) = match text.rsplit_once(" _") {
            Some((text, alias)) => (text, Some(alias.strip_suffix('_').context("an alias")?.to_string())),
            None => (text, None),
        };
        let mut words = BTreeMap::new();
        let of = self.words("for", text, "type", &mut words)?;
        Ok((of, alias, words.remove("for").unwrap_or_default()))
    }

    /// Read a text, and note its wording at `place` when it is not the usual one.
    fn words(
        &self,
        place: &str,
        text: &str,
        category: &str,
        words: &mut BTreeMap<String, Wording>,
    ) -> Result<Term> {
        let mut readings: Vec<Term> = Vec::new();
        for (before, _) in text.match_indices("| is present").chain(text.match_indices("| is not present")) {
            let name = text[..before].rsplit('|').next().unwrap_or_default();
            self.asked.borrow_mut().insert(name.to_string());
        }
        let read = match self.book.exact(category, text) {
            Some(phrase) => vec![phrase.pattern.clone()],
            None => read::read(self.book, self.names, category, text)?,
        };
        for reading in read {
            let reading = self.symbols(&reading, false, &self.tested)?;
            if !readings.contains(&reading) {
                readings.push(reading);
            }
        }
        let Some(first) = readings.first() else { bail!("no reading as {category}: {text}") };
        if readings.len() > 1 {
            let shown: Vec<String> = readings.iter().map(print::any).collect();
            bail!("several readings as {category}: {text}\n      {}", shown.join("\n      "));
        }
        let Some(choices) = self.book.solve(first, category, text) else {
            bail!("reads as `{}` but is not printed so: {text}", print::any(first));
        };
        if !choices.is_empty() {
            words.insert(place.to_string(), Wording { choices, ..Wording::default() });
        }
        Ok(first.clone())
    }

    /// What `|X|` is in the steps of a rule (§5.2.2): the part of the production, when every production
    /// of the rule has one; else the Parse Node that the rule is for, when it is an instance of `X`;
    /// else the `X` of a node that was just tested to have one; else a grammar symbol.
    fn named(&self, name: &str, tested: &[(Term, Production)]) -> Result<Term> {
        let has = |p: &Production| {
            let with = |a: &grammar::Alternative| a.symbols.iter().any(|s| s.nonterminal() == Some(name));
            p.each().iter().filter(|a| with(a)).count()
        };
        let with: usize = self.productions.iter().map(has).sum();
        let all: usize = self.productions.iter().map(|p| p.each().len()).sum();
        let word = Term::word(name);
        if with > 0 && with == all {
            return Ok(Term::node("child", vec![word, Term::word("")]));
        }
        if all > 0 && self.productions.iter().all(|p| p.name == name) {
            return Ok(Term::node("thisnode", vec![word]));
        }
        if with > 0 {
            // “If |BindingIdentifier| is present and …”
            let asked = self.asked.borrow().contains(name);
            ensure!(asked, "{with} of the {all} productions of the rule have a |{name}|");
            return Ok(Term::node("child", vec![word, Term::word("")]));
        }
        let symbol = Term::node("symbol", vec![word]);
        Ok(match tested.iter().rev().find(|(_, p)| has(p) > 0) {
            Some((of, _)) => {
                Term::node("prim", vec![Term::word("childOf"), Term::List(vec![symbol, of.clone()])])
            }
            None => symbol,
        })
    }

    /// Say what each `|X|` of a reading is: the text writes them all the same way. `plain` where only a
    /// grammar symbol can stand.
    fn symbols(&self, term: &Term, plain: bool, tested: &[(Term, Production)]) -> Result<Term> {
        let all = |parts: &[Term], plain: bool| -> Result<Vec<Term>> {
            parts.iter().map(|p| self.symbols(p, plain, tested)).collect()
        };
        let one = |term: &Term, plain: bool| self.symbols(term, plain, tested);
        Ok(match term {
            Term::Node("child", parts) if parts[1].text().is_empty() => match plain {
                true => Term::node("symbol", vec![parts[0].clone()]),
                false => self.named(parts[0].text(), tested)?,
            },
            Term::Node(head @ ("ifthen" | "ifthenelse" | "elseifthen" | "when"), parts) => {
                let condition = one(&parts[0], false)?;
                let mut holds = tested.to_vec();
                tests_in(&condition, &mut holds)?;
                let mut new = vec![condition, self.symbols(&parts[1], false, &holds)?];
                new.extend(all(&parts[2..], false)?);
                Term::Node(head, new)
            }
            Term::Node("text", parts) if plain => Term::node("terminal", parts.clone()),
            // `_symbol_ is |X|`, in Contains.
            Term::Node(head @ ("is" | "isoneof"), parts)
                if parts[0] == Term::node("var", vec![Term::word("symbol")]) =>
            {
                Term::Node(head, vec![parts[0].clone(), one(&parts[1], true)?])
            }
            Term::Node("sdo", parts) if parts[0].text() == "Contains" => {
                Term::node("sdo", vec![parts[0].clone(), one(&parts[1], plain)?, one(&parts[2], true)?])
            }
            Term::Node(head, parts) => Term::Node(head, all(parts, plain)?),
            Term::List(parts) => Term::List(all(parts, plain)?),
            Term::Word(_) | Term::Meta(_) => term.clone(),
        })
    }

    /// The steps between the tags at `start` and `end - 1`, for the item before them.
    fn algorithm(&mut self, start: usize, end: usize, items: &mut [Drafted]) {
        let Some(item) = items.last_mut() else {
            self.problem(start, "steps of nothing");
            return;
        };
        if let Item::Algorithm(header, _) = &item.item
            && header.kind == Kind::Shorthand
            && end == start + 3
            && self.lines[start + 1].trim().starts_with(&format!("1. {}(", header.name))
        {
            // How the shorthand is used.
            item.holes.push((
                start + 1,
                end - 1,
                vec![format!("{}{{{{use}}}}", indent(&self.lines[start + 1]))],
            ));
            return;
        }
        let steps_of = match &item.item {
            Item::Algorithm(_, steps) | Item::Rule(_, steps) | Item::Property(_, _, steps) => steps,
            _ => {
                self.problem(start, "steps of nothing");
                return;
            }
        };
        if !steps_of.is_empty() {
            self.problem(start, "more steps for the same item");
            return;
        }
        let set = |item: &mut Drafted, steps: Vec<Line>| match &mut item.item {
            Item::Algorithm(_, old) | Item::Rule(_, old) | Item::Property(_, _, old) => *old = steps,
            _ => unreachable!("just matched"),
        };
        if self.lines[start].trim() != "<emu-alg>" {
            set(item, missing());
            self.problem(start, format!("steps under `{}`", self.lines[start].trim()));
            return;
        }
        let depth = indent(&self.lines[start]).len() + 2;
        let mut words = BTreeMap::new();
        let mut at = start + 1;
        let (steps, whole) = self.steps(&mut at, end - 1, depth, &mut vec![], &mut words);
        let item = items.last_mut().expect("just seen");
        if at != end - 1 {
            self.problem(at, "a line that is not a step");
        }
        if !whole || at != end - 1 {
            set(item, missing());
            return;
        }
        item.words.extend(words);
        item.holes.push((start + 1, end - 1, vec![format!("{}{{{{steps}}}}", " ".repeat(depth))]));
        set(item, steps);
    }

    /// Rules written as a list of values: `The MV of <emu-grammar>A :: b</emu-grammar> is 1.`
    fn values(&mut self, start: usize, end: usize, operation: &str, items: &mut Vec<Drafted>) {
        let mut i = start;
        while i < end {
            let text = self.lines[i + 1].clone();
            if self.lines[i].trim() != "<li>" || self.lines[i + 2].trim() != "</li>" {
                self.problem(i, "a value over several lines");
                return;
            }
            match self.value(text.trim(), operation) {
                Ok((mut item, options)) => {
                    let hole = format!("{}{{{{value{options}}}}}", indent(&text));
                    item.holes.push((i + 1, i + 2, vec![hole]));
                    items.push(item);
                }
                Err(e) => self.problem(i + 1, format!("{e:#}")),
            }
            i += 3;
        }
    }

    fn value(&mut self, text: &str, operation: &str) -> Result<(Drafted, String)> {
        let mut rest =
            text.strip_prefix(&format!("The {operation} ")).context("a value of something else")?;
        let mut grammars = Vec::new();
        while let Some(more) = rest.strip_prefix("of <emu-grammar>") {
            let (grammar, after) = more.split_once("</emu-grammar> ").context("a grammar without end")?;
            grammars.push(grammar);
            rest = after.strip_prefix("or ").unwrap_or(after);
        }
        let texts: Vec<String> = grammars.iter().map(|g| grammar::from_html(g)).collect();
        let mut productions = Vec::new();
        for text in &texts {
            productions.extend(grammar::productions(&[text])?);
        }
        let options = ["", " bare"];
        let options =
            options.iter().find(|o| rule_text(&productions, o).is_ok_and(|shown| shown == grammars));
        let options = options.context("a grammar in a shape no style prints")?;
        self.productions = productions.clone();
        let mut words = BTreeMap::new();
        let step = self.words("1", rest, "value", &mut words)?;
        let lines = vec![Line { label: None, step, body: vec![] }];
        self.reads_back(&lines[0])?;
        let mut item = Drafted::new(Item::Rule(productions, lines));
        item.words = words;
        Ok((item, options.to_string()))
    }

    /// Whether the notation says a line as it was read.
    fn reads_back(&self, line: &Line) -> Result<()> {
        let mut shown = String::new();
        print::lines(std::slice::from_ref(line), 0, &mut shown);
        let lines: Vec<&str> = shown.lines().collect();
        let again = file::steps(&lines, 1, 0).context("the notation does not read it back")?;
        ensure!(again == std::slice::from_ref(line), "the notation reads it back differently: {shown}");
        Ok(())
    }

    /// The steps for each type of a value, which the last step of an algorithm looks up in a table.
    fn cases(&mut self, start: usize, end: usize, of: &mut Drafted) -> Result<()> {
        let mut rows: Vec<Vec<Cell>> = Vec::new();
        for i in start..end {
            match self.lines[i].trim() {
                "<tr>" => rows.push(vec![]),
                "<td>" => rows.last_mut().context("a cell outside a row")?.push(Cell::at(&self.lines, i)?),
                _ => {}
            }
        }
        rows.retain(|row| !row.is_empty());
        let Item::Algorithm(_, steps) = &mut of.item else { bail!("cases of no algorithm") };
        let mut words = BTreeMap::new();
        let mut holes = Vec::new();
        let mut cases = Vec::new();
        for (i, row) in rows.iter().enumerate() {
            let [key, result] = row.as_slice() else { bail!("a row with {} cells", row.len()) };
            holes.push((key.line, key.line + 1, vec![format!("{}{{{{key}}}}{}", key.before, key.after)]));
            let mut path = vec![steps.len(), i + 1];
            let body = if result.text == "<emu-alg>" {
                let close = self.end_of(result.line, "</emu-alg>") - 1;
                let depth = indent(&self.lines[result.line]).len() + 2;
                let mut at = result.line + 1;
                let (body, whole) = self.steps(&mut at, close, depth, &mut path, &mut words);
                ensure!(whole && at == close, "steps that can not be read in a cell");
                holes.push((
                    result.line + 1,
                    close,
                    vec![format!("{}{{{{cell steps}}}}", " ".repeat(depth))],
                ));
                body
            } else {
                path.push(1);
                let line = Line::of(self.words(&show_path(&path), &result.text, "line", &mut words)?);
                self.reads_back(&line)?;
                let hole = format!("{}{{{{cell}}}}{}", result.before, result.after);
                holes.push((result.line, result.line + 1, vec![hole]));
                vec![line]
            };
            let case = Term::node("case", vec![Term::word(&key.text)]);
            cases.push(Line { label: None, step: case, body });
        }
        let last = steps.last_mut().context("no step")?;
        last.body = cases;
        self.reads_back(last)?;
        of.words.extend(words);
        of.holes.extend(holes);
        Ok(())
    }

    /// The headings of a table, and its other rows with a cell for each column; none where one from above reaches down.
    fn rows(&self, start: usize, end: usize) -> Result<(Vec<String>, Vec<Row>)> {
        let headings = self.headings(start, end)?;
        let mut rows: Vec<Row> = Vec::new();
        // How many more rows the last cell of each column reaches down.
        let mut below = vec![0; headings.len()];
        for i in start..end {
            let tag = self.lines[i].trim();
            if tag == "<tr>" || tag.starts_with("<tr ") {
                rows.push(vec![]);
            } else if tag.starts_with("<td") {
                let row = rows.last_mut().context("a cell outside a row")?;
                while below.get(row.len()).is_some_and(|more| *more > 0) {
                    below[row.len()] -= 1;
                    row.push(None);
                }
                let cell = Cell::at(&self.lines, i)?;
                *below.get_mut(row.len()).context("more cells than headings")? = cell.height - 1;
                row.push(Some(cell));
            } else if tag == "</tr>"
                && let Some(row) = rows.last_mut()
                && !row.is_empty()
            {
                while row.len() < headings.len() {
                    let more = &mut below[row.len()];
                    *more = more.checked_sub(1).context("a row with too few cells")?;
                    row.push(None);
                }
            }
        }
        rows.retain(|row| !row.is_empty());
        Ok((headings, rows))
    }

    /// The essential internal methods of objects, from the table with their signatures (§6.1.7.2).
    fn internal_methods(&mut self, start: usize, end: usize, of: &str) -> Result<Drafted> {
        let caption = internal_caption(of);
        let mut holes =
            vec![(start, start + 1, vec![self.lines[start].replacen(&caption, "{{internal}}", 1)])];
        let mut words = BTreeMap::new();
        let mut methods = Vec::new();
        for (i, row) in self.rows(start, end)?.1.iter().enumerate() {
            let [Some(called), Some(cell), ..] = row.as_slice() else { bail!("a method without signature") };
            holes.extend([called.hole("{{name}}"), cell.hole("{{signature}}")]);
            let place = format!("h{}", i + 1);
            let mut kinds = |text: &str| -> Result<Term> {
                let mut one = |text: &str| self.words(&place, text, "signature", &mut words);
                match text.contains(" | ") {
                    true => {
                        let all = text.split(" | ").map(one).collect::<Result<Vec<_>>>()?;
                        Ok(Term::node("teither", vec![Term::List(all)]))
                    }
                    false => one(text),
                }
            };
            let of = cell.text.strip_prefix('(').and_then(|text| text.split_once(") <b>→</b> "));
            let (inside, returns) = of.with_context(|| format!("not a signature: {}", cell.text))?;
            let param = |text: &str| -> Result<Term> {
                let (called, kind) = match text.strip_prefix('_').and_then(|text| text.strip_suffix('_')) {
                    Some(called) => (called, Term::node("tany", vec![])),
                    None => ("_", kinds(text)?),
                };
                Ok(Term::node("param", vec![Term::word("required"), Term::word(called), kind]))
            };
            let params = match inside.trim() {
                "" => vec![],
                inside => inside.split(", ").map(param).collect::<Result<_>>()?,
            };
            methods.push(Header {
                kind: Kind::Internal,
                name: called.text.clone(),
                params,
                returns: Some(kinds(returns)?),
                receiver: None,
                skip_return_checks: false,
                facts: vec![],
            });
        }
        let mut item = Drafted::new(Item::Abstract(of.to_string(), methods));
        (item.holes, item.words) = (holes, words);
        Ok(item)
    }

    /// What the Records of a schema, the objects of a kind and so on have, when that is what the table is about.
    fn members(&mut self, start: usize, end: usize) -> Result<Option<Drafted>> {
        let Some((at, caption, (kind, of, template))) = self.lists_members(start) else { return Ok(None) };
        let (headings, rows) = self.rows(start, end)?;
        let mut words = BTreeMap::new();
        let tag = self.lines[at].replacen(&caption, &format!("{{{{members {template}}}}}"), 1);
        let mut holes = vec![(at, at + 1, vec![tag])];
        let mut all = Vec::new();
        let id = spec::attribute(&self.lines[start], "id");
        let looked = self.book.tables.iter().find(|table| Some(table.id.as_str()) == id);
        // The cells of the other columns that steps look at.
        let mut cells: Vec<Term> = Vec::new();
        for (i, row) in rows.iter().enumerate() {
            let place = format!("m{}", i + 1);
            let called = row[0].as_ref().context("a member without name")?;
            let column = |of: &str| {
                let of: &[&str] = match of {
                    "only" => &[
                        "Values of the [[Kind]] field for which it is present",
                        "Types of property for which it is present",
                    ],
                    "type" => &["Value", "Value Type", "Type", "Value Domain", "Result"],
                    "default" => &["Default Value"],
                    _ => &[],
                };
                headings.iter().position(|heading| of.contains(&heading.as_str()))
            };
            let cell = |of: &str| column(of).and_then(|at| row[at].as_ref());
            let name = member_name(&called.text).with_context(|| format!("not a member: {}", called.text))?;
            let is_same = column("type").is_some_and(|at| row[at].is_none());
            holes.push(called.hole(if is_same { "{{name same}}" } else { "{{name}}" }));
            let mut only = Vec::new();
            if let Some(cell) = cell("only") {
                only = only_of(kind, &cell.text)
                    .with_context(|| format!("not what a member is for: {}", cell.text))?;
                holes.push(cell.hole("{{only}}"));
            }
            let mut of = Term::node("tany", vec![]);
            if is_same {
                let above: &Term = all.last().context("no member above this one")?;
                of = above.parts()[1].clone();
            } else if kind != "components" && column("type").is_some() {
                let cell = cell("type").context("no column with the types")?;
                of = self.words(&place, &cell.text, type_of(kind), &mut words)?;
                holes.push(cell.hole("{{type}}"));
            }
            if let Some(cell) = cell("default") {
                let value = self.words(&format!("{place}d"), &cell.text, "atom", &mut words)?;
                of = Term::node("tdefault", vec![of, value]);
                holes.push(cell.hole("{{default}}"));
            }
            let mut own = vec![name.clone()];
            for (j, &column) in looked.iter().flat_map(|table| &table.columns).enumerate().skip(1) {
                let cell = row[column].as_ref().context("a cell that reaches down")?;
                let (term, hole) = self.cell(cell, (i, j), None, false, &mut words)?;
                own.push(term);
                holes.push(hole);
            }
            cells.push(Term::node("row", own));
            all.push(Term::node("member", vec![name, of, Term::List(only)]));
        }
        // `Field`, `Meaning`: a table that says what each field is there for, and nothing of types.
        let has_only_meanings = headings.len() == 2 && headings[1] == "Meaning";
        ensure!(
            all.iter().any(|member| !member.parts()[1].is("tany"))
                || matches!(kind, "slots" | "components")
                || looked.is_some()
                || has_only_meanings,
            "no column with the types"
        );
        let table = looked.map(|looked| {
            let named = |&column: &usize| headings.get(column).cloned();
            let columns = looked.columns.iter().map(named).collect::<Option<_>>();
            Ok::<_, anyhow::Error>(file::Table {
                id: looked.id.clone(),
                columns: columns.context("a table without that column")?,
                rows: cells,
            })
        });
        let mut item = Drafted::new(Item::Members(Members { kind, of, all, table: table.transpose()? }));
        (item.holes, item.words) = (holes, words);
        Ok(Some(item))
    }

    /// The caption of a table that lists members, with its line and what it says that it lists. It is an attribute of the table, or
    /// stands on a line of its own.
    fn lists_members(&self, start: usize) -> Option<(usize, String, (&'static str, String, String))> {
        let own = || {
            let line = self.lines.get(start + 1)?.trim();
            Some((start + 1, line.strip_prefix("<emu-caption>")?.strip_suffix("</emu-caption>")?))
        };
        let of_tag = spec::attribute(&self.lines[start], "caption").map(|caption| (start, caption));
        let (at, caption) = of_tag.or_else(own)?;
        Some((at, caption.to_string(), self.caption(caption)?))
    }

    /// What the clause that starts on a line does to one of the edition: its id or an old one is that clause's, its heading links to it, or
    /// one of its sentences says that it takes the place of that one. Where it leaves out what stays, `[...]`, it adds; so does one with
    /// rows of a table and no headings.
    fn of_edition(&self, start: usize, id: &str) -> Result<Option<Of>> {
        if let Some((clause, ..)) = self.superseded.get(id) {
            ensure!(self.names.edition.contains_key(clause), "the edition has no {clause}");
            return Ok(Some(Of { clause: clause.clone(), adds: false, is_said: true }));
        }
        let tag = &self.lines[start];
        let ids = spec::attribute(tag, "id").into_iter();
        let ids = ids.chain(spec::old_ids(tag));
        let heading = self.lines[start..].iter().take(6).find_map(|line| line.trim().strip_prefix("<h1>"));
        let link = heading.and_then(|heading| spec::attribute(names::linked(heading).0, "href"));
        let link = link.and_then(|link| link.split_once('#')).map(|(_, id)| id);
        if let Some(gone) =
            link.filter(|id| !self.names.edition.is_empty() && !self.names.edition.contains_key(*id))
        {
            bail!("the heading leads to {gone}, which the edition does not have");
        }
        let ids = ids.chain(link);
        let mut known: Vec<&str> = ids.filter(|id| self.names.edition.contains_key(*id)).collect();
        known.dedup();
        // One that has its own place there can have taken in what was elsewhere, which goes (`Edition::taken_away`).
        if spec::attribute(tag, "id").is_some_and(|own| known.first() == Some(&own)) {
            known.truncate(1);
        }
        let clause = match known.as_slice() {
            [] => return Ok(None),
            [one] => one.to_string(),
            several => bail!("a clause in the place of several: {}", several.join(", ")),
        };
        let mut depth = 0;
        let mut own = Vec::new();
        for line in &self.lines[start..] {
            let line = line.trim();
            depth += i32::from(line.starts_with("<emu-clause") || line.starts_with("<emu-annex"));
            depth -= i32::from(line == "</emu-clause>" || line == "</emu-annex>");
            match depth {
                0 => break,
                1 => own.push(line),
                _ => {}
            }
        }
        let has = |start: &str| own.iter().any(|line| line.starts_with(start));
        let adds = has("<p>[...]</p>") || (has("<emu-table") && !has("<th>") && !has("<th "));
        Ok(Some(Of { clause, adds, is_said: false }))
    }

    /// What a table with this caption lists, of what, and the caption with `*` for its name.
    fn caption(&self, caption: &str) -> Option<(&'static str, String, String)> {
        let forms = [
            ("attributes", "Attributes of an Object ", ""),
            ("components", "State Components for All ", "s"),
            ("components", "Additional State Components for ", "s"),
            ("slots", "Internal Slots of ", " Instances"),
            ("slots", "Internal Slots of ", "s"),
            ("fields", "Additional Fields of ", "s"),
            ("fields", "", " Event Fields"),
            ("fields", "", " Record Fields"),
            ("fields", "", " Fields"),
            ("properties", "", " Required Properties"),
            ("optional properties", "", " Optional Properties"),
            ("properties", "", " Properties"),
            ("results", "", " Operations"),
            ("fields", "", ""),
        ];
        // One that the phrasebook knows as a whole.
        if let Some((of, _)) = self.book.captions.iter().find(|(_, known)| known == caption)
            && let Some((kind, name)) =
                MEMBERS.iter().find_map(|kind| Some((*kind, of.strip_prefix(kind)?.trim_start())))
        {
            return Some((kind, name.to_string(), format!("= {caption}")));
        }
        // The name with the capitals that it has in a sentence.
        let known = |kind: &str, shown: &str| {
            let types = self.book.phrases.iter().filter(|phrase| phrase.category == "kind");
            let types = types
                .filter(|phrase| phrase.pattern.is("tname"))
                .map(|phrase| phrase.pattern.parts()[0].text());
            let mut names = types.chain(self.book.members.iter().map(String::as_str));
            names.find(|name| in_caption(kind, name) == shown).map(str::to_string)
        };
        forms.iter().find_map(|(kind, before, after)| {
            let shown = caption.strip_prefix(before)?.strip_suffix(after)?;
            let name = match known(kind, shown) {
                Some(name) => name,
                // `Iterator Record Fields`: the Record's own name has the word, too. A caption without any other word is the name.
                None if *after == " Record Fields" || before.is_empty() && after.is_empty() => return None,
                None => shown.to_string(),
            };
            let is_interface = kind.ends_with("properties");
            (is_interface == name.ends_with(" interface")).then(|| (*kind, name, format!("{before}*{after}")))
        })
    }

    /// What the table that starts on a line is about when its caption says that it has the abstract methods of some Records and nothing else does: “Abstract
    /// Methods of Module Records”.
    fn lists_methods(&self, start: usize) -> Option<String> {
        let caption = spec::attribute(&self.lines[start], "caption")?;
        caption.strip_prefix("Abstract Methods of ")?.strip_suffix('s').map(str::to_string)
    }

    /// The methods of such a table, as older editions have it: names with parameters and no types, `ResolveExport(_exportName_ [, _resolveSet_])`. The phrasebook knows
    /// the header of each (`[headers]`).
    fn named_methods(&mut self, start: usize, end: usize) -> Result<Drafted> {
        let of = self.lists_methods(start).context("no caption")?;
        // The first cell of each row, whatever the row has more: a cell without a heading is there, too.
        let tags: Vec<&str> = self.lines[..end].iter().map(|line| line.trim()).collect();
        let first = (start..end).filter(|&i| tags[i].starts_with("<td") && tags[i - 1].starts_with("<tr"));
        let first = first.map(|i| Cell::at(&self.lines, i)).collect::<Result<Vec<_>>>()?;
        let tag = self.lines[start].replacen(&format!("Methods of {of}s\""), "Methods of {{abstract}}s\"", 1);
        let mut holes = vec![(start, start + 1, vec![tag])];
        let mut methods = Vec::new();
        for cell in &first {
            let named = |(known, named): &(Header, Option<String>)| {
                known.kind == Kind::Method && named.as_deref().unwrap_or("") == cell.text
            };
            let known = self.book.headers.iter().find(|one| named(one));
            let (known, _) = known.with_context(|| {
                format!("`{}` is no header of a method in `[headers]` of the phrasebook", cell.text)
            })?;
            methods.push(known.clone());
            holes.push(cell.hole("{{method named}}"));
        }
        let mut item = Drafted::new(Item::Abstract(of, methods));
        item.holes = holes;
        Ok(item)
    }

    /// The abstract methods of the Records of a schema.
    fn abstract_methods(&mut self, start: usize, end: usize) -> Result<Drafted> {
        let several = spec::attribute(&self.lines[start], "of").context("methods of nothing")?.to_string();
        let of = several.strip_suffix('s').context("methods of one Record")?.to_string();
        let tag = self.lines[start].replacen(&format!(" of=\"{several}\""), " of=\"{{abstract}}s\"", 1);
        let (_, rows) = self.rows(start, end)?;
        let mut item = Drafted::new(Item::Abstract(of, vec![]));
        item.holes.push((start, start + 1, vec![tag]));
        let mut methods = Vec::new();
        for (i, row) in rows.iter().enumerate() {
            let cell = row[0].as_ref().context("a method without header")?;
            let line = cell.line;
            // `<td>HasThisBinding ( ): a Boolean</td>`, or on lines like a heading.
            let (one, end) = match cell.after.is_empty() {
                true => (false, self.end_of(line, "</td>") - 1),
                false => (true, line + 1),
            };
            let text = if one { format!("<h1>{}</h1>", cell.text) } else { String::new() };
            let old = one.then(|| std::mem::replace(&mut self.lines[line], text));
            // A heading has its tag before it and after it.
            let (from, to) = if one { (line, line + 1) } else { (line - 1, end + 1) };
            let drafted = self.header(from, to, Kind::Method);
            if let Some(old) = old {
                self.lines[line] = old;
            }
            let drafted = drafted?;
            let Item::Algorithm(header, _) = drafted.item else { bail!("no header") };
            methods.push(header);
            item.words.extend(
                drafted.words.into_iter().map(|(place, words)| (format!("h{}{place}", i + 1), words)),
            );
            let hole = match one {
                true => format!("{}{{{{method}}}}{}", cell.before, cell.after),
                false => format!("{}{{{{method}}}}", indent(&self.lines[line])),
            };
            item.holes.push((line, end, vec![hole]));
        }
        item.item = match item.item {
            Item::Abstract(of, _) => Item::Abstract(of, methods),
            other => other,
        };
        Ok(item)
    }

    /// The columns of a table that algorithms look something up in.
    fn table(&mut self, start: usize, end: usize, table: &Looked) -> Result<Drafted> {
        let headings = self.headings(start, end)?;
        let mut rows: Vec<Vec<Cell>> = Vec::new();
        for i in start..end {
            let tag = self.lines[i].trim();
            if let Some(cell) = Cell::alone(&self.lines, i) {
                rows.push(vec![cell]);
            } else if tag == "<tr>" {
                rows.push(vec![]);
            } else if tag.starts_with("<td") {
                rows.last_mut().context("a cell outside a row")?.push(Cell::at(&self.lines, i)?);
            }
        }
        // The first row has the headings.
        rows.retain(|row| !row.is_empty());
        let columns = match table.by_name {
            true => table.columns.iter().map(|&c| headings.get(c).cloned()).collect::<Option<_>>(),
            false => Some(vec![]),
        };
        let columns = columns.context("a table without that column")?;
        let tag = self.lines[start].replacen(&format!("id=\"{}\"", table.id), "id=\"{{table}}\"", 1);
        let mut holes = vec![(start, start + 1, vec![tag])];
        // The cells of the rows above that reach down to the next one, by column.
        // A text that only adds rows to a table does not say the headings again.
        let width = rows.iter().map(Vec::len).max().unwrap_or(0).max(headings.len());
        let mut high: Vec<(usize, Term)> = vec![(0, Term::word("")); width];
        let mut out = Vec::new();
        let mut words = BTreeMap::new();
        for row in rows {
            let width = row.len();
            let mut cells = row.into_iter().peekable();
            let mut parts = Vec::new();
            // Whether the row has a cell of its own already.
            let mut has_begun = false;
            // How many more columns the cell before is in, and what it has.
            let mut wide = (0, Term::word(""));
            // What the cell before says, when nothing looks it up.
            let mut before: Option<String> = None;
            for (column, (left, above)) in high.iter_mut().enumerate() {
                let chosen = table.columns.contains(&column);
                if wide.0 > 0 {
                    wide.0 -= 1;
                    ensure!(chosen, "a cell that is in column {} too, which is not looked up", column + 1);
                    parts.push(wide.1.clone());
                    let (_, _, hole) = holes.last_mut().expect("the table's own is first");
                    hole[0] = hole[0].replacen("{{cell}}", "{{cell wide}}", 1);
                    continue;
                }
                if *left > 0 {
                    *left -= 1;
                    if chosen {
                        parts.push(above.clone());
                    }
                    if chosen && has_begun {
                        let (_, _, hole) = holes.last_mut().expect("the table's own is first");
                        hole[0] = hole[0].replacen("{{key}}", "{{key same}}", 1).replacen(
                            "{{cell}}",
                            "{{cell same}}",
                            1,
                        );
                    }
                    continue;
                }
                let cell = cells.next().with_context(|| format!("a row with {width} cells"))?;
                if chosen && cell.text == "</td>" {
                    // Nothing is in the cell, not even a line.
                    parts.push(Term::node("enum", vec![Term::word("empty")]));
                    let (_, _, hole) = holes.last_mut().expect("the table's own is first");
                    let empty = hole[0].replacen("{{key}}", "{{key empty}}", 1);
                    hole[0] = empty.replacen("{{cell}}", "{{cell empty}}", 1);
                } else if chosen {
                    // The name of a code point is in the next column, or in the one before when there is no next one.
                    let name = cells.peek().map(|next| next.text.clone()).or(before.clone());
                    let place = (out.len(), parts.len());
                    let is_plain = table.has_plain_keys && parts.is_empty();
                    let (term, mut hole) = self.cell(&cell, place, name.as_deref(), is_plain, &mut words)?;
                    if !has_begun && !parts.is_empty() {
                        hole.2[0] =
                            hole.2[0].replacen("{{cell", &format!("{{{{cell under={}", parts.len()), 1);
                    }
                    has_begun = true;
                    holes.push(hole);
                    wide = (cell.width - 1, term.clone());
                    *above = term.clone();
                    parts.push(term);
                }
                ensure!(
                    chosen || cell.width == 1,
                    "a cell in several columns, of which only some are looked up"
                );
                *left = cell.height - 1;
                before = (!chosen).then_some(cell.text);
            }
            out.push(Term::node("row", parts));
        }
        let mut item =
            Drafted::new(Item::Table(file::Table { id: table.id.to_string(), columns, rows: out }));
        (item.holes, item.words) = (holes, words);
        Ok(item)
    }

    /// The value of a cell, by its row and its column in the table of the notation, and its hole. What is no value by itself is a
    /// calculation, which the phrasebook reads: `3.6 × 10<sup>12</sup>`.
    fn cell(
        &self,
        cell: &Cell,
        (row, column): (usize, usize),
        name: Option<&str>,
        is_plain: bool,
        words: &mut BTreeMap<String, Wording>,
    ) -> Result<(Term, Hole)> {
        let place = cell_place(row, column);
        let kind = if column == 0 { "key" } else { "cell" };
        let of = |head, text: &str| Term::node(head, vec![Term::word(text)]);
        let value = match is_plain {
            true => Some((String::new(), of("string", &cell.text), String::new())),
            false => cell_value(&cell.text, column == 0, name),
        };
        let (before, term, hole, after) = if cell.text.is_empty() {
            (String::new(), of("enum", "empty"), format!("{{{{{kind} nothing}}}}"), String::new())
        } else if let Some(text) = code_points_of(&cell.text) {
            let hole = format!("{{{{{kind} {}}}}}", code_points_hole(&cell.text));
            (String::new(), of("text", &text), hole, String::new())
        } else if let Some((before, term, after)) = value {
            (before, term, format!("{{{{{kind}}}}}"), after)
        } else {
            let (term, option) = match self.words(&place, &cell.text, "expr", words) {
                Ok(term) => (term, "words"),
                Err(e) => match self.words(&place, &cell.text, "cell", words) {
                    Ok(term) => (term, "sentence"),
                    Err(_) => return Err(e.context(format!("a cell: {}", cell.text))),
                },
            };
            (String::new(), term, format!("{{{{{kind} {option}}}}}"), String::new())
        };
        Ok((term, cell.hole(&format!("{before}{hole}{after}"))))
    }

    /// The headings of a table's columns. One that is as wide as several is that of each, and a second row of them is for the reader.
    fn headings(&self, start: usize, end: usize) -> Result<Vec<String>> {
        let mut out = Vec::new();
        for i in start..end {
            let tag = self.lines[i].trim();
            if tag.starts_with("<th>") || tag.starts_with("<th ") {
                let width = spec::attribute(tag, "colspan").map_or(Ok(1), str::parse)?;
                // A word that must not become a link is a word all the same.
                let text =
                    Cell::at(&self.lines, i)?.text.replace("<emu-not-ref>", "").replace("</emu-not-ref>", "");
                out.extend(std::iter::repeat_n(text, width));
            } else if tag == "</tr>" && !out.is_empty() {
                break;
            }
        }
        Ok(out)
    }

    /// The steps from line `at` at a depth, and whether every one was read.
    fn steps(
        &mut self,
        at: &mut usize,
        end: usize,
        depth: usize,
        path: &mut Vec<usize>,
        words: &mut BTreeMap<String, Wording>,
    ) -> (Vec<Line>, bool) {
        let mut out = Vec::new();
        let mut whole = true;
        while *at < end {
            let line = self.lines[*at].clone();
            let Some(text) = line.get(depth..).filter(|_| indent(&line).len() == depth) else { break };
            let Some(text) = text.strip_prefix("1. ") else { break };
            let start = *at;
            *at += 1;
            let mut text = text.to_string();
            while *at < end
                && let Some(item) = self.lines[*at].get(depth + 2..).and_then(|l| l.strip_prefix("* "))
            {
                text += &format!(" • {item}");
                *at += 1;
            }
            let mut style = None;
            if text.ends_with(" {") {
                // `Return Time Record {`, with a line for each field and one that ends it.
                let raw: Vec<&str> =
                    self.lines[*at..end].iter().map(|line| line.get(depth..).unwrap_or("")).collect();
                let close = raw.iter().position(|line| line.trim_start().starts_with('}'));
                let raw = close.map_or(&[][..], |close| &raw[..=close]);
                if let Some(rows) = Rows::of(raw) {
                    text += &rows.joined(raw);
                    style = Some(rows.show());
                    *at += raw.len();
                }
            }
            if *at < end && self.lines[*at].trim() == "<figure>" {
                let close = self.end_of(*at, "</figure>");
                let raw: Vec<&str> =
                    self.lines[*at..close].iter().map(|l| l.get(depth + 2..).unwrap_or("")).collect();
                let rows: Vec<String> = raw.iter().filter_map(|l| figure_row(l)).collect();
                let rows: Vec<&str> = rows.iter().map(String::as_str).collect();
                let styles = ["", "tbody"];
                let found = styles.into_iter().find(|s| figure(&rows, s).is_ok_and(|shown| shown == raw));
                style = found.map(str::to_string);
                if style.is_some() {
                    text += &rows.iter().map(|row| format!(" ¶ {row}")).collect::<String>();
                    *at = close;
                }
            }
            path.push(out.len() + 1);
            let place = show_path(path);
            let mut label = None;
            let mut attributes = Vec::new();
            if text.starts_with('[')
                && !text.starts_with("[[")
                && let Some((inside, rest)) = text[1..].split_once("] ")
            {
                // Attributes are separated by `, `; the values of `declared` hold commas of their own.
                let mut parts: Vec<String> = Vec::new();
                for part in inside.split(", ") {
                    match parts.last_mut() {
                        Some(last) if last.matches('"').count() % 2 == 1 => *last += &format!(", {part}"),
                        _ => parts.push(part.to_string()),
                    }
                }
                for part in parts {
                    match part.strip_prefix("id=\"").and_then(|p| p.strip_suffix('"')) {
                        Some(id) if label.is_none() && attributes.is_empty() => label = Some(id.to_string()),
                        _ => attributes.push(part),
                    }
                }
                text = rest.to_string();
            }
            let (text, aside) = split_aside(&text, &self.book.asides);
            let step = self.words(&place, &text, "line", words);
            if aside.is_some() {
                words.entry(place.clone()).or_default().aside = aside;
            }
            if let Some(style) = style.filter(|s| !s.is_empty()) {
                words.entry(place.clone()).or_default().style = Some(style);
            }
            if !attributes.is_empty() {
                words.entry(place).or_default().attributes = Some(attributes.join(", "));
            }
            let before = self.tested.len();
            if let Ok(Term::Node("if" | "elseif", condition)) = &step
                && let Err(e) = tests_in(&condition[0], &mut self.tested)
            {
                self.problem(start, format!("{e:#}"));
            }
            let (body, body_whole) = self.steps(at, end, depth + 2, path, words);
            self.tested.truncate(before);
            whole &= body_whole;
            path.pop();
            match step {
                Ok(step) => {
                    let line = Line { label, step, body };
                    if !body_whole {
                        out.push(line);
                        continue;
                    }
                    // The cases of a step are in the table after the algorithm.
                    if !line.step.is("bytype")
                        && let Err(e) = self.reads_back(&line)
                    {
                        self.problem(start, format!("{e:#}"));
                        whole = false;
                    }
                    out.push(line);
                }
                Err(e) => {
                    self.problem(start, format!("{e:#}"));
                    whole = false;
                    out.push(Line { label, step: Term::word("?"), body });
                }
            }
        }
        (out, whole)
    }

    /// The early errors in the list that starts at or after `start`, and the line after it.
    fn errors(&mut self, start: usize, items: &mut [Drafted]) -> usize {
        let list = (start..self.lines.len()).find(|&j| self.lines[j].trim() == "<ul>").unwrap_or(start);
        let end = self.end_at_depth(list, "</ul>");
        let item = items.last_mut().expect("the errors were just started");
        let mut rules = Vec::new();
        let mut words = BTreeMap::new();
        let mut holes = Vec::new();
        let mut i = list + 1;
        while i < end - 1 {
            let line = self.lines[i].clone();
            let (text, new_holes, next) = match line.trim() {
                "<li>" => {
                    let next = self.end_at_depth(i, "</li>");
                    let (text, holes) = self.several(i + 1, next - 1);
                    (text, holes, next)
                }
                one_line => {
                    let Some(text) = one_line.strip_prefix("<li>").and_then(|t| t.strip_suffix("</li>"))
                    else {
                        self.problem(i, format!("not an early error: {one_line}"));
                        rules.push(Term::node(UNTRANSCRIBED, vec![]));
                        break;
                    };
                    let hole = format!("{}<li>{{{{error}}}}</li>", indent(&line));
                    (text.to_string(), vec![(i, i + 1, vec![hole])], i + 1)
                }
            };
            let place = format!("e{}", rules.len() + 1);
            let (text, aside) = split_aside(&text, &self.book.asides);
            match self.words(&place, &text, "error", &mut words) {
                Ok(rule) => {
                    rules.push(rule);
                    holes.extend(new_holes);
                    if aside.is_some() {
                        words.entry(place).or_default().aside = aside;
                    }
                }
                Err(e) => {
                    self.problem(i, format!("{e:#}"));
                    rules.push(Term::node(UNTRANSCRIBED, vec![]));
                }
            }
            i = next;
        }
        item.words.extend(words);
        item.holes.extend(holes);
        if let Item::Errors(_, old) = &mut item.item {
            *old = rules;
        }
        end
    }

    /// The text of an early error from its lines, with ` ¶ ` between two of them, and their holes:
    /// one for each line that is more than a tag.
    fn several(&self, start: usize, end: usize) -> (String, Vec<Hole>) {
        let mut texts: Vec<String> = Vec::new();
        let mut holes = Vec::new();
        for (i, line) in self.lines.iter().enumerate().take(end).skip(start) {
            let text = line.trim();
            let alone =
                ["<p>", "</p>", "<ul>", "</ul>", "<ul normative-optional>", "<emu-alg>", "</emu-alg>"];
            if alone.contains(&text) {
                continue;
            }
            let inside = |tag: &str| {
                text.strip_prefix(&format!("<{tag}>")).and_then(|t| t.strip_suffix(&format!("</{tag}>")))
            };
            let hole = if texts.is_empty() { "{{error}}" } else { "{{more}}" };
            let (text, hole) = match (inside("p"), inside("li")) {
                (Some(text), _) => (text, format!("<p>{hole}</p>")),
                (_, Some(text)) => (text, format!("<li>{hole}</li>")),
                _ => (text, hole.to_string()),
            };
            texts.push(text.to_string());
            holes.push((i, i + 1, vec![format!("{}{hole}", indent(line))]));
        }
        (texts.join(" ¶ "), holes)
    }
}

/// A cell of a table in the text: the line of its content, what stands around the content there, and
/// how many rows it is high.
struct Cell {
    line: usize,
    before: String,
    text: String,
    after: String,
    height: usize,
    /// How many columns it is in.
    width: usize,
}

/// The cells of a row by their columns; none where a cell from above reaches down.
type Row = Vec<Option<Cell>>;

/// The kinds of object whose essential internal methods are in a table with their signatures.
const INTERNAL: &[&str] = &["object", "function object"];

/// The name of a member, from its cell.
fn member_name(text: &str) -> Option<Term> {
    let inner = |open: &str, close: &str| text.strip_prefix(open)?.strip_suffix(close);
    let (head, name) = match (inner("[[", "]]"), inner("*\"", "\"*"), inner("`%", "%`")) {
        (Some(name), ..) => ("fieldname", name),
        (_, Some(name), _) => ("string", name),
        (.., Some(name)) => ("intrinsic", name),
        _ if text.chars().all(|c| c.is_ascii_alphabetic() || c == ' ') => ("enum", text),
        _ if text.contains("::") && text.chars().all(|c| c.is_ascii_alphabetic() || c == ':') => {
            ("algorithm", text)
        }
        _ => return None,
    };
    Some(Term::node(head, vec![Term::word(name)]))
}

/// What a member is there for, from its cell; nothing where that is everything.
fn only_of(kind: &str, text: &str) -> Option<Vec<Term>> {
    if text == "All" {
        return Some(vec![]);
    }
    if kind == "attributes" {
        let one = |text: &str| Some(Term::node("var", vec![Term::word(text.strip_suffix(" property")?)]));
        return text.split(" or ").map(one).collect();
    }
    let one =
        |text: &str| Some(Term::node("enum", vec![Term::word(text.strip_prefix('~')?.strip_suffix('~')?)]));
    text.split(" and ").map(one).collect()
}

impl Cell {
    /// The cell with a hole in the place of its text.
    fn hole(&self, hole: &str) -> Hole {
        (self.line, self.line + 1, vec![format!("{}{hole}{}", self.before, self.after)])
    }

    /// The only cell of a row that stands on one line: `<tr><td>acre</td></tr>`.
    fn alone(lines: &[String], i: usize) -> Option<Cell> {
        let (indent, rest) = lines[i].split_once("<tr><td>")?;
        let text = rest.strip_suffix("</td></tr>").filter(|text| !text.contains("<td"))?;
        let (before, after) = (format!("{indent}<tr><td>"), "</td></tr>".to_string());
        Some(Cell { line: i, before, text: text.to_string(), after, height: 1, width: 1 })
    }

    /// The cell whose tag is on line `i`. Its content is on that line too, or on the next.
    fn at(lines: &[String], i: usize) -> Result<Cell> {
        let line = &lines[i];
        let (tag, rest) = line.split_once('>').context("a tag without end")?;
        let height = spec::attribute(tag, "rowspan").map_or(Ok(1), str::parse)?;
        let width = spec::attribute(tag, "colspan").map_or(Ok(1), str::parse)?;
        let (line, mut before, mut text, mut after) = match rest {
            "" => {
                let line = lines.get(i + 1).context("a cell without end")?;
                (i + 1, indent(line).to_string(), line.trim().to_string(), String::new())
            }
            _ => {
                let at = rest.rfind("</t").context("a cell without end")?;
                // White space beside the text is not of it.
                let text = rest[..at].trim();
                let (before, after) =
                    rest[..at].split_once(text).filter(|_| !text.is_empty()).unwrap_or(("", ""));
                (i, format!("{tag}>{before}"), text.to_string(), format!("{after}{}", &rest[at..]))
            }
        };
        for name in ["a", "emu-not-ref"] {
            let close = format!("</{name}>");
            if text.starts_with(&format!("<{name}"))
                && let Some((open, inner)) = text.split_once('>')
                && let Some(inner) = inner.strip_suffix(&close)
            {
                (before, after) = (format!("{before}{open}>"), format!("{close}{after}"));
                text = inner.to_string();
            }
        }
        Ok(Cell { line, before, text, after, height, width })
    }
}

/// The value of a cell with the marks around it. `name` is what the next column says: the name of a code
/// point stands there.
fn cell_value(text: &str, is_key: bool, name: Option<&str>) -> Option<(String, Term, String)> {
    // The name of a constructor, and its intrinsic on the next line.
    if let Some(name) = text.strip_suffix("<br>") {
        let term = Term::node("string", vec![Term::word(name)]);
        return Some((String::new(), term, "<br>".to_string()));
    }
    if let Some(name) = text.strip_prefix('~').and_then(|t| t.strip_suffix('~')).filter(|t| !t.contains('~'))
    {
        return Some(("~".to_string(), Term::node("enum", vec![Term::word(name)]), "~".to_string()));
    }
    // A Number.
    if let Some(number) = text.strip_prefix('*').and_then(|t| t.strip_suffix("*<sub>𝔽</sub>")) {
        let term = Term::node("number", vec![Term::word(number)]);
        return Some(("*".to_string(), term, "*<sub>𝔽</sub>".to_string()));
    }
    // The name of an operation.
    if text.starts_with(|c: char| c.is_ascii_uppercase()) && text.chars().all(|c| c.is_ascii_alphanumeric()) {
        let term = Term::node("algorithm", vec![Term::word(text)]);
        return Some((String::new(), term, String::new()));
    }
    // `any code point in general category “Space_Separator”`, `&lt;TAB>`
    for (before, after) in [("any code point in general category “", "”"), ("&lt;", ">")] {
        if let Some(name) = text.strip_prefix(before).and_then(|t| t.strip_suffix(after)) {
            return Some((before.to_string(), Term::node("enum", vec![Term::word(name)]), after.to_string()));
        }
    }
    // `calendar-dependent`: no value, but a word for what is there in its place.
    if text.contains('-') && text.chars().all(|c| c.is_ascii_lowercase() || c == '-') {
        return Some((String::new(), Term::node("enum", vec![Term::word(text)]), String::new()));
    }
    let (mark, inner) = match text.strip_prefix('`').and_then(|t| t.strip_suffix('`')) {
        Some(inner) => ("`", inner),
        None => ("", text),
    };
    let marked = |term: Term| Some((mark.to_string(), term, mark.to_string()));
    // `<code>\\</code>` has its text as it is, where a backslash between two `` ` `` would hide the one behind it.
    if let Some(code) = text.strip_prefix("<code>").and_then(|t| t.strip_suffix("</code>")) {
        let term = Term::node("terminal", vec![Term::word(code)]);
        return Some(("<code>".to_string(), term, "</code>".to_string()));
    }
    if let Some(number) = inner.strip_prefix("U+") {
        // Several of them, and words behind one, are no code point.
        let is_one = !number.is_empty() && number.chars().all(|c| c.is_ascii_hexdigit());
        let named = name.filter(|_| is_one)?;
        return marked(Term::node("codepoint", vec![Term::word(inner), Term::word(named)]));
    }
    if !is_key && mark == "`" && inner.starts_with("\\\\") {
        // `` `\\b` `` as a value is a String with the backslash.
        return marked(Term::node("string", vec![Term::word(inner.replace("\\\\", "\\"))]));
    }
    if mark.is_empty() && !inner.is_empty() && inner.chars().all(|c| c.is_ascii_digit()) {
        return marked(Term::node("math", vec![Term::word(inner)]));
    }
    cell(text)
}

/// A cell of a table: the marks around its value, and the value.
fn cell(text: &str) -> Option<(String, Term, String)> {
    let marks = [
        ("intrinsic", "<dfn>%", "%</dfn>"),
        ("intrinsic", "%", "%"),
        ("fieldname", "[[", "]]"),
        ("string", "*\"", "\"*"),
    ];
    for (head, open, close) in marks {
        // Several values, `*"narrow"*, *"short"*`, are not one.
        let inner = text.strip_prefix(open).and_then(|t| t.strip_suffix(close));
        if let Some(inner) = inner.filter(|inner| !inner.contains(close)) {
            return Some((open.to_string(), Term::node(head, vec![Term::word(inner)]), close.to_string()));
        }
    }
    let inner = text.strip_prefix('`')?.strip_suffix('`')?;
    if let Some(escape) = inner.strip_prefix("\\\\") {
        // `\b`: the backslash is the same in every row. The text writes each backslash twice.
        let escape = escape.replace("\\\\", "\\");
        return Some(("`\\\\".to_string(), Term::node("text", vec![Term::word(escape)]), "`".to_string()));
    }
    // `\"`: one that the text writes once is as it stands.
    let head = match inner {
        _ if inner.starts_with("0x") => "math",
        _ if inner.contains('\\') => "terminal",
        _ => "text",
    };
    let value = inner.replace("&lt;", "<").replace("&amp;", "&");
    Some(("`".to_string(), Term::node(head, vec![Term::word(value)]), "`".to_string()))
}

/// The row of a table under a step, from its line: `key ⇒ value`.
fn figure_row(line: &str) -> Option<String> {
    let inner = line.trim().strip_prefix("<tr><t")?.strip_suffix("></tr>")?;
    let cells: Vec<&str> = inner.split("><t").collect();
    let cell = |c: &str| {
        let text = c.get(2..c.len().checked_sub(4)?)?.trim();
        Some(text.replace("&gt;", ">"))
    };
    match cells.as_slice() {
        [a, b] => Some(format!("{} ⇒ {}", cell(a)?, cell(b)?)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR2, FR3: a cell of a table says one backslash where the standard writes two, and prints
    /// the same text again.
    #[test]
    fn a_cell_has_one_backslash_for_two() {
        let cases = [("`\\\\b`", "b"), ("`\\\\\\\\`", "\\"), ("`&lt;`", "<"), ("`0x005C`", "0x005C")];
        for (text, value) in cases {
            let (before, term, after) = cell(text).expect("it is a cell");
            assert_eq!(term.parts()[0].text(), value, "{text}");
            let again = crate::layout::cell_text(&term).expect("it prints");
            assert_eq!(format!("{before}{again}{after}"), text);
        }
    }

    /// spec 010 FR10: in a clause that adds to another one, a sentence that is there already only shows where the changes are. Any other has to be read.
    #[test]
    fn a_sentence_that_is_there_already_is_no_change() {
        let sentence = |size: u8| format!("<p>A hat has the attributes {{ Size: {size} }}.</p>");
        let edition = [("sec-hats".to_string(), format!("<h1>Hats</h1> <p>Each fits.</p> {}", sentence(1)))];
        let mut names = Names::default();
        names.edition = edition.into();
        let book = Phrasebook::parse("[atom]\n@var($x)\n  _$x_\n").expect("it reads");
        let problems = |gap: &str, size: u8| {
            let text = format!(
                "<emu-clause id=\"sec-hats\">\n<h1>Hats</h1>\n{gap}{}\n</emu-clause>",
                sentence(size)
            );
            let lines = text.lines().map(|line| (At::default(), line.to_string())).collect();
            draft(&book, &names, lines)
                .problems
                .into_iter()
                .map(|problem| problem.message)
                .collect::<Vec<_>>()
        };
        assert_eq!(problems("<p>[...]</p>\n", 1), Vec::<String>::new());
        assert!(problems("<p>[...]</p>\n", 2)[0].contains("Size: 2"));
        // Without `[...]` the clause takes the place of the other one, and says all of it itself.
        assert!(problems("", 1)[0].contains("Size: 1"));
    }
}
