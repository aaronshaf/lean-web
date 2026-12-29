//! The phrasebook: which words the standard uses for each construct of the notation.
//!
//! A phrasebook is a text file (`phrasebook/ecma262.txt`). A section names a category; an entry is a
//! pattern in the notation and, under it, one or more templates in the standard's markup:
//!
//! ```text
//! [expr]
//! #listLength($xs)
//!   the number of elements in $xs
//!   the number of elements of $xs {of}
//! ```
//!
//! The first template is the usual wording. The others have a label, and the layout of a clause says
//! where one of them is used. A pattern can have several entries; earlier ones are tried first.
//!
//! In a template, `$x` stands for the words of what the pattern calls `$x`. `$x:sum` asks for a
//! narrower category, and `$xs{,}`, `$xs{,and}`, `$xs{,or}` join a list with commas, with “and” and
//! with “or”. Inside a mark (`_$x_`, `[[$f]]`) it is a name.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};

use crate::file::{self, Clause, Item};
use crate::parse;
use crate::prose::{self, Kind, Mark, Token};
use crate::term::Term;

/// What kind of thing a place in a term holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    Name,
    Expr,
    Cond,
    Type,
    Step,
    /// An early error rule.
    Rule,
    Field,
    Param,
    /// A row of a table.
    Entry,
    /// A list of things of one kind.
    Names,
    Exprs,
    Conds,
    Types,
    Steps,
    Fields,
    Params,
    Entries,
}

/// The arguments of each constructor.
pub fn signature(head: &str) -> Option<&'static [Sort]> {
    use Sort::{
        Cond, Conds, Entries, Expr, Exprs, Fields, Name, Names, Params, Rule, Step, Steps, Type, Types,
    };
    Some(match head {
        "var" | "math" | "number" | "bigint" | "string" | "enum" | "intrinsic" | "text" | "fieldname"
        | "symbol" | "terminal" | "algorithm" | "alternative" | "thisnode" | "constant" => &[Name],
        "undefined" | "null" | "true" | "false" | "this" | "newtarget" | "node" => &[],
        "codeunit" | "codepoint" | "child" => &[Name, Name],
        "list" => &[Exprs],
        "record" => &[Name, Fields],
        "init" => &[Name, Expr],
        "field" => &[Expr, Name],
        "index" | "entry" => &[Expr, Expr],
        "lookup" => &[Entries, Expr],
        "call" | "prim" | "fact" => &[Name, Exprs],
        "method" | "internal" => &[Expr, Name, Exprs],
        "apply" => &[Expr, Exprs],
        "sdo" => &[Name, Expr, Exprs],
        "try" | "bang" => &[Expr],
        "closure" | "jobclosure" => &[Params, Names],
        "param" => &[Name, Name, Type],
        "is" | "contains" => &[Expr, Expr],
        "isoneof" => &[Expr, Exprs],
        "isa" => &[Expr, Type],
        "compare" => &[Name, Expr, Expr],
        "not" => &[Cond],
        "and" | "or" => &[Conds],
        "implies" => &[Cond, Cond],
        "present" => &[Expr],
        "hasfield" | "hasslot" | "hasmethod" => &[Expr, Name],
        "some" | "every" | "one" | "find" | "filter" => &[Name, Expr, Cond],
        "derives" => &[Expr, Names],
        "pred" => &[Name, Exprs],
        "teither" => &[Types],
        "tany" => &[],
        "tname" | "tnode" => &[Name],
        "tvalue" => &[Expr],
        "tlist" | "tnonempty" => &[Type],
        "tcompletion" => &[Name, Type],
        "trecord" => &[Fields],
        "tfield" => &[Name, Type],
        "tslot" => &[Name, Name],
        "texcept" => &[Type, Type],
        "tdefault" => &[Type, Expr],
        "tfrom" => &[Type, Name],
        "tinterval" | "tbelow" => &[Type, Expr, Expr],
        "tclosure" => &[Types, Type],
        "closurekind" => &[Name, Types, Type],
        "let" | "foreach" => &[Name, Expr],
        "foreachif" => &[Name, Expr, Cond],
        "foreachdo" => &[Name, Expr, Step],
        "bytype" => &[Expr, Expr],
        "case" => &[Name],
        "foreachpair" => &[Name, Name, Expr],
        "ifthrows" => &[Expr, Name],
        "lets" => &[Names, Expr],
        "set" => &[Expr, Expr],
        "return" | "perform" => &[Expr],
        "assert" => &[Cond],
        "throw" | "note" | "claim" => &[Name],
        "act" | "expand" => &[Name, Exprs],
        "steps" => &[Steps],
        "if" | "elseif" | "while" | "until" => &[Cond],
        "ifthen" | "elseifthen" => &[Cond, Step],
        "ifthenelse" => &[Cond, Step, Step],
        "else" | "repeat" | "anyorder" | "break" | "continue" => &[],
        "elsedo" => &[Step],
        "error" => &[Cond],
        "mustcover" => &[Expr, Name],
        "rulesof" => &[Name],
        "when" => &[Cond, Rule],
        _ => return None,
    })
}

/// The categories of phrases. A category takes the phrases of the ones after it in its row: where an
/// expression can stand, a product can; where a product must stand, a sum needs parentheses.
pub const ROWS: &[&[&str]] = &[
    &["expr", "sum", "product", "power", "prefix", "single", "atom"],
    &["cond", "either", "both", "test"],
    &["type", "onetype", "kind"],
    &["types"],
    &["signature"],
    &["step"],
    &["line"],
    &["error"],
    &["value"],
    &["fact"],
    &["entry"],
    &["field"],
    &["fieldtype"],
    &["param"],
    &["argument"],
    &["prose"],
    &["record"],
    &["closure"],
];

/// The category a place of this sort asks for when the template does not say.
fn usual(sort: Sort) -> &'static str {
    match sort {
        Sort::Name | Sort::Names => "name",
        Sort::Expr | Sort::Exprs => "expr",
        Sort::Cond | Sort::Conds => "cond",
        Sort::Type | Sort::Types => "type",
        Sort::Step | Sort::Steps => "step",
        Sort::Rule => "error",
        Sort::Field | Sort::Fields => "field",
        Sort::Param | Sort::Params => "param",
        Sort::Entry | Sort::Entries => "entry",
    }
}

/// How the items of a list are joined.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Join {
    /// `a, b, c`
    Commas,
    /// `a`, `a and b`, `a, b, and c`
    And,
    /// `a`, `a or b`, `a, b, or c`
    Or,
    /// `a nor b nor c`
    Nor,
    /// One line each, after a mark of its own: `• a • b`. The lines are put together again when the
    /// text of a step is read or written (`layout.rs`).
    Bullets,
    /// The rows of a table, one line each: `¶ a ¶ b`.
    Rows,
}

impl Join {
    /// What stands between item `i` and the next one of `n`.
    fn between(self, i: usize, n: usize) -> Vec<Token> {
        let word = match self {
            Join::Commas => return prose::tokens(","),
            Join::Bullets => return prose::tokens(" •"),
            Join::Rows => return prose::tokens(" ¶"),
            Join::Nor => return prose::tokens(" nor"),
            Join::And => " and",
            Join::Or => " or",
        };
        let text = match (n, i + 2 == n) {
            (2, _) => word.to_string(),
            (_, true) => format!(",{word}"),
            (_, false) => ",".to_string(),
        };
        prose::tokens(&text)
    }
}

/// One part of a template.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Part {
    /// Words that stand as they are.
    Fixed(Kind),
    /// A name inside a mark, or a plain word for the name of an algorithm.
    Name(Option<Mark>, String),
    /// The words of a part of the term, in a category; the first letter capital when `true`.
    Hole(String, String, bool),
    /// The words of a list's items, each in a category.
    Items(String, String, Join),
    /// The rest of the line, as it is.
    Rest(String),
    /// A number.
    Number(String),
    /// Words in capitals: the Unicode name of a character.
    Capitals(String),
    /// The name of a Record's schema, written in front of its fields.
    Schema(String),
    /// Words that name a schema or a kind of object.
    Title(String),
    /// `a` or `an`, by the first letter of what follows.
    Article,
}

impl Part {
    /// The place of the pattern that the part shows.
    fn place(&self) -> Option<&String> {
        match self {
            Part::Fixed(_) | Part::Article => None,
            Part::Name(_, name)
            | Part::Hole(name, ..)
            | Part::Items(name, ..)
            | Part::Rest(name)
            | Part::Number(name)
            | Part::Capitals(name)
            | Part::Schema(name)
            | Part::Title(name) => Some(name),
        }
    }
}

/// Schemas that a Record value names differently from its type: `PropertyDescriptor { … }` is a
/// Property Descriptor.
const SCHEMAS: &[(&str, &str)] = &[("Property Descriptor", "PropertyDescriptor")];

/// The words of a schema in front of a Record's fields.
pub fn schema_words(schema: &str) -> &str {
    SCHEMAS.iter().find(|(name, _)| *name == schema).map_or(schema, |(_, words)| words)
}

/// The schema that words in front of a Record's fields name.
pub fn schema_named(words: &str) -> &str {
    SCHEMAS.iter().find(|(_, w)| *w == words).map_or(words, |(name, _)| name)
}

/// A part, and whether a space stands before it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Piece {
    pub part: Part,
    pub space: bool,
}

/// A pattern and one wording.
#[derive(Clone, Debug)]
pub struct Phrase {
    pub category: String,
    pub pattern: Term,
    pub template: Vec<Piece>,
    pub label: Option<String>,
    /// Whether the words are read back as the pattern. `{unread}` after a template says they are
    /// not, because they say it only where the reader can not see: `|X|` is mostly a child.
    pub read: bool,
    /// The line of the phrasebook, for messages.
    pub line: usize,
    /// The words as they stand there.
    pub text: String,
}

/// All the phrases of a standard.
#[derive(Default)]
pub struct Phrasebook {
    pub phrases: Vec<Phrase>,
    /// Assertions that a run can not check, as the standard words them after “Assert: ”. Only these
    /// are read as claims, so an assertion the phrasebook does not know is not passed over.
    pub claims: Vec<String>,
    /// Host-defined operations that the standard asks for in passing, by the clause that does (“such
    /// an object created in a host-defined manner”). The phrases say where they are called.
    pub host: Vec<(String, String)>,
    /// Operations of our own, for words whose meaning needs steps, by the clause with those words.
    pub operations: Vec<Clause>,
    /// Which schema of Records extends which: the child, then its parent.
    pub parents: Vec<(String, String)>,
    /// How sentences about objects start that say nothing the data needs: what follows from the
    /// rest, or advice to the reader.
    pub remarks: Vec<String>,
    /// What can follow a sentence for the reader only, such as `(see {x}).`: `{x}` stands for a
    /// reference to a clause, `*` for any text without a tag.
    pub asides: Vec<String>,
    /// The internal slots that objects of a kind are created with.
    pub slots: Vec<(String, Vec<String>)>,
    /// The fields that a sentence gives to the Records of a schema, where no table lists them.
    pub forms: Vec<(String, Vec<String>)>,
    /// Sentences that mean the same wherever they stand, each with its mark in front (`marks.rs`): `…` stands for any text without a
    /// tag, and `{x}` for a reference.
    pub sentences: Vec<(String, String)>,
    /// What tables list the members of and no type is called, where some word of it is written small: `iterator interface`. The caption of
    /// a table has every word capitalized.
    pub members: Vec<String>,
}

/// What a pattern's places are filled with: the part of the term and its number, counting every
/// part of the line's term in order.
type Filled<'t> = BTreeMap<String, (usize, &'t Term)>;

/// The words chosen in a line where they are not the usual ones: labels by the number of the part
/// they are for.
pub type Choices = Vec<(usize, String)>;

/// The sections that are not a category of phrases.
const SECTIONS: &[&str] = &[
    "typenames",
    "claims",
    "host",
    "operations",
    "unnamed",
    "parents",
    "remarks",
    "asides",
    "created",
    "forms",
    "sentences",
    "members",
];

impl Phrasebook {
    /// Read a phrasebook.
    pub fn parse(text: &str) -> Result<Phrasebook> {
        let mut phrases = Vec::new();
        let mut claims = Vec::new();
        let mut host = Vec::new();
        let mut parents = Vec::new();
        let mut remarks = Vec::new();
        let mut asides = Vec::new();
        let mut slots = Vec::new();
        let mut forms = Vec::new();
        let mut sentences = Vec::new();
        let mut members = Vec::new();
        let mut mark = String::new();
        let mut unnamed = Vec::new();
        let mut own = String::new();
        // The operations that a phrase calls although its words do not name them, with its line.
        let mut calls = Vec::new();
        let mut category = String::new();
        let mut pattern: Option<Term> = None;
        let mut problems: Vec<String> = Vec::new();
        let phrase = |category: &str, pattern: &Term, template: &str, label: Option<String>, line: usize| {
            let said = template;
            let template = read_template(template, pattern, category)?;
            // `{unread}`, or `{bare, unread}` when it has a label too.
            let labels: Vec<&str> = label.iter().flat_map(|l| l.split(", ")).collect();
            let read = !labels.contains(&"unread");
            let mut sorts = BTreeMap::new();
            places(pattern, whole(category), &mut sorts)?;
            for name in sorts.keys().filter(|_| read) {
                let shown = template.iter().any(|piece| piece.part.place() == Some(name));
                ensure!(shown, "the words do not say what `${name}` is");
            }
            let text = said.to_string();
            Ok::<_, anyhow::Error>(Phrase {
                text,
                category: category.to_string(),
                pattern: pattern.clone(),
                template,
                label: labels.into_iter().find(|l| *l != "unread").map(str::to_string),
                read,
                line,
            })
        };
        for (i, line) in text.lines().enumerate() {
            let at = || format!("phrasebook line {}: {line}", i + 1);
            if line.trim().is_empty() || line.starts_with("# ") || line == "#" {
                continue;
            }
            if let Some(name) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']'))
                && (SECTIONS.contains(&name) || ROWS.iter().any(|row| row.contains(&name)))
            {
                category = name.to_string();
                pattern = None;
                continue;
            }
            if category == "claims" {
                claims.push(line.to_string());
                continue;
            }
            if category == "operations" {
                own += line;
                own.push('\n');
                continue;
            }
            if category == "host" {
                let (clause, header) = line.split_once(": ").with_context(at)?;
                host.push((clause.to_string(), header.to_string()));
                continue;
            }
            if category == "unnamed" {
                let (operation, _reason) = line.split_once(": ").with_context(at)?;
                unnamed.push(operation.to_string());
                continue;
            }
            if category == "created" || category == "forms" {
                let (kind, names) = line.split_once(": ").with_context(at)?;
                // `[[Pattern]]?`: some have it.
                let slot = |s: &str| {
                    let (name, may) = s.strip_suffix('?').map_or((s, ""), |s| (s, "?"));
                    let name = name.strip_prefix("[[").and_then(|s| s.strip_suffix("]]"))?;
                    Some(format!("{name}{may}"))
                };
                let names = names.split(", ").map(slot).collect::<Option<Vec<_>>>().with_context(at)?;
                let known = if category == "created" { &mut slots } else { &mut forms };
                known.push((kind.to_string(), names));
                continue;
            }
            if category == "asides" {
                // Between quotes, because an aside can start with a space.
                let aside = line.strip_prefix('"').and_then(|l| l.strip_suffix('"')).with_context(at)?;
                asides.push(aside.to_string());
                continue;
            }
            if category == "members" {
                members.push(line.to_string());
                continue;
            }
            if category == "sentences" {
                match line.strip_prefix("  ") {
                    Some(words) => sentences.push((mark.clone(), words.to_string())),
                    None => mark = line.to_string(),
                }
                continue;
            }
            if category == "remarks" {
                remarks.push(line.to_string());
                continue;
            }
            if category == "parents" {
                let (child, parent) = line.split_once(": ").with_context(at)?;
                parents.push((child.to_string(), parent.to_string()));
                continue;
            }

            if category == "typenames" {
                // `name | one | several`
                let parts: Vec<&str> = line.split(" | ").collect();
                let [name, one, several] = parts.as_slice() else {
                    bail!("expected `name | one | several`, {}", at())
                };
                let name = Term::node("tname", vec![Term::word(*name)]);
                phrases.push(phrase("kind", &name, one, None, i + 1).with_context(at)?);
                phrases.push(phrase("types", &name, several, None, i + 1).with_context(at)?);
                continue;
            }
            if let Some(template) = line.strip_prefix("  ") {
                let pattern = pattern.clone().with_context(at)?;
                let (template, label) = match template.strip_suffix('}').and_then(|t| t.rsplit_once(" {")) {
                    Some((template, label))
                        if label.chars().all(|c| c.is_ascii_alphanumeric() || "-, ".contains(c)) =>
                    {
                        (template, Some(label.to_string()))
                    }
                    _ => (template, None),
                };
                // A paragraph that tells what a function does sums its steps up.
                if category != "prose" {
                    let mut called = Vec::new();
                    operations(&pattern, &mut called);
                    called.retain(|operation| !template.contains(operation.as_str()));
                    calls.extend(called.into_iter().map(|operation| (operation, i + 1)));
                }
                match phrase(&category, &pattern, template, label, i + 1).with_context(at) {
                    Ok(phrase) => phrases.push(phrase),
                    Err(e) => problems.push(format!("{e:#}")),
                }
                continue;
            }
            ensure!(!category.is_empty(), "a pattern before any category, {}", at());
            pattern = Some(read_pattern(&category, line).with_context(at)?);
        }
        let operations = file::parse(&own).context("in [operations]")?;
        let declared: Vec<&str> = operations
            .iter()
            .flat_map(|clause| &clause.items)
            .filter_map(|item| match item {
                Item::Algorithm(header, _) => Some(header.name.as_str()),
                _ => None,
            })
            .collect();
        for (operation, line) in calls {
            let of_host =
                |(_, header): &(String, String)| header.contains(&format!(" operation {operation}("));
            let of_ours = declared.contains(&operation.as_str());
            if !unnamed.contains(&operation) && !host.iter().any(of_host) && !of_ours {
                problems.push(format!("phrasebook line {line}: the words do not name {operation}"));
            }
        }
        ensure!(problems.is_empty(), "{}", problems.join("\n"));
        Ok(Phrasebook {
            phrases,
            claims,
            host,
            operations,
            parents,
            remarks,
            asides,
            slots,
            forms,
            sentences,
            members,
        })
    }

    /// The phrases that can stand where `category` is asked for, in order: those of narrower
    /// categories come with their row.
    pub fn of_category<'a>(&'a self, category: &str) -> impl Iterator<Item = &'a Phrase> {
        let row = ROWS.iter().find_map(|row| {
            let at = row.iter().position(|c| *c == category)?;
            Some(&row[at..])
        });
        let row = row.unwrap_or(&[]);
        self.phrases.iter().filter(move |p| row.contains(&p.category.as_str()))
    }

    /// The phrase without any place that says exactly this text, if there is one: the phrasebook says
    /// what the text means as a whole, and no other reading of it counts.
    pub fn exact(&self, category: &str, text: &str) -> Option<&Phrase> {
        let tokens = prose::tokens(text);
        let is_it = |phrase: &&Phrase| {
            let same = |(i, (piece, token)): (usize, (&Piece, &Token))| {
                piece.part == Part::Fixed(token.kind.clone()) && (i == 0 || piece.space == token.space)
            };
            phrase.read
                && phrase.template.len() == tokens.len()
                && phrase.template.iter().zip(&tokens).enumerate().all(same)
        };
        self.of_category(category).find(is_it)
    }

    /// The usual phrase for a term where a category is asked for: of those without a label the one
    /// with the most specific pattern, or the first of all when every one has a label.
    fn usual<'a>(&'a self, term: &Term, category: &str) -> Option<&'a Phrase> {
        let fits = |p: &&Phrase| unify(&p.pattern, term, 0).is_some();
        let phrases = || self.of_category(category).filter(fits);
        // A phrase for any term at all only wraps the words of another one: of those, parentheses
        // are what lets a wide expression stand where a narrow one must.
        let wraps = |p: &&Phrase| matches!(p.pattern, Term::Meta(_));
        let widest = ROWS.iter().any(|row| row[0] == category);
        // The phrase that says the most about the term, the first of those.
        phrases()
            .filter(|p| p.label.is_none())
            .min_by_key(|p| std::cmp::Reverse(fixed(&p.pattern)))
            .or_else(|| phrases().find(|p| !wraps(p)))
            .or_else(|| phrases().find(|p| !widest && p.label.as_deref() == Some("parens")))
    }

    /// The words of a line, given the labels of the wordings that are not the usual ones.
    pub fn print(&self, term: &Term, category: &str, choices: &Choices) -> Result<String> {
        let mut printer = Printer { book: self, choices: choices.clone() };
        let out = printer.term(term, 0, category)?;
        ensure!(
            printer.choices.is_empty(),
            "no part of `{}` has the wordings {:?}",
            crate::print::any(term),
            printer.choices
        );
        Ok(out.strip_prefix(' ').unwrap_or(&out).to_string())
    }

    /// The labels that make the printed line equal to `text`, if there are any.
    pub fn solve(&self, term: &Term, category: &str, text: &str) -> Option<Choices> {
        let tokens = prose::tokens(text);
        if prose::untokenize(&tokens) != text {
            return None;
        }
        let solver = Solver { book: self, tokens: &tokens };
        solver
            .term(term, 0, category, 0, false)
            .into_iter()
            .find(|(end, _)| *end == tokens.len())
            .map(|r| r.1)
    }
}

/// How much of a pattern is not a place to fill.
fn fixed(pattern: &Term) -> usize {
    match pattern {
        Term::Meta(_) => 0,
        Term::Word(_) => 1,
        Term::Node(_, parts) | Term::List(parts) => 1 + parts.iter().map(fixed).sum::<usize>(),
    }
}

/// The parts of a term a pattern takes apart, or nothing when it does not fit.
pub fn unify<'t>(pattern: &Term, term: &'t Term, index: usize) -> Option<Filled<'t>> {
    let mut filled = Filled::new();
    fits(pattern, term, index, &mut filled).then_some(filled)
}

/// Whether a term can stand twice in the meaning of a phrase although the text has it once. Evaluated
/// twice, a call can give two different Records, or take twice as long at every level of a recursion.
fn can_repeat(term: &Term) -> bool {
    const NOT: &[&str] =
        &["call", "method", "apply", "sdo", "expand", "try", "bang", "record", "closure", "jobclosure"];
    !NOT.iter().any(|head| term.is(head)) && term.parts().iter().all(can_repeat)
}

fn fits<'t>(pattern: &Term, term: &'t Term, index: usize, filled: &mut Filled<'t>) -> bool {
    match (pattern, term) {
        (Term::Meta(name), _) => match filled.get(name) {
            Some((_, known)) => *known == term && can_repeat(term),
            None => {
                filled.insert(name.clone(), (index, term));
                true
            }
        },
        (Term::Word(a), Term::Word(b)) => a == b,
        (Term::Node(a, xs), Term::Node(b, ys)) => a == b && fit_all(xs, ys, index, filled),
        (Term::List(xs), Term::List(ys)) => fit_all(xs, ys, index, filled),
        _ => false,
    }
}

fn fit_all<'t>(patterns: &[Term], terms: &'t [Term], index: usize, filled: &mut Filled<'t>) -> bool {
    if patterns.len() != terms.len() {
        return false;
    }
    let mut at = index + 1;
    for (pattern, term) in patterns.iter().zip(terms) {
        if !fits(pattern, term, at, filled) {
            return false;
        }
        at += term.size();
    }
    true
}

/// The operations of the standard that a meaning calls.
fn operations(term: &Term, out: &mut Vec<String>) {
    if let Term::Node("call" | "sdo" | "expand", parts) = term
        && let Term::Word(name) = &parts[0]
    {
        out.push(name.clone());
    }
    term.parts().iter().for_each(|part| operations(part, out));
}

/// The items of a list with their numbers.
fn items(list: &Term, index: usize) -> Vec<(usize, &Term)> {
    let mut at = index + 1;
    let mut out = Vec::new();
    for item in list.parts() {
        out.push((at, item));
        at += item.size();
    }
    out
}

struct Printer<'a> {
    book: &'a Phrasebook,
    choices: Choices,
}

impl Printer<'_> {
    /// The words of a term, with a space in front when its phrase has one there.
    fn term(&mut self, term: &Term, index: usize, category: &str) -> Result<String> {
        // The first label queued for this part, when a phrase that fits here has it.
        let queued = self.choices.iter().position(|(i, _)| *i == index);
        let chosen = queued.and_then(|at| {
            let label = Some(&self.choices[at].1);
            let mut phrases = self.book.of_category(category).filter(|p| p.label.as_ref() == label);
            let phrase = phrases.find(|p| unify(&p.pattern, term, index).is_some())?;
            Some((at, phrase))
        });
        let phrase = match chosen {
            Some((at, phrase)) => {
                self.choices.remove(at);
                phrase
            }
            None => self
                .book
                .usual(term, category)
                .with_context(|| format!("no phrase for {category} `{}`", crate::print::any(term)))?,
        };
        let filled = unify(&phrase.pattern, term, index).expect("the phrase fits");
        let mut out = String::new();
        let mut article = None;
        for piece in &phrase.template {
            let words = self.piece(&piece.part, &filled)?;
            if piece.space && !out.is_empty() {
                out.push(' ');
            }
            if let Some(at) = article.take()
                && takes_an(&words)
            {
                out.insert(at, 'n');
            }
            out.push_str(&words);
            if piece.part == Part::Article {
                article = Some(out.len());
            }
        }
        Ok(out)
    }

    fn piece(&mut self, part: &Part, filled: &Filled) -> Result<String> {
        Ok(match part {
            Part::Fixed(kind) => Token { kind: kind.clone(), space: false, link: None }.text(),
            Part::Name(mark, name) => {
                let text = filled[name].1.text();
                mark.map_or_else(|| text.to_string(), |m| m.wrap(text))
            }
            Part::Rest(name) | Part::Number(name) | Part::Capitals(name) | Part::Title(name) => {
                filled[name].1.text().to_string()
            }
            Part::Schema(name) => schema_words(filled[name].1.text()).to_string(),
            Part::Article => "a".to_string(),
            Part::Hole(name, category, capital) => {
                let (index, term) = filled[name];
                let words = self.term(term, index, category)?;
                if *capital { capitalize(&words) } else { words }
            }
            Part::Items(name, category, join) => {
                let (index, list) = filled[name];
                let items = items(list, index);
                let mut out = String::new();
                for (i, (index, item)) in items.iter().enumerate() {
                    if i > 0 {
                        for token in join.between(i - 1, items.len()) {
                            if token.space {
                                out.push(' ');
                            }
                            out.push_str(&token.text());
                        }
                        out.push(' ');
                    }
                    match named(category, item.text()) {
                        Some(kind) => out.push_str(&Token { kind, space: false, link: None }.text()),
                        None => out.push_str(&self.term(item, *index, category)?),
                    }
                }
                out
            }
        })
    }
}

/// The mark of the items of a list that are names: aliases, or productions.
pub fn mark_of(category: &str) -> Option<Mark> {
    match category {
        "name" => Some(Mark::Alias),
        "grammar" => Some(Mark::Grammar),
        "fieldname" => Some(Mark::Field),
        _ => None,
    }
}

/// An item that is a name, in its mark.
fn named(category: &str, text: &str) -> Option<Kind> {
    mark_of(category).map(|mark| Kind::Marked(mark, text.to_string()))
}

/// Whether “an” goes in front of these words: their first letter is a vowel.
fn takes_an(words: &str) -> bool {
    words
        .chars()
        .find(|c| c.is_alphabetic())
        .is_some_and(|c| matches!(c.to_ascii_lowercase(), 'a' | 'e' | 'i' | 'o' | 'u'))
}

/// How many tokens from `at` hold these words, or none when they are not there.
fn words_at(tokens: &[Token], at: usize, words: &str) -> Option<usize> {
    let expected = prose::tokens(words);
    let found = tokens.get(at..at + expected.len())?;
    let same = found
        .iter()
        .zip(&expected)
        .enumerate()
        .all(|(i, (a, b))| a.kind == b.kind && (i == 0 || a.space == b.space));
    (same && !expected.is_empty()).then_some(expected.len())
}

/// The text with a capital first letter.
pub fn capitalize(text: &str) -> String {
    let mut chars = text.chars();
    match chars.next() {
        Some(first) => first.to_uppercase().chain(chars).collect(),
        None => String::new(),
    }
}

/// Finds the wordings that make a term's words equal to a text.
struct Solver<'a> {
    book: &'a Phrasebook,
    tokens: &'a [Token],
}

/// Where a match ends, and the labels it used.
type Match = (usize, Choices);

/// More matches than this for one part mean the phrasebook is wrong.
const MATCHES: usize = 64;

impl Solver<'_> {
    /// The ways the term's words can start at token `at`.
    fn term(&self, term: &Term, index: usize, category: &str, at: usize, capital: bool) -> Vec<Match> {
        let mut out: Vec<Match> = Vec::new();
        let usual = self.book.usual(term, category).map(|p| p.line);
        for phrase in self.book.of_category(category) {
            let Some(filled) = unify(&phrase.pattern, term, index) else { continue };
            let label = phrase.label.iter().filter(|_| usual != Some(phrase.line));
            let start: Choices = label.map(|l| (index, l.clone())).collect();
            let mut ends = vec![(at, start)];
            for (i, piece) in phrase.template.iter().enumerate() {
                let mut next = Vec::new();
                for (end, choices) in ends {
                    for (end, more) in self.piece(piece, i == 0, &filled, end, capital && i == 0) {
                        next.push((end, choices.iter().cloned().chain(more).collect()));
                    }
                }
                ends = next;
                if ends.is_empty() {
                    break;
                }
            }
            for found in ends {
                if out.len() < MATCHES && !out.iter().any(|(end, _)| *end == found.0) {
                    out.push(found);
                }
            }
        }
        out
    }

    fn piece(&self, piece: &Piece, first: bool, filled: &Filled, at: usize, capital: bool) -> Vec<Match> {
        let one = |ok: bool| if ok { vec![(at + 1, vec![])] } else { vec![] };
        let Some(token) = self.tokens.get(at) else {
            return match &piece.part {
                Part::Items(name, ..) if filled[name].1.parts().is_empty() => vec![(at, vec![])],
                Part::Rest(name) if filled[name].1.text().is_empty() => vec![(at, vec![])],
                _ => vec![],
            };
        };
        let spaced = first || token.space == piece.space;
        match &piece.part {
            Part::Fixed(kind) => one(spaced && same(kind, &token.kind, capital)),
            Part::Name(mark, name) => {
                let text = filled[name].1.text();
                one(spaced
                    && match (mark, &token.kind) {
                        (Some(m), Kind::Marked(n, inner)) => m == n && inner == text,
                        (None, Kind::Plain(word)) => word == text,
                        _ => false,
                    })
            }
            Part::Rest(name)
            | Part::Number(name)
            | Part::Capitals(name)
            | Part::Schema(name)
            | Part::Title(name) => {
                let text = filled[name].1.text();
                let text = if matches!(piece.part, Part::Schema(_)) { schema_words(text) } else { text };
                match spaced.then(|| words_at(self.tokens, at, text)).flatten() {
                    Some(len) => vec![(at + len, vec![])],
                    None => vec![],
                }
            }
            Part::Article => {
                let an = self.tokens.get(at + 1).is_some_and(|t| takes_an(&t.text()));
                one(spaced && token.kind == Kind::Plain(if an { "an" } else { "a" }.to_string()))
            }
            Part::Hole(name, category, big) if spaced => {
                let (index, term) = filled[name];
                self.term(term, index, category, at, *big || capital)
            }
            Part::Items(name, category, join) => {
                let (index, list) = filled[name];
                let items = items(list, index);
                if items.is_empty() {
                    return vec![(at, vec![])];
                }
                if !spaced {
                    return vec![];
                }
                let mut ends: Vec<Match> = vec![(at, vec![])];
                for (i, (index, item)) in items.iter().enumerate() {
                    let mut next = Vec::new();
                    for (end, choices) in ends {
                        let Some(end) = self.separator(*join, i, items.len(), end) else { continue };
                        let found = match named(category, item.text()) {
                            Some(kind) => match self.tokens.get(end).is_some_and(|t| t.kind == kind) {
                                true => vec![(end + 1, vec![])],
                                false => vec![],
                            },
                            None => self.term(item, *index, category, end, false),
                        };
                        next.extend(
                            found
                                .into_iter()
                                .map(|(e, more)| (e, choices.iter().cloned().chain(more).collect())),
                        );
                    }
                    ends = next;
                }
                ends
            }
            Part::Hole(..) => vec![],
        }
    }

    /// The token after what stands before item `i` of `n`, when it is there.
    fn separator(&self, join: Join, i: usize, n: usize, at: usize) -> Option<usize> {
        if i == 0 {
            return Some(at);
        }
        let expected = join.between(i - 1, n);
        let found = self.tokens.get(at..at + expected.len())?;
        (found == expected.as_slice() && self.tokens.get(at + expected.len())?.space)
            .then_some(at + expected.len())
    }
}

/// Whether two tokens are the same, the second with a capital first letter when `capital`.
pub fn same(expected: &Kind, found: &Kind, capital: bool) -> bool {
    match (expected, found) {
        (Kind::Plain(a), Kind::Plain(b)) if capital => capitalize(a) == *b,
        _ => expected == found,
    }
}

/// The pattern of a phrase, in the notation.
fn read_pattern(category: &str, text: &str) -> Result<Term> {
    if text.starts_with('@') {
        let (term, rest) = constructor(text)?;
        ensure!(rest.is_empty(), "after the pattern: `{rest}`");
        return Ok(term);
    }
    match category {
        "expr" | "sum" | "product" | "power" | "prefix" | "single" | "atom" => parse::expr(text),
        "cond" | "either" | "both" | "test" => parse::cond(text),
        "type" | "types" | "onetype" | "kind" | "signature" | "record" => parse::ty(text),
        "closure" => parse::closure_kind(text),
        "step" | "line" | "value" | "prose" => Ok(parse::line(text)?.0),
        "entry" => parse::entry(text),
        "fact" => parse::fact(text),
        "error" => parse::error(text),
        "field" => parse::field_init(text),
        "fieldtype" => parse::field_type(text),
        "param" | "argument" => parse::param(text),
        _ => bail!("no category `{category}`"),
    }
}

/// A constructor with its arguments written out, for what the notation has no syntax of its own:
/// `@child($n, 1)`, `@isa($x, @teither($ts))`. An argument is a place, a constructor or a word.
fn constructor(text: &str) -> Result<(Term, &str)> {
    let (name, mut rest) = text[1..].split_once('(').context("`@name(` expected")?;
    let sorts = signature(name).with_context(|| format!("no constructor `{name}`"))?;
    let mut args = Vec::new();
    loop {
        rest = rest.trim_start();
        if let Some(after) = rest.strip_prefix(')')
            && args.is_empty()
        {
            rest = after;
            break;
        }
        if rest.starts_with('@') {
            let (arg, after) = constructor(rest)?;
            args.push(arg);
            rest = after;
        } else {
            let end = rest.find([',', ')']).context("an argument without end")?;
            args.push(match rest[..end].strip_prefix('$') {
                Some(place) => Term::Meta(place.to_string()),
                None => Term::word(&rest[..end]),
            });
            rest = &rest[end..];
        }
        if let Some(after) = rest.strip_prefix(')') {
            rest = after;
            break;
        }
        rest = rest.strip_prefix(',').context("`,` or `)` expected")?;
    }
    let short = name == "param" && args.len() == 2;
    ensure!(args.len() == sorts.len() || short, "`{name}` has {} arguments", sorts.len());
    Ok((Term::node(name, args), rest))
}

/// The sort of each place of a pattern.
fn places(pattern: &Term, sort: Sort, out: &mut BTreeMap<String, Sort>) -> Result<()> {
    match pattern {
        Term::Meta(name) => {
            out.insert(name.clone(), sort);
        }
        Term::Word(_) => {}
        Term::List(parts) => {
            let item = match sort {
                Sort::Names => Sort::Name,
                Sort::Exprs => Sort::Expr,
                Sort::Conds => Sort::Cond,
                Sort::Types => Sort::Type,
                Sort::Steps => Sort::Step,
                Sort::Fields => Sort::Field,
                Sort::Params => Sort::Param,
                Sort::Entries => Sort::Entry,
                _ => bail!("a list where one {sort:?} goes"),
            };
            for part in parts {
                places(part, item, out)?;
            }
        }
        Term::Node(head, parts) => {
            let sorts = signature(head).with_context(|| format!("no constructor `{head}`"))?;
            for (part, sort) in parts.iter().zip(sorts) {
                places(part, *sort, out)?;
            }
        }
    }
    Ok(())
}

/// The sort of a whole pattern that is one place.
fn whole(category: &str) -> Sort {
    match category {
        "cond" | "either" | "both" | "test" => Sort::Cond,
        "type" | "types" | "onetype" | "kind" | "signature" | "record" | "closure" => Sort::Type,
        "step" | "line" | "prose" => Sort::Step,
        "error" => Sort::Rule,
        _ => Sort::Expr,
    }
}

/// The parts of a template.
fn read_template(text: &str, pattern: &Term, category: &str) -> Result<Vec<Piece>> {
    let mut sorts = BTreeMap::new();
    places(pattern, whole(category), &mut sorts)?;
    let mut pieces = Vec::new();
    let mut rest = text;
    let mut space = false;
    while let Some(first) = rest.chars().next() {
        if first == ' ' {
            space = true;
            rest = &rest[1..];
            continue;
        }
        let (part, len) = match rest.strip_prefix('$') {
            Some(after) => read_hole(after, &sorts).map(|(part, len)| (part, len + 1))?,
            None if rest.starts_with("a(n) ") => (Part::Article, "a(n)".len()),
            None => {
                let token = prose::tokens(rest).into_iter().next().expect("a token starts here");
                let len = token.text().len();
                let part = match token.kind {
                    // `` `&gt;$t` ``: a text with entities.
                    Kind::Marked(Mark::Entity, name) if name.starts_with(">$") => {
                        ensure!(sorts.contains_key(&name[2..]), "the pattern has no `{name}`");
                        Part::Name(Some(Mark::Entity), name[2..].to_string())
                    }
                    // `*"&$s"*`: a String value with an `&` as it is.
                    Kind::Marked(Mark::Raw, name) if name.starts_with("&$") => {
                        ensure!(sorts.contains_key(&name[2..]), "the pattern has no `{name}`");
                        Part::Name(Some(Mark::Raw), name[2..].to_string())
                    }
                    // A String value can start with a `$` of its own.
                    Kind::Marked(mark, name)
                        if name.starts_with('$')
                            && name[1..].starts_with(|c: char| c.is_ascii_alphabetic()) =>
                    {
                        ensure!(sorts.contains_key(&name[1..]), "the pattern has no `{name}`");
                        Part::Name(Some(mark), name[1..].to_string())
                    }
                    kind => Part::Fixed(kind),
                };
                (part, len)
            }
        };
        pieces.push(Piece { part, space });
        space = false;
        rest = &rest[len..];
    }
    ensure!(!pieces.is_empty(), "an empty template");
    Ok(pieces)
}

/// A place of a template, after its `$`: `x`, `x:sum`, `x:Step`, `xs{,and}`, `xs:test{,or}`,
/// `x:rest`.
fn read_hole(text: &str, sorts: &BTreeMap<String, Sort>) -> Result<(Part, usize)> {
    let word = |t: &str| t.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(t.len());
    let mut len = word(text);
    let name = text[..len].to_string();
    let sort = *sorts.get(&name).with_context(|| format!("the pattern has no `${name}`"))?;
    let mut category = usual(sort).to_string();
    let mut capital = false;
    if let Some(after) = text[len..].strip_prefix(':')
        && after.starts_with(|c: char| c.is_ascii_alphabetic())
    {
        let end = word(after);
        category = after[..end].to_string();
        capital = category.starts_with(|c: char| c.is_ascii_uppercase());
        category = category.to_lowercase();
        len += 1 + end;
    }
    let joins = [
        ("{,}", Join::Commas),
        ("{,and}", Join::And),
        ("{,or}", Join::Or),
        ("{nor}", Join::Nor),
        ("{•}", Join::Bullets),
        ("{¶}", Join::Rows),
    ];
    let join = joins.into_iter().find(|(mark, _)| text[len..].starts_with(mark));
    if let Some((mark, join)) = join {
        return Ok((Part::Items(name, category, join), len + mark.len()));
    }
    let part = match (sort, category.as_str()) {
        (_, "rest") => Part::Rest(name),
        (_, "number") => Part::Number(name),
        (_, "words") => Part::Capitals(name),
        (_, "schema") => Part::Schema(name),
        (_, "title") => Part::Title(name),
        (Sort::Name, _) => Part::Name(None, name),
        _ => Part::Hole(name, category, capital),
    };
    Ok((part, len))
}

#[cfg(test)]
mod tests {
    use super::*;

    const BOOK: &str = "\
[atom]
@var($x)
  _$x_

[single]
$f of $n
  the $f of $n

[test]
$x is not $y
  $x is not $y
some a in $xs satisfies (some b in $xs satisfies (a is not b))
  $xs has two different entries {two}
";

    /// spec 010 FR2: evaluated twice, an operation gives two different Records, and the entries of both
    /// are never the same. A meaning that would do so with the one call of the text has no words.
    #[test]
    fn a_call_is_not_repeated() {
        let two = "some a in $xs satisfies (some b in $xs satisfies (a is not b))";
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let printed = |xs: &str| {
            let term = parse::cond(&two.replace("$xs", xs)).expect("a condition");
            book.print(&term, "test", &vec![])
        };
        assert_eq!(printed("xs").expect("a name can stand twice"), "_xs_ has two different entries");
        assert!(printed("Entries of n").is_err());
        let once = BOOK.replace(
            two,
            &two.replace("$xs", "l")
                .replacen("some a", "some l in « $xs » satisfies (some a", 1)
                .replacen("))", ")))", 1),
        );
        let book = Phrasebook::parse(&once).expect("the phrasebook reads");
        let term = "some l in « Entries of n » satisfies (some a in l satisfies (some b in l satisfies (a is not b)))";
        let term = parse::cond(term).expect("a condition");
        let words = book.print(&term, "test", &vec![]).expect("it is evaluated once");
        assert_eq!(words, "the Entries of _n_ has two different entries");
    }

    /// spec 010 FR2, FR3: where the words name no operation, the meaning calls none, unless the phrasebook
    /// says why it does.
    #[test]
    fn a_call_is_named() {
        let phrase = "[step]\nperform Define($x)\n  create the property $x\n";
        let of = |more: &str| Phrasebook::parse(&format!("{more}{phrase}")).map(|_| ());
        let error = of("").expect_err("the words do not name it").to_string();
        assert_eq!(error, "phrasebook line 3: the words do not name Define");
        assert!(of("[unnamed]\nDefine: “create the property”\n").is_ok());
        assert!(of("[host]\nsec-a: host operation Define(x: String): ~unused~\n").is_ok());
        let named = phrase.replace("create the property $x", "perform Define($x)");
        assert!(Phrasebook::parse(&named).is_ok());
    }
}
