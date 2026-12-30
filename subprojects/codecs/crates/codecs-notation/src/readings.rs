//! What is said by hand about the words of a text: which of them are remarks for people, and what those mean that `words` does not read, in the
//! notation of the text. Each stands by its place, and none of the text's words is here.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

use crate::markdown::Section;
use crate::parse;
use crate::processes::Sets;
use crate::signs::{Form, Piece, Sign};
use crate::tree::{Expr, Function, Item, Stmt};
use crate::words::Paragraph;
use crate::words::phrases::{self, Phrases, Place};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reading {
    Remark,
    /// `marks.txt` or `checks.txt` says what makes it true.
    Elsewhere,
    /// What stands under it is done, and it says nothing itself.
    Head,
    /// What streams have to keep to.
    Requires,
    /// Statements, as they are written there with the line that they begin on.
    Means(String, usize),
    /// Functions.
    Defines(String, usize),
    /// What stands behind it, up to this paragraph, is done when this holds.
    Case(Expr, usize),
    /// A variable is the array of probabilities that another syntax element has.
    As(String, String),
}

/// Write each line that has the name of a set as often as the set has names.
fn unfold(source: &str, sets: &Sets) -> String {
    let mut out = String::new();
    for line in source.lines() {
        let set = sets.iter().find(|(name, _)| line.contains(&***name));
        match set {
            Some((name, all)) => {
                for (own, is_array) in all {
                    // What is zero is so in all places of an array.
                    let zero = if *is_array { "every( 0 )" } else { "0" };
                    out.push_str(&line.replace(&**name, own).replace("$zero", zero));
                    out.push('\n');
                }
            }
            None => {
                out.push_str(line);
                out.push('\n');
            }
        }
    }
    out
}

/// Statements that are written here from this line on.
pub fn steps(source: &str, line: usize) -> Result<Vec<Stmt>> {
    let items = parse::items(&Piece::cut(source, Form::Code, line)?.signs)
        .with_context(|| format!("what is said from line {line} on"))?;
    let step = |item| match item {
        Item::Step(step) => Ok(built_in(step)),
        _ => bail!("line {line}: no step"),
    };
    items.into_iter().map(step).collect()
}

impl Reading {
    /// What it means, with the names of the sets in their places.
    pub fn steps(&self, sets: &Sets) -> Result<Vec<Stmt>> {
        let Reading::Means(source, line) = self else { return Ok(vec![]) };
        steps(&unfold(source, sets), *line)
    }
}

/// The same for what stands in a condition: `is_written( a )`.
fn asked(own: Expr) -> Expr {
    let inside = |own: Box<Expr>| Box::new(asked(*own));
    match own {
        Expr::Call(name, mut inputs) if name == "is_written" && inputs.len() == 1 => {
            Expr::There(Box::new(inputs.remove(0)))
        }
        Expr::Paren(a) => Expr::Paren(inside(a)),
        Expr::Before(mark, a) => Expr::Before(mark, inside(a)),
        Expr::Between(mark, a, b) => Expr::Between(mark, inside(a), inside(b)),
        Expr::Choice(a, b, c) => Expr::Choice(inside(a), inside(b), inside(c)),
        other => other,
    }
}

/// What the notation has no signs for is written as a call: `copy( a, b )`, `forget( a )`, `x = every( 0 )`.
pub fn built_in(own: Stmt) -> Stmt {
    let inside = |own: Box<Stmt>| Box::new(built_in(*own));
    match own {
        Stmt::Do(Expr::Call(name, mut inputs)) if name == "copy" && inputs.len() == 2 => {
            let from = inputs.remove(1);
            Stmt::Copy(inputs.remove(0), from)
        }
        Stmt::Do(Expr::Call(name, mut inputs)) if name == "forget" && inputs.len() == 1 => {
            Stmt::Forget(inputs.remove(0))
        }
        Stmt::Do(Expr::Call(name, mut inputs)) if name == "require" && inputs.len() == 1 => {
            Stmt::Require(asked(inputs.remove(0)))
        }
        Stmt::Set(to, mark, Expr::Call(name, mut inputs)) if name == "every" && inputs.len() == 1 => {
            Stmt::Set(to, mark, Expr::Every(Box::new(inputs.remove(0))))
        }
        Stmt::Block(all) => Stmt::Block(all.into_iter().map(built_in).collect()),
        Stmt::If(condition, yes, no) => Stmt::If(asked(condition), inside(yes), no.map(inside)),
        Stmt::While(condition, body) => Stmt::While(condition, inside(body)),
        Stmt::DoWhile(body, condition) => Stmt::DoWhile(inside(body), condition),
        Stmt::For(first, condition, next, body) => Stmt::For(first, condition, next, inside(body)),
        other => other,
    }
}

/// What is read by hand, by section and paragraph.
#[derive(Debug, Default)]
pub struct Readings {
    all: BTreeMap<(String, usize), Reading>,
    /// Sections with the title of a process that describe none, or none that is read.
    others: BTreeSet<String>,
    /// Sections that describe one although their titles do not say so.
    processes: BTreeSet<String>,
    /// Constants that the text calls by another name where it uses them.
    names: Vec<(String, String)>,
    /// Tables whose rows end behind the last value that they need.
    short: BTreeSet<String>,
    /// Variables of a process that begin with a capital letter and are its own.
    own: BTreeSet<(String, String)>,
    /// The variables that a decoder has from the start, with their values.
    given: Vec<(String, i64)>,
    /// What functions of the pseudo-code do first, by their names: statements with the line that they begin on.
    first: Vec<(String, String, usize)>,
    /// Signs that are remarks, by section and paragraph: their numbers, from 1.
    remarks: BTreeMap<(String, usize), Vec<usize>>,
    /// Signs of a paragraph that are others than they should be.
    slips: BTreeMap<(String, usize), Vec<Slip>>,
    /// Phrases that the reader looks for, by their names and their places in the text.
    phrases: Vec<(String, Place)>,
}

/// A slip in a sentence.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Slip {
    /// The number of the sign, from 1.
    at: usize,
    is: String,
    /// Nothing, or several signs.
    should: Vec<String>,
    /// The page of `docs/spec-issues/` that says why.
    page: String,
}

/// `3-5,8`
pub fn numbers(own: &str) -> Result<Vec<usize>> {
    let mut all = Vec::new();
    for part in own.split(',') {
        let (from, to) = part.split_once('-').unwrap_or((part, part));
        let number = |own: &str| own.parse::<usize>().with_context(|| format!("`{own}` is no number"));
        all.extend(number(from)?..=number(to)?);
    }
    Ok(all)
}

impl Readings {
    /// The lines that `readings.txt` says at its beginning.
    pub fn parse(source: &str) -> Result<Readings> {
        let mut own = Readings::default();
        let mut lines = source.lines().enumerate().peekable();
        while let Some((at, line)) = lines.next() {
            let words: Vec<&str> = line.split_whitespace().collect();
            let what = || format!("line {}: `{line}`", at + 1);
            match words[..] {
                [] => {}
                [first, ..] if first.starts_with('#') => {}
                ["own", section, ..] => {
                    own.own.extend(words[2..].iter().map(|name| (section.to_string(), name.to_string())));
                }
                ["remark", section, paragraph, signs] => {
                    let key = (section.to_string(), paragraph.parse().with_context(what)?);
                    own.remarks.entry(key).or_default().extend(numbers(signs).with_context(what)?);
                }
                [kind @ ("remarks" | "requires" | "head" | "elsewhere"), section, all] => {
                    let reading = match kind {
                        "remarks" => Reading::Remark,
                        "requires" => Reading::Requires,
                        "elsewhere" => Reading::Elsewhere,
                        _ => Reading::Head,
                    };
                    for number in numbers(all).with_context(what)? {
                        own.add(section, number, reading.clone())?;
                    }
                }
                ["case", section, all, ..] => {
                    let all = numbers(all).with_context(what)?;
                    let condition = words[3..].join(" ");
                    let condition = parse::expression(&Piece::cut(&condition, Form::Code, at + 1)?.signs)?;
                    own.add(section, all[0], Reading::Case(condition, all[all.len() - 1]))?;
                }
                ["as", section, all, name, element] => {
                    for number in numbers(all).with_context(what)? {
                        own.add(section, number, Reading::As(name.into(), element.into()))?;
                    }
                }
                ["given", name, value] => own.given.push((name.into(), value.parse().with_context(what)?)),
                ["phrase", name, section, paragraph, signs, of] => {
                    ensure!(phrases::is_known(name), "{}: nobody looks for `{name}`", what());
                    let place = Place {
                        section: section.into(),
                        paragraph: paragraph.parse().with_context(what)?,
                        signs: numbers(signs).with_context(what)?,
                        of: of.parse().with_context(what)?,
                    };
                    own.phrases.push((name.into(), place));
                }
                ["short", name] => {
                    own.short.insert(name.into());
                }
                ["process", section] => {
                    own.processes.insert(section.into());
                }
                ["name", is, other, _] => own.names.push((is.into(), other.into())),
                ["other", section] => {
                    own.others.insert(section.into());
                }
                ["slip", section, paragraph, sign, is, .., page] => {
                    let key = (section.to_string(), paragraph.parse().with_context(what)?);
                    own.slips.entry(key).or_default().push(Slip {
                        at: sign.parse().with_context(what)?,
                        is: is.into(),
                        should: words[5..words.len() - 1].iter().map(|own| own.to_string()).collect(),
                        page: page.into(),
                    });
                }
                [kind @ ("means" | "defines" | "first"), section, all, ..] => {
                    let mut code = String::new();
                    while let Some((_, line)) = lines.next_if(|(_, line)| line.starts_with(' ')) {
                        code.push_str(line);
                        code.push('\n');
                    }
                    if let ("first", [function]) = (kind, &words[3..]) {
                        own.first.push((function.to_string(), code, at + 2));
                        for number in numbers(all).with_context(what)? {
                            own.add(section, number, Reading::Defines(String::new(), at + 2))?;
                        }
                        continue;
                    }
                    ensure!(words.len() == 3, "{}: no reading", what());
                    for (index, number) in numbers(all).with_context(what)?.into_iter().enumerate() {
                        // Several paragraphs that say one thing: the first has it.
                        let code = if index == 0 { code.clone() } else { String::new() };
                        let reading = if kind == "means" { Reading::Means } else { Reading::Defines };
                        own.add(section, number, reading(code, at + 2))?;
                    }
                }
                _ => bail!("{}: no reading", what()),
            }
        }
        Ok(own)
    }

    fn add(&mut self, section: &str, number: usize, reading: Reading) -> Result<()> {
        let old = self.all.insert((section.into(), number), reading);
        ensure!(old.is_none(), "{section} {number} is read twice");
        Ok(())
    }

    /// The functions that are defined by hand, with their sections.
    pub fn defined(&self, sets: &Sets) -> Result<Vec<(String, Function)>> {
        let mut all = Vec::new();
        for ((section, _), reading) in &self.all {
            let Reading::Defines(source, line) = reading else { continue };
            let items = parse::items(&Piece::cut(&unfold(source, sets), Form::Code, *line)?.signs)
                .with_context(|| format!("what is defined from line {line} on"))?;
            for item in items {
                let Item::Function(mut own) = item else { bail!("line {line}: no function") };
                own.body = own.body.into_iter().map(built_in).collect();
                all.push((section.clone(), own));
            }
        }
        Ok(all)
    }

    pub fn of(&self, section: &str, number: usize) -> Option<&Reading> {
        self.all.get(&(section.to_string(), number))
    }

    /// The variables that a process has although their names begin with a capital letter.
    pub fn own(&self, section: &str) -> BTreeSet<String> {
        self.own.iter().filter(|(own, _)| own == section).map(|(_, name)| name.clone()).collect()
    }

    /// The signs of a paragraph but for those that are remarks.
    pub fn without_remarks(&self, section: &str, number: usize, signs: &[Sign]) -> Result<Vec<Sign>> {
        let none = Vec::new();
        let remarks = self.remarks.get(&(section.to_string(), number)).unwrap_or(&none);
        let is_there = remarks.iter().all(|at| (1..=signs.len()).contains(at));
        ensure!(is_there, "{section} {number} has {} signs, and a remark behind them", signs.len());
        Ok(signs
            .iter()
            .enumerate()
            .filter(|(at, _)| !remarks.contains(&(at + 1)))
            .map(|(_, own)| own.clone())
            .collect())
    }

    /// The signs of a paragraph that are called remarks: some of them, or all.
    pub fn called_remarks<'a>(&self, section: &str, number: usize, signs: &'a [Sign]) -> Vec<&'a str> {
        let is_all = matches!(self.of(section, number), Some(Reading::Remark));
        let some = self.remarks.get(&(section.to_string(), number));
        let is_one = |at: usize| is_all || some.is_some_and(|own| own.contains(&at));
        signs.iter().enumerate().filter(|(at, _)| is_one(at + 1)).map(|(_, own)| &*own.text).collect()
    }

    /// The phrases with their words, which are those of the text.
    pub fn phrases(&self, sections: &[Section]) -> Result<Phrases> {
        Phrases::read(&self.phrases, sections)
    }

    pub fn given(&self) -> &[(String, i64)] {
        &self.given
    }

    /// What a function of the pseudo-code does before what its text has.
    pub fn first(&self, function: &str) -> Result<Vec<Stmt>> {
        let mut all = Vec::new();
        for (_, code, line) in self.first.iter().filter(|(own, ..)| own == function) {
            all.extend(steps(code, *line)?);
        }
        Ok(all)
    }

    pub fn is_process(&self, section: &str) -> bool {
        self.processes.contains(section)
    }

    pub fn is_short(&self, table: &str) -> bool {
        self.short.contains(table)
    }

    pub fn names(&self) -> &[(String, String)] {
        &self.names
    }

    pub fn is_no_process(&self, section: &str) -> bool {
        self.others.contains(section)
    }

    /// Put the signs of a paragraph right.
    pub fn correct(&self, section: &str, number: usize, own: &mut Paragraph) -> Result<()> {
        let Some(all) = self.slips.get(&(section.to_string(), number)) else { return Ok(()) };
        let first = own.piece.signs.len() - own.signs().len();
        for Slip { at, is, should, .. } in all.iter().rev() {
            let place = first + at - 1;
            let sign = own.piece.signs.get(place).filter(|sign| sign.text == *is);
            let sign = sign.with_context(|| format!("{section} {number}: sign {at} is no `{is}`"))?.clone();
            own.piece.signs.splice(place..=place, should.iter().map(|own| sign.instead(own)));
        }
        Ok(())
    }

    /// Every place of which something is said, to see that each is there.
    pub fn places(&self) -> impl Iterator<Item = &(String, usize)> {
        self.all.keys().chain(self.remarks.keys()).chain(self.slips.keys())
    }

    /// The pages that say why a slip is one.
    pub fn pages(&self) -> BTreeSet<&str> {
        self.slips.values().flatten().map(|own| &*own.page).collect()
    }
}
