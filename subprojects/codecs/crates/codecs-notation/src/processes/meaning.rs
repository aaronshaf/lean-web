//! What conditions, ranges and tables mean, as expressions and statements of the notation.

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, bail};

use crate::constants;
use crate::markdown::Block;
use crate::parse;
use crate::signs::{Form, Piece};
use crate::tree::{Expr, Stmt};
use crate::words::{Condition, MULTIPLE, Range, Test};

pub fn between(mark: &str, left: Expr, right: Expr) -> Expr {
    Expr::Between(mark.into(), Box::new(left), Box::new(right))
}

fn paren(own: Expr) -> Expr {
    Expr::Paren(Box::new(own))
}

pub fn set(name: &str, value: Expr) -> Stmt {
    Stmt::Set(Expr::Name(name.into()), "=".into(), value)
}

/// Several expressions with one mark between them.
fn several(mark: &str, all: impl IntoIterator<Item = Expr>) -> Option<Expr> {
    all.into_iter().reduce(|all, own| between(mark, all, own))
}

/// Statements for every number of these ranges, the first one outermost.
pub fn over(ranges: &[Range], all: Vec<Stmt>) -> Vec<Stmt> {
    ranges.iter().rev().fold(all, |all, own| {
        let name = || Expr::Name(own.name.clone());
        let first = set(&own.name, own.from.clone());
        match &own.to {
            Some((_, to)) => {
                // `i = (size-2)..0` goes down: nothing counts up to zero but zero itself.
                let is_zero = |own: &Expr| matches!(own, Expr::Number(own) if own == "0");
                let (step, mark) =
                    if is_zero(to) && !is_zero(&own.from) { ("--", ">=") } else { ("++", "<=") };
                let next = Stmt::Do(Expr::After(Box::new(name()), step.into()));
                let condition = between(mark, name(), to.clone());
                let body = Box::new(Stmt::Block(all));
                vec![Stmt::For(Some(Box::new(first)), condition, Some(Box::new(next)), body)]
            }
            None => std::iter::once(first).chain(all).collect(),
        }
    })
}

/// Whether one of several has to be so of an expression.
fn tested(left: &Expr, test: &Test) -> Option<Expr> {
    let all = test.with.iter().map(|(_, with)| match test.mark {
        MULTIPLE => between("==", between("%", left.clone(), paren(with.clone())), Expr::Number("0".into())),
        mark => between(mark, left.clone(), with.clone()),
    });
    let own = several("||", all)?;
    Some(if test.with.len() > 1 { paren(own) } else { own })
}

/// What a condition means, an expression.
pub fn meaning(own: &Condition) -> Result<Expr> {
    let nothing = "nothing to compare with";
    Ok(match own {
        Condition::Holds(own, _) => own.clone(),
        Condition::Written(own, _, is) => {
            let there = Expr::There(Box::new(own.clone()));
            if *is { there } else { Expr::Before("!".into(), Box::new(there)) }
        }
        Condition::Compare(left, tests) => {
            let all = tests.iter().map(|one| tested(left, one)).collect::<Option<Vec<_>>>();
            several("&&", all.context(nothing)?).context("no test")?
        }
        Condition::Both(all, one) => {
            let all = all.iter().map(|(_, left)| tested(left, one)).collect::<Option<Vec<_>>>();
            several("&&", all.context(nothing)?).context("no test")?
        }
        Condition::All(_) => bail!("conditions that are not listed"),
        Condition::Several(all) => {
            // `a, b, and c`: a comma means what comes in the end. `and` binds closer than `or`.
            let mut groups: Vec<Vec<Expr>> = vec![vec![]];
            for (at, (words, own)) in all.iter().enumerate() {
                let is_or = |words: &Vec<String>| words.last().is_some_and(|word| word == "or");
                let is_new = if words == &[","] {
                    all[at..].iter().any(|(words, _)| is_or(words))
                } else {
                    is_or(words)
                };
                if at > 0 && is_new {
                    groups.push(vec![]);
                }
                let own = match own {
                    Condition::Several(_) | Condition::Holds(..) => paren(meaning(own)?),
                    _ => meaning(own)?,
                };
                groups.last_mut().context("a group")?.push(own);
            }
            let is_one = groups.len() == 1;
            let groups = groups.into_iter().filter_map(|own| several("&&", own));
            several("||", groups.map(|own| if is_one { own } else { paren(own) })).context("no conditions")?
        }
    })
}

/// The arrays of which a condition asks whether something has been written there for this frame.
pub fn asked_of_frame(own: &Condition, all: &mut BTreeSet<String>) {
    match own {
        Condition::Written(own, ..) => all.extend(own.base().map(str::to_string)),
        Condition::Several(own) => own.iter().for_each(|(_, one)| asked_of_frame(one, all)),
        _ => {}
    }
}

/// A table that says what a variable is for the values of others: their names are in its head, that of the variable is the last.
pub fn chosen(block: &Block) -> Result<Vec<Stmt>> {
    if !constants::of_table(block)?.is_empty() {
        return Ok(vec![]);
    }
    let mut rows = constants::rows(block);
    // A bar at the end of a line begins no cell.
    let count = rows.first().map_or(0, |head| head.iter().filter(|own| !own.is_empty()).count());
    rows.iter_mut().for_each(|row| row.truncate(count));
    let (head, rows) = rows.split_first().context("an empty table")?;
    let expression = |own: &str| parse::expression(&Piece::cut(own, Form::Code, block.line)?.signs);
    if head.len() < 2 || !head.iter().all(|own| parse::is_name(own)) {
        return Ok(vec![]);
    }
    let (names, to) = head.split_at(head.len() - 1);
    let mut chain: Option<Stmt> = None;
    for row in rows.iter().rev() {
        let Some((value, given)) = row.split_last().filter(|(value, _)| **value != "N/A") else { continue };
        let mut tests = Vec::new();
        for (name, own) in names.iter().zip(given) {
            tests.push(between("==", Expr::Name(name.clone()), expression(own)?));
        }
        let step = set(&to[0], expression(value)?);
        chain =
            Some(Stmt::If(several("&&", tests).context("no value")?, Box::new(step), chain.map(Box::new)));
    }
    Ok(chain.into_iter().collect())
}
