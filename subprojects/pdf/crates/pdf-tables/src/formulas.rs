//! What the program of a spot function computes, as one formula (ISO 32000-2, 10.6.3 and 7.10.5). The programs themselves are words of the text, and none of these goes into
//! the repository (spec 003 FR14). So each is run here with `x` and `y` in the place of numbers, and what is left on its stack is the formula.

use anyhow::{Context as _, Result, ensure};

use crate::phrases::{decimal, string};

/// The operators that make one number, or one answer, of one item and of two (annex B).
const OF_ONE: [&str; 5] = ["abs", "cos", "neg", "sin", "sqrt"];
const OF_TWO: [&str; 9] = ["add", "div", "eq", "ge", "gt", "le", "lt", "mul", "sub"];

#[derive(Clone, Debug, PartialEq, Eq)]
enum Formula {
    X,
    Y,
    Number(String),
    One(String, Box<Formula>),
    Two(String, Box<[Formula; 2]>),
    /// The condition, and what it is where that is true and where it is not.
    Choice(Box<[Formula; 3]>),
}

impl Formula {
    /// The term of Lean.
    fn term(&self) -> String {
        match self {
            Formula::X => ".x".to_string(),
            Formula::Y => ".y".to_string(),
            Formula::Number(number) => format!("(.number {number})"),
            Formula::One(operator, a) => format!("(.one {} {})", string(operator), a.term()),
            Formula::Two(operator, of) => {
                format!("(.two {} {} {})", string(operator), of[0].term(), of[1].term())
            }
            Formula::Choice(of) => {
                format!("(.choice {} {} {})", of[0].term(), of[1].term(), of[2].term())
            }
        }
    }
}

/// A word with its place in the program, whose words have one space between them.
type Placed<'a> = (usize, &'a str);

/// The formula of a program as a term of `Except Nat Formula`: where a word of it is no operator, the place of that.
pub fn formula(words: &[String]) -> Result<String> {
    let mut place = 0;
    let mut placed: Vec<Placed> = Vec::new();
    for word in words {
        placed.push((place, word));
        place += word.len() + 1;
    }
    let inside = match placed.as_slice() {
        [(_, "{"), inside @ .., (_, "}")] => inside,
        _ => anyhow::bail!("it is not between braces"),
    };
    let mut stack = vec![Formula::X, Formula::Y];
    match run(inside, &mut stack) {
        Err(place) => Ok(format!(".error {place}")),
        Ok(()) => {
            ensure!(stack.len() == 1, "it leaves {} items", stack.len());
            Ok(format!(".ok {}", stack.pop().context("no item")?.term()))
        }
    }
}

/// Where an expression ends, which begins with the first of these words.
fn end_of(words: &[Placed]) -> Option<usize> {
    let mut depth = 0;
    words.iter().position(|(_, word)| {
        depth += match *word {
            "{" => 1,
            "}" => -1,
            _ => 0,
        };
        depth == 0
    })
}

/// What some words make of a stack, or the place of the first one that can do nothing there.
fn run(words: &[Placed], stack: &mut Vec<Formula>) -> Result<(), usize> {
    // The expressions that no `if` has taken yet.
    let mut expressions: Vec<&[Placed]> = Vec::new();
    let mut at = 0;
    while let Some((place, word)) = words.get(at) {
        let mut pop = || stack.pop().ok_or(*place);
        match *word {
            "{" => {
                let end = end_of(&words[at..]).ok_or(*place)?;
                expressions.push(&words[at + 1..at + end]);
                at += end;
            }
            "if" | "ifelse" => {
                let condition = pop()?;
                let second: &[Placed] = if *word == "if" { &[] } else { expressions.pop().ok_or(*place)? };
                let first = expressions.pop().ok_or(*place)?;
                let mut other = stack.clone();
                run(first, stack)?;
                run(second, &mut other)?;
                if stack.len() != other.len() {
                    return Err(*place);
                }
                for (own, other) in stack.iter_mut().zip(other).filter(|(own, other)| *own != other) {
                    *own = Formula::Choice(Box::new([condition.clone(), own.clone(), other]));
                }
            }
            "pop" => _ = pop()?,
            "dup" => {
                let own = pop()?;
                stack.extend([own.clone(), own]);
            }
            "exch" => {
                let (b, a) = (pop()?, pop()?);
                stack.extend([b, a]);
            }
            "copy" => {
                let Formula::Number(count) = pop()? else { return Err(*place) };
                let count: usize = count.parse().map_err(|_| *place)?;
                let from = stack.len().checked_sub(count).ok_or(*place)?;
                stack.extend_from_within(from..);
            }
            operator if OF_ONE.contains(&operator) => {
                let a = pop()?;
                stack.push(Formula::One(operator.to_string(), Box::new(a)));
            }
            operator if OF_TWO.contains(&operator) => {
                let (b, a) = (pop()?, pop()?);
                stack.push(Formula::Two(operator.to_string(), Box::new([a, b])));
            }
            word => stack.push(Formula::Number(decimal(word).ok_or(*place)?)),
        }
        at += 1;
    }
    if expressions.is_empty() { Ok(()) } else { Err(words.last().map_or(0, |(place, _)| *place)) }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(program: &str) -> Result<String> {
        formula(&program.split(' ').map(str::to_string).collect::<Vec<_>>())
    }

    /// spec 070 FR3, spec 003 FR14: a program becomes what it computes of `x` and `y`, whichever way its numbers go on the stack.
    #[test]
    fn programs_are_formulas() {
        for (program, expected) in [
            ("{ pop }", ".x"),
            ("{ exch pop }", ".y"),
            ("{ sub 0.5 mul }", "(.two \"mul\" (.two \"sub\" .x .y) (.number 0.5))"),
            ("{ pop dup sub abs }", "(.one \"abs\" (.two \"sub\" .x .x))"),
            ("{ 2 copy pop pop pop }", ".x"),
            ("{ 2 copy exch sub sub sub }", "(.two \"sub\" .x (.two \"sub\" .y (.two \"sub\" .y .x)))"),
            ("{ 2 copy ge { pop } { exch pop } ifelse }", "(.choice (.two \"ge\" .x .y) .x .y)"),
            (
                "{ dup 0 lt { pop } { exch pop 1 add } ifelse }",
                "(.choice (.two \"lt\" .y (.number 0)) .x (.two \"add\" .y (.number 1)))",
            ),
            (
                "{ dup 0 gt { neg } if sub }",
                "(.two \"sub\" .x (.choice (.two \"gt\" .y (.number 0)) (.one \"neg\" .y) .y))",
            ),
        ] {
            assert_eq!(of(program).unwrap(), format!(".ok {expected}"), "{program}");
        }
    }

    /// spec 070 FR3: the place of a word that is no operator is told, wherever it stands, and also that of one that lacks its numbers.
    #[test]
    fn programs_that_are_none_say_where() {
        assert_eq!(of("{ pop du }").unwrap(), ".error 6");
        assert_eq!(of("{ dup 0 lt { pop } { exch du } ifelse }").unwrap(), ".error 26");
        assert_eq!(of("{ add add }").unwrap(), ".error 6");
        assert_eq!(of("{ add if }").unwrap(), ".error 6");
        assert_eq!(of("{ add { 1 } }").unwrap(), ".error 10");
        assert_eq!(of("{ dup 0 lt { dup } if pop }").unwrap(), ".error 19");
        assert!(of("{ 1 }").is_err() && of("pop").is_err());
    }
}
