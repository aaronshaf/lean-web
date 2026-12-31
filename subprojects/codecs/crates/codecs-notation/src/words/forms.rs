//! Wordings that a text has beside those that `clauses` reads: `readings.txt` says of each which of those it means, `reads <words> => <words>`. One line holds
//! for every sentence with this form. `$a` stands for an expression and `@a` for one sign, `a|b` for one of several words, and a word with `?` behind it can
//! be missing. The lines are gone through in their order, each at every place.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};

use crate::parse;
use crate::signs::Sign;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Part {
    Words { all: Vec<String>, is_needed: bool },
    Expression(String),
    Sign(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Wording {
    from: Vec<Part>,
    to: Vec<Part>,
}

fn part(own: &str) -> Part {
    let hole =
        |mark: char| own.strip_prefix(mark).filter(|own| own.starts_with(|c: char| c.is_ascii_lowercase()));
    if let Some(name) = hole('$') {
        return Part::Expression(name.into());
    }
    if let Some(name) = hole('@') {
        return Part::Sign(name.into());
    }
    let (own, is_needed) = match own.strip_suffix('?') {
        Some(short) if !short.is_empty() => (short, false),
        _ => (own, true),
    };
    let all = if own == "||" || own == "|" {
        vec![own.into()]
    } else {
        own.split('|').map(str::to_string).collect()
    };
    Part::Words { all, is_needed }
}

impl Wording {
    pub fn read(line: &str) -> Result<Wording> {
        let (from, to) =
            line.split_once(" => ").or_else(|| Some((line.strip_suffix(" =>")?, ""))).context("no `=>`")?;
        let parts = |own: &str| own.split_whitespace().map(part).collect::<Vec<_>>();
        let own = Wording { from: parts(from), to: parts(to) };
        let is_known = |one: &Part| match one {
            Part::Words { all, is_needed } => all.len() == 1 && *is_needed,
            hole => own.from.contains(hole),
        };
        ensure!(
            !own.from.is_empty() && own.to.iter().all(is_known),
            "`{line}` says something that it has not read"
        );
        Ok(own)
    }

    /// Where it ends when it begins here, and what stands in its holes.
    fn behind(&self, signs: &[Sign], mut at: usize) -> Option<(usize, BTreeMap<&str, Vec<Sign>>)> {
        let mut holes = BTreeMap::new();
        for own in &self.from {
            match own {
                Part::Words { all, is_needed } => {
                    let is_it = signs.get(at).is_some_and(|sign| all.contains(&sign.text));
                    if is_it {
                        at += 1;
                    } else if *is_needed {
                        return None;
                    }
                }
                Part::Sign(name) => {
                    holes.insert(&**name, vec![signs.get(at)?.clone()]);
                    at += 1;
                }
                Part::Expression(name) => {
                    let end = parse::in_words(signs, at).ok()?.1;
                    holes.insert(&**name, signs[at..end].to_vec());
                    at = end;
                }
            }
        }
        Some((at, holes))
    }

    fn put(&self, signs: &[Sign], at: usize, holes: &BTreeMap<&str, Vec<Sign>>) -> Vec<Sign> {
        let first = &signs[at];
        let mut out: Vec<Sign> = Vec::new();
        for own in &self.to {
            match own {
                Part::Words { all, .. } => out.push(first.instead(&all[0])),
                Part::Expression(name) | Part::Sign(name) => out.extend(holes[&**name].iter().cloned()),
            }
        }
        out
    }
}

/// The signs with every form that is there in the words that it means, and which of them were.
pub fn rewritten(signs: &[Sign], forms: &[Wording]) -> (Vec<Sign>, Vec<usize>) {
    let mut own = signs.to_vec();
    let mut used = Vec::new();
    for (number, form) in forms.iter().enumerate() {
        let mut at = 0;
        while at < own.len() {
            match form.behind(&own, at) {
                Some((end, holes)) if end > at => {
                    let by = form.put(&own, at, &holes);
                    let count = by.len();
                    own.splice(at..end, by);
                    at += count;
                    used.push(number);
                }
                _ => at += 1,
            }
        }
    }
    (own, used)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::signs::{Form as Cut, Piece};

    /// spec 068 FR21: a line about a wording holds for every sentence that has it, with what stands in its holes, and one line goes on from the one before.
    #[test]
    fn wordings_mean_others() {
        let forms: Vec<Wording> = [
            "the lid $a is shut => Lid[ $a ] is equal to 1",
            "$a is painted bright? @c => $a is set equal to @c",
            "with a|one key =>",
        ]
        .map(|line| Wording::read(line).unwrap())
        .to_vec();
        let of = |source: &str| {
            let signs = Piece::cut(source, Cut::Words, 1).unwrap().signs;
            let own = rewritten(&signs, &forms).0;
            own.iter().map(|sign| &*sign.text).collect::<Vec<_>>().join(" ")
        };
        assert_eq!(
            of("If the lid b + 1 is shut with one key, x is painted red."),
            "If Lid[ b + 1 ] is equal to 1 , x is set equal to red ."
        );
        assert_eq!(of("the lid is shut"), "the lid is shut");
        assert!(Wording::read("a $b => $c").is_err() && Wording::read("a b").is_err());
    }
}
