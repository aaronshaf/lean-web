//! `unicode/collation`: the files `CollationTest_*.txt` of UTS #10 (§12.2), whose lines are texts in their order: each has to come after the one
//! before it or be equal to it, with the default table and all levels, by the code points at last (spec 061 FR5, FR17).
//!
//! Behind each text is a comment with its weights. The standard does not ask for them, only for the order; they are compared here all the same,
//! because a wrong weight can hide between two lines that are far from each other.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

use crate::files::{Points, points};

pub struct Collation;

/// The two settings that there are files for, as the program and as the files call them, and how many levels their weights have.
const SETTINGS: [(&str, &str, usize); 2] = [("non-ignorable", "NON_IGNORABLE", 3), ("shifted", "SHIFTED", 4)];

/// How many lines a case has.
const LINES: usize = 2000;

/// A line: a text, and its weights by levels.
#[derive(Debug, PartialEq, Eq)]
struct Line {
    text: Points,
    weights: Vec<Points>,
}

/// `0061 0021;\t# (a) LATIN SMALL LETTER A\t[2485 | 0020 | 0002 | FFFF 0269 |]`: behind the last bar would be the text itself. The
/// comments of a text can have brackets too, so the last one is what counts.
fn line(line: &str, levels: usize) -> Result<Line> {
    let (text, comment) = line.split_once(';').with_context(|| format!("`{line}` has no text"))?;
    let (_, weights) = comment.rsplit_once('[').with_context(|| format!("`{line}` has no weights"))?;
    let weights = weights.trim_end().strip_suffix("|]").with_context(|| format!("`{line}` has no end"))?;
    let weights: Vec<Points> = weights.split('|').map(points).collect::<Result<_>>()?;
    ensure!(weights.len() == levels, "`{line}` has weights of {} levels", weights.len());
    Ok(Line { text: points(text)?, weights })
}

fn read(text: &str, levels: usize) -> Result<Vec<Line>> {
    let data = text.lines().filter(|line| !line.is_empty() && !line.starts_with('#'));
    data.map(|own| line(own, levels)).collect()
}

/// What the text of the standard gives for the weights of a comment. By table 11 every element that is not variable has the fourth weight
/// FFFF, and in the comments of 18.0.0 U+FFFE has 0001, which nothing else has (`docs/spec-issues/fourth-weight-of-a-separator.md`).
fn by_the_text(mut weights: Vec<Points>) -> Vec<Points> {
    for weight in weights.get_mut(3).into_iter().flatten() {
        if *weight == 1 {
            *weight = 0xFFFF;
        }
    }
    weights
}

/// The levels of a key, between which is a 0. The last one is the text.
fn levels(key: &Value) -> Option<Vec<Points>> {
    let numbers = key.as_array()?.iter().map(|n| u32::try_from(n.as_u64()?).ok());
    let numbers: Points = numbers.collect::<Option<_>>()?;
    let mut found: Vec<Points> = numbers.split(|&n| n == 0).map(<[u32]>::to_vec).collect();
    found.pop()?;
    Some(found)
}

/// The one file with a name under a directory.
fn find(directory: &Path, name: &str) -> Result<PathBuf> {
    let mut found = Vec::new();
    let mut open = vec![directory.to_path_buf()];
    while let Some(directory) = open.pop() {
        for entry in
            std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?
        {
            let path = entry?.path();
            if path.is_dir() {
                open.push(path);
            } else if path.file_name().is_some_and(|own| own == name) {
                found.push(path);
            }
        }
    }
    match &found[..] {
        [path] => Ok(path.clone()),
        _ => bail!("{} has {name} {} times", directory.display(), found.len()),
    }
}

impl Suite for Collation {
    fn name(&self) -> &str {
        "collation"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for (version, directory) in inputs.versions("unicode-tests")? {
            for (setting, file, count) in SETTINGS {
                let path = find(&directory.join("collation"), &format!("CollationTest_{file}.txt"))?;
                let text =
                    std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
                let lines = read(&text, count).with_context(|| path.display().to_string())?;
                ensure!(!lines.is_empty(), "{} has no lines", path.display());
                for first in (0..lines.len()).step_by(LINES) {
                    // The last text of the case before is the first one of this, so that every two lines are compared.
                    let own = &lines[first.saturating_sub(1)..lines.len().min(first + LINES)];
                    let texts: Vec<&Points> = own.iter().map(|line| &line.text).collect();
                    let weights: Vec<Vec<Points>> =
                        own.iter().map(|line| by_the_text(line.weights.clone())).collect();
                    cases.push(Case {
                        id: format!("{setting}/{version}/{}", first + 1),
                        request: json!({
                            "version": version, "ask": "sortKeys", "variables": setting, "texts": texts,
                        }),
                        expected: json!(weights),
                    });
                }
            }
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let expected = case.expected.as_array().map_or(&[][..], Vec::as_slice);
        let (Some(orders), Some(keys)) = (answer["orders"].as_str(), answer["keys"].as_array()) else {
            return Verdict::fail(format!("no answer: {}", excerpt(&answer.to_string())));
        };
        if keys.len() != expected.len() || orders.len() + 1 != expected.len() {
            return Verdict::fail("not every text has an answer");
        }
        if orders.contains('<') {
            return Verdict::fail("a text comes before the one that it stands behind");
        }
        if keys.iter().zip(expected).any(|(key, weights)| json!(levels(key)) != *weights) {
            return Verdict::fail("a text has other weights than its comment");
        }
        Verdict::pass()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const LINE: &str = "0061 005B;\t# (a) LATIN SMALL LETTER A [\t[2485 | 0020 | 0002 | FFFF 0290 |]";

    /// spec 061 FR17: a line has a text and its weights by levels, also when there are none; one that is no such line is refused.
    #[test]
    fn lines_are_read_with_their_weights() {
        let own = line(LINE, 4).unwrap();
        assert_eq!(own.text, [0x61, 0x5B]);
        assert_eq!(own.weights, [vec![0x2485], vec![0x20], vec![2], vec![0xFFFF, 0x290]]);
        let ignored = line("0000;\t# ('\\u0000') <NULL>\t[| | |]", 3).unwrap();
        assert_eq!(ignored.weights, vec![Points::new(); 3]);
        assert_eq!(read(&format!("# a comment\n\n{LINE}\n"), 4).unwrap(), [own]);
        for wrong in
            ["0061", "0061; # a", "0061; # [2485 | 0020 | 0002 | FFFF", "X; # [2485 | 0020 | 0002 | FFFF |]"]
        {
            assert!(line(wrong, 4).is_err(), "{wrong}");
        }
        assert!(line(LINE, 3).is_err());
    }

    /// spec 061 FR17: the order of every two lines counts, and every weight.
    #[test]
    fn orders_and_weights_are_judged() {
        let expected = json!([[[1], [2], [3]], [[1, 1], [2], [3]]]);
        let case = Case { id: "x/1.0/1".into(), request: json!(null), expected };
        let answer = |orders: &str, last: u32| json!({ "orders": orders, "keys": [[1, 0, 2, 0, 3, 0, 9], [1, 1, 0, 2, 0, last, 0, 9]] });
        assert_eq!(Collation.judge(&case, &answer(">", 3)), Verdict::pass());
        assert_eq!(Collation.judge(&case, &answer("=", 3)), Verdict::pass());
        for wrong in [answer("<", 3), answer(">", 4), answer("", 3), json!({ "orders": ">" }), json!(null)] {
            assert_ne!(Collation.judge(&case, &wrong), Verdict::pass(), "{wrong}");
        }
        assert_eq!(levels(&json!([0, 0, 0, 7])), Some(vec![vec![], vec![], vec![]]));
    }

    /// spec 061 FR5: a comment's fourth weight of U+FFFE is what table 11 says, wherever it stands, and no other weight is touched.
    #[test]
    fn the_fourth_weight_of_a_separator_is_that_of_the_text() {
        let weights = |last: &[u32]| vec![vec![0x2485, 0x200], vec![0x20, 0x20], vec![2, 1], last.to_vec()];
        assert_eq!(by_the_text(weights(&[0xFFFF, 1, 0x269])), weights(&[0xFFFF, 0xFFFF, 0x269]));
        assert_eq!(by_the_text(vec![vec![0x200], vec![0x20], vec![1]]), [[0x200], [0x20], [1]]);
    }
}
