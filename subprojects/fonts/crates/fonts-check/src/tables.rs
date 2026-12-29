//! `fonts/tables`: every table of every font of the corpus, read whole (spec 064 FR1).
//!
//! The Lean program follows all offsets of a table and gives every number that is behind them. A structure with a field too many,
//! too few or of another size reads what is another structure's, and leaves bytes that nobody reads. So every byte has to be read
//! by exactly one number, or by one that several structures share as a whole; and what nothing reads has to be padding: at most
//! three zeros. The fonts are other people's, so what they get wrong is in the expectations, each with what explains it.

use anyhow::Result;
use conformance::{Case, Inputs, Suite, Verdict};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::corpus::fonts;

pub struct Tables;

/// What the Lean program says of a table.
#[derive(Debug, Deserialize)]
struct Answer {
    /// Why it cannot be read, or parts of it cannot.
    faults: Vec<String>,
    /// At how many places two numbers have some of their bytes in common.
    shared: usize,
    /// How many numbers are not in the table, or not as a whole.
    outside: usize,
    /// The ranges that nothing reads: where each begins, its size, and whether it is all zeros.
    unread: Vec<(usize, usize, bool)>,
}

/// The most zeros that fill up what is before a number of 32 bits.
const PADDING: usize = 3;

impl Suite for Tables {
    fn name(&self) -> &str {
        "tables"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for file in fonts(|input| inputs.directory(input))? {
            let is_collection = file.fonts.len() > 1;
            for (index, tags) in file.fonts.iter().enumerate() {
                for tag in tags {
                    let of = if is_collection { format!("{index}/") } else { String::new() };
                    cases.push(Case {
                        id: format!("{}/{of}{}", file.id, named(tag)),
                        request: json!({ "whole": tag, "of": file.path, "index": index }),
                        expected: Value::Null,
                    });
                }
            }
        }
        Ok(cases)
    }

    fn judge(&self, _: &Case, answer: &Value) -> Verdict {
        match Answer::deserialize(answer) {
            Ok(answer) => judged(&answer),
            Err(why) => Verdict::fail(format!("no answer about a table: {why}")),
        }
    }
}

/// A tag as a part of a case's name: `CFF`, `OS_2`, and `a%00b` for what no tag should have.
fn named(tag: &str) -> String {
    let one = |c: char| match c {
        '/' => "_".to_string(),
        c if c.is_ascii_alphanumeric() => c.to_string(),
        c => format!("%{:02X}", u32::from(c)),
    };
    tag.trim_end_matches(' ').chars().map(one).collect()
}

fn judged(answer: &Answer) -> Verdict {
    if let Some((first, rest)) = answer.faults.split_first() {
        let more = if rest.is_empty() { String::new() } else { format!(", and {} faults more", rest.len()) };
        return Verdict::fail(format!("{first}{more}"));
    }
    if answer.shared > 0 {
        return Verdict::fail("two numbers have some of their bytes in common");
    }
    if answer.outside > 0 {
        return Verdict::fail(format!("{} numbers are not in the table", answer.outside));
    }
    let (zeros, others): (Vec<_>, Vec<_>) = answer
        .unread
        .iter()
        .filter(|(_, size, is_zero)| !is_zero || *size > PADDING)
        .partition(|range| range.2);
    let sum = |ranges: &[&(usize, usize, bool)]| ranges.iter().map(|range| range.1).sum::<usize>();
    match (sum(&others), sum(&zeros)) {
        (0, 0) => Verdict::pass(),
        (0, zeros) => Verdict::fail(format!("nothing reads {zeros} zeros, and they are no padding")),
        (others, _) => Verdict::fail(format!("nothing reads {others} of its bytes")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR1: a table is read whole when each of its bytes belongs to one number, but for padding.
    #[test]
    fn a_table_is_read_whole() {
        let why = |faults: &[&str], shared: usize, unread: &[(usize, usize, bool)]| {
            let answer =
                json!({ "faults": faults, "shared": shared, "outside": 0, "unread": unread, "numbers": 5 });
            Tables.judge(&Case { id: "a".into(), request: json!({}), expected: Value::Null }, &answer).why
        };
        assert_eq!([why(&[], 0, &[]), why(&[], 0, &[(8, 3, true), (20, 1, true)])], ["", ""]);
        assert_eq!(
            why(&["GSUB: a read beyond the end", "b"], 0, &[]),
            "GSUB: a read beyond the end, and 1 faults more"
        );
        assert_eq!(why(&[], 1, &[]), "two numbers have some of their bytes in common");
        assert_eq!(
            why(&[], 0, &[(8, 4, true), (20, 5, true)]),
            "nothing reads 9 zeros, and they are no padding"
        );
        assert_eq!(
            why(&[], 0, &[(6, 9, true), (15, 1, false), (20, 2, false)]),
            "nothing reads 3 of its bytes"
        );
        let answer = json!({ "faults": [], "shared": 0, "outside": 2, "unread": [] });
        assert_eq!(judged(&Answer::deserialize(&answer).unwrap()).why, "2 numbers are not in the table");
        assert_eq!(["OS/2", "CFF ", "a\0 b"].map(named), ["OS_2", "CFF", "a%00%20b"]);
    }
}
