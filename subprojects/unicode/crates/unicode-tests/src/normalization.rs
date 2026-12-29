//! `unicode/normalization`: `NormalizationTest.txt`, which Unicode publishes with each version (spec 061 FR2, FR17). Its header says what
//! has to hold: "The following invariants must be true for all conformant implementations", of each line and each form, and that every
//! assigned code point that part 1 does not list is its own form.

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

use crate::files::{Files, Points, points};

pub struct Normalization;

const FILE: &str = "NormalizationTest.txt";

/// A line of the file.
struct Line {
    part: usize,
    /// Which line of the file it is.
    number: usize,
    /// "source; NFC; NFD; NFKC; NFKD".
    columns: [Points; 5],
}

fn read(text: &str) -> Result<Vec<Line>> {
    let mut found = Vec::new();
    let mut part = None;
    for (line, number) in text.lines().zip(1..) {
        let line = line.split('#').next().unwrap_or_default().trim();
        if let Some(name) = line.strip_prefix("@Part") {
            part = Some(name.trim().parse().with_context(|| format!("`{line}` is no part"))?);
            continue;
        }
        if line.is_empty() {
            continue;
        }
        let part = part.with_context(|| format!("line {number} is in no part"))?;
        let columns: Vec<Points> =
            line.strip_suffix(';').unwrap_or(line).split(';').map(points).collect::<Result<_>>()?;
        let columns = <[Points; 5]>::try_from(columns)
            .ok()
            .filter(|columns| columns.iter().all(|text| !text.is_empty()))
            .with_context(|| format!("line {number} does not have five texts"))?;
        found.push(Line { part, number, columns });
    }
    Ok(found)
}

/// The forms, in the order in which the program gives them, each with the columns that it makes of the five: "c2 == toNFC(c1) == toNFC(c2)
/// == toNFC(c3)" and "c4 == toNFC(c4) == toNFC(c5)", and so on.
const FORMS: [(&str, [usize; 5]); 4] =
    [("NFC", [1, 1, 1, 3, 3]), ("NFD", [2, 2, 2, 4, 4]), ("NFKC", [3; 5]), ("NFKD", [4; 5])];

/// The code points that part 1 lists.
fn listed(lines: &[Line]) -> Result<BTreeSet<u32>> {
    let own = lines.iter().filter(|line| line.part == 1);
    own.map(|line| match line.columns[0][..] {
        [c] => Ok(c),
        _ => Err(anyhow::anyhow!("line {} of part 1 is not about one character", line.number)),
    })
    .collect()
}

impl Suite for Normalization {
    fn name(&self) -> &str {
        "normalization"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for (version, directory) in inputs.versions("unicode")? {
            let files = Files { directory };
            let lines = read(&files.text(FILE)?)?;
            let listed = listed(&lines)?;
            ensure!(!listed.is_empty(), "{FILE} of {version} has no part 1");
            for Line { part, number, columns } in &lines {
                let of = |text: usize| FORMS.map(|(_, gives)| &columns[gives[text]]);
                cases.push(Case {
                    id: format!("part{part}/{version}/{number}"),
                    request: json!({ "version": version, "ask": "normalize", "texts": columns }),
                    expected: json!([of(0), of(1), of(2), of(3), of(4)]),
                });
            }
            // "For every code point X assigned in this version of Unicode that is not specifically listed in Part 1 … X == toNFC(X) ==
            // toNFD(X) == toNFKC(X) == toNFKD(X)." Those that are not assigned have no mapping, and no form changes them either. The other
            // way round, part 1 has a character only if some form changes it.
            cases.push(Case {
                id: format!("others/{version}"),
                request: json!({ "version": version, "ask": "changed" }),
                expected: json!(listed),
            });
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if case.id.starts_with("others/") {
            let own = answer["changed"].as_array().map_or(&[][..], Vec::as_slice);
            let expected = case.expected.as_array().map_or(&[][..], Vec::as_slice);
            let more = own.iter().find(|c| !expected.contains(c));
            let fewer = expected.iter().find(|c| !own.contains(c));
            return match (more, fewer) {
                (None, None) if own.len() == expected.len() => Verdict::pass(),
                (Some(c), _) => {
                    Verdict::fail(format!("a form changes {}, which part 1 does not list", hex(c)))
                }
                (_, Some(c)) => Verdict::fail(format!("no form changes {}, which part 1 lists", hex(c))),
                _ => Verdict::fail("a code point is there twice"),
            };
        }
        for (text, column) in (0..5).zip(["source", "NFC", "NFD", "NFKC", "NFKD"]) {
            for (form, (name, _)) in FORMS.iter().enumerate() {
                if answer["texts"][text][form] != case.expected[text][form] {
                    return Verdict::fail(format!("the {name} of the column {column} is another one"));
                }
            }
        }
        match answer["texts"].as_array().map(Vec::len) {
            Some(5) => Verdict::pass(),
            _ => Verdict::fail(format!("no answer for five texts: {}", excerpt(&answer.to_string()))),
        }
    }
}

fn hex(c: &Value) -> String {
    c.as_u64().map_or_else(|| c.to_string(), |c| format!("U+{c:04X}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "# a comment\n@Part0 # Specific cases\n1E0A;1E0A;0044 0307;1E0A;0044 0307; # LATIN …\n@Part1\n\
        00A0;00A0;00A0;0020;0020;\n";

    /// spec 061 FR17: every line of the file is read, with its part, and one that is no line is refused.
    #[test]
    fn lines_are_read_with_their_parts() {
        let lines = read(TEXT).unwrap();
        assert_eq!(lines.iter().map(|line| (line.part, line.number)).collect::<Vec<_>>(), [(0, 3), (1, 5)]);
        assert_eq!(lines[0].columns[2], [0x44, 0x307]);
        assert_eq!(lines[1].columns.concat(), [0xA0, 0xA0, 0xA0, 0x20, 0x20]);
        assert_eq!(listed(&lines).unwrap(), [0xA0].into());
        for wrong in ["1E0A;1E0A;0044;1E0A;", "1E0A;1E0A;0044;1E0A;0044;0045;", "X;X;X;X;X;", ";;;;;"] {
            assert!(read(&format!("@Part0\n{wrong}\n")).is_err(), "{wrong}");
        }
        assert!(read("1E0A;1E0A;0044 0307;1E0A;0044 0307;\n").is_err());
        assert!(listed(&read("@Part1\n41 42;41;41;41;41;\n").unwrap()).is_err());
    }

    /// spec 061 FR2, FR17: each form of each column is held to the column that the file's header names, and the code points that change to
    /// those of part 1, both ways.
    #[test]
    fn every_form_of_every_column_is_judged() {
        let suite = Normalization;
        let line = |id: &str, expected: Value| Case { id: id.into(), request: json!(null), expected };
        let columns = &read(TEXT).unwrap()[1].columns;
        let of = |text: usize| FORMS.map(|(_, gives)| columns[gives[text]].clone());
        let right = [of(0), of(1), of(2), of(3), of(4)];
        assert_eq!(right[0], [vec![0xA0], vec![0xA0], vec![0x20], vec![0x20]]);
        assert_eq!(right[3], [vec![0x20], vec![0x20], vec![0x20], vec![0x20]]);
        let case = line("part1/1.0/5", json!(right));
        assert_eq!(suite.judge(&case, &json!({ "texts": right })), Verdict::pass());
        for text in 0..5 {
            for form in 0..4 {
                let mut wrong = right.clone();
                wrong[text][form].push(0x41);
                assert_ne!(suite.judge(&case, &json!({ "texts": wrong })), Verdict::pass(), "{text} {form}");
            }
        }
        assert_ne!(suite.judge(&case, &json!({ "texts": right[..4] })), Verdict::pass());
        let others = line("others/1.0", json!([0xA0, 0xC0]));
        assert_eq!(suite.judge(&others, &json!({ "changed": [0xA0, 0xC0] })), Verdict::pass());
        for wrong in [json!([0xA0]), json!([0xA0, 0xC0, 0xC1]), json!([0xA0, 0xC0, 0xC0]), json!(null)] {
            assert_ne!(suite.judge(&others, &json!({ "changed": wrong })), Verdict::pass(), "{wrong}");
        }
    }
}
