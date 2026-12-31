//! `unicode/idna`: `IdnaTestV2.txt`, which Unicode publishes with each version (spec 061 FR11, FR17): what ToUnicode and ToASCII of UTS #46 make of each of its domains, with and without
//! transitional processing, and everything that is wrong with it by the file's own names.

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

use crate::database::{domains, first_difference, runs};
use crate::files::{Files, Points, number};

pub struct Idna;

const FILE: &str = "IdnaTestV2.txt";

/// What a domain becomes, and what is wrong with it. An error has a name such as `V7`, and none is there twice.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Outcome {
    domain: Points,
    errors: BTreeSet<String>,
}

/// A line of the file.
struct Line {
    /// Which line of the file it is.
    number: usize,
    source: Points,
    /// ToUnicode, ToASCII, and ToASCII with transitional processing.
    outcomes: [Outcome; 3],
}

/// The three questions, each by what the runner is asked.
const ASKED: [(&str, bool); 3] = [("text", false), ("ascii", false), ("ascii", true)];

/// A column with a text. Some characters are written `\uXXXX` or `\x{XXXX}`, and `""` is the empty text.
fn text(column: &str) -> Result<Points> {
    if column == "\"\"" {
        return Ok(Points::new());
    }
    let mut found = Points::new();
    let mut rest = column;
    while let Some(c) = rest.chars().next() {
        rest = &rest[c.len_utf8()..];
        if c != '\\' {
            found.push(c.into());
            continue;
        }
        let digits;
        (digits, rest) = if let Some(braced) = rest.strip_prefix("x{") {
            braced.split_once('}').with_context(|| format!("`{column}` has a character without its end"))?
        } else if let Some(four) = rest.strip_prefix('u').filter(|rest| rest.is_char_boundary(4)) {
            four.split_at(4)
        } else {
            bail!("`{column}` has `\\` before something else");
        };
        found.push(number(digits)?);
    }
    Ok(found)
}

/// A column with names of errors, `[B5, B6]`.
fn errors(column: &str) -> Result<BTreeSet<String>> {
    let inner = column.strip_prefix('[').and_then(|rest| rest.strip_suffix(']'));
    let inner = inner.with_context(|| format!("`{column}` is no list of errors"))?;
    Ok(inner.split(',').map(str::trim).filter(|name| !name.is_empty()).map(str::to_string).collect())
}

/// The lines of the file. An empty column says what the one says that its header names.
fn read(file: &str) -> Result<Vec<Line>> {
    let mut found = Vec::new();
    for (line, number) in file.lines().zip(1..) {
        // A domain can't have a `#`: the file writes that character by its number.
        let data = line.split('#').next().unwrap_or_default().trim();
        if data.is_empty() {
            continue;
        }
        let columns: Vec<&str> = data.split(';').map(str::trim).collect();
        let [source, unicode, unicode_errors, ascii, ascii_errors, transitional, transitional_errors] =
            columns[..]
        else {
            bail!("line {number} has {} columns", columns.len());
        };
        let or =
            |column: &str, other: &Points| if column.is_empty() { Ok(other.clone()) } else { text(column) };
        let or_errors = |column: &str, other: &BTreeSet<String>| {
            if column.is_empty() { Ok(other.clone()) } else { errors(column) }
        };
        let of_line = || -> Result<Line> {
            let source = text(source)?;
            let first = Outcome {
                domain: or(unicode, &source)?,
                errors: or_errors(unicode_errors, &BTreeSet::new())?,
            };
            let mut second = Outcome {
                domain: or(ascii, &first.domain)?,
                errors: or_errors(ascii_errors, &first.errors)?,
            };
            let mut third = Outcome {
                domain: or(transitional, &second.domain)?,
                errors: or_errors(transitional_errors, &second.errors)?,
            };
            // X4_2 is only about ToUnicode. Where a column of ToASCII is empty, it says the same of an empty label by its own name, A4_2.
            for ascii in [&mut second, &mut third] {
                if ascii.errors.remove("X4_2") {
                    ascii.errors.insert("A4_2".to_string());
                }
            }
            Ok(Line { number, source, outcomes: [first, second, third] })
        };
        found.push(of_line().with_context(|| format!("line {number}"))?);
    }
    ensure!(!found.is_empty(), "{FILE} says nothing");
    Ok(found)
}

/// How many domains are asked at once: a request for each of 38,000 would take longer than what it asks.
const TOGETHER: usize = 100;

fn shown(points: &[u32]) -> String {
    points.iter().map(|c| char::from_u32(*c).map_or_else(|| format!("\\u{c:04X}"), String::from)).collect()
}

impl Outcome {
    fn write(&self) -> Value {
        json!({ "domain": self.domain, "errors": self.errors })
    }

    /// Of an answer, or of what `write` gave.
    fn read(given: &Value) -> Option<Outcome> {
        let domain = given["domain"].as_array()?.iter().map(|c| c.as_u64()?.try_into().ok());
        let errors = given["errors"].as_array()?.iter().map(|name| Some(name.as_str()?.to_string()));
        Some(Outcome { domain: domain.collect::<Option<_>>()?, errors: errors.collect::<Option<_>>()? })
    }

    /// What is wrong with an outcome that should be this one.
    fn against(&self, own: &Outcome) -> Option<String> {
        let more: Vec<&String> = own.errors.difference(&self.errors).collect();
        let fewer: Vec<&String> = self.errors.difference(&own.errors).collect();
        if !more.is_empty() || !fewer.is_empty() {
            return Some(format!("finds {more:?} beside what the file has, and not {fewer:?}"));
        }
        (own.domain != self.domain)
            .then(|| format!("gives {}, and not {}", shown(&own.domain), shown(&self.domain)))
    }
}

impl Suite for Idna {
    fn name(&self) -> &str {
        "idna"
    }

    /// A case is some lines with one of the three questions, or the whole table for domain names, as the library derives it.
    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for (version, directory) in inputs.versions("unicode")? {
            cases.push(Case {
                id: format!("derived/{version}"),
                request: json!({ "version": version, "ask": "derivedDomains" }),
                expected: json!({ "runs": domains(&Files { directory })? }),
            });
        }
        for (version, directory) in inputs.versions("unicode-tests")? {
            let lines = read(&Files { directory }.text(FILE)?)?;
            for some in lines.chunks(TOGETHER) {
                let domains: Vec<&Points> = some.iter().map(|line| &line.source).collect();
                for (question, (to, transitional)) in ASKED.into_iter().enumerate() {
                    let name = if transitional { "transitional" } else { to };
                    let expected =
                        some.iter().map(|line| json!([line.number, line.outcomes[question].write()]));
                    cases.push(Case {
                        id: format!("{name}/{version}/{:05}", some[0].number),
                        request: json!({
                            "version": version, "ask": "domainNames", "domains": domains, "to": to,
                            "transitional": transitional
                        }),
                        expected: expected.collect(),
                    });
                }
            }
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if let Some(right) = runs(&case.expected) {
            return match runs(answer) {
                Some(given) if given == right => Verdict::pass(),
                Some(given) => Verdict::fail(first_difference(&right, &given)),
                None => Verdict::fail(format!("no table: {}", excerpt(&answer.to_string()))),
            };
        }
        let lines = case.expected.as_array().map_or(&[][..], Vec::as_slice);
        let results = answer["results"].as_array().map_or(&[][..], Vec::as_slice);
        if results.len() != lines.len() {
            return Verdict::fail(format!("no answer for each domain: {}", excerpt(&answer.to_string())));
        }
        let wrong = lines.iter().zip(results).find_map(|(line, result)| {
            let why = match (Outcome::read(&line[1]), Outcome::read(result)) {
                (Some(expected), Some(own)) => expected.against(&own)?,
                _ => format!("no answer: {}", excerpt(&result.to_string())),
            };
            Some(format!("line {} {why}", line[0]))
        });
        wrong.map_or_else(Verdict::pass, Verdict::fail)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 061 FR17: a column that is empty says what the one before it says, and `""` is the empty text.
    #[test]
    fn columns_say_what_the_header_says() {
        let file = "# a comment\nfass.de; ; ; ; ; ;  # fass.de\n\nFa\u{df}.de; fa\u{df}.de; ; xn--fa-hia.de; ; fass.de;  # x\n\
            \\u200C; ; [C1]; xn--0ug; ; \"\"; [A4_1, A4_2] # \n\"\"; ; [X4_2]; ; [A4_1, A4_2]; ; #\nxn--; \"\"; [P4, X4_2]; ; ; ; #\n";
        let lines = read(file).unwrap();
        let of = |line: usize| {
            lines[line].outcomes.clone().map(|Outcome { domain, errors }| {
                (shown(&domain), errors.into_iter().collect::<Vec<_>>().join(" "))
            })
        };
        let both = |domain: &str, errors: &str| (domain.to_string(), errors.to_string());
        assert_eq!(of(0), [both("fass.de", ""), both("fass.de", ""), both("fass.de", "")]);
        assert_eq!(of(1), [both("fa\u{df}.de", ""), both("xn--fa-hia.de", ""), both("fass.de", "")]);
        assert_eq!(of(2), [both("\u{200C}", "C1"), both("xn--0ug", "C1"), both("", "A4_1 A4_2")]);
        assert_eq!(of(3), [both("", "X4_2"), both("", "A4_1 A4_2"), both("", "A4_1 A4_2")]);
        assert_eq!(of(4)[1], both("", "A4_2 P4"));
        assert_eq!((lines[0].number, lines[1].number, lines[2].source.as_slice()), (2, 4, &[0x200C][..]));
        assert_eq!(text("a\\x{1F600}\\u0300").unwrap(), [0x61, 0x1F600, 0x300]);
        for wrong in ["a; b", "a; ; B1; ; ; ;", "\\q; ; ; ; ; ;", "\\u12; ; ; ; ; ;", "\\x{12; ; ; ; ; ;", ""]
        {
            assert!(read(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 061 FR11, FR17: a domain has to become what the file says, with exactly the errors that it has.
    #[test]
    fn domains_and_their_errors_are_judged() {
        let expected = json!([[7, { "domain": [0x61], "errors": ["B1", "V7"] }]]);
        let case = Case { id: "ascii/1/00007".into(), request: json!(null), expected };
        let of = |results: Value| Idna.judge(&case, &json!({ "results": results }));
        assert_eq!(of(json!([{ "domain": [0x61], "errors": ["V7", "B1"] }])), Verdict::pass());
        for wrong in [
            json!([{ "domain": [0x61], "errors": ["B1"] }]),
            json!([{ "domain": [0x61], "errors": ["B1", "V7", "V6"] }]),
            json!([{ "domain": null, "errors": ["B1", "V7"] }]),
            json!([{ "domain": [0x61] }]),
            json!([]),
        ] {
            assert_ne!(of(wrong.clone()), Verdict::pass(), "{wrong}");
        }
        let another = of(json!([{ "domain": [0x62], "errors": ["B1", "V7"] }]));
        assert_eq!(another.why, "line 7 gives b, and not a");
    }
}
