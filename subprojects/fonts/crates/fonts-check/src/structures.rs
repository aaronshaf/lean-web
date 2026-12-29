//! `fonts/structures`: the structures of `subprojects/fonts/lean/` against the tables of the OpenType specification,
//! row by row (spec 064 FR23). A case is a structure of the standard, and one more asks for structures that the
//! standard does not have. `fonts/values` does the same with its tables of masks and of other numbers with a meaning.
//!
//! What the standard says is read from its pages each time. The structures of the library are made from the same pages (`fonts-tables`), so
//! what this finds is a structure that somebody wrote by hand and wrongly, one that is not in the library, and a part of the way from the
//! page to the program that loses something.

use anyhow::{Result, ensure};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

use crate::coverage;
use fonts_pages::{Named, Page, pages, structures, values, version, words};

pub struct Structures;

impl Suite for Structures {
    fn name(&self) -> &str {
        "structures"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        // The library says what it follows by addresses of the pages. One that no page has is a slip.
        coverage::check(&inputs.own().join("../../.."), inputs.directory("opentype")?)?;
        cases_of(inputs, "structure", "structures", structures)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        compare(case, answer)
    }
}

pub struct Values;

impl Suite for Values {
    fn name(&self) -> &str {
        "values"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        cases_of(inputs, "values", "allValues", values)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        compare(case, answer)
    }
}

/// A case for each table of the pages that `read` finds, and one for those that the standard does not have.
fn cases_of<R: PartialEq + serde::Serialize>(
    inputs: &Inputs,
    one: &str,
    all: &str,
    read: fn(&Page) -> Named<R>,
) -> Result<Vec<Case>> {
    let directory = inputs.directory("opentype")?;
    let version = version(directory)?;
    let (mut cases, mut names) = (Vec::new(), Vec::new());
    for page in pages(directory)? {
        for table in read(&page).0 {
            names.push(json!([page.name, table.name]));
            cases.push(Case {
                id: format!("{version}/{}/{}", page.name, words(&table.name)),
                request: json!({ one: [page.name, table.name] }),
                expected: json!(table.rows),
            });
        }
    }
    ensure!(!cases.is_empty(), "nothing on the pages of {}", directory.display());
    cases.push(Case {
        id: format!("{version}/all/none-is-made-up"),
        request: json!({ all: names }),
        expected: json!([]),
    });
    Ok(cases)
}

fn compare(case: &Case, answer: &Value) -> Verdict {
    if let Some(unknown) = answer.get("unknown") {
        return match *unknown == case.expected {
            true => Verdict::pass(),
            false => Verdict::fail(format!("the standard has no {unknown}")),
        };
    }
    let rows = |value: &Value| value.as_array().cloned().unwrap_or_default();
    let (here, standard) = (rows(&answer["rows"]), rows(&case.expected));
    match here.iter().zip(&standard).find(|(a, b)| a != b) {
        Some((a, b)) => Verdict::fail(format!("the row {a} is {b} in the standard")),
        None if here.len() != standard.len() => Verdict::fail("it has not as many rows as in the standard"),
        None => Verdict::pass(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR23: a row that is missing, wrong or made up is a failure.
    #[test]
    fn a_wrong_row_fails() {
        let case =
            Case { id: "a".into(), request: json!({}), expected: json!([["uint16", "a"], ["Tag", "b"]]) };
        let is_right = |rows: Value| compare(&case, &json!({ "rows": rows })) == Verdict::pass();
        assert!(is_right(json!([["uint16", "a"], ["Tag", "b"]])));
        assert!(!is_right(json!([["uint16", "a"]])));
        assert!(!is_right(json!([["uint16", "a"], ["Tag", "c"]])));
        assert!(!is_right(json!([["uint16", "a"], ["Tag", "b"], ["Tag", "c"]])));
        assert!(!is_right(Value::Null));
    }
}
