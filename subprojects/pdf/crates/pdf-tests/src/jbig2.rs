//! JBIG2 for its comparison (spec 070 FR6, FR21): regions of every kind that `Pdf.Jbig2.Encode` can write (`Pdf.Run.Streams`), and PDFium's decoder, which
//! both browsers have. Every bit of the picture has to be the same.

use std::path::Path;

use anyhow::Result;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::compare::Comparison;
use crate::itu;

/// A stream, and what the filter gives of it.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Case {
    width: usize,
    height: usize,
    kinds: Vec<String>,
    data: String,
    #[serde(flatten)]
    ours: Given,
}

/// Rows of bits, or why there are none.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub struct Given {
    rows: String,
    #[serde(skip_serializing_if = "String::is_empty")]
    wrong: String,
}

pub struct Jbig2;

impl Comparison for Jbig2 {
    type Case = Case;
    type Theirs = Given;
    const MODULE: &'static str = "chrome/pdfjs/content/web/wasm/jbig2.wasm";
    const SCRIPT: &'static str = include_str!("pdfium.js");

    fn data<'a>(&self, case: &'a Case) -> &'a str {
        &case.data
    }

    fn question(&self, case: &Case) -> Option<Value> {
        Some(json!({ "width": case.width, "height": case.height, "data": case.data }))
    }

    /// How many bits are others, or what else differs. What stands behind the last pixel of a row is nobody's.
    fn difference(&self, case: &Case, theirs: &Given) -> Result<Option<String>> {
        Ok(difference(case, theirs))
    }

    fn kinds(&self, case: &Case) -> Vec<String> {
        case.kinds.clone()
    }

    fn known(&self) -> Result<Vec<(String, Case)>> {
        let mut all = Vec::new();
        for (name, itu::Stream { width, height, data, gives }) in itu::given(Path::new(itu::PROFILES))? {
            let Some((_, rows)) = gives.get(itu::PDFIUM) else { continue };
            let ours = Given { rows: rows.clone(), wrong: String::new() };
            all.push((
                format!("{}/{name}", itu::PROFILES),
                Case { width, height, data, ours, ..Case::default() },
            ));
        }
        Ok(all)
    }
}

fn difference(case: &Case, theirs: &Given) -> Option<String> {
    if case.ours.rows.is_empty() || theirs.rows.is_empty() {
        let is_none = case.ours.rows.is_empty() && theirs.rows.is_empty();
        return (!is_none).then(|| format!("here `{}`, there `{}`", case.ours.wrong, theirs.wrong));
    }
    let digits = case.width.div_ceil(8) * 2;
    if case.ours.rows.len() != theirs.rows.len() {
        return Some(format!("{} digits here, and {} there", case.ours.rows.len(), theirs.rows.len()));
    }
    let bits = |rows: &str, y: usize, x: usize| -> bool {
        let digit = rows.as_bytes()[y * digits + x / 4];
        char::from(digit).to_digit(16).unwrap_or(0) >> (3 - x % 4) & 1 == 1
    };
    let is_other = |&(y, x): &(usize, usize)| bits(&case.ours.rows, y, x) != bits(&theirs.rows, y, x);
    let count = (0..case.height).flat_map(|y| (0..case.width).map(move |x| (y, x))).filter(is_other).count();
    (count > 0).then(|| format!("{count} of {} pixels", case.width * case.height))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn case(rows: &str) -> Case {
        Case {
            width: 9,
            height: 2,
            ours: Given { rows: rows.into(), wrong: String::new() },
            ..Case::default()
        }
    }

    /// spec 070 FR21: every pixel counts, and nothing behind the last one of a row.
    #[test]
    fn pixels_are_compared() {
        let given = |rows: &str| Given { rows: rows.into(), wrong: String::new() };
        assert_eq!(difference(&case("ff80ff80"), &given("ff80ff80")), None);
        assert_eq!(difference(&case("ff80ff80"), &given("ffffff81")), None);
        assert_eq!(difference(&case("ff80ff80"), &given("ff80ff00")).as_deref(), Some("1 of 18 pixels"));
        assert_eq!(difference(&case("ff80ff80"), &given("7f80fe00")).as_deref(), Some("3 of 18 pixels"));
        assert!(difference(&case("ff80ff80"), &given("ff80")).is_some());
    }

    /// spec 070 FR21: where one side has a picture and the other one stops, they differ, and where both stop they don't.
    #[test]
    fn ends_are_compared() {
        let stopped = Given { rows: String::new(), wrong: "abort".into() };
        assert!(difference(&case("ff80ff80"), &stopped).is_some());
        assert!(difference(&case(""), &Given { rows: "ff80ff80".into(), wrong: String::new() }).is_some());
        assert_eq!(difference(&case(""), &stopped), None);
    }

    /// spec 070 FR21: an answer of the Lean program is a case, and one that is kept is read again.
    #[test]
    fn cases_are_kept() {
        let text = r#"{"width":9,"height":2,"kinds":["text"],"data":"00ff","rows":"ff80ff80"}"#;
        let own: Case = serde_json::from_str(text).unwrap();
        assert_eq!((own.width, own.ours.rows.as_str(), own.data.as_str()), (9, "ff80ff80", "00ff"));
        let kept: Case = serde_json::from_str(&serde_json::to_string(&own).unwrap()).unwrap();
        assert_eq!((kept.kinds, kept.ours), (own.kinds, own.ours));
    }
}
