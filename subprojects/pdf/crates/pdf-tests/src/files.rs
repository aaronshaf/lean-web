//! `pdf/files`: files that others have written, read by the standard's own rules (spec 070 FR1, FR5, FR8).
//!
//! Every object of a file has to be there and every stream decoded, and all of them and the pages the same as what another reader finds:
//! `pdf-text`, which this project has for reading standards. The two have no code in common and none of either was made by looking at the other. An encrypted
//! file only the library reads; that its streams inflate, with the checksum that they end with, shows that they were decrypted.
//!
//! What a file does that the standard does not allow is in the expectations, each with the page that says it.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result};
use conformance::{Case, Inputs, Suite, Verdict};
use pdf_text::File;
use serde::Deserialize;
use serde_json::{Value, json};

use crate::objects::Contents;

pub struct Files;

/// The inputs, in the order of the list in `Cargo.toml`.
const MANIFEST: &str = include_str!("../Cargo.toml");

/// What the Lean program says of a file.
#[derive(Debug, Default, Deserialize)]
#[serde(default)]
pub struct Answer {
    /// Why nothing of it can be read.
    pub wrong: String,
    /// Whose password opened it, where it is encrypted.
    pub opened: String,
    /// What cannot be read of it, and which streams cannot be decoded, each with why.
    faults: Vec<String>,
    undecoded: Vec<String>,
    #[serde(flatten)]
    contents: Contents,
}

impl Answer {
    /// Without the objects whose numbers are above one.
    pub fn keep_up_to(&mut self, last: u32) {
        self.contents.objects.retain(|(number, _)| *number <= last);
    }
}

impl Suite for Files {
    fn name(&self) -> &str {
        "files"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for input in listed(MANIFEST) {
            let root = inputs.directory(input)?;
            let mut files = Vec::new();
            pdfs(root, &mut files)?;
            for path in files {
                let inside = path.strip_prefix(root)?.to_string_lossy().replace(char::is_whitespace, "_");
                cases.push(Case {
                    id: format!("{input}/{inside}"),
                    request: json!({ "objects": path }),
                    expected: Value::Null,
                });
            }
        }
        Ok(cases)
    }

    /// The other reader reads the file when it is its turn, for one has 100,000 objects.
    fn ready<'a>(&self, case: &'a Case) -> Result<std::borrow::Cow<'a, Case>> {
        let path = case.request["objects"].as_str().context("a request without a file")?;
        let expected = match File::read(std::fs::read(path)?) {
            Ok(file) => json!(Contents::of(&file)?),
            // It reads no encrypted file, and none with a mistake that matters.
            Err(_) => Value::Null,
        };
        Ok(std::borrow::Cow::Owned(Case { expected, ..case.clone() }))
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let Ok(answer) = Answer::deserialize(answer) else { return Verdict::fail("no answer about a file") };
        judged(&answer, Contents::deserialize(&case.expected).ok().as_ref())
    }
}

/// The inputs of the suite in the manifest.
pub fn listed(manifest: &str) -> Vec<&str> {
    let list = manifest.split_once("inputs = [").and_then(|(_, rest)| rest.split_once(']'));
    list.map_or(vec![], |(list, _)| list.split('"').skip(1).step_by(2).collect())
}

pub fn pdfs(directory: &Path, found: &mut Vec<PathBuf>) -> Result<()> {
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    for entry in entries {
        let path = entry?.path();
        if path.is_dir() {
            pdfs(&path, found)?;
        } else if path.extension().is_some_and(|extension| extension.eq_ignore_ascii_case("pdf")) {
            found.push(path);
        }
    }
    Ok(())
}

pub fn judged(answer: &Answer, expected: Option<&Contents>) -> Verdict {
    if !answer.wrong.is_empty() {
        return Verdict::fail(answer.wrong.clone());
    }
    // A decoder that is not there yet says so, and all others have to be right.
    let undecoded = answer.undecoded.iter().filter(|why| !why.starts_with("unsupported"));
    let all: Vec<&String> = answer.faults.iter().chain(undecoded).collect();
    if let [first, rest @ ..] = all.as_slice() {
        let more = if rest.is_empty() { String::new() } else { format!(", and {} more", rest.len()) };
        return Verdict::fail(format!("{first}{more}"));
    }
    match expected.and_then(|expected| answer.contents.unlike(expected)) {
        None => Verdict::pass(),
        Some(why) => Verdict::fail(why),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 070 FR21: a file passes when nothing of it is wrong and both readers have the same of it.
    #[test]
    fn a_file_is_what_both_readers_read() {
        let why = |answer: Value, expected: Option<&Contents>| {
            judged(&Answer::deserialize(&answer).unwrap(), expected).why
        };
        let same = json!({ "objects": [[1, 7], [2, 8]], "undecoded": ["unsupported \"JPXDecode\""] });
        let expected = Contents::deserialize(json!({ "objects": [[1, 7], [2, 8]] })).unwrap();
        assert_eq!(why(same.clone(), Some(&expected)), "");
        assert_eq!(why(same.clone(), None), "");
        assert!(why(same, Some(&Contents::default())).starts_with("2 objects are not"));
        assert_eq!(why(json!({ "wrong": "header" }), None), "header");
        assert_eq!(why(json!({ "faults": ["length"], "undecoded": ["data"] }), None), "length, and 1 more");
    }

    /// spec 070 FR21: the inputs of the suite are those of its manifest.
    #[test]
    fn inputs_are_listed() {
        assert_eq!(listed("inputs = [\n \"a\", \"b-1\",\n]\nseconds = 1"), ["a", "b-1"]);
        assert!(listed(MANIFEST).contains(&"iso32000-2"));
    }
}
