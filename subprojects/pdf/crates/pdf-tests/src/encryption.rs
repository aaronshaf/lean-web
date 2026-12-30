//! `pdf/encryption`: small files that another program has encrypted, with each password (spec 070 FR8).
//!
//! `tests/encrypted/` has one file five times: as it is, and encrypted in the revisions 2, 3, 4 and 6 of the standard security handler by pypdf 7.4.2,
//! with one password for its owner and one for its users. The strings and streams of each have to be those of the first one.

use std::path::Path;

use anyhow::{Context as _, Result};
use conformance::{Case, Inputs, Suite, Verdict};
use pdf_text::File;
use serde::Deserialize;
use serde_json::{Value, json};

use crate::files::{Answer, judged};
use crate::objects::Contents;

pub struct Encryption;

/// The files that are encrypted, and what each password does.
const FILES: [&str; 4] = ["rc4-40", "rc4-128", "aes-128", "aes-256"];
const PASSWORDS: [(&str, &str); 4] =
    [("owner", "owner"), ("user", "user"), ("another", "password"), ("none", "password")];

impl Suite for Encryption {
    fn name(&self) -> &str {
        "encryption"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let directory = inputs.own().join("encrypted");
        let plain = File::read(std::fs::read(directory.join("plain.pdf"))?).context("plain.pdf")?;
        let contents = Contents::of(&plain)?;
        let one = |name: &str, (password, access): (&str, &str)| -> Case {
            let mut request = json!({ "objects": path(&directory, name) });
            if password != "none" {
                request["password"] = json!(password);
            }
            Case {
                id: format!("{name}/{password}"),
                request,
                expected: json!({ "opened": access, "contents": contents }),
            }
        };
        Ok(FILES.iter().flat_map(|name| PASSWORDS.map(|password| one(name, password))).collect())
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let Ok(mut answer) = Answer::deserialize(answer) else {
            return Verdict::fail("no answer about a file");
        };
        let access = case.expected["opened"].as_str().unwrap_or_default();
        let found = if answer.wrong.is_empty() { &answer.opened } else { &answer.wrong };
        if found != access {
            return Verdict::fail(format!("`{found}` where `{access}` has to be"));
        }
        if !answer.wrong.is_empty() {
            return Verdict::pass();
        }
        let expected = Contents::deserialize(&case.expected["contents"]).unwrap_or_default();
        // The encryption dictionary is one object more, behind all others.
        answer.keep_up_to(expected.objects.last().map_or(0, |(number, _)| *number));
        judged(&answer, Some(&expected))
    }
}

fn path(directory: &Path, name: &str) -> std::path::PathBuf {
    directory.join(format!("{name}.pdf"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 070 FR8: a password opens a file as whose it is, another one doesn't, and what is inside is what was encrypted.
    #[test]
    fn a_password_opens_its_file() {
        let case = |opened: &str| Case {
            id: "a".into(),
            request: json!({}),
            expected: json!({ "opened": opened, "contents": { "objects": [[1, 7], [2, 8]] } }),
        };
        let why = |opened: &str, answer: Value| Encryption.judge(&case(opened), &answer).why;
        assert_eq!(why("owner", json!({ "opened": "owner", "objects": [[1, 7], [2, 8], [3, 9]] })), "");
        assert_eq!(why("password", json!({ "wrong": "password" })), "");
        assert_eq!(why("owner", json!({ "wrong": "password" })), "`password` where `owner` has to be");
        assert_eq!(why("owner", json!({ "opened": "user" })), "`user` where `owner` has to be");
        assert!(why("user", json!({ "opened": "user", "objects": [[1, 7], [2, 9]] })).contains("1 objects"));
    }
}
