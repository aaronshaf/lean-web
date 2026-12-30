//! The cases of `tests/profiles/wgsl/` (spec 004 FR20, spec 067 FR11): modules of which a browser, or WebGPU's conformance suite, says something else than the text. The input is a
//! module on a line, and a profile gives `a module` or `an error`.
//!
//! Browsers were asked for these modules when the cases were written, and the comments of each say which and when. The suite `shaders/profiles` holds our Lean to the files.

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, GIVEN, Given, Inputs, Suite, Verdict};
use serde_json::{Value, json};

pub struct Profiles;

/// What the program says of a module.
fn given(answer: &Value) -> &'static str {
    if answer.get("refused").is_some() { "an error" } else { "a module" }
}

/// A case for each profile that a file says something of.
fn cases_of(name: &str, text: &str) -> Result<Vec<Case>> {
    let given = Given::read(text)?;
    let case = |(profile, gives): (&String, &Vec<String>)| Case {
        id: format!("{name}/{profile}"),
        request: json!({ "ask": "module", "profile": profile, "code": given.input }),
        expected: json!({ "gives": gives, "notYet": given.not_yet.contains(profile) }),
    };
    Ok(given.gives.iter().map(case).collect())
}

impl Suite for Profiles {
    fn name(&self) -> &str {
        "profiles"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let folder = inputs.own().join("../../../tests/profiles/wgsl");
        let mut cases = Vec::new();
        for entry in std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))? {
            let path = entry?.path();
            let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
            ensure!(path.extension().is_some_and(|ending| ending == GIVEN), "{} is no case", path.display());
            cases.extend(cases_of(name, &std::fs::read_to_string(&path)?).with_context(|| name.to_string())?);
        }
        Ok(cases)
    }

    /// The Lean gives what the file says of a profile, or something else where it says `not yet`.
    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let ours = given(answer);
        match (json!([ours]) == case.expected["gives"], case.expected["notYet"] == true) {
            (true, false) | (false, true) => Verdict::pass(),
            (true, true) => Verdict::fail("does so by now, and the file says `not yet`"),
            (false, false) => Verdict::fail(format!("gives {ours}")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR20, spec 067 FR11: a profile has to give what its file says of it, and something else where the file says `not yet`.
    #[test]
    fn a_profile_is_held_to_its_file() {
        let text =
            "# not yet: firefox\n# Why.\n\nconst a = 1--2;\n\nstandard:\na module\nfirefox:\nan error\n";
        let cases = cases_of("minus", text).unwrap();
        let ids: Vec<&str> = cases.iter().map(|case| case.id.as_str()).collect();
        assert_eq!(ids, ["minus/firefox", "minus/standard"]);
        assert_eq!(
            cases[0].request,
            json!({ "ask": "module", "profile": "firefox", "code": "const a = 1--2;" })
        );
        let (taken, refused) =
            (json!({ "taken": true, "messages": [] }), json!({ "refused": "x", "place": 0 }));
        assert_eq!(Profiles.judge(&cases[1], &taken), Verdict::pass());
        assert_eq!(Profiles.judge(&cases[1], &refused), Verdict::fail("gives an error"));
        assert_eq!(Profiles.judge(&cases[0], &taken), Verdict::pass());
        assert_ne!(Profiles.judge(&cases[0], &refused), Verdict::pass());
    }
}
