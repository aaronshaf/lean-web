//! `wasm/core`: the scripts in `test/core/` of the specification's repository. Every module and every assertion is a case.
//!
//! What a module in text form is, and what a module does, nothing here can answer yet: such a case is asked with what it needs, and Lean says
//! that it is not there. A module in binary form is decoded. One that is meant to be malformed has to be refused for the reason that the script
//! gives, and any other one has to be read, also where the script goes on to say that it is not valid.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

use crate::script::{Node, read};

pub struct Core;

impl Suite for Core {
    fn name(&self) -> &str {
        "core"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let root = inputs.directory("wasm")?.join("test/core");
        let mut files = Vec::new();
        scripts(&root, &mut files)?;
        ensure!(!files.is_empty(), "no scripts in {}", root.display());
        let mut cases = Vec::new();
        for path in files {
            let name = path.strip_prefix(&root)?.with_extension("");
            let name = name.to_str().context("a name that is no text")?;
            let script = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            cases.extend(cases_of(name, &script).with_context(|| format!("in {}", path.display()))?);
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let said = answer["malformed"].as_str();
        match (case.expected["malformed"].as_str(), said) {
            (None, None) if answer["module"] == json!(true) => Verdict::pass(),
            (None, Some(said)) => Verdict::fail(format!("refused: {said}")),
            // The reference interpreter compares them like this, too.
            (Some(why), Some(said)) if said.starts_with(why) => Verdict::pass(),
            (Some(why), Some(said)) => Verdict::fail(format!("refused with \"{said}\", for \"{why}\"")),
            (Some(why), None) => Verdict::fail(format!("read, and not refused for \"{why}\"")),
            (None, None) => Verdict::fail(format!("an answer that nobody knows: {answer}")),
        }
    }
}

/// The scripts in a directory and in those in it.
fn scripts(directory: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    for entry in entries {
        let path = entry?.path();
        if path.is_dir() {
            scripts(&path, out)?;
        } else if path.extension().is_some_and(|end| end == "wast") {
            out.push(path);
        }
    }
    Ok(())
}

/// The cases of a script: `binary/binary/assert_malformed-12` is the twelfth command of `binary.wast` that has this name, and is about the binary
/// format. The name in the middle is what a command is about, so that a slice can have all of one kind.
fn cases_of(script: &str, text: &[u8]) -> Result<Vec<Case>> {
    let mut counts = BTreeMap::new();
    let mut cases = Vec::new();
    for command in read(text)? {
        let command = command.list().context("a command is a list")?;
        let name = command.first().and_then(Node::word).context("a command has a name")?;
        let count = counts.entry(name.to_string()).or_insert(0);
        *count += 1;
        let Asked { about, request, expected } =
            asked(name, &command[1..]).with_context(|| format!("the command `{name}` number {count}"))?;
        cases.push(Case { id: format!("{script}/{about}/{name}-{count}"), request, expected });
    }
    Ok(cases)
}

/// What Lean is asked for a command, and what is right.
struct Asked {
    /// `binary`, `text`, `invalid`, `run` or `instances`.
    about: &'static str,
    request: Value,
    expected: Value,
}

impl Asked {
    /// A command that nothing in Lean can do yet, with what it needs.
    fn later(about: &'static str, what: &str) -> Asked {
        Asked { about, request: json!({ "needs": what }), expected: json!({}) }
    }
}

fn asked(name: &str, arguments: &[Node]) -> Result<Asked> {
    Ok(match name {
        "module" => module(arguments, json!({})),
        "assert_malformed" => {
            let [given, why] = arguments else { bail!("a module and a reason") };
            let given = given.list().filter(|given| given.first().and_then(Node::word) == Some("module"));
            let why = why.text().context("the reason is a string")?;
            module(&given.context("no module")?[1..], json!({ "malformed": String::from_utf8_lossy(why) }))
        }
        "assert_invalid" => {
            let [given, _] = arguments else { bail!("a module and a reason") };
            let given = given.list().filter(|given| given.first().and_then(Node::word) == Some("module"));
            let mut asked = module(&given.context("no module")?[1..], json!({}));
            // It has to be read before anybody can say that it is not valid. That it was read is no answer to the assertion.
            asked.request["needs"] = json!("validation");
            Asked { about: "invalid", ..asked }
        }
        "assert_return" | "assert_trap" | "assert_exhaustion" | "assert_exception" | "assert_unlinkable"
        | "invoke" | "get" => Asked::later("run", "the machine"),
        "register" => Asked::later("instances", "instances"),
        // The declarations of a module can stand in a script by themselves.
        "type" | "rec" | "import" | "func" | "table" | "memory" | "tag" | "global" | "export" | "start"
        | "elem" | "data" => Asked::later("text", "the text format"),
        _ => bail!("nobody knows this command"),
    })
}

/// A module: `definition? <name>? binary <string>*`, `quote <string>*`, an instance of another one, or a module in text form.
fn module(arguments: &[Node], expected: Value) -> Asked {
    let mut words = arguments.iter().map(|node| node.word().unwrap_or_default());
    let mut form = words.next().unwrap_or_default();
    if form == "instance" {
        return Asked::later("instances", "instances");
    }
    if form == "definition" {
        form = words.next().unwrap_or_default();
    }
    if form.starts_with('$') {
        form = words.next().unwrap_or_default();
    }
    if form != "binary" {
        return Asked::later("text", "the text format");
    }
    let bytes = arguments.iter().filter_map(Node::text).flatten();
    let digits: String = bytes.map(|byte| format!("{byte:02x}")).collect();
    Asked { about: "binary", request: json!({ "decode": digits }), expected }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn case(script: &str) -> Case {
        let mut cases = cases_of("a/b", script.as_bytes()).unwrap();
        cases.pop().unwrap()
    }

    /// spec 016 FR8: every command is a case, and Lean is asked for the bytes of a module.
    #[test]
    fn commands_are_cases() {
        let script = "(module) (module $a binary \"\\00a\" \"sm\") (module definition binary) (module definition $b quote \"(\") (module instance) (func)\n\
             (assert_malformed (module binary \"\\01\") \"unexpected end\") (assert_invalid (module) \"type mismatch\") (assert_invalid (module binary \"\\02\") \"type mismatch\") (register \"a\")\n\
             (assert_return (invoke \"f\"))";
        let cases = cases_of("a/b", script.as_bytes()).unwrap();
        let said: Vec<String> =
            cases.iter().map(|case| format!("{} {} {}", case.id, case.request, case.expected)).collect();
        assert_eq!(
            said,
            [
                r#"a/b/text/module-1 {"needs":"the text format"} {}"#,
                r#"a/b/binary/module-2 {"decode":"0061736d"} {}"#,
                r#"a/b/binary/module-3 {"decode":""} {}"#,
                r#"a/b/text/module-4 {"needs":"the text format"} {}"#,
                r#"a/b/instances/module-5 {"needs":"instances"} {}"#,
                r#"a/b/text/func-1 {"needs":"the text format"} {}"#,
                r#"a/b/binary/assert_malformed-1 {"decode":"01"} {"malformed":"unexpected end"}"#,
                r#"a/b/invalid/assert_invalid-1 {"needs":"validation"} {}"#,
                r#"a/b/invalid/assert_invalid-2 {"decode":"02","needs":"validation"} {}"#,
                r#"a/b/instances/register-1 {"needs":"instances"} {}"#,
                r#"a/b/run/assert_return-1 {"needs":"the machine"} {}"#,
            ]
        );
        assert!(
            cases_of("a", b"(assert_nothing)").is_err()
                && cases_of("a", b"(assert_malformed (module))").is_err()
        );
    }

    /// spec 016 FR8, FR12: a module that is malformed has to be refused for the reason that the script gives, and another one read.
    #[test]
    fn reasons_are_judged() {
        let judge = |script: &str, answer: Value| {
            Core.judge(&case(script), &answer).status == conformance::Status::Pass
        };
        let malformed = "(assert_malformed (module binary \"\") \"unexpected end\")";
        assert!(judge("(module binary)", json!({ "module": true })));
        assert!(!judge("(module binary)", json!({ "malformed": "unexpected end", "place": 0 })));
        assert!(judge(
            malformed,
            json!({ "malformed": "unexpected end of section or function", "place": 0 })
        ));
        assert!(!judge(malformed, json!({ "malformed": "magic header not detected", "place": 0 })));
        assert!(
            !judge(malformed, json!({ "module": true })) && !judge("(module binary)", json!({ "other": 1 }))
        );
        // A module that is said not to be valid has to be read all the same.
        let invalid = "(assert_invalid (module binary \"\") \"type mismatch\")";
        assert!(!judge(invalid, json!({ "malformed": "unexpected end", "place": 0 })));
    }
}
