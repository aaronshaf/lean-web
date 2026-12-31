//! The suites whose cases are the commands of scripts: `wasm/core` and those of the proposals and of annotations. Every module and every assertion is a case.
//!
//! The commands of a script build on each other, so Lean runs a whole script when it is asked for the first of its commands, and says for each what
//! came of it. What a script expects is read here, without Lean, and compared here.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

use crate::pattern::pattern;
use crate::script::{Node, read};
use crate::words::{BEFORE, words};

/// Where scripts are.
struct Root {
    input: &'static str,
    /// A directory with everything in it, or one script.
    path: &'static str,
    /// The proposals that are on for them, by the names that Lean's runner has.
    features: &'static str,
    /// What stands in front of their names, where another root has the same ones.
    prefix: &'static str,
}

const fn root(input: &'static str, path: &'static str, features: &'static str) -> Root {
    Root { input, path, features, prefix: "" }
}

pub struct Scripts {
    name: &'static str,
    roots: &'static [Root],
    /// Whether the annotations and the names of modules have to be right, too.
    annotations: bool,
}

/// The core test suite of the specification's repository.
pub const CORE: Scripts =
    Scripts { name: "core", roots: &[root("wasm", "test/core", "")], annotations: false };

/// The legacy instructions for exceptions, also that nothing later than release 3.0 stands beside them. Two proposals have a script about that, each with its own.
pub const LEGACY: Scripts = Scripts {
    name: "legacy",
    roots: &[
        root("wasm", "test/legacy/exceptions/core", "legacy-exceptions"),
        root(
            "wasm-wide-arithmetic",
            "test/legacy/exceptions/core/no_wide_arithmetic.wast",
            "legacy-exceptions wide-arithmetic",
        ),
        root(
            "wasm-compact-import-section",
            "test/legacy/exceptions/core/no_compact_imports.wast",
            "legacy-exceptions compact-imports",
        ),
    ],
    annotations: false,
};

/// Threads: atomic instructions, shared memories, and scripts that start threads.
pub const THREADS: Scripts = Scripts {
    name: "threads",
    roots: &[root("wasm-threads", "test/core/threads", "threads")],
    annotations: false,
};

/// The other proposals that a pinned engine has on. The rest of the scripts in their repositories are the core's.
pub const PROPOSALS: Scripts = Scripts {
    name: "proposals",
    roots: &[
        root("wasm-wide-arithmetic", "test/core/wide-arithmetic.wast", "wide-arithmetic"),
        root("wasm-compact-import-section", "test/core/compact-import-section", "compact-imports"),
    ],
    annotations: false,
};

/// Custom sections, names and branch hints, as annotations and in the bytes of a module.
pub const CUSTOM: Scripts = Scripts {
    name: "custom",
    roots: &[
        root("wasm", "test/custom", ""),
        Root {
            input: "wasm-extended-name-section",
            path: "test/custom/name",
            features: "",
            prefix: "extended/",
        },
    ],
    annotations: true,
};

impl Suite for Scripts {
    fn name(&self) -> &str {
        self.name
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for root in self.roots {
            let path = inputs.directory(root.input)?.join(root.path);
            let mut files = Vec::new();
            let directory = if path.is_dir() {
                scripts(&path, &mut files)?;
                path.as_path()
            } else {
                files.push(path.clone());
                path.parent().context("a script in no directory")?
            };
            ensure!(!files.is_empty(), "no scripts in {}", path.display());
            for path in files {
                let name = path.strip_prefix(directory)?.with_extension("");
                let name = format!("{}{}", root.prefix, name.to_str().context("a name that is no text")?);
                let file = path.to_str().context("a path that is no text")?;
                let script = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
                let asked = self.asked(root, file);
                cases.extend(
                    cases_of(&name, &asked, &script).with_context(|| format!("in {}", path.display()))?,
                );
            }
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let expected = match read(case.expected.as_str().unwrap_or_default().as_bytes()) {
            Ok(nodes) => nodes,
            Err(why) => return Verdict::fail(format!("the case does not read: {why:#}")),
        };
        match judged(&expected, answer) {
            Ok(()) => Verdict::pass(),
            Err(why) => Verdict::fail(format!("{why:#}")),
        }
    }
}

impl Scripts {
    /// What Lean is asked about each command of a script, without the command's number.
    fn asked(&self, root: &Root, file: &str) -> Value {
        let mut asked = json!({ "script": file, "before": BEFORE });
        if !root.features.is_empty() {
            asked["features"] = json!(root.features);
        }
        if self.annotations {
            asked["annotations"] = json!(true);
        }
        asked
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

/// The words that begin a declaration of a module. Such declarations can stand in a script by themselves, and those that follow each other are one module.
const DECLARATIONS: &[&str] =
    &["type", "rec", "import", "func", "table", "memory", "tag", "global", "export", "start", "elem", "data"];

/// The commands of a script in the order in which Lean counts them: those in a thread come behind the one that starts it. Declarations that follow each other are one command, the first of them.
fn commands(nodes: &[Node]) -> Result<Vec<(&str, &[Node])>> {
    let mut commands = Vec::new();
    let mut is_open = false;
    for node in nodes {
        let (word, arguments) = command(node)?;
        let is_declaration = DECLARATIONS.contains(&word);
        if is_declaration && std::mem::replace(&mut is_open, true) {
            continue;
        }
        is_open = is_declaration;
        let name = if is_declaration { "module" } else { word };
        add(name, arguments, &mut commands)?;
    }
    Ok(commands)
}

fn command(node: &Node) -> Result<(&str, &[Node])> {
    let list = node.list().context("a command is a list")?;
    let word = list.first().and_then(Node::word).context("a command has a name")?;
    Ok((word, &list[1..]))
}

/// A command, and those in it if it starts a thread: behind the thread's name and the modules that are shared with it.
fn add<'a>(name: &'a str, arguments: &'a [Node], out: &mut Vec<(&'a str, &'a [Node])>) -> Result<()> {
    out.push((name, arguments));
    if name == "thread" {
        for node in arguments.iter().filter(|node| node.list().is_some()) {
            let (word, inner) = command(node)?;
            if word != "shared" {
                add(word, inner, out)?;
            }
        }
    }
    Ok(())
}

/// The cases of a script: `binary/binary/assert_malformed-12` is the twelfth command of `binary.wast` that has this name, and is about the binary
/// format. The name in the middle is what a command is about, so that a slice can have all of one kind. `asked` is what every request has.
fn cases_of(script: &str, asked: &Value, text: &[u8]) -> Result<Vec<Case>> {
    let mut counts = BTreeMap::new();
    let mut cases = Vec::new();
    for (name, arguments) in commands(&read(text)?)? {
        let count = counts.entry(name.to_string()).or_insert(0);
        *count += 1;
        let about = about(name, arguments).with_context(|| format!("the command `{name}` number {count}"))?;
        let expected = expectation(name, arguments)?;
        // What cannot be read is a mistake here, and nobody has to wait for Lean to see it.
        read(expected.as_bytes()).and_then(|nodes| check(&nodes)).with_context(|| format!("`{expected}`"))?;
        let mut request = asked.clone();
        request["command"] = json!(cases.len());
        cases.push(Case {
            id: format!("{script}/{about}/{name}-{count}"),
            request,
            expected: json!(expected),
        });
    }
    Ok(cases)
}

/// `binary`, `text`, `invalid`, `run`, `instances`, `annotations` or `threads`.
fn about(name: &str, arguments: &[Node]) -> Result<&'static str> {
    Ok(match name {
        "module" => form(arguments),
        "assert_malformed" => {
            let given = arguments.first().and_then(Node::list).context("no module")?;
            ensure!(given.first().and_then(Node::word) == Some("module"), "no module");
            form(&given[1..])
        }
        "assert_invalid" => "invalid",
        "assert_return" | "assert_trap" | "assert_exhaustion" | "assert_exception" | "assert_unlinkable"
        | "invoke" | "get" => "run",
        "register" => "instances",
        "assert_malformed_custom" | "assert_invalid_custom" => "annotations",
        "thread" | "wait" => "threads",
        _ => bail!("nobody knows this command"),
    })
}

/// The form of a module: `definition? <name>? binary <string>*`, `quote <string>*`, an instance of another one, or a module in text form.
fn form(arguments: &[Node]) -> &'static str {
    let words = arguments.iter().map(|node| node.word().unwrap_or_default());
    let mut words = words.skip_while(|word| *word == "definition" || word.starts_with('$'));
    match words.next().unwrap_or_default() {
        "instance" => "instances",
        "binary" => "binary",
        _ => "text",
    }
}

/// What a command expects, as nodes: the word of the answer, and what has to be in it.
fn expectation(name: &str, arguments: &[Node]) -> Result<String> {
    let why = || -> Result<String> {
        let why = arguments.get(1).and_then(Node::text).context("the reason is a string")?;
        Ok(Node::Text(why.to_vec()).to_string())
    };
    Ok(match name {
        "module" | "register" | "thread" | "wait" => "done".to_string(),
        "invoke" | "get" => "values_of_any_kind".to_string(),
        "assert_return" => {
            let patterns: Vec<String> = arguments.iter().skip(1).map(Node::to_string).collect();
            format!("values {}", patterns.join(" "))
        }
        "assert_trap" => format!("trap {}", why()?),
        "assert_exhaustion" => format!("exhausted {}", why()?),
        "assert_exception" => "exception".to_string(),
        "assert_unlinkable" => format!("unlinkable {}", why()?),
        "assert_malformed" => format!("malformed {}", why()?),
        "assert_invalid" => format!("invalid {}", why()?),
        "assert_malformed_custom" => format!("malformed_custom {}", why()?),
        "assert_invalid_custom" => format!("invalid_custom {}", why()?),
        _ => bail!("nobody knows this command"),
    })
}

/// Whether what a command expects can be compared.
fn check(expected: &[Node]) -> Result<()> {
    match expected.first().and_then(Node::word) {
        Some("values") => expected[1..].iter().try_for_each(|node| pattern(node).map(drop)),
        _ => Ok(()),
    }
}

/// Compare an answer with what is expected.
fn judged(expected: &[Node], answer: &Value) -> Result<()> {
    let answer = answer.as_object().context("an answer that says nothing")?;
    // Where a text is wrong, or what an annotation is in.
    let at = answer.get("at").or_else(|| answer.get("in")).and_then(Value::as_str).unwrap_or_default();
    let (kind, said) = answer
        .iter()
        .find(|(key, _)| !["at", "in"].contains(&key.as_str()))
        .context("an answer that says nothing")?;
    let kind = kind.replace(' ', "_");
    let shown = said.as_str().map_or_else(|| said.to_string(), str::to_string);
    let (word, rest) = expected.split_first().context("nothing is expected")?;
    let word = word.word().context("a word")?;
    if word == "values_of_any_kind" {
        ensure!(kind == "values", "{kind}: {shown}");
        return Ok(());
    }
    if word == "values" {
        ensure!(kind == "values", "{kind}: {shown}, for values");
        let values = said.as_array().context("values are a list")?;
        ensure!(values.len() == rest.len(), "{} values, for {}", values.len(), rest.len());
        for (value, node) in values.iter().zip(rest) {
            let value = value.as_str().context("a value is a string")?;
            ensure!(pattern(node)?.is(value), "another value");
        }
        return Ok(());
    }
    let wanted = rest.first().and_then(Node::text).map(String::from_utf8_lossy);
    let wanted = wanted.as_deref().unwrap_or_default();
    ensure!(kind == word, "{kind}: {shown}, for {word} {wanted}");
    if word == "done" || word == "exception" {
        return Ok(());
    }
    let words = words(&kind, &shown, at).with_context(|| format!("{kind}: nobody has words for {shown}"))?;
    // The reference interpreter compares them like this, too.
    ensure!(words.starts_with(wanted), "{kind}: {shown}, which is `{words}`, for `{wanted}`");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn requests() -> Value {
        json!({ "script": "b.wast", "features": "threads" })
    }

    fn case(script: &str) -> Case {
        let mut cases = cases_of("a/b", &requests(), script.as_bytes()).unwrap();
        cases.pop().unwrap()
    }

    fn said(cases: &[Case]) -> Vec<String> {
        let line = |case: &Case| {
            format!("{} {} {}", case.request["command"], case.id, case.expected.as_str().unwrap())
        };
        cases.iter().map(line).collect()
    }

    /// spec 016 FR8: every command is a case, and Lean is asked for it by its number. Declarations that follow each other are one module.
    #[test]
    fn commands_are_cases() {
        let script = "(module) (module $a binary \"\\00a\" \"sm\") (module definition binary) (module definition $b quote \"(\") (module instance) (func) (memory 1)\n\
             (assert_malformed (module binary \"\\01\") \"unexpected end\") (func) (assert_invalid (module) \"type mismatch\") (register \"a\") (invoke \"f\")\n\
             (assert_return (invoke \"f\") (i32.const 1) (ref.extern)) (assert_trap (invoke \"f\") \"unreachable\") (assert_exception (invoke \"f\"))";
        let cases = cases_of("a/b", &requests(), script.as_bytes()).unwrap();
        assert_eq!(
            said(&cases),
            [
                "0 a/b/text/module-1 done",
                "1 a/b/binary/module-2 done",
                "2 a/b/binary/module-3 done",
                "3 a/b/text/module-4 done",
                "4 a/b/instances/module-5 done",
                "5 a/b/text/module-6 done",
                "6 a/b/binary/assert_malformed-1 malformed \"unexpected end\"",
                "7 a/b/text/module-7 done",
                "8 a/b/invalid/assert_invalid-1 invalid \"type mismatch\"",
                "9 a/b/instances/register-1 done",
                "10 a/b/run/invoke-1 values_of_any_kind",
                "11 a/b/run/assert_return-1 values (i32.const 1) (ref.extern)",
                "12 a/b/run/assert_trap-1 trap \"unreachable\"",
                "13 a/b/run/assert_exception-1 exception",
            ]
        );
        assert!(
            cases
                .iter()
                .all(|case| case.request["script"] == "b.wast" && case.request["features"] == "threads")
        );
        for script in
            ["(assert_nothing)", "(assert_malformed (module))", "(assert_return (invoke \"f\") (nothing))"]
        {
            assert!(cases_of("a", &requests(), script.as_bytes()).is_err(), "{script}");
        }
    }

    /// spec 016 FR7, FR8: a thread is a command, and so is each in it, with the numbers behind its own, however deep.
    #[test]
    fn threads_have_commands() {
        let script = "(module $M) (thread $T (shared (module $M)) (module) (thread $U (invoke \"g\")) (wait $U) (invoke \"f\")) (wait $T) (thread (register \"a\"))";
        assert_eq!(
            said(&cases_of("a", &requests(), script.as_bytes()).unwrap()),
            [
                "0 a/text/module-1 done",
                "1 a/threads/thread-1 done",
                "2 a/text/module-2 done",
                "3 a/threads/thread-2 done",
                "4 a/run/invoke-1 values_of_any_kind",
                "5 a/threads/wait-1 done",
                "6 a/run/invoke-2 values_of_any_kind",
                "7 a/threads/wait-2 done",
                "8 a/threads/thread-3 done",
                "9 a/instances/register-1 done",
            ]
        );
        assert!(cases_of("a", &requests(), b"(thread $T (nothing))").is_err());
    }

    /// spec 016 FR8, FR17: an annotation is refused for the reason that the script gives, and a module that is refused itself is another answer.
    #[test]
    fn annotations_are_judged() {
        let judge = |script: &str, answer: Value| {
            CUSTOM.judge(&case(script), &answer).status == conformance::Status::Pass
        };
        let malformed =
            "(assert_malformed_custom (module quote \"\") \"@name annotation: multiple tag param names\")";
        assert!(judge(
            malformed,
            json!({ "malformed custom": "name severalNames \"parameter\"", "in": "tag" })
        ));
        for answer in [
            json!({ "malformed custom": "name severalNames \"parameter\"", "in": "type" }),
            json!({ "malformed custom": "name misplacedName", "in": "tag" }),
            json!({ "malformed": "reserved \"x\"", "at": "" }),
            json!({ "done": true }),
        ] {
            assert!(!judge(malformed, answer.clone()), "{answer}");
        }
        let invalid =
            "(assert_invalid_custom (module) \"custom @name: invalid local index 2 for function 0\")";
        assert!(judge(invalid, json!({ "invalid custom": "contents inner \"local\" 2 \"function\" 0" })));
        assert!(!judge(invalid, json!({ "invalid custom": "contents inner \"local\" 2 \"function\" 1" })));
    }

    /// spec 016 FR8, FR12: a module has to be refused in the way and for the reason that the script gives, a call has to end as it says, and its
    /// values are those that it names. An answer of another kind is never right.
    #[test]
    fn reasons_and_values_are_judged() {
        let judge = |script: &str, answer: Value| {
            CORE.judge(&case(script), &answer).status == conformance::Status::Pass
        };
        let malformed = "(assert_malformed (module binary \"\") \"unexpected end\")";
        assert!(judge(malformed, json!({ "malformed": "sectionEnd", "at": "" })));
        for answer in [
            json!({ "malformed": "magicHeader", "at": "" }),
            json!({ "malformed": "nobody knows this one", "at": "" }),
            json!({ "invalid": "unexpectedEnd" }),
            json!({ "done": true }),
            json!({ "broken": "unexpected end" }),
            json!({}),
        ] {
            assert!(!judge(malformed, answer.clone()), "{answer}");
        }
        assert!(
            judge("(module)", json!({ "done": true }))
                && !judge("(module)", json!({ "invalid": "constant" }))
        );
        assert!(
            judge("(invoke \"f\")", json!({ "values": ["i32:1"] }))
                && !judge("(invoke \"f\")", json!({ "trap": "unreachable" }))
        );
        let returns = "(assert_return (invoke \"f\") (i32.const 1) (f32.const nan:canonical))";
        assert!(judge(returns, json!({ "values": ["i32:1", "f32:2143289344"] })));
        for answer in [
            json!({ "values": ["i32:2", "f32:2143289344"] }),
            json!({ "values": ["i32:1", "f32:0"] }),
            json!({ "values": ["i32:1"] }),
            json!({ "values": ["i32:1", "f32:2143289344", "i32:0"] }),
            json!({ "trap": "unreachable" }),
        ] {
            assert!(!judge(returns, answer.clone()), "{answer}");
        }
        let traps = "(assert_trap (invoke \"f\") \"uninitialized element\")";
        assert!(
            judge(traps, json!({ "trap": "uninitializedElement 2" }))
                && !judge(traps, json!({ "trap": "undefinedElement 2" }))
        );
    }
}
