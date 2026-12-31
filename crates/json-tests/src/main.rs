#![forbid(unsafe_code)]
//! The suite `json`: whether files are JSON texts as ECMA-404 defines them (spec 015 FR9, spec 006 FR16), by the parser that `JSON.parse` asks. The files are of four public suites, and the name of a file, or of
//! its directory, says what its suite takes it for:
//!
//! * JSONTestSuite, of Nicolas Seriot: `y_` for what every reader has to take, `n_` for what none may take, and `i_` for what is left to each. A second directory has files that all readers take, and make
//!   different things of.
//! * JSON_checker, of json.org, as simdjson keeps it with the files that it has added: `pass…` and `fail…`. It looks at none of those with `EXCLUDE` in their names, which a reader can refuse for something else
//!   than their syntax: a string that stands alone, twenty arrays in each other, and a name that is there twice.
//! * Jansson's: a directory of valid ones, and two of invalid ones.
//! * yajl's: beside each file stands what yajl says of it, an error among that. The name says when an option has to be on, and what such an option allows is no JSON: comments, more behind the text, several
//!   texts, and a text without its end.
//!
//! ECMA-404 decides about every file, also where a suite leaves it to the reader: "A conforming processor of JSON texts should not accept any inputs that are not conforming JSON texts" (§2). Where a suite
//! contradicts it, a row of `docs/disagreements.md` says so, and the case of that row is here too.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, GIVEN, Given, Inputs, Suite, Verdict, excerpt};
use serde_json::{Value, json};

struct Json;

/// What a file is, as the Lean program says it. Bytes that are not UTF-8 are no code points, so they are no JSON text either.
const A_TEXT: &str = "a text";
const NO_TEXT: &str = "no text";
const NO_POINTS: &str = "no code points";

/// Those of the files that JSONTestSuite leaves to a reader which are no JSON texts, by ECMA-404: they are not UTF-8, and in the last one U+FEFF stands in front, which is no white space (§4). All others are
/// texts, for §8 has no greatest number, and by §9 every `\u` with its four digits can stand in a string, half of a pair too.
const NO_TEXTS: [&str; 17] = [
    "i_string_UTF-16LE_with_BOM",
    "i_string_UTF-8_invalid_sequence",
    "i_string_UTF8_surrogate_U+D800",
    "i_string_invalid_utf-8",
    "i_string_iso_latin_1",
    "i_string_lone_utf8_continuation_byte",
    "i_string_not_in_unicode_range",
    "i_string_overlong_sequence_2_bytes",
    "i_string_overlong_sequence_6_bytes",
    "i_string_overlong_sequence_6_bytes_null",
    "i_string_truncated-utf-8",
    "i_string_utf16BE_no_BOM",
    "i_string_utf16LE_no_BOM",
    "string_1_invalid_codepoint",
    "string_2_invalid_codepoints",
    "string_3_invalid_codepoints",
    "i_structure_UTF-8_BOM_empty_object",
];

/// The cases of the rows of `docs/disagreements.md`, from the directory of the project's tests.
const PROFILES: &str = "profiles/json";
/// What stands there for the text, whose answer is the one that counts.
const STANDARD: &str = "standard";

/// A file of a suite: its name as a case, where it is, and whether it is a JSON text.
struct File {
    id: String,
    path: PathBuf,
    is_a_text: bool,
}

/// The files of a directory with this ending, by their names without it.
fn files(directory: &Path, ending: &str) -> Result<Vec<(String, PathBuf)>> {
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    let mut found = Vec::new();
    for entry in entries {
        let path = entry?.path();
        let name = path.file_name().and_then(|name| name.to_str()).context("a name is not UTF-8")?;
        if let Some(name) = name.strip_suffix(ending) {
            found.push((name.to_string(), path.clone()));
        }
    }
    ensure!(!found.is_empty(), "{} has no file `…{ending}`", directory.display());
    found.sort();
    Ok(found)
}

/// Those of JSONTestSuite.
fn of_test_suite(directory: &Path) -> Result<Vec<File>> {
    let mut found = Vec::new();
    for (part, folder) in [("test_parsing", "parsing"), ("test_transform", "transform")] {
        for (name, path) in files(&directory.join(part), ".json")? {
            let is_a_text = match name.split_once('_').map(|(says, _)| says) {
                Some("y") => true,
                Some("n") => false,
                Some("i") => !NO_TEXTS.contains(&name.as_str()),
                _ if folder == "transform" => !NO_TEXTS.contains(&name.as_str()),
                _ => bail!("`{name}` does not say what it is"),
            };
            found.push(File { id: format!("JSONTestSuite/{folder}/{name}"), path, is_a_text });
        }
    }
    Ok(found)
}

/// Those of json.org and of simdjson.
fn of_checker(directory: &Path) -> Result<Vec<File>> {
    let mut found = Vec::new();
    for (name, path) in files(&directory.join("jsonchecker"), ".json")? {
        let is_a_text = name.starts_with("pass") || name.contains("EXCLUDE");
        ensure!(is_a_text || name.starts_with("fail"), "`{name}` does not say what it is");
        found.push(File { id: format!("JSON_checker/{name}"), path, is_a_text });
    }
    Ok(found)
}

/// Those of Jansson: a directory for each, whose name says what it is about.
fn of_jansson(directory: &Path) -> Result<Vec<File>> {
    let mut found = Vec::new();
    for (part, is_a_text) in [("valid", true), ("invalid", false), ("invalid-unicode", false)] {
        for (name, path) in files(&directory.join("test/suites").join(part), "")? {
            if path.is_dir() {
                found.push(File {
                    id: format!("jansson/{part}/{name}"),
                    path: path.join("input"),
                    is_a_text,
                });
            }
        }
    }
    Ok(found)
}

/// How the names of yajl's files begin that ask for an option: comments, something behind the text, several texts, and a text without its end.
const OPTIONS: [&str; 4] = ["ac_", "ag_", "am_", "ap_"];

fn of_yajl(directory: &Path) -> Result<Vec<File>> {
    let mut found = Vec::new();
    for (name, path) in files(&directory.join("test/parsing/cases"), ".json")? {
        let said = path.with_extension("json.gold");
        let said = std::fs::read_to_string(&said).with_context(|| format!("reading {}", said.display()))?;
        let is_a_text = !said.contains("error: ") && !OPTIONS.iter().any(|option| name.starts_with(option));
        found.push(File { id: format!("yajl/{name}"), path, is_a_text });
    }
    Ok(found)
}

/// The cases of the rows: `json <bytes>`, and what each profile makes of them.
fn of_rows(tests: &Path) -> Result<Vec<Case>> {
    let mut found = Vec::new();
    for (name, path) in files(&tests.join(PROFILES), &format!(".{GIVEN}"))? {
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let given = Given::read(&text).with_context(|| format!("in {}", path.display()))?;
        let bytes =
            given.input.strip_prefix("json ").with_context(|| format!("{name} is no `json <bytes>`"))?;
        let own =
            given.gives.get(STANDARD).with_context(|| format!("{name} does not say what the text says"))?;
        found.push(Case {
            id: format!("rows/{name}"),
            request: json!({ "bytes": bytes }),
            expected: json!(own.join("\n")),
        });
    }
    Ok(found)
}

/// What a JSON text has that a library refuses, as far as the libraries here do: runs that say the same have one row that explains them.
fn what_it_has(case: &Case) -> &'static str {
    let bytes = case.request["bytes"].as_str().unwrap_or_default();
    let has = |text: &str| bytes.contains(&hexadecimal(text.as_bytes()));
    let is_alone = |text: &str| bytes.trim_end_matches("0a") == hexadecimal(text.as_bytes());
    match () {
        () if is_alone("null") => "a value by itself",
        () if has("\\u0000") => "U+0000 as an escape",
        () if has("\\ud") || has("\\uD") => "half of a surrogate pair",
        () if !has("\"") => "a number that is too large for it",
        () => "nobody has looked at it",
    }
}

fn hexadecimal(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

impl Suite for Json {
    fn name(&self) -> &str {
        "json"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut files = of_test_suite(inputs.directory("json-test-suite")?)?;
        files.extend(of_checker(inputs.directory("json-checker")?)?);
        files.extend(of_jansson(inputs.directory("jansson")?)?);
        files.extend(of_yajl(inputs.directory("yajl")?)?);
        let mut found = of_rows(inputs.own())?;
        for File { id, path, is_a_text } in files {
            let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            found.push(Case {
                id,
                request: json!({ "bytes": hexadecimal(&bytes) }),
                expected: json!(if is_a_text { A_TEXT } else { NO_TEXT }),
            });
        }
        Ok(found)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let is = answer["is"].as_str().unwrap_or_default();
        match (is, case.expected.as_str().unwrap_or_default()) {
            (A_TEXT, A_TEXT) | (NO_TEXT | NO_POINTS, NO_TEXT) => Verdict::pass(),
            (A_TEXT, NO_TEXT) => {
                let library = case.id.split('/').next().unwrap_or_default();
                Verdict::fail(format!("{library} refuses a JSON text: {}", what_it_has(case)))
            }
            (NO_TEXT | NO_POINTS, A_TEXT) => Verdict::fail("it takes something that is no JSON text"),
            _ => Verdict::fail(format!("no answer: {}", excerpt(&answer.to_string()))),
        }
    }
}

fn main() -> ExitCode {
    conformance::main(&[&Json])
}
