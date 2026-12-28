//! The streams that others publish with what they decode to, or with what is wrong with them (spec 062 FR15).

use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

use crate::case::{Format, Hex, read_hex};
use crate::node::name_of;

pub struct Vectors;

impl Suite for Vectors {
    fn name(&self) -> &str {
        "vectors"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let zlib = inputs.directory("zlib")?;
        let mut cases = infcover(&read(&zlib.join("test/infcover.c"))?)?.cases;
        cases.extend(puff(&read(&zlib.join("contrib/puff/Makefile"))?)?);
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let ended = answer.get("ended").and_then(Value::as_str).unwrap_or("no answer");
        let expected = case.expected.as_str().unwrap_or_default();
        // Some say only that there is an error.
        if ended == expected || expected == "error" && ended.starts_with("error.") {
            return Verdict::pass();
        }
        Verdict::fail(format!("ends with {ended}, not {expected}"))
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, String)>> {
        Ok(infcover(&read(&inputs.directory("zlib")?.join("test/infcover.c"))?)?.left_out)
    }
}

fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

fn case(id: String, format: Format, data: Vec<u8>, ended: String) -> Case {
    // What is published here is about zlib, and so are its rules.
    Case {
        id,
        request: json!({ "format": format, "data": Hex(data), "rules": "zlib" }),
        expected: Value::String(ended),
    }
}

/// A name for a case, from its place in the file and what the file says about it.
fn id(file: &str, number: usize, about: &str) -> String {
    let words = about.split(|c: char| !c.is_ascii_alphanumeric()).filter(|word| !word.is_empty());
    format!("zlib/{file}/{number:02}-{}", words.collect::<Vec<_>>().join("-").to_lowercase())
}

struct Infcover {
    cases: Vec<Case>,
    left_out: Vec<(String, String)>,
}

/// The calls of zlib's `test/infcover.c`: `try("4 0 fe ff", "invalid code lengths set", 1)` says what zlib's message
/// is, if there is one, and `inf("3 0", "use fixed blocks", 0, -15, 1, Z_STREAM_END)` how the first call of `inflate`
/// ends, for a kind of stream that the fourth argument names.
fn infcover(source: &str) -> Result<Infcover> {
    let mut found = Infcover { cases: Vec::new(), left_out: Vec::new() };
    let mut rest = source;
    let mut number = 0;
    while let Some(start) = ["    try(\"", "    inf(\""].iter().filter_map(|call| rest.find(call)).min() {
        let call = &rest[start + 4..];
        let is_try = call.starts_with("try");
        let end = call.find(");").context("a call without an end")?;
        let arguments = arguments(&call[4..end])?;
        rest = &call[end..];
        number += 1;
        let [data, about] = [0, 1].map(|i| arguments.get(i).cloned().unwrap_or_default());
        let id = id("infcover", number, &about);
        let data = spaced_hex(&data)?;
        let is_gzip = data.starts_with(&[0x1f, 0x8b]);
        let last = arguments.last().map_or("", String::as_str);
        let (format, ended) = if is_try {
            match last {
                "0" => {
                    found.left_out.push((id, "says nothing about how it ends".to_string()));
                    continue;
                }
                "1" | "-1" => {
                    let format = if last == "1" { Format::Deflate } else { Format::Gzip };
                    let name = name_of(format, &about).with_context(|| format!("no name for `{about}`"))?;
                    (format, format!("error.{name}"))
                }
                _ => anyhow::bail!("`{last}` is no result of a call of try"),
            }
        } else {
            let window = arguments.get(3).map_or("", String::as_str);
            let format = match window {
                "-15" | "-8" => Format::Deflate,
                "31" | "47" if is_gzip => Format::Gzip,
                "15" | "47" | "0" | "8" => Format::Zlib,
                "1" => {
                    found.left_out.push((id, "is about zlib's window parameter".to_string()));
                    continue;
                }
                _ => anyhow::bail!("`{window}` is no window of a call of inf"),
            };
            let ended = match last {
                "Z_STREAM_END" => "done",
                "Z_NEED_DICT" => "error.dictionary",
                "Z_DATA_ERROR" if about == "bad zlib window size" => {
                    found.left_out.push((id, "is about zlib's window parameter".to_string()));
                    continue;
                }
                "Z_DATA_ERROR" => "error",
                "Z_OK" => {
                    found.left_out.push((id, "says only that the first call goes well".to_string()));
                    continue;
                }
                _ => anyhow::bail!("`{last}` is no result of a call of inf"),
            };
            (format, ended.to_string())
        };
        found.cases.push(case(id, format, data, ended));
    }
    ensure!(found.cases.len() > 20, "only {} calls in infcover.c", found.cases.len());
    Ok(found)
}

/// The arguments of a call in C: strings, of which several in a row are one, and words.
fn arguments(text: &str) -> Result<Vec<String>> {
    let mut found = vec![String::new()];
    let mut parts = text.split('"');
    // What is outside of quotes, and then what is inside.
    while let Some(outside) = parts.next() {
        for (i, word) in outside.split(',').enumerate() {
            if i > 0 {
                found.push(String::new());
            }
            found.last_mut().context("there is one")?.push_str(word.trim());
        }
        if let Some(inside) = parts.next() {
            ensure!(!inside.contains('\\'), "an escape in a string: {inside}");
            found.last_mut().context("there is one")?.push_str(inside);
        }
    }
    Ok(found)
}

/// Bytes as infcover.c and puff's Makefile have them: one or two digits each, with spaces between.
fn spaced_hex(text: &str) -> Result<Vec<u8>> {
    let bytes = text.split_whitespace().map(|digits| read_hex(&format!("{digits:0>2}")));
    Ok(bytes.collect::<Result<Vec<_>>>()?.concat())
}

/// What the statuses of puff mean, by the comment above `puff` in puff.c.
const PUFF: [(i32, &str); 13] = [
    (2, "needsInput"),
    (0, "done"),
    (-1, "error.reservedBlockType"),
    (-2, "error.storedLengths"),
    (-3, "error.tooManySymbols"),
    (-4, "error.codeLengthCode"),
    (-5, "error.lengthRepeat"),
    (-6, "error.lengthRepeat"),
    (-7, "error.literalLengths"),
    (-8, "error.distanceLengths"),
    (-9, "error.noEndOfBlock"),
    // It has one for both codes.
    (-10, "error"),
    (-11, "error.distanceTooFar"),
];

/// The lines of puff's `Makefile` such as `@echo '04' | xxd -r -p | puft 2> /dev/null || test $$? -eq 2`: bytes, and the
/// status that puff ends with, modulo 256.
fn puff(makefile: &str) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for line in makefile.lines().filter(|line| line.contains("@echo '") && line.contains("-eq")) {
        let (_, rest) = line.split_once("@echo '").context("a line without bytes")?;
        let (digits, rest) = rest.split_once('\'').context("a line without an end of its bytes")?;
        let status: i32 = rest.rsplit(' ').next().unwrap_or_default().trim().parse()?;
        let status = if status > 127 { status - 256 } else { status };
        let ended = PUFF.iter().find(|(code, _)| *code == status);
        let (_, ended) = ended.with_context(|| format!("puff has no status {status}"))?;
        let mut data = spaced_hex(digits)?;
        if status == -5 {
            // It sees that there is nothing to repeat before it reads how often; zlib, and so the decoder here, after.
            data.push(0);
        }
        let id = id("puff", cases.len() + 1, digits);
        cases.push(case(id, Format::Deflate, data, (*ended).to_string()));
    }
    ensure!(cases.len() > 10, "only {} lines in puff's Makefile", cases.len());
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR15: calls are read with strings that go over several lines, and what says nothing is named.
    #[test]
    fn calls_are_read_as_c_has_them() {
        assert_eq!(
            arguments("\"5 c0\"\n   \" ff\", \"a, b\", 0, -15, Z_OK").unwrap(),
            ["5 c0 ff", "a, b", "0", "-15", "Z_OK"]
        );
        assert_eq!(spaced_hex("5 c0 ff").unwrap(), [5, 0xc0, 0xff]);
        assert!(spaced_hex("5g").is_err() && spaced_hex("123").is_err());
        assert_eq!(
            id("infcover", 3, "invalid code -- missing end-of-block"),
            "zlib/infcover/03-invalid-code-missing-end-of-block"
        );
    }

    /// spec 062 FR15: a status above 127 is a negative one, and names an error.
    #[test]
    fn statuses_of_puff_are_errors() {
        let line = |digits: &str, status: u8| {
            format!("\t@echo '{digits}' | xxd -r -p | puft 2> /dev/null || test $$? -eq {status}\n")
        };
        let mut makefile = line("04", 2) + &line("0c c0", 245);
        makefile += &line("00", 2).repeat(9);
        let cases = puff(&makefile).unwrap();
        assert_eq!(
            (&cases[0].expected, &cases[1].expected),
            (&json!("needsInput"), &json!("error.distanceTooFar"))
        );
        assert_eq!(cases[1].request, json!({ "format": "deflate", "data": "0cc0", "rules": "zlib" }));
        assert!(puff(&makefile.replace("245", "200")).is_err());
    }
}
