//! The streams that the encoders of a reference write, at every level and with every other setting (spec 062 FR5): each
//! has to decode to what went in.

use std::time::Duration;

use anyhow::Result;
use conformance::{Case, Inputs, Limits, Suite, Verdict};
use serde_json::{Map, Value, json};

use crate::case::{Format, Hex, crc32};
use crate::node::{self, Node};
use crate::random::Random;

pub struct Encoders;

impl Suite for Encoders {
    fn name(&self) -> &str {
        "encoders"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 2_048 };
        let mut node = Node::new(node::program(inputs.directory("node")?)?, limits);
        let mut cases = Vec::new();
        for (name, text) in texts() {
            for (format, folder) in
                [(Format::Deflate, "deflate"), (Format::Zlib, "zlib"), (Format::Gzip, "gzip")]
            {
                for (setting, options) in settings() {
                    let stream = node.encode(format, options, None, text.clone())?;
                    cases.push(Case {
                        id: format!("{folder}/{name}/{setting}"),
                        request: json!({ "format": format, "data": Hex(stream) }),
                        expected: json!({ "size": text.len(), "crc32": crc32(&text) }),
                    });
                }
            }
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let ended = answer.get("ended").and_then(Value::as_str).unwrap_or("no answer");
        if ended != "done" {
            return Verdict::fail(format!("ends with {ended}"));
        }
        let size = case.request["data"].as_str().map_or(0, str::len) / 2;
        if answer["used"].as_u64() != u64::try_from(size).ok() {
            return Verdict::fail("does not use all of the stream");
        }
        match ["size", "crc32"].iter().all(|field| answer[field] == case.expected[field]) {
            true => Verdict::pass(),
            false => Verdict::fail("is another output"),
        }
    }
}

/// Texts that make an encoder do each thing that it does: nothing at all, what a stored block just holds and just
/// does not, what fits no window, what cannot be made smaller, and what is one long repetition.
fn texts() -> Vec<(&'static str, Vec<u8>)> {
    let mut random = Random(62);
    let mut letters =
        |size: usize| -> Vec<u8> { (0..size).map(|_| *random.pick(b"aaaaaaaabbbbccde     \n")).collect() };
    let (block, more) = (letters(65_535), letters(65_536));
    let mut random = Random(63);
    let mut words = Vec::new();
    while words.len() < 100_000 {
        let word = random.next() % 700;
        words.extend(format!("w{word} ").bytes());
    }
    vec![
        ("nothing", Vec::new()),
        ("one-byte", b"a".to_vec()),
        ("letters-65535", block),
        ("letters-65536", more),
        ("noise-70000", (0..70_000).map(|_| random.byte()).collect()),
        ("words-100000", words),
        ("zeros-300000", vec![0; 300_000]),
    ]
}

/// Every level; every strategy with a level of each of zlib's three algorithms; every window and amount of memory.
fn settings() -> Vec<(String, Map<String, Value>)> {
    let options = |options: &[(&str, usize)]| -> Map<String, Value> {
        options.iter().map(|(name, value)| ((*name).to_string(), Value::from(*value))).collect()
    };
    let levels = (0..10).map(|level| (format!("level-{level}"), options(&[("level", level)])));
    let strategies = (1..5).flat_map(|strategy| {
        [1, 5, 9].map(|level| {
            (
                format!("level-{level}-strategy-{strategy}"),
                options(&[("level", level), ("strategy", strategy)]),
            )
        })
    });
    let windows = (9..15).map(|bits| (format!("window-{bits}"), options(&[("windowBits", bits)])));
    let memory = (1..10).map(|level| (format!("memory-{level}"), options(&[("memLevel", level)])));
    levels.chain(strategies).chain(windows).chain(memory).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR5, FR15: every setting is another one, and the texts are what their names say.
    #[test]
    fn settings_are_all_there_is() {
        let settings = settings();
        assert_eq!(settings.len(), 10 + 12 + 6 + 9);
        for (i, (name, options)) in settings.iter().enumerate() {
            assert!(settings[..i].iter().all(|(other, set)| other != name && set != options), "{name}");
        }
        for (name, text) in texts() {
            if let Some(size) = name.rsplit('-').next().and_then(|size| size.parse::<usize>().ok()) {
                assert!((size..size + 5).contains(&text.len()), "{name}: {}", text.len());
            }
        }
    }

    /// spec 062 FR5, spec 002 FR13: only the whole text is right, from all of the stream.
    #[test]
    fn another_output_is_no_pass() {
        let case = Case {
            id: "zlib/one-byte/level-6".to_string(),
            request: json!({ "format": "zlib", "data": "789c0300" }),
            expected: json!({ "size": 1, "crc32": 7 }),
        };
        let answer = json!({ "ended": "done", "used": 4, "seen": 4, "size": 1, "crc32": 7 });
        let passes = |field: &str, value: Value| {
            let mut answer = answer.clone();
            answer[field] = value;
            Encoders.judge(&case, &answer) == Verdict::pass()
        };
        assert!(passes("ended", json!("done")));
        assert!(!passes("ended", json!("needsInput")) && !passes("used", json!(3)));
        assert!(!passes("size", json!(2)) && !passes("crc32", json!(8)) && !passes("crc32", Value::Null));
    }
}
