//! Every word of Brotli's static dictionary with every transformation (spec 062 FR10): a stream for each length and
//! transformation, which the pinned Node decodes too.

use std::time::Duration;

use anyhow::{Result, ensure};
use conformance::{Case, Inputs, Limits, Suite, Verdict};
use serde_json::{Value, json};

use crate::brotli::{self, TRANSFORMS, WORD_BITS};
use crate::case::{self, Format, Hex};
use crate::node::{self, Node};

pub struct Words;

impl Suite for Words {
    fn name(&self) -> &str {
        "words"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 2_048 };
        let mut node = Node::new(node::program(inputs.directory("node")?)?, limits);
        let mut cases = Vec::new();
        for length in (0..WORD_BITS.len()).filter(|length| WORD_BITS[*length] > 0) {
            for transform in 0..TRANSFORMS {
                let data = brotli::words(length, transform, 0..1 << WORD_BITS[length]);
                let asked = case::Case { format: Format::Brotli, data: Hex(data), dictionary: None };
                let there = node.decode(&asked)?;
                ensure!(there.ended == "needsInput", "Node gives {there:?} for {length}, {transform}");
                cases.push(Case {
                    id: format!("length-{length:02}/transform-{transform:03}"),
                    request: json!(asked),
                    expected: json!({ "ended": there.ended, "size": there.size, "crc32": there.crc32 }),
                });
            }
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if answer["ended"] != case.expected["ended"] {
            return Verdict::fail(format!("ends with {}", answer["ended"]));
        }
        match ["size", "crc32"].iter().all(|field| answer[field] == case.expected[field]) {
            true => Verdict::pass(),
            false => Verdict::fail("is another output"),
        }
    }
}
