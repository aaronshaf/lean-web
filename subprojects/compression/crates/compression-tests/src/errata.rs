//! A stream for each erratum of a format's text, in which it matters (spec 062 FR1). Few errata are verified, so it has to be
//! one that the reference decoder decodes as the erratum says.

use anyhow::{Result, ensure};
use conformance::Case;
use serde_json::json;

use crate::case::{Format, read_hex};
use crate::node::Node;
use crate::vectors::{case, of_reference, output};

struct Erratum {
    number: u16,
    format: Format,
    stream: &'static str,
    /// What the stream decodes to by the erratum.
    text: &'static str,
}

const ERRATA: [Erratum; 3] = [
    // RFC 1951 §3.2.5: the extra bits of a length are 1 and 0, which are 1 and not 2. So 19 + 1 bytes are copied.
    Erratum {
        number: 7764,
        format: Format::Deflate,
        stream: "4b4c4ac68600",
        text: "abcabcabcabcabcabcabcab",
    },
    // RFC 1951 §3.2.7: a block whose only distance code has a length of zero, and that has no distances.
    Erratum { number: 8429, format: Format::Deflate, stream: "05c001090000000090adfe9f1004", text: "aaaa" },
    // RFC 7932 §9.3: the first block of distances has one, and the second copy has an implicit distance. That reads no block
    // switch, though the count is zero.
    Erratum {
        number: 6977,
        format: Format::Brotli,
        stream: "8201808802004087898d91495110802022d8fb07",
        text: "abcdabcddbcdd",
    },
];

pub fn cases(node: &mut Node) -> Result<Vec<Case>> {
    ERRATA.iter().map(|erratum| agreed(node, erratum)).collect()
}

/// The case, when the reference decoder has the same for it.
fn agreed(node: &mut Node, erratum: &Erratum) -> Result<Case> {
    let Erratum { number, format, stream, text } = erratum;
    let stream = read_hex(stream)?;
    let mut expected = output(text.as_bytes());
    expected["used"] = json!(stream.len());
    let case = case(format!("errata/{number}"), *format, stream, expected);
    let theirs = of_reference(node, &case.request)?;
    ensure!(theirs == case.expected, "the reference decoder has {theirs} for erratum {number}");
    Ok(case)
}
