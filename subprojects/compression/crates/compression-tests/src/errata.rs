//! A stream for each erratum of a format's text, in which it matters (spec 062 FR1). Few errata are verified, so it has to be
//! one that the reference decoder decodes as the erratum says.

use anyhow::{Context as _, Result, ensure};
use conformance::Case;
use serde_json::{Value, json};

use crate::case::{Format, Hex, read_hex};
use crate::golden::refused;
use crate::node::Node;
use crate::vectors::{case, of_reference, output};

struct Erratum {
    /// Its number, and what the stream is when there are several.
    name: &'static str,
    format: Format,
    stream: &'static str,
    /// What the stream decodes to by the erratum, or the error that it is.
    says: Result<&'static [u8], &'static str>,
}

const DEFLATE_AND_BROTLI: [Erratum; 3] = [
    // RFC 1951 §3.2.5: the extra bits of a length are 1 and 0, which are 1 and not 2. So 19 + 1 bytes are copied.
    Erratum {
        name: "7764",
        format: Format::Deflate,
        stream: "4b4c4ac68600",
        says: Ok(b"abcabcabcabcabcabcabcab"),
    },
    // RFC 1951 §3.2.7: a block whose only distance code has a length of zero, and that has no distances.
    Erratum {
        name: "8429",
        format: Format::Deflate,
        stream: "05c001090000000090adfe9f1004",
        says: Ok(b"aaaa"),
    },
    // RFC 7932 §9.3: the first block of distances has one, and the second copy has an implicit distance. That reads no block
    // switch, though the count is zero; the third copy does.
    Erratum {
        name: "6977",
        format: Format::Brotli,
        stream: "6201808802004087898d91495100002400d80d",
        says: Ok(b"abcdabcdabcd"),
    },
];

/// The errata of RFC 8878. The frames have a window of 1 KiB, and some begin with a block of "abcdefgh".
const ZSTANDARD: [Erratum; 11] = [
    // Appendix A: two sequences whose first states are 0 in all three tables. From there the next ones take 4, 6 and 5 bits.
    // By the row that is too many they take none.
    Erratum {
        name: "6441",
        format: Format::Zstd,
        stream: "28b52ffd000040000061626364656667684d000008690200b940000004",
        says: Ok(b"abcdefghefgigigi"),
    },
    // Table 18: an offset value of 1 without literals is the second offset, and that is 1. The row said that it is the first
    // one less a byte, and that is 4.
    Erratum {
        name: "6442",
        format: Format::Zstd,
        stream: "28b52ffd0000400000616263646566676844000008690154010300083d000000015400000001",
        says: Ok(b"abcdefghiefgggg"),
    },
    // Table 18: after the values 3 and 1 without literals, the third offset is the one that was the second before them, 1. The
    // row said that it is the third one, 4.
    Erratum {
        name: "8085",
        format: Format::Zstd,
        stream: "28b52ffd0000400000616263646566676844000008690154010300083c0000000154000100033c0000000154000000014500\
                 00086a015401010003",
        says: Ok(b"abcdefghiefgieffgijjjj"),
    },
    // Table 26: the literals 0, 1, 4 and 5, with the codes that table 25 has.
    Erratum {
        name: "8195",
        format: Format::Zstd,
        stream: "28b52ffd000055000042800184432010010d00",
        says: Ok(b"\x00\x01\x04\x05"),
    },
    // §3.1.1.3.1.1: six literals in four streams, of which the last one has none, and five.
    Erratum {
        name: "7297-six-literals",
        format: Format::Zstd,
        stream: "28b52ffd0000950000668003844320100100010001000d90230100",
        says: Ok(b"\x00\x01\x02\x04\x05\x00"),
    },
    Erratum {
        name: "7297-five-literals",
        format: Format::Zstd,
        stream: "28b52ffd0000950000568003844320100100010001000d90110100",
        says: Err("error.fewLiterals"),
    },
    // §3.1.1.3.1.4: between the tree and the literals that use it again there is a block with raw ones.
    Erratum {
        name: "8668",
        format: Format::Zstd,
        stream: "28b52ffd000054000042800184432010010d0024000010686900350000438000010d00",
        says: Ok(b"\x00\x01\x04\x05hi\x00\x01\x04\x05"),
    },
    // §3.1.1.1.3: a dictionary that is not there, with the number 40,000, which is not reserved.
    Erratum {
        name: "9223",
        format: Format::Zstd,
        stream: "28b52ffd0200409c1100006869",
        says: Err("error.dictionary"),
    },
    // §3: "hi" with a checksum of 0.
    Erratum {
        name: "9228",
        format: Format::Zstd,
        stream: "28b52ffd0400110000686900000000",
        says: Err("error.checksum"),
    },
    // §3.1.1.3.2.1: no sequences, in two bytes; and the block after it uses the tables again of the one before it.
    Erratum {
        name: "9267",
        format: Format::Zstd,
        stream: "28b52ffd00004400000861015401020004240000086280002d0000086301fc05",
        says: Ok(b"aaaabcbcb"),
    },
    // §5: a literal and three bytes from the first offset of the dictionary, which is as large as its content.
    Erratum {
        name: "9266-16",
        format: Format::Zstd,
        stream: "28b52ffd00004500000861015401000001",
        says: Ok(b"aBCD"),
    },
];

/// §5 and erratum 9266 of RFC 8878: a dictionary with 16 bytes of content and 44 of all, whose first offset is this byte.
fn dictionary(offset: u8) -> Result<Vec<u8>> {
    let start = read_hex("37a430ec010000008010f003f003f003")?;
    let offsets = [offset, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0];
    Ok([&start[..], &offsets, b"ABCDEFGHIJKLMNOP"].concat())
}

pub fn cases(node: &mut Node) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for Erratum { name, format, stream, says } in DEFLATE_AND_BROTLI.iter().chain(&ZSTANDARD) {
        let case = case(format!("errata/{name}"), *format, read_hex(stream)?, Value::Null);
        // The dictionary is for the erratum about one.
        let case = if name.starts_with("9266") { with_dictionary(case, 16)? } else { case };
        cases.push(match says {
            Ok(text) => taken(node, case, text)?,
            Err(error) => refused(node, case, error)?,
        });
    }
    // Its offsets of 17, which are less than its size, and of 0.
    for offset in [17, 0] {
        let case = case(format!("errata/9266-{offset}"), Format::Zstd, Vec::new(), Value::Null);
        cases.push(refused(node, with_dictionary(case, offset)?, "error.dictionaryFormat")?);
    }
    Ok(cases)
}

fn with_dictionary(mut case: Case, offset: u8) -> Result<Case> {
    case.request["dictionary"] = json!(Hex(dictionary(offset)?));
    Ok(case)
}

/// The case, when the reference decoder has this text for it, after all of its bytes.
fn taken(node: &mut Node, case: Case, text: &[u8]) -> Result<Case> {
    let mut expected = output(text);
    let digits = case.request["data"].as_str().context("no data")?;
    expected["used"] = json!(digits.len() / 2);
    let theirs = of_reference(node, &case.request)?;
    ensure!(theirs == expected, "the reference decoder has {theirs} for {}", case.id);
    Ok(Case { expected, ..case })
}
