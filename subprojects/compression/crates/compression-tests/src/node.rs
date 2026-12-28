//! The pinned Node, whose decoders are those that browsers have too: zlib, and Brotli's and Zstandard's own.

use std::collections::BTreeMap;
use std::path::Path;
use std::time::Duration;

use anyhow::{Context as _, Result, ensure};
use conformance::{Limits, Program, Worker};
use serde_json::{Map, Value, json};

use crate::case::{Case, Decoded, Format, Hex, answer};

/// What one answer may take, of Node and of the Lean program.
pub const LIMITS: Limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 2_048 };

/// The names of the errors of spec 062 FR7, by what zlib says.
const ZLIB: [(&str, &str); 11] = [
    ("invalid block type", "reservedBlockType"),
    ("invalid stored block lengths", "storedLengths"),
    ("too many length or distance symbols", "tooManySymbols"),
    ("invalid code lengths set", "codeLengthCode"),
    ("invalid bit length repeat", "lengthRepeat"),
    ("invalid code -- missing end-of-block", "noEndOfBlock"),
    ("invalid literal/lengths set", "literalLengths"),
    ("invalid distances set", "distanceLengths"),
    ("invalid literal/length code", "literalCode"),
    ("invalid distance code", "distanceCode"),
    ("invalid distance too far back", "distanceTooFar"),
];

/// What zlib says about its own wrapper, and gzip's.
const WRAPPERS: [(Format, &str, &str); 11] = [
    (Format::Zlib, "incorrect header check", "headerCheck"),
    (Format::Zlib, "unknown compression method", "method"),
    (Format::Zlib, "invalid window size", "windowSize"),
    (Format::Zlib, "Missing dictionary", "dictionary"),
    (Format::Zlib, "Bad dictionary", "dictionary"),
    (Format::Zlib, "incorrect data check", "dataCheck"),
    (Format::Gzip, "incorrect header check", "identification"),
    (Format::Gzip, "unknown compression method", "method"),
    (Format::Gzip, "unknown header flags set", "reservedFlags"),
    (Format::Gzip, "header crc mismatch", "headerCheck"),
    (Format::Gzip, "incorrect data check", "dataCheck"),
];

/// What Node calls the errors of Brotli's decoder.
const BROTLI: [(&str, &str); 17] = [
    ("EXUBERANT_NIBBLE", "metaBlockLength"),
    ("RESERVED", "reserved"),
    ("EXUBERANT_META_NIBBLE", "metadataLength"),
    ("SIMPLE_HUFFMAN_ALPHABET", "symbolRange"),
    ("SIMPLE_HUFFMAN_SAME", "symbolTwice"),
    ("CL_SPACE", "codeLengthSpace"),
    ("HUFFMAN_SPACE", "codeSpace"),
    ("CONTEXT_MAP_REPEAT", "contextMapRepeat"),
    // The one is found where output is given out, and the other at the end of the meta-block.
    ("BLOCK_LENGTH_1", "tooLong"),
    ("BLOCK_LENGTH_2", "tooLong"),
    ("TRANSFORM", "transform"),
    ("DICTIONARY", "wordLength"),
    ("WINDOW_BITS", "windowBits"),
    ("PADDING_1", "padding"),
    ("PADDING_2", "lastPadding"),
    ("DISTANCE", "distance"),
    ("BLOCK_SWITCH", "blockSwitch"),
];

/// The name here of the error that a reference decoder has a message for.
pub fn name_of(format: Format, message: &str) -> Option<String> {
    if matches!(format, Format::Brotli | Format::BrotliLarge) {
        if message == "ERR__ERROR_COMPOUND_DICTIONARY" {
            return Some("dictionaryEnd".to_string());
        }
        let own = message.strip_prefix("ERR__ERROR_FORMAT_")?;
        return BROTLI.iter().find(|(said, _)| *said == own).map(|(_, name)| (*name).to_string());
    }
    if let Some((_, name)) = ZLIB.iter().find(|(said, _)| *said == message) {
        return Some(if format == Format::Deflate { (*name).to_string() } else { format!("deflate.{name}") });
    }
    if format == Format::Gzip && message == "incorrect length check" {
        return Some("lengthCheck".to_string());
    }
    let found = WRAPPERS.iter().find(|(of, said, _)| *of == format && *said == message);
    found.map(|(.., name)| (*name).to_string())
}

/// The program, from the directory of its input. It is the only one of its archive.
pub fn program(directory: &Path) -> Result<Program> {
    let release = directory.join("release");
    let mut found = Vec::new();
    for entry in std::fs::read_dir(&release).with_context(|| format!("reading {}", release.display()))? {
        found.push(entry?.path().join("bin/node"));
    }
    let [path] = &found[..] else { anyhow::bail!("{} programs in {}", found.len(), release.display()) };
    ensure!(path.is_file(), "no {}", path.display());
    Ok(Program { path: path.clone(), args: vec!["-e".into(), include_str!("node.js").into()] })
}

pub struct Node(Worker);

impl Node {
    pub fn new(program: Program, limits: Limits) -> Node {
        Node(Worker::new(program, limits))
    }

    /// The versions of what is in it.
    pub fn versions(&mut self) -> Result<BTreeMap<String, String>> {
        answer(self.0.ask(&json!({ "versions": true }))?)
    }

    pub fn decode(&mut self, case: &Case) -> Result<Decoded> {
        let mut decoded: Decoded = answer(self.0.ask(case)?)?;
        if let Some(message) = decoded.ended.strip_prefix("error: ") {
            // One that has no name here is a difference, and shown as it is.
            let name = name_of(case.format, message).unwrap_or_else(|| format!("`{message}`"));
            decoded.ended = format!("error.{name}");
        }
        Ok(decoded)
    }

    /// The stream that its encoder writes with these options, and when it is told so, with a flush of a kind after each
    /// third of the text but the last.
    pub fn encode(
        &mut self,
        format: Format,
        options: Map<String, Value>,
        flush: Option<&str>,
        dictionary: Option<&Hex>,
        text: Vec<u8>,
    ) -> Result<Vec<u8>> {
        let request = json!({
            "encode": true, "format": format, "options": options, "flush": flush, "dictionary": dictionary,
            "data": Hex(text),
        });
        let Hex(stream) = answer(self.0.ask(&request)?)?;
        Ok(stream)
    }
}
