//! Bytes that the texts print as examples, with which the tests hold what is generated to them.

use anyhow::{Context as _, Result, ensure};
use rfc_text::reading::Reading;

use crate::lean::comment;

/// Bytes that a text prints: where, by which name we call them, and their digits.
pub struct Example {
    section: &'static str,
    name: &'static str,
    digits: String,
}

/// The text, its section, how the paragraph begins, what stands before the digits in it, and our name for them.
const PRINTED: [(&str, &str, &str, &str, &str); 7] = [
    ("rfc9001", "A.1", "client in:", "client in:", "client_in"),
    ("rfc9001", "A.1", "server in:", "server in:", "server_in"),
    ("rfc9001", "A.1", "quic key:", "quic key:", "quic_key"),
    ("rfc9001", "A.1", "quic iv:", "quic iv:", "quic_iv"),
    ("rfc9001", "A.1", "quic hp:", "quic hp:", "quic_hp"),
    ("rfc9001", "A.2", "060040f1010000ed", "", "client_initial_payload"),
    ("rfc9001", "A.3", "02000000000600405a", "", "server_initial_payload"),
];

pub fn read(name: &str, text: &mut Reading) -> Result<Vec<Example>> {
    let mut found = Vec::new();
    for (_, section, beginning, label, own) in PRINTED.iter().filter(|(of, ..)| *of == name) {
        let paragraph = text.paragraph(&format!("§{section}"), beginning)?;
        let digits = paragraph.text();
        let digits = digits.trim_start().strip_prefix(label).with_context(|| format!("no `{label}`"))?;
        let digits: String = digits.split_whitespace().collect();
        let is_hex = digits.bytes().all(|b| b.is_ascii_hexdigit()) && digits.len() % 2 == 0;
        ensure!(is_hex, "§{section}: `{digits}` are no bytes");
        found.push(Example { section, name: own, digits });
    }
    Ok(found)
}

/// The examples of a text as a module.
pub fn module(name: &str, examples: &[Example]) -> (String, String) {
    let number = name.trim_start_matches("rfc");
    let mut body = String::new();
    for Example { section, name, digits } in examples {
        // Lines of 32 bytes, in groups of four digits.
        let groups: Vec<String> =
            digits.as_bytes().chunks(4).map(|own| String::from_utf8_lossy(own).into_owned()).collect();
        let lines: Vec<String> = groups.chunks(16).map(|line| line.join(" ")).collect();
        // What the bytes are, keys and protected packets, is said there too, and somebody else computes it.
        let doc = comment(&format!("(see RFC {number}, {section})"), 0);
        body += &format!("\n{doc}def {name} : Bytes := hex \"\n  {}\"\n", lines.join("\n  "));
    }
    let imports = ["Compression.Bytes", "Net.Wire.Codec"].map(str::to_string);
    let about = format!("Bytes that RFC {number} prints as examples.");
    let space = format!("Net.Examples.Rfc{number}");
    crate::lean::module(
        &format!("Examples/Rfc{number}"),
        &imports,
        &about,
        &space,
        &["Compression (hex)"],
        &body,
    )
}
