//! Bytes that the texts print as examples, with which the tests hold what is generated to them.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::pages::Paragraph;
use rfc_text::reading::Reading;

use crate::lean::comment;

/// What a text prints: where, by which name we call it, and what it is.
pub struct Example {
    section: &'static str,
    name: &'static str,
    value: Value,
}

/// Digits of bytes, or a number.
enum Value {
    Bytes(String),
    Number(u64),
}

/// A paragraph with such values, by its section and how it begins, and each of them by what stands before it, with our name for it. Nothing
/// stands before one when the paragraph is all digits.
struct Printed {
    text: &'static str,
    section: &'static str,
    beginning: &'static str,
    values: &'static [(&'static str, &'static str)],
}

const fn printed(
    text: &'static str,
    section: &'static str,
    beginning: &'static str,
    values: &'static [(&'static str, &'static str)],
) -> Printed {
    Printed { text, section, beginning, values }
}

const PRINTED: [Printed; 18] = [
    printed("rfc8422", "5.1.1", "00 0A 00 06", &[("", "supported_groups")]),
    printed("rfc9001", "A.1", "client in:", &[("client in:", "client_in")]),
    printed("rfc9001", "A.1", "server in:", &[("server in:", "server_in")]),
    printed("rfc9001", "A.1", "quic key:", &[("quic key:", "quic_key")]),
    printed("rfc9001", "A.1", "quic iv:", &[("quic iv:", "quic_iv")]),
    printed("rfc9001", "A.1", "quic hp:", &[("quic hp:", "quic_hp")]),
    printed("rfc9001", "A.2", "060040f1010000ed", &[("", "client_initial_payload")]),
    printed("rfc9001", "A.2", "c300000001088394", &[("", "client_initial_header")]),
    printed("rfc9001", "A.2", "sample = ", &[("sample =", "client_sample")]),
    printed("rfc9001", "A.2", "c000000001088394", &[("", "client_initial_packet")]),
    printed("rfc9001", "A.3", "02000000000600405a", &[("", "server_initial_payload")]),
    printed("rfc9001", "A.3", "c1000000010008f0", &[("", "server_initial_header")]),
    printed(
        "rfc9001",
        "A.3",
        "sample = ",
        &[("sample =", "server_sample"), ("mask =", "server_mask"), ("header =", "server_protected_header")],
    ),
    printed("rfc9001", "A.3", "cf000000010008f0", &[("", "server_initial_packet")]),
    printed("rfc9001", "A.4", "ff000000010008f0", &[("", "retry_packet")]),
    printed(
        "rfc9001",
        "A.5",
        "pn ",
        &[
            ("pn =", "short_packet_number"),
            ("nonce =", "short_nonce"),
            ("unprotected header =", "short_header"),
            ("payload plaintext =", "short_payload"),
            ("payload ciphertext =", "short_ciphertext"),
        ],
    ),
    printed(
        "rfc9001",
        "A.5",
        "sample = ",
        &[("sample =", "short_sample"), ("mask =", "short_mask"), ("header =", "short_protected_header")],
    ),
    printed("rfc9001", "A.5", "packet = ", &[("packet =", "short_packet")]),
];

pub fn read(name: &str, text: &mut Reading) -> Result<Vec<Example>> {
    let mut found = Vec::new();
    for own in PRINTED.iter().filter(|own| own.text == name) {
        let paragraph = text.example(&format!("§{}", own.section), own.beginning)?;
        found.extend(own.read(&paragraph).with_context(|| format!("§{}", own.section))?);
    }
    Ok(found)
}

impl Printed {
    /// The values of its paragraph, each with all of its lines.
    fn read(&self, paragraph: &Paragraph) -> Result<Vec<Example>> {
        let lines = paragraph.lines.iter().map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "));
        // A value goes on in the lines that name no other one.
        let mut all: Vec<(String, String)> = Vec::new();
        for line in lines {
            match (line.find(['=', ':']), all.last_mut()) {
                (Some(end), _) => all.push((line[..=end].to_string(), line[end + 1..].trim().to_string())),
                (None, Some((_, own))) => *own += &line,
                (None, None) => all.push((String::new(), line)),
            }
        }
        let own: Vec<&str> = all.iter().map(|(label, _)| label.as_str()).collect();
        let named: Vec<&str> = self.values.iter().map(|(label, _)| *label).collect();
        ensure!(own == named, "it has the values {own:?}, and not {named:?}");
        let values = all.iter().zip(self.values);
        let one = |((_, value), (_, name)): (&(String, String), &(&str, &'static str))| {
            let value = Value::read(value).with_context(|| (*name).to_string())?;
            Ok(Example { section: self.section, name, value })
        };
        values.map(one).collect()
    }
}

impl Value {
    /// `4200bff4`, `00 0A 00 06`, or `654360564 (decimal)`
    fn read(own: &str) -> Result<Value> {
        if let Some(number) = own.strip_suffix(" (decimal)") {
            return Ok(Value::Number(number.parse()?));
        }
        let digits: String = own.split_whitespace().collect();
        if digits.is_empty() || digits.len() % 2 > 0 || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
            bail!("`{own}` are no bytes");
        }
        Ok(Value::Bytes(digits.to_lowercase()))
    }

    /// As Lean, with its type.
    fn lean(&self) -> String {
        match self {
            Value::Number(number) => format!("Nat := {number}"),
            Value::Bytes(digits) => {
                // Lines of 32 bytes, in groups of four digits.
                let groups: Vec<&[u8]> = digits.as_bytes().chunks(4).collect();
                let shown = |line: &[&[u8]]| String::from_utf8_lossy(&line.join(&b' ')).into_owned();
                let lines: Vec<String> = groups.chunks(16).map(shown).collect();
                format!("Bytes := hex \"\n  {}\"", lines.join("\n  "))
            }
        }
    }
}

/// The examples of a text as a module.
pub fn module(name: &str, examples: &[Example]) -> (String, String) {
    let number = name.trim_start_matches("rfc");
    let mut body = String::new();
    for Example { section, name, value } in examples {
        // What the bytes are, keys and protected packets, is said there too, and nobody computes it yet.
        let doc = comment(&format!("(see RFC {number}, {section})"), 0);
        body += &format!("\n{doc}def {name} : {}\n", value.lean());
    }
    let imports = ["Compression.Bytes", "Net.Wire.Part"].map(str::to_string);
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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR2: what a text prints is read with all of its lines, bytes and numbers, and anything else is refused.
    #[test]
    fn printed_values_are_read() {
        let of = |own: &Printed, lines: &str| {
            let text = format!("\n1.  A\n\n{lines}");
            own.read(&Reading::new(&text).example("§1", "").unwrap())
        };
        let digits = printed("rfc8422", "5.1.1", "", &[("", "own")]);
        let (path, lean) = module("rfc8422", &of(&digits, "   00 0A 00 06\n   00 04\n").unwrap());
        assert_eq!(path, "Examples/Rfc8422.lean");
        assert!(
            lean.contains("/-- (see RFC 8422, 5.1.1) -/\ndef own : Bytes := hex \"\n  000a 0006 0004\"\n"),
            "{lean}"
        );
        for lines in ["   00 0A\n   00 0\n", "   00 0A\n   = 00 04\n", "   00 0A\n   0x 04\n"] {
            assert!(of(&digits, lines).is_err(), "{lines}");
        }
        let named = printed("rfc8422", "5.1.1", "", &[("pn =", "number"), ("key =", "key")]);
        let found = of(&named, "   pn  = 654360564 (decimal)\n   key = 0102\n         0304\n").unwrap();
        let found: Vec<_> = found.iter().map(|own| (own.name, own.value.lean())).collect();
        let key = "Bytes := hex \"\n  0102 0304\"".to_string();
        assert_eq!(found, [("number", "Nat := 654360564".to_string()), ("key", key)]);
        for lines in
            ["   pn  = 1 (decimal)\n", "   key = 0102\n   pn  = 1 (decimal)\n", "   pn  =\n   key = 01\n"]
        {
            assert!(of(&named, lines).is_err(), "{lines}");
        }
    }
}
