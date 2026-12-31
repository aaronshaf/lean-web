//! What is read, as Lean.

use std::fmt::Write as _;

use anyhow::Result;

use crate::productions::{Grammar, Symbol};
use crate::tables::{Piece, Table};

/// A string of Lean.
pub fn string(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""))
}

fn symbol(symbol: &Symbol) -> String {
    match symbol {
        Symbol::Name(name) => format!(".name {}", string(name)),
        Symbol::Sign(sign) => format!(".sign {}", string(sign)),
        Symbol::Word(word) => format!(".word {}", string(word)),
        Symbol::Near => ".near".to_string(),
        Symbol::Many(item, between) => format!(".many ({}) ({})", self::symbol(item), self::symbol(between)),
        Symbol::Some(item, between) => format!(".some ({}) ({})", self::symbol(item), self::symbol(between)),
        Symbol::Optional(item) => format!(".optional ({})", self::symbol(item)),
    }
}

/// The name of a production in Lean, where `Type` is a word of its own.
fn name(own: &str) -> String {
    if own == "Type" { "«Type»".to_string() } else { own.to_string() }
}

/// `X.680`, as comments cite it.
fn cited(text: &str) -> String {
    format!("X.{}", &text[1..])
}

/// The modules, by their names in the directory.
pub fn files(
    grammars: &[(&'static str, Grammar)],
    tables: &[Table],
    pieces: &[(&'static Piece, String)],
) -> Result<Vec<(String, String)>> {
    let mut files = vec![
        ("Asn1/Tables.lean".to_string(), of_tables(tables)),
        ("Asn1/Pieces.lean".to_string(), of_pieces(pieces)),
    ];
    for (text, grammar) in grammars {
        let cited = cited(text);
        let mut out = format!(
            "import Crypto.Asn1.Grammar\n\n/-!\n# The productions of {cited}\n\nWritten by `asn1-gen` from the text, each by its name (see {cited}). \
             Not a file to change.\n-/\n\nnamespace Crypto.Asn1.Gen.{}\n\n",
            cited.replace('.', "")
        );
        for own in &grammar.productions {
            let alternatives: Vec<String> = own
                .alternatives
                .iter()
                .map(|symbols| format!("[{}]", symbols.iter().map(symbol).collect::<Vec<_>>().join(", ")))
                .collect();
            let _ = write!(
                out,
                "/-- See {cited}, {}. -/\ndef {} : Production :=\n  ⟨{}, [\n    {}]⟩\n\n",
                own.section,
                name(&own.name),
                string(&own.name),
                alternatives.join(",\n    ")
            );
        }
        let names: Vec<String> = grammar.productions.iter().map(|own| name(&own.name)).collect();
        let _ = write!(
            out,
            "/-- All of them, in their order. -/\ndef productions : List Production := [\n  {}]\n\n",
            names.join(",\n  ")
        );
        let _ = writeln!(out, "end Crypto.Asn1.Gen.{}", cited.replace('.', ""));
        files.push((format!("Asn1/{}.lean", cited.replace('.', "")), out));
    }
    Ok(files)
}

fn of_tables(tables: &[Table]) -> String {
    let mut out = String::from(
        "/-!\n# The tables and lists of X.680, X.681 and X.690\n\nWritten by `asn1-gen` from the texts. Not a file to change.\n-/\n\nnamespace Crypto.Asn1.Gen\n\n",
    );
    for Table { text, name, section, about, kind, rows } in tables {
        let cited = cited(text);
        let _ = write!(
            out,
            "/-- {about} (see {cited}, {section}). -/\ndef {name} : List ({kind}) := [\n  {}]\n\n",
            rows.join(",\n  ")
        );
    }
    out + "end Crypto.Asn1.Gen\n"
}

fn of_pieces(pieces: &[(&'static Piece, String)]) -> String {
    let mut out = String::from(
        "/-!\n# What the texts write in ASN.1 itself, for everybody to use\n\nWritten by `asn1-gen` from the texts. Not a file to change.\n-/\n\nnamespace Crypto.Asn1.Gen\n\n",
    );
    for (Piece { text, name, section, about }, written) in pieces {
        let cited = cited(text);
        let lines: Vec<String> = written.lines().map(string).collect();
        let _ = write!(
            out,
            "/-- {about} (see {cited}, {section}). -/\ndef {name} : String := \"\\n\".intercalate [\n  {}]\n\n",
            lines.join(",\n  ")
        );
    }
    out + "end Crypto.Asn1.Gen\n"
}
