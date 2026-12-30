//! Which notations an RFC uses in a section. A section that nothing cites waits for them, by the same words everywhere, so that
//! the list by construct says what to build next (spec 004 FR25).

use std::collections::BTreeSet;

use units::sentences::Form;

use crate::pages::{Paragraph, gaps, mark};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Construct {
    /// `Certificate ::= SEQUENCE { … }`
    Asn1,
    /// `token = 1*tchar`, and the older `<label> ::= …`
    Grammar,
    /// `struct { … } ClientHello;`
    TlsStructure,
    /// `Long Header Packet { Header Form (1) = 1, … }`
    QuicStructure,
    /// `COSE_Key = { 1 => tstr / int, … }`
    Cddl,
    /// Fields drawn below a ruler of bits.
    Bits,
    Table,
    /// `1.  …`, `a.  …`, `Step 1: …`
    Steps,
    /// `T(1) = HMAC-Hash(PRK, T(0) | info | 0x01)`
    Formula,
    C,
    Python,
    /// A figure, or a notation that is none of the others.
    Figure,
}

impl Construct {
    /// What a unit waits for.
    pub fn waits(self) -> &'static str {
        match self {
            Construct::Asn1 => "an assignment of ASN.1",
            Construct::Grammar => "a production of a grammar",
            Construct::TlsStructure => "a structure of TLS's language",
            Construct::QuicStructure => "a structure of QUIC's notation",
            Construct::Cddl => "a rule of CDDL",
            Construct::Bits => "a layout drawn in bits",
            Construct::Table => "a table",
            Construct::Steps => "steps",
            Construct::Formula => "a formula",
            Construct::C => "code in C",
            Construct::Python => "code in Python",
            Construct::Figure => "a figure",
        }
    }
}

/// The notations that an RFC names. Its lines with `=` are formulas otherwise.
#[derive(Clone, Copy, Debug, Default)]
pub struct Named {
    grammar: bool,
    cddl: bool,
}

impl Named {
    pub fn of(text: &str) -> Named {
        let grammar = ["ABNF", "BNF", "Backus", "RFC 822", "RFC822"].iter().any(|name| text.contains(name));
        Named { grammar, cddl: text.contains("CDDL") }
    }
}

/// The constructs of some paragraphs of an RFC that names these notations.
pub fn constructs(paragraphs: &[Paragraph], named: Named) -> BTreeSet<Construct> {
    let mut found = BTreeSet::new();
    for (i, paragraph) in paragraphs.iter().enumerate() {
        if is_step(paragraph) && paragraphs.get(i + 1).is_some_and(is_step) {
            found.insert(Construct::Steps);
        }
        if !paragraph.is_prose() {
            found.extend(construct(paragraph, named));
        }
    }
    // A figure among other notations is one of them, drawn over several paragraphs.
    if found.len() > 1 {
        found.remove(&Construct::Figure);
    }
    found
}

/// Of which construct each of some paragraphs is, for a text whose parts are units by themselves; none for prose. A step is one of several.
pub fn construct_of_each(paragraphs: &[Paragraph], named: Named) -> Vec<Option<Construct>> {
    let is_of_steps = |i: usize| {
        is_step(&paragraphs[i])
            && (i > 0 && is_step(&paragraphs[i - 1]) || paragraphs.get(i + 1).is_some_and(is_step))
    };
    let of = |i: usize| match paragraphs[i].is_prose() {
        true => is_of_steps(i).then_some(Construct::Steps),
        false => Some(construct(&paragraphs[i], named).unwrap_or(Construct::Figure)),
    };
    (0..paragraphs.len()).map(of).collect()
}

/// What a paragraph is made of. In a notation, comments say what must be as sentences do; in code they are for who reads it.
pub fn form(paragraph: &Paragraph, named: Named) -> Form {
    if let Some(form) = paragraph.form {
        return form;
    }
    if paragraph.is_prose() {
        return Form::Prose;
    }
    let is_of_code = |line: &String| {
        let line = line.trim();
        let is_comment = ["/*", "* ", "*/", "//", "#"].iter().any(|sign| line.starts_with(sign));
        is_comment || line == "*" || line.ends_with(");") || line.starts_with("if (")
    };
    match construct(paragraph, named) {
        Some(Construct::C | Construct::Python) => Form::Code,
        Some(Construct::Asn1) => Form::Notation,
        _ if paragraph.lines.iter().any(is_of_code) => Form::Code,
        _ => Form::Notation,
    }
}

/// Whether a paragraph is an item with a number or a letter: one with a bullet is none.
fn is_step(paragraph: &Paragraph) -> bool {
    let first = paragraph.lines[0].trim_start();
    let is_named =
        first.strip_prefix("Step ").is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit()));
    is_named || mark(&paragraph.lines[0]).is_some() && !first.starts_with(['o', '*', '-', '+', '•', '–', '—'])
}

/// The notation of a paragraph that is no prose; none for a few words, as before an example.
fn construct(paragraph: &Paragraph, named: Named) -> Option<Construct> {
    let text = paragraph.text();
    let lines: Vec<&str> = paragraph.lines.iter().map(|line| line.trim()).collect();
    let has = |what: &str| text.contains(what);
    if has("::=") {
        let is_older = lines.iter().any(|line| line.starts_with('<') && line.contains("> ::="));
        return Some(if is_older { Construct::Grammar } else { Construct::Asn1 });
    }
    if has("DEFINITIONS IMPLICIT TAGS") || has("DEFINITIONS EXPLICIT TAGS") || has(" OBJECT IDENTIFIER") {
        return Some(Construct::Asn1);
    }
    if has("struct {")
        || has("enum {")
        || has("enum{")
        || lines.iter().any(|line| line.starts_with("opaque ") || line.starts_with("select ("))
    {
        return Some(Construct::TlsStructure);
    }
    if has("+-+-") {
        return Some(Construct::Bits);
    }
    if is_c(&lines) {
        return Some(Construct::C);
    }
    if lines.iter().any(|line| {
        line.starts_with("def ") && line.ends_with(':') || line.starts_with("import ") && !line.contains(';')
    }) {
        return Some(Construct::Python);
    }
    if lines[0].ends_with(" {") && lines.iter().skip(1).any(|line| line.contains(" (") && line.contains(')'))
    {
        return Some(Construct::QuicStructure);
    }
    if let Some(found) = equation(&lines, named) {
        return Some(found);
    }
    let has_columns = lines.iter().filter(|line| line.starts_with('|') || line.starts_with("+-")).count() > 1
        || lines.len() > 2 && paragraph.lines.iter().filter(|line| gaps(line) > 0).count() * 2 > lines.len();
    if has_columns {
        return Some(Construct::Table);
    }
    // A name with a few words, a header of an example, a number.
    let words = text.split_whitespace().count();
    (words > 6 || lines.len() > 2).then_some(Construct::Figure)
}

fn is_c(lines: &[&str]) -> bool {
    const STARTS: [&str; 15] = [
        "#include",
        "#define",
        "#if",
        "typedef ",
        "static ",
        "int ",
        "void ",
        "uint8_t ",
        "uint32_t ",
        "uint64_t ",
        "for (",
        "while (",
        "unsigned ",
        "const ",
        "char ",
    ];
    let is_statement = |line: &&&str| line.ends_with([';', '{', '}']) || line.starts_with('#');
    let is_start = |line: &&str| STARTS.iter().any(|start| line.starts_with(start)) && is_statement(&line);
    lines.iter().any(is_start)
        || lines.len() > 3 && lines.iter().filter(is_statement).count() * 4 > lines.len() * 3
}

/// Lines with a name, `=` and what it is: a grammar's, one of CDDL, or a formula.
fn equation(lines: &[&str], named: Named) -> Option<Construct> {
    const RULES: [&str; 22] = [
        "ALPHA", "DIGIT", "HEXDIG", "OCTET", "CRLF", "DQUOTE", "VCHAR", "WSP", "HTAB", "BWS", "OWS", "RWS",
        "CTL", "BIT", "CHAR", "LWSP", "SP", "CR", "LF", "%x", "%d", "%b",
    ];
    const TYPES: [&str; 9] = ["tstr", "bstr", "uint", "nint", "int", "bool", "any", "=>", "#6."];
    let mut found = None;
    for (i, line) in lines.iter().enumerate() {
        let Some((name, value)) =
            line.split_once(" =").or_else(|| line.split_once(" <-")).or_else(|| line.split_once(" :="))
        else {
            continue;
        };
        let (is_more, value) = value.strip_prefix('/').map_or((false, value), |value| (true, value));
        if !value.is_empty() && !value.starts_with(' ') && !value.starts_with('=') {
            continue;
        }
        let name = name.trim_end();
        let is_name =
            name.len() > 1 && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_');
        // What it is can begin in the next line.
        let value = if value.trim().is_empty() {
            lines.get(i + 1).copied().unwrap_or_default()
        } else {
            value.trim()
        };
        let parts: Vec<&str> =
            value.split([' ', '(', ')', '[', ']', '*', ',']).filter(|part| !part.is_empty()).collect();
        let is_rule = |part: &&str| {
            RULES.iter().any(|rule| part == rule || rule.starts_with('%') && part.starts_with(rule))
        };
        let is_type = |part: &&str| {
            TYPES.iter().any(|name| part == name || name.starts_with('#') && part.starts_with(name))
        };
        let has_calls = value.contains('(')
            && value.chars().zip(value.chars().skip(1)).any(|(a, b)| b == '(' && a.is_alphanumeric());
        // What a grammar has and a formula has not: strings, choices, repetitions and `[ options ]`.
        let has_signs = value.contains(['"', '<'])
            || [" / ", "*(", "[ ", "1*", "( "].iter().any(|sign| value.contains(sign));
        let is_grammar = is_more || parts.iter().any(is_rule) || !has_calls && has_signs;
        let is_cddl = parts.iter().any(is_type) || value.starts_with(['{', '[']) && !value.contains("*(");
        let construct = if is_name && named.cddl && is_cddl {
            Construct::Cddl
        } else if is_name && named.grammar && is_grammar {
            Construct::Grammar
        } else {
            Construct::Formula
        };
        found = found.min(Some(construct)).or(Some(construct));
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pages::{lines, paragraphs};

    /// spec 004 FR25: a comment says what must be in a notation, and in code it is for who reads it.
    #[test]
    fn code_is_told_from_notations() {
        for (text, expected) in [
            ("   The version must be v2.", Form::Prose),
            ("   -- the version must be v2", Form::Notation),
            ("   Version ::= INTEGER -- must be v2", Form::Notation),
            ("   /* Must set the state first. */\n   int a;", Form::Code),
            ("   static int a = {1, 2};\n   int f(int a) {\n       return a; must be odd }", Form::Code),
            ("    * This must be set.\n    */", Form::Code),
            ("    if (a == b)\n       printf(\"Should be %d.\", a);", Form::Code),
            ("   #x must be odd.\n   def f(x):\n       return x", Form::Code),
        ] {
            assert_eq!(form(&paragraphs(&lines(text))[0], Named::default()), expected, "{text}");
        }
    }

    /// spec 004 FR25: each notation of an RFC is told by its form.
    #[test]
    fn notations_are_told_apart() {
        for (text, expected) in [
            (
                "   Certificate  ::=  SEQUENCE  {\n        tbsCertificate  TBSCertificate }",
                vec![Construct::Asn1],
            ),
            ("   id-ce OBJECT IDENTIFIER ::=  { joint-iso-ccitt(2) ds(5) 29 }", vec![Construct::Asn1]),
            ("<domain> ::= <subdomain> | \" \"", vec![Construct::Grammar]),
            (
                "     token          = 1*tchar\n     tchar          = \"!\" / \"#\" / DIGIT / ALPHA",
                vec![Construct::Grammar],
            ),
            ("     Host = uri-host [ \":\" port ] ; Section 4\n     x =/ \"a\"", vec![Construct::Grammar]),
            (
                "   struct {\n       ProtocolVersion legacy_version = 0x0303;\n   } ClientHello;",
                vec![Construct::TlsStructure],
            ),
            (
                "   Initial Packet {\n     Header Form (1) = 1,\n     Version (32),\n   }",
                vec![Construct::QuicStructure],
            ),
            (
                "    0                   1\n    0 1 2 3 4 5 6 7\n   +-+-+-+-+-+-+-+-+\n   |V=2|P|X|  CC   |\n   +-+-+-+-+-+-+-+-+",
                vec![Construct::Bits],
            ),
            (
                "   +------+-------+\n   | Name | Value |\n   +------+-------+\n   | kty  | 1     |\n   +------+-------+",
                vec![Construct::Table],
            ),
            (
                "   Name            Length    Notes\n   ALG_ID          2         a number\n   KEY             32        a key",
                vec![Construct::Table],
            ),
            (
                "   COSE_Key = {\n       1 => tstr / int,          ; kty\n       * label => values\n   }",
                vec![Construct::Cddl],
            ),
            ("   PRK = HMAC-Hash(salt, IKM)", vec![Construct::Formula]),
            ("   T(1) = HMAC-Hash(PRK, T(0) | info | 0x01)", vec![Construct::Formula]),
            ("   x_2 = AA * BB\n   z_2 = E * (AA + a24 * E)", vec![Construct::Formula]),
            (
                "   int SHA1Reset(SHA1Context *context)\n   {\n       if (!context) {\n           return shaNull;\n       }",
                vec![Construct::C],
            ),
            (
                "   def decodeLittleEndian(b, bits):\n       return sum([b[i] << 8*i for i in range((bits+7)/8)])",
                vec![Construct::Python],
            ),
            (
                "   1.  Hash the key.\n   2.  Clear the lowest bits of the first octet.",
                vec![Construct::Steps],
            ),
            ("   o  One thing of this list.\n   o  Another thing of this list.", vec![]),
            ("   where:", vec![]),
            ("   A sentence with some words and nothing else in it.", vec![]),
        ] {
            let all = Named { grammar: true, cddl: true };
            let found: Vec<Construct> = constructs(&paragraphs(&lines(text)), all).into_iter().collect();
            assert_eq!(found, expected, "{text}");
        }
        // In an RFC without a grammar the same line is a formula.
        let named = Named::of("This document uses the Augmented BNF.");
        let rule = paragraphs(&lines("   label = \"HPKE\" / 1"));
        assert_eq!(constructs(&rule, named), [Construct::Grammar].into());
        assert_eq!(constructs(&rule, Named::of("This document has formulas.")), [Construct::Formula].into());
    }
}
