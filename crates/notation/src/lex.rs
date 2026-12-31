//! The tokens of the notation (`docs/notation.md`).

use anyhow::{Result, bail};

/// One token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    /// A name or a keyword: `x`, `IsLooselyEqual`, `Number::add`, `let`.
    Name(String),
    /// `#listLength`, a primitive.
    Prim(String),
    /// `$x`, a place to fill, in the phrasebook.
    Meta(String),
    /// `_$x_`, the alias whose name fills the place `$x`, in the phrasebook.
    MetaAlias(String),
    /// `@msPerDay`, a constant that the standard names.
    Constant(String),
    /// `~normal~`
    Enum(String),
    /// `%Array.prototype%`
    Intrinsic(String),
    /// `[[Value]]`
    Field(String),
    /// `|Identifier|`
    Nonterminal(String),
    /// `"text"`, a String value.
    Str(String),
    /// `` `typeof` ``, source text.
    Text(String),
    /// `12`, `-1`, `0x10FFFF`, `0.5`, `+∞`, as written.
    Math(String),
    /// `+0𝔽`, `NaN𝔽`: a Number, as written without the suffix.
    Number(String),
    /// `1ℤ`, a BigInt, without the suffix.
    BigInt(String),
    /// `<0x0020 SPACE>`, a code unit: its number and name.
    CodeUnit(String, String),
    /// `<U+0020 SPACE>`, a code point.
    CodePoint(String, String),
    /// `⟨ForDeclaration : LetOrConst ForBinding⟩`, an alternative of a production, as written.
    Alternative(String),
    /// Punctuation.
    Sym(&'static str),
}

/// Punctuation, longest first.
const SYMBOLS: &[&str] = &[
    "...", ".(", "<=", ">=", "!=", "=>", "(", ")", "[", "]", "{", "}", "«", "»", ",", ".", ":", ";", "+",
    "-", "*", "/", "^", "<", ">", "=", "?", "!", "|",
];

/// The tokens of one line, without its indentation.
pub fn tokens(line: &str) -> Result<Vec<Tok>> {
    let mut out = Vec::new();
    let mut rest = line;
    // Whether a sign here starts a number rather than an operation on what came before.
    let mut fresh = true;
    while let Some(first) = rest.chars().next() {
        if first == ' ' {
            rest = &rest[1..];
            fresh = true;
            continue;
        }
        let (tok, len) = token(rest, fresh)?;
        fresh = matches!(tok, Tok::Sym(s) if matches!(s, "(" | "[" | "{" | "«" | ".("));
        out.push(tok);
        rest = &rest[len..];
    }
    Ok(out)
}

/// The text between two marks at the start of `rest`, and the length with the marks.
fn between(rest: &str, open: &str, close: &str) -> Option<(String, usize)> {
    let inner = rest.strip_prefix(open)?;
    let end = inner.find(close)?;
    Some((inner[..end].to_string(), open.len() + end + close.len()))
}

/// Whether a character can start a name.
fn starts_name(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

/// Whether a text names a nonterminal: `Statement`, or `FormalParameters[+Yield, ~Await]` for a goal
/// symbol with its parameters.
fn is_nonterminal(text: &str) -> bool {
    let (name, params) = match text.strip_suffix(']').and_then(|t| t.split_once('[')) {
        Some((name, params)) => (name, params),
        None => (text, ""),
    };
    name.chars().all(|c| c.is_ascii_alphanumeric() || c == '$')
        && params.chars().all(|c| c.is_ascii_alphanumeric() || "+~, ".contains(c))
}

/// The length of the name at the start of `text`: letters, digits and `_`, with `::` inside.
fn name_length(text: &str) -> usize {
    let word = |t: &str| t.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).unwrap_or(t.len());
    let mut len = word(text);
    loop {
        // `Number::add`, and `ForIn/OfHeadEvaluation`.
        if let Some(more) = text[len..].strip_prefix("::")
            && more.starts_with(starts_name)
        {
            len += 2 + word(more);
        } else if text[len..].starts_with("/Of") {
            len += 1 + word(&text[len + 1..]);
        } else {
            return len;
        }
    }
}

/// The token at the start of `rest`, and its length.
fn token(rest: &str, fresh: bool) -> Result<(Tok, usize)> {
    let first = rest.chars().next().expect("a token starts here");
    if first == '"' {
        return string(rest);
    }
    if let Some((text, len)) = between(rest, "`", "`") {
        return Ok((Tok::Text(text), len));
    }
    if let Some((text, len)) = between(rest, "⟨", "⟩") {
        return Ok((Tok::Alternative(text), len));
    }
    if let Some((text, len)) = between(rest, "~", "~") {
        return Ok((Tok::Enum(text), len));
    }
    if let Some((text, len)) = between(rest, "%", "%") {
        return Ok((Tok::Intrinsic(text), len));
    }
    if let Some((text, len)) = between(rest, "[[", "]]")
        // The heading of a column can be the name of a field: `[[Year (Days 1–29)]]`.
        && text.chars().all(|c| c.is_ascii_alphanumeric() || "$%.@ -_()–/".contains(c))
    {
        return Ok((Tok::Field(text), len));
    }
    if let Some((text, len)) = between(rest, "|", "|")
        && text.starts_with(|c: char| c.is_ascii_uppercase() || c == '$')
        && is_nonterminal(&text)
    {
        return Ok((Tok::Nonterminal(text), len));
    }
    if (rest.starts_with("<0x") || rest.starts_with("<U+"))
        && let Some((text, len)) = between(rest, "<", ">")
        && let Some((number, name)) = text.split_once(' ')
    {
        let (number, name) = (number.to_string(), name.to_string());
        let tok =
            if number.starts_with("0x") { Tok::CodeUnit(number, name) } else { Tok::CodePoint(number, name) };
        return Ok((tok, len));
    }
    if let Some(named) = rest.strip_prefix("_$")
        && let len = name_length(named)
        && let Some(name) = named[..len].strip_suffix('_')
        && !name.is_empty()
    {
        return Ok((Tok::MetaAlias(name.to_string()), 2 + len));
    }
    if let Some(named) = rest.strip_prefix(['#', '$', '@'])
        && named.starts_with(starts_name)
    {
        let len = name_length(named);
        let name = named[..len].to_string();
        let tok = match first {
            '#' => Tok::Prim(name),
            '$' => Tok::Meta(name),
            _ => Tok::Constant(name),
        };
        return Ok((tok, 1 + len));
    }
    if let Some(found) = number(rest, fresh) {
        return Ok(found);
    }
    if starts_name(first) {
        let len = name_length(rest);
        return Ok((Tok::Name(rest[..len].to_string()), len));
    }
    match SYMBOLS.iter().find(|s| rest.starts_with(**s)) {
        Some(symbol) => Ok((Tok::Sym(symbol), symbol.len())),
        None => bail!("no token starts with {first:?} in {rest:?}"),
    }
}

/// A String value: `"` to the next `"` that no `\` precedes. The text is kept as written.
fn string(rest: &str) -> Result<(Tok, usize)> {
    let mut escaped = false;
    for (i, c) in rest.char_indices().skip(1) {
        match c {
            '"' if !escaped => return Ok((Tok::Str(rest[1..i].to_string()), i + 1)),
            '\\' => escaped = !escaped,
            _ => escaped = false,
        }
    }
    bail!("a String value does not end in {rest:?}")
}

/// A number: digits, a hexadecimal number, a decimal or ∞, with a sign when it follows a space or an
/// opening bracket, and the suffix 𝔽 or ℤ of its type.
fn number(rest: &str, fresh: bool) -> Option<(Tok, usize)> {
    let sign = usize::from(fresh && rest.starts_with(['+', '-']));
    let body = &rest[sign..];
    let mut len = if body.starts_with('∞') {
        '∞'.len_utf8()
    } else if body.starts_with("NaN𝔽") {
        3
    } else if let Some(hex) = body.strip_prefix("0x") {
        2 + hex.find(|c: char| !c.is_ascii_hexdigit()).unwrap_or(hex.len())
    } else if body.starts_with(|c: char| c.is_ascii_digit()) {
        let digits = |t: &str| t.find(|c: char| !c.is_ascii_digit()).unwrap_or(t.len());
        let whole = digits(body);
        match body[whole..].strip_prefix('.') {
            Some(fraction) if digits(fraction) > 0 => whole + 1 + digits(fraction),
            _ => whole,
        }
    } else {
        return None;
    };
    len += sign;
    let text = rest[..len].to_string();
    if rest[len..].starts_with('𝔽') {
        Some((Tok::Number(text), len + '𝔽'.len_utf8()))
    } else if rest[len..].starts_with('ℤ') {
        Some((Tok::BigInt(text), len + 'ℤ'.len_utf8()))
    } else {
        Some((Tok::Math(text), len))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR1: every kind of token.
    #[test]
    fn tokens_of_every_kind() {
        let n = |s: &str| Tok::Name(s.to_string());
        let cases: Vec<(&str, Vec<Tok>)> = vec![
            (
                "Number::add(x, y)",
                vec![n("Number::add"), Tok::Sym("("), n("x"), Tok::Sym(","), n("y"), Tok::Sym(")")],
            ),
            (
                "#listLength(xs) - 1",
                vec![
                    Tok::Prim("listLength".into()),
                    Tok::Sym("("),
                    n("xs"),
                    Tok::Sym(")"),
                    Tok::Sym("-"),
                    Tok::Math("1".into()),
                ],
            ),
            ("-1", vec![Tok::Math("-1".into())]),
            ("(-0𝔽)", vec![Tok::Sym("("), Tok::Number("-0".into()), Tok::Sym(")")]),
            (
                "NaN𝔽 1ℤ 0x10FFFF 0.5 +∞",
                vec![
                    Tok::Number("NaN".into()),
                    Tok::BigInt("1".into()),
                    Tok::Math("0x10FFFF".into()),
                    Tok::Math("0.5".into()),
                    Tok::Math("+∞".into()),
                ],
            ),
            (
                "~normal~ %Array.prototype% [[Value]] |Identifier|",
                vec![
                    Tok::Enum("normal".into()),
                    Tok::Intrinsic("Array.prototype".into()),
                    Tok::Field("Value".into()),
                    Tok::Nonterminal("Identifier".into()),
                ],
            ),
            (
                r#""a\"b" `typeof` <0x0020 SPACE> <U+0020 SPACE>"#,
                vec![
                    Tok::Str(r#"a\"b"#.into()),
                    Tok::Text("typeof".into()),
                    Tok::CodeUnit("0x0020".into(), "SPACE".into()),
                    Tok::CodePoint("U+0020".into(), "SPACE".into()),
                ],
            ),
            (
                "x[0].(a) < b",
                vec![
                    n("x"),
                    Tok::Sym("["),
                    Tok::Math("0".into()),
                    Tok::Sym("]"),
                    Tok::Sym(".("),
                    n("a"),
                    Tok::Sym(")"),
                    Tok::Sym("<"),
                    n("b"),
                ],
            ),
            (
                "x derives ⟨A : `(` B⟩ $e",
                vec![n("x"), n("derives"), Tok::Alternative("A : `(` B".into()), Tok::Meta("e".into())],
            ),
            // In a phrasebook: a place, and the alias whose name is in a place.
            ("$e_x _$x_", vec![Tok::Meta("e_x".into()), Tok::MetaAlias("x".into())]),
        ];
        for (text, expected) in cases {
            assert_eq!(tokens(text).unwrap(), expected, "{text}");
        }
    }

    /// spec 010 FR1: what is not a token is refused, not skipped.
    #[test]
    fn unknown_characters_are_refused() {
        assert!(tokens("a @ b").is_err());
        assert!(tokens("\"open").is_err());
    }
}
