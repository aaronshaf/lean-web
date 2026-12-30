//! The tokens of C++, and of JavaScript where the two are the same.

use std::rc::Rc;

/// Where a token is: a file of `Files`, and its line from 1.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Place {
    pub file: u32,
    pub line: u32,
}

/// What a token is.
#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Ident(Rc<str>),
    /// A number as it is written, with its suffix.
    Number(Rc<str>),
    /// A string literal: its bytes, and how it is written.
    Str(Rc<[u8]>, Rc<str>),
    /// A character literal.
    Char(i64),
    Punct(&'static str),
}

/// The macros that a token came out of, which are not expanded in it again.
pub type Hidden = Option<Rc<Vec<Rc<str>>>>;

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub place: Place,
    /// Whether there is white space before it.
    pub spaced: bool,
    /// Whether it is the first of its line.
    pub first: bool,
    pub hidden: Hidden,
}

impl Token {
    pub fn is(&self, punct: &str) -> bool {
        matches!(&self.tok, Tok::Punct(p) if *p == punct)
    }

    pub fn ident(&self) -> Option<&Rc<str>> {
        match &self.tok {
            Tok::Ident(name) => Some(name),
            _ => None,
        }
    }

    pub fn is_ident(&self, name: &str) -> bool {
        matches!(&self.tok, Tok::Ident(n) if &**n == name)
    }

    /// The token as it is written.
    pub fn text(&self) -> String {
        match &self.tok {
            Tok::Ident(t) | Tok::Number(t) | Tok::Str(_, t) => t.to_string(),
            Tok::Char(c) => format!("'\\x{c:x}'"),
            Tok::Punct(p) => (*p).to_string(),
        }
    }
}

/// The operators and other signs, the longest first.
const PUNCTS: &[&str] = &[
    "...", "<<=", ">>=", "<=>", "->*", "::", "->", "++", "--", "<<", ">>", "<=", ">=", "==", "!=", "&&",
    "||", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "##", ".*", "{", "}", "[", "]", "(", ")", ";", ":",
    "?", ".", "+", "-", "*", "/", "%", "^", "&", "|", "~", "!", "=", "<", ">", ",", "#", "@", "\\", "`",
];

/// Whether a character can stand in a name, at its beginning or later.
fn in_name(c: u8, later: bool) -> bool {
    c.is_ascii_alphabetic() || c == b'_' || c == b'$' || c >= 0x80 || (later && c.is_ascii_digit())
}

/// Reads the bytes of a string literal up to its closing quote.
fn unescape(text: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < text.len() {
        let c = text[i];
        i += 1;
        if c != b'\\' || i >= text.len() {
            out.push(c);
            continue;
        }
        let e = text[i];
        i += 1;
        let digits = |i: &mut usize, radix: u32, most: usize| -> u32 {
            let (mut value, mut n) = (0u32, 0);
            while n < most && *i < text.len() && (text[*i] as char).is_digit(radix) {
                value =
                    value.wrapping_mul(radix).wrapping_add((text[*i] as char).to_digit(radix).unwrap_or(0));
                *i += 1;
                n += 1;
            }
            value
        };
        match e {
            b'n' => out.push(b'\n'),
            b't' => out.push(b'\t'),
            b'r' => out.push(b'\r'),
            b'a' => out.push(7),
            b'b' => out.push(8),
            b'f' => out.push(12),
            b'v' => out.push(11),
            b'e' => out.push(27),
            b'x' => out.push(digits(&mut i, 16, 8) as u8),
            b'0'..=b'7' => {
                i -= 1;
                out.push(digits(&mut i, 8, 3) as u8);
            }
            b'u' | b'U' => {
                let cp = digits(&mut i, 16, if e == b'u' { 4 } else { 8 });
                let mut buf = [0; 4];
                out.extend_from_slice(
                    char::from_u32(cp).unwrap_or('\u{FFFD}').encode_utf8(&mut buf).as_bytes(),
                );
            }
            other => out.push(other),
        }
    }
    out
}

/// The tokens of a file. Comments are white space, and a line that ends in `\` goes on in the next one.
pub fn tokens(source: &str, file: u32) -> Vec<Token> {
    let s = source.as_bytes();
    let mut out: Vec<Token> = Vec::new();
    let (mut i, mut line) = (0usize, 1u32);
    let (mut spaced, mut first) = (false, true);
    while i < s.len() {
        let c = s[i];
        match c {
            b'\n' => {
                (line, first, spaced) = (line + 1, true, true);
                i += 1;
                continue;
            }
            b'\\' if s.get(i + 1) == Some(&b'\n') || s[i + 1..].starts_with(b"\r\n") => {
                i += if s.get(i + 1) == Some(&b'\n') { 2 } else { 3 };
                (line, spaced) = (line + 1, true);
                continue;
            }
            b' ' | b'\t' | b'\r' | 0x0b | 0x0c => {
                spaced = true;
                i += 1;
                continue;
            }
            b'/' if s.get(i + 1) == Some(&b'/') => {
                while i < s.len() && s[i] != b'\n' {
                    if s[i] == b'\\' && s.get(i + 1) == Some(&b'\n') {
                        line += 1;
                        i += 1;
                    }
                    i += 1;
                }
                spaced = true;
                continue;
            }
            b'/' if s.get(i + 1) == Some(&b'*') => {
                i += 2;
                while i < s.len() && !s[i..].starts_with(b"*/") {
                    if s[i] == b'\n' {
                        line += 1;
                    }
                    i += 1;
                }
                i += 2;
                spaced = true;
                continue;
            }
            _ => {}
        }
        let place = Place { file, line };
        let start = i;
        // The prefix of a literal: `u8"…"`, `L'…'`, `R"(…)"`.
        let mut quote = i;
        while quote < s.len() && quote < i + 3 && (s[quote].is_ascii_alphabetic() || s[quote] == b'8') {
            quote += 1;
        }
        let prefix = &source[i..quote];
        let is_prefix = matches!(prefix, "" | "u" | "u8" | "U" | "L" | "R" | "u8R" | "LR" | "uR" | "UR");
        let tok = if is_prefix && s.get(quote) == Some(&b'"') && prefix.ends_with('R') {
            let open = quote + 1 + s[quote + 1..].iter().position(|&b| b == b'(').unwrap_or(0);
            let end = [b")", &s[quote + 1..open], b"\""].concat();
            let length = s[open + 1..].windows(end.len()).position(|w| w == end).unwrap_or(0);
            let body = &s[open + 1..open + 1 + length];
            line += body.iter().filter(|&&b| b == b'\n').count() as u32;
            i = open + 1 + length + end.len();
            Tok::Str(body.into(), source[start..i].into())
        } else if is_prefix && s.get(quote) == Some(&b'"') {
            i = quote + 1;
            while i < s.len() && s[i] != b'"' && s[i] != b'\n' {
                i += if s[i] == b'\\' { 2 } else { 1 };
            }
            let body = unescape(&s[quote + 1..i.min(s.len())]);
            i = (i + 1).min(s.len());
            // `"x"sv` is a `std::string_view`, which is no other than the text here.
            for suffix in ["sv", "s"] {
                if source[i..].starts_with(suffix)
                    && !s.get(i + suffix.len()).is_some_and(|c| in_name(*c, true))
                {
                    i += suffix.len();
                    break;
                }
            }
            Tok::Str(body.into(), source[start..i].into())
        } else if is_prefix && s.get(quote) == Some(&b'\'') {
            i = quote + 1;
            while i < s.len() && s[i] != b'\'' && s[i] != b'\n' {
                i += if s[i] == b'\\' { 2 } else { 1 };
            }
            let body = unescape(&s[quote + 1..i.min(s.len())]);
            i = (i + 1).min(s.len());
            let value = match std::str::from_utf8(&body).ok().and_then(|t| t.chars().next()) {
                Some(c) if body.len() > 1 => i64::from(u32::from(c)),
                _ => body.first().map_or(0, |b| i64::from(*b as i8)),
            };
            Tok::Char(value)
        } else if in_name(c, false) {
            while i < s.len() && in_name(s[i], true) {
                i += 1;
            }
            Tok::Ident(source[start..i].into())
        } else if c.is_ascii_digit() || (c == b'.' && s.get(i + 1).is_some_and(u8::is_ascii_digit)) {
            i += 1;
            while i < s.len() {
                let exponent =
                    matches!(s[i - 1], b'e' | b'E' | b'p' | b'P') && !source[start..i].starts_with("0x");
                let hex_exponent = matches!(s[i - 1], b'p' | b'P');
                let digit_after = s.get(i + 1).is_some_and(u8::is_ascii_alphanumeric);
                if s[i].is_ascii_alphanumeric()
                    || s[i] == b'.'
                    || s[i] == b'_'
                    || (s[i] == b'\'' && digit_after)
                    || (matches!(s[i], b'+' | b'-') && (exponent || hex_exponent))
                {
                    i += 1;
                } else {
                    break;
                }
            }
            Tok::Number(source[start..i].into())
        } else if let Some(p) = PUNCTS.iter().find(|p| s[i..].starts_with(p.as_bytes())) {
            i += p.len();
            Tok::Punct(p)
        } else {
            i += 1;
            continue;
        };
        out.push(Token { tok, place, spaced, first, hidden: None });
        (spaced, first) = (false, false);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 021 FR24: what a literal is, and which line a token is on.
    #[test]
    fn cpp_literals_are_read() {
        let source = "a /* x\n y */ \"b\\n\\x41\" 'c' 0x1'0u \\\n R\"q(d\n\"e)q\" u8\"é\" x>>=1";
        let read = tokens(source, 7);
        let texts: Vec<String> = read.iter().map(Token::text).collect();
        assert_eq!(texts[0], "a");
        assert_eq!(read[1].tok, Tok::Str(b"b\nA"[..].into(), "\"b\\n\\x41\"".into()));
        assert_eq!(read[2].tok, Tok::Char(99));
        assert_eq!(texts[3], "0x1'0u");
        assert_eq!(read[4].place, Place { file: 7, line: 3 });
        assert!(matches!(&read[4].tok, Tok::Str(b, _) if **b == *b"d\n\"e"));
        assert!(matches!(&read[5].tok, Tok::Str(b, _) if **b == *"é".as_bytes()));
        assert_eq!(texts[6..], ["x", ">>=", "1"]);
        assert_eq!(read[6].place.line, 4);
    }
}
