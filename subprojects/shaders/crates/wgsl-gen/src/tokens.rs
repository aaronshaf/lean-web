//! The words of a cell of a table, one after the other.

use crate::page;

/// A word, a number or a sign.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub text: String,
    /// Whether it is the first one of a line.
    pub starts_line: bool,
    /// Whether nothing is between it and the one before it.
    pub is_glued: bool,
    /// The number of the piece of code that it is in, from 1, and 0 outside of code.
    pub code: usize,
}

/// The tokens of a text, whose pieces of code are between `page::CODE`'s two characters.
pub fn tokens(text: &str) -> Vec<Token> {
    let mut out: Vec<Token> = Vec::new();
    let (mut starts_line, mut is_glued, mut code, mut pieces) = (true, false, 0, 0);
    let mut rest = text;
    while let Some(first) = rest.chars().next() {
        rest = &rest[first.len_utf8()..];
        match first {
            '\n' => (starts_line, is_glued) = (true, false),
            c if c.is_whitespace() => is_glued = false,
            c if c == page::CODE[0] => {
                pieces += 1;
                code = pieces;
            }
            c if c == page::CODE[1] => code = 0,
            c => {
                let length = length_of_token(c, rest);
                let word = format!("{c}{}", &rest[..length]);
                rest = &rest[length..];
                for text in parts(&word) {
                    out.push(Token { text, starts_line, is_glued, code });
                    (starts_line, is_glued) = (false, true);
                }
            }
        }
    }
    out
}

/// How much of `rest` belongs to the token that starts with `first`.
fn length_of_token(first: char, rest: &str) -> usize {
    for (one, more) in [('.', ".."), ('_', "{"), ('^', "{")] {
        if first == one && rest.starts_with(more) {
            return more.len();
        }
    }
    if !(first.is_ascii_alphanumeric() || first == '_') {
        return 0;
    }
    let is_digit = |c: Option<char>| c.is_some_and(|c| c.is_ascii_digit());
    let is_number = first.is_ascii_digit();
    let mut length = 0;
    for (at, c) in rest.char_indices() {
        let next = &rest[at + c.len_utf8()..];
        // `x_{i}` is a name with something below it, and `0.5` one number.
        let goes_on = c == '_' && !next.starts_with('{') || c.is_ascii_alphanumeric();
        if !(goes_on || is_number && c == '.' && is_digit(next.chars().next())) {
            break;
        }
        length = at + c.len_utf8();
    }
    length
}

/// `vecN` and `mat4xR` have numbers in them, or what stands for numbers. Any other word is one.
fn parts(word: &str) -> Vec<String> {
    let is_size = |text: &str| matches!(text.as_bytes(), [b'2'..=b'4' | b'A'..=b'Z']);
    if let Some(size) = word.strip_prefix("vec").filter(|size| is_size(size)) {
        return vec!["vec".to_string(), size.to_string()];
    }
    let sizes = word.strip_prefix("mat").and_then(|sizes| sizes.split_once('x'));
    match sizes.filter(|(columns, rows)| is_size(columns) && is_size(rows)) {
        Some((columns, rows)) => ["mat", columns, "x", rows].map(str::to_string).to_vec(),
        None => vec![word.to_string()],
    }
}

/// Tokens as a text.
pub fn shown(tokens: &[Token]) -> String {
    let mut out = String::new();
    for token in tokens {
        if !token.is_glued && !out.is_empty() {
            out.push(' ');
        }
        out.push_str(&token.text);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR3: words, numbers and signs are told apart, and each knows its line and its code.
    #[test]
    fn a_text_has_its_tokens() {
        let [open, close] = page::CODE;
        let text = format!("e1: vecN<T>\nK_{{in}} is {open}x y{close}, 0.5... 2. mat3xR vector");
        let all = tokens(&text);
        let words: Vec<&str> = all.iter().map(|token| token.text.as_str()).collect();
        let expected = [
            "e1", ":", "vec", "N", "<", "T", ">", "K", "_{", "in", "}", "is", "x", "y", ",", "0.5", "...",
            "2", ".", "mat", "3", "x", "R", "vector",
        ];
        assert_eq!(words, expected);
        let lines: Vec<usize> = (0..all.len()).filter(|i| all[*i].starts_line).collect();
        let code: Vec<usize> = (0..all.len()).filter(|i| all[*i].code > 0).collect();
        assert_eq!((lines, code), (vec![0, 7], vec![12, 13]));
        assert_eq!(shown(&all[..7]), "e1: vecN<T>");
        assert_eq!(shown(&all[11..]), "is x y, 0.5... 2. mat3xR vector");
    }
}
