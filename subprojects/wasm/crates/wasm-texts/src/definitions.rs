//! Sources in SpecTec: each definition, rule and grammar by its first words, as the source has them. What becomes of them is `wasm-gen`'s to say.

use crate::{Is, Paragraph, Section};

const WORDS: [&str; 7] = ["syntax", "def", "relation", "rule", "rulegroup", "grammar", "var"];

/// The definitions of a source: `relation Expr_ok`, `rule Step/block`. Those of one name in a row are one.
pub fn sections(text: &str) -> Vec<Section> {
    let mut found: Vec<Section> = Vec::new();
    for line in without_comments(text).lines() {
        let word = line.split_once(' ').filter(|(word, _)| WORDS.contains(word));
        if let Some((word, rest)) = word {
            let name = rest.trim_start().split(|c: char| c.is_whitespace() || c == '(' || c == ':').next();
            let name = format!("{word} {}", name.unwrap_or_default());
            if found.last().is_none_or(|last| last.name != name) {
                found.push(Section { name, paragraphs: vec![Paragraph::new(Is::Source, "")] });
            }
        }
        // Nothing but comments stands before the first one.
        if let Some(own) = found.last_mut().and_then(|last| last.paragraphs.last_mut()) {
            *own = Paragraph::new(own.is, &format!("{} {line}", own.words));
        }
    }
    found
}

/// The source without `;; …` and `(; … ;)`. A text in quotation marks has none.
fn without_comments(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        let taken = if rest.starts_with(";;") {
            rest.find('\n').unwrap_or(rest.len())
        } else if rest.starts_with("(;") {
            rest.find(";)").map_or(rest.len(), |end| end + 2)
        } else {
            let end = match c {
                '"' => rest[1..].find('"').map_or(rest.len(), |end| end + 2),
                _ => c.len_utf8(),
            };
            out += &rest[..end];
            end
        };
        rest = &rest[taken..];
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR4, spec 004 FR25: a source is cut where its definitions begin, and a comment is none of their words.
    #[test]
    fn definitions_are_found() {
        let text = ";; Types\n\nsyntax t hint(show \";;\") =\n  | A  ;; one\n  | B\n\n(; old\nsyntax u ;)\ndef $f(t) : nat\ndef $f(A) = 1\nrule Ok/a:\n  x\n";
        let shown: Vec<String> =
            sections(text).iter().map(|own| format!("{} | {}", own.name, own.paragraphs[0].words)).collect();
        assert_eq!(
            shown,
            [
                "syntax t | syntax t hint(show \";;\") = | A | B",
                "def $f | def $f(t) : nat def $f(A) = 1",
                "rule Ok/a | rule Ok/a: x"
            ]
        );
    }
}
