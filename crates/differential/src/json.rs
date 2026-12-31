//! Texts of JSON for the lines about it (`lines.rs`; spec 015 FR9, spec 004 FR6): what the productions of ECMA-404 write, read from the source of that standard, most of it with a character changed, and the
//! texts of simdjson that made its own readers disagree. For each line, all engines and the semantics say which values `JSON.parse` finds and where, or that the text is none.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use notation::grammar::{Alternative, Symbol, productions};
use numbers::Random;

use crate::productions::below;

/// The nonterminal that every text is one of.
const GOAL: &str = "JSONText";
/// White space can stand on both sides of each of the structural tokens (ECMA-404, §4), which no production says.
const STRUCTURAL: [&str; 6] = ["[", "]", "{", "}", ":", ","];
const SPACE: &str = "JSONWhiteSpace";

/// What stands for "any Unicode code point": letters, what looks like white space or a quotation mark elsewhere, the ends of what UTF-16 has, and halves of pairs.
const CHARACTERS: [u32; 27] = [
    0x61, 0x7a, 0x30, 0x20, 0x2f, 0x27, 0x7b, 0x5d, 0x3a, 0x2c, 0x7f, 0x80, 0x85, 0xa0, 0xe9, 0x2028, 0x2029,
    0x3000, 0xd7ff, 0xd800, 0xdbff, 0xdc00, 0xdfff, 0xfeff, 0xffff, 0x1_f600, 0x10_ffff,
];
/// What a text gets somewhere when it is changed: a character of the grammar, one that needs an escape, or one of the others.
const CHANGES: &str =
    "[]{}:,\"\\/-+.eE0129truefalsnlb \t\n\r\u{0}\u{b}\u{c}\u{1f}'`;xXNIa\u{a0}\u{2028}\u{feff}\u{85}";

pub struct Texts {
    productions: BTreeMap<String, Vec<Alternative>>,
    /// How deep the shallowest text of each nonterminal goes.
    least: BTreeMap<String, usize>,
    /// Texts of others that are looked at first.
    kept: Vec<Vec<u16>>,
}

impl Texts {
    /// The grammar of the source of ECMA-404, and the files of a directory.
    pub fn load(source: &Path, kept: &Path) -> Result<Texts> {
        let text =
            std::fs::read_to_string(source).with_context(|| format!("reading {}", source.display()))?;
        let mut texts = Texts::of(&text)?;
        let entries = std::fs::read_dir(kept).with_context(|| format!("reading {}", kept.display()))?;
        let mut paths: Vec<_> = entries.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?;
        paths.sort();
        for path in paths {
            let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            // What is not UTF-8 is no text of JavaScript, which has code units: the suite `json` has those files.
            texts.kept.extend(String::from_utf8(bytes).ok().map(|text| text.encode_utf16().collect()));
        }
        Ok(texts)
    }

    fn of(source: &str) -> Result<Texts> {
        let mut all = BTreeMap::new();
        for part in source.split("<emu-grammar type=\"definition\">").skip(1) {
            let (block, _) = part.split_once("</emu-grammar>").context("a grammar has no end")?;
            let block = block.replace("&lt;", "<").replace("&gt;", ">");
            let lines: Vec<&str> =
                block.lines().map(|line| line.strip_prefix("    ").unwrap_or("")).collect();
            for production in productions(&lines)? {
                let is_new = all.insert(production.name.clone(), production.each()).is_none();
                ensure!(is_new, "`{}` has two productions", production.name);
            }
        }
        ensure!(all.contains_key(GOAL), "ECMA-404 has no {GOAL}");
        let mut texts = Texts { productions: all, least: BTreeMap::new(), kept: Vec::new() };
        // Until nothing gets shallower.
        loop {
            let before = texts.least.clone();
            for (name, alternatives) in &texts.productions {
                let least = alternatives.iter().filter_map(|a| texts.depth(a)).min();
                if let Some(least) = least {
                    texts.least.insert(name.clone(), least + 1);
                }
            }
            if texts.least == before {
                break;
            }
        }
        let endless = texts.productions.keys().find(|name| !texts.least.contains_key(*name));
        ensure!(endless.is_none(), "{endless:?} has no text");
        Ok(texts)
    }

    /// How deep an alternative goes at least; nothing while that is not known of one of its symbols.
    fn depth(&self, alternative: &Alternative) -> Option<usize> {
        let of = |symbol: &Symbol| match symbol {
            Symbol::Optional(_) => Some(0),
            symbol => symbol.nonterminal().map_or(Some(0), |name| self.least.get(name).copied()),
        };
        alternative.symbols.iter().map(of).try_fold(0, |most, depth| Some(most.max(depth?)))
    }

    /// The text of a seed, in code units.
    pub fn text(&self, random: &mut Random) -> Result<Vec<u16>> {
        let mut out = Vec::new();
        let depth = 6 + below(random, 40);
        self.write(GOAL, depth, random, &mut out)?;
        // Half of the texts stay as they are.
        for _ in 0..[0, 0, 1, 1, 2, 3][below(random, 6)] {
            change(&mut out, random);
        }
        Ok(out)
    }

    /// One of the texts of others, by its number.
    pub fn kept(&self, at: usize) -> Option<&[u16]> {
        self.kept.get(at).map(Vec::as_slice)
    }

    fn write(&self, name: &str, depth: usize, random: &mut Random, out: &mut Vec<u16>) -> Result<()> {
        let all = self.productions.get(name).with_context(|| format!("no production of `{name}`"))?;
        let left = depth.saturating_sub(1);
        let can = |a: &&Alternative| self.depth(a).is_some_and(|least| least <= left);
        let mut ways: Vec<&Alternative> = all.iter().filter(can).collect();
        if ways.is_empty() {
            let least = all.iter().filter_map(|a| self.depth(a)).min();
            ways = all.iter().filter(|a| self.depth(a) == least).collect();
        }
        let chosen = ways[below(random, ways.len())];
        for (at, symbol) in chosen.symbols.iter().enumerate() {
            if at > 0
                && (is_structural(symbol) || is_structural(&chosen.symbols[at - 1]))
                && below(random, 8) == 0
            {
                self.write(SPACE, 3, random, out)?;
            }
            self.symbol(symbol, left, random, out)?;
        }
        Ok(())
    }

    fn symbol(&self, symbol: &Symbol, depth: usize, random: &mut Random, out: &mut Vec<u16>) -> Result<()> {
        match symbol {
            Symbol::Terminal(text) => out.extend(text.encode_utf16()),
            Symbol::Named(name) => push(point(name)?, out),
            Symbol::Nonterminal(name, _) => self.write(name, depth, random, out)?,
            Symbol::Optional(inner) => {
                let least = inner.nonterminal().and_then(|name| self.least.get(name)).copied().unwrap_or(0);
                if least <= depth && below(random, 2) == 0 {
                    self.symbol(inner, depth, random, out)?;
                }
            }
            Symbol::Prose(_) => push(CHARACTERS[below(random, CHARACTERS.len())], out),
            // Without what is excluded: none of the characters that stand for any is one that must be escaped.
            Symbol::ButNot(inner, ..) => self.symbol(inner, depth, random, out)?,
            other => bail!("nobody can write {other:?}"),
        }
        Ok(())
    }
}

fn is_structural(symbol: &Symbol) -> bool {
    matches!(symbol, Symbol::Terminal(text) if STRUCTURAL.contains(&text.as_str()))
}

/// The code point of `U+0009`.
fn point(name: &str) -> Result<u32> {
    let digits = name.strip_prefix("U+").with_context(|| format!("`{name}` is no code point"))?;
    u32::from_str_radix(digits, 16).with_context(|| format!("`{name}` is no code point"))
}

/// The code units of a code point, which can be half of a pair.
fn push(point: u32, out: &mut Vec<u16>) {
    match char::from_u32(point) {
        Some(c) => out.extend(c.encode_utf16(&mut [0; 2]).iter()),
        None => out.extend(u16::try_from(point)),
    }
}

/// Put a character somewhere, take one away, put another in its place, change two, or write a part twice.
fn change(text: &mut Vec<u16>, random: &mut Random) {
    let one = |random: &mut Random| -> Vec<u16> {
        let all: Vec<char> = CHANGES.chars().collect();
        all[below(random, all.len())].encode_utf16(&mut [0; 2]).to_vec()
    };
    let at = below(random, text.len() + 1);
    let end = (at + 1).min(text.len());
    match below(random, 5) {
        0 => drop(text.splice(at..at, one(random))),
        1 => drop(text.drain(at..end)),
        2 => drop(text.splice(at..end, one(random))),
        3 if at + 1 < text.len() => text.swap(at, at + 1),
        _ => {
            let end = (at + 1 + below(random, 4)).min(text.len());
            let part = text[at..end].to_vec();
            drop(text.splice(end..end, part));
        }
    }
}

/// The line about a text: `tree('…')`, with each code unit outside of ASCII, and each one that a string of JavaScript cannot have, as its escape.
pub fn line(text: &[u16]) -> String {
    let mut out = String::from("tree('");
    for unit in text {
        match u8::try_from(*unit) {
            Ok(byte @ (b'\'' | b'\\')) => out.extend(['\\', char::from(byte)]),
            Ok(byte @ 0x20..0x7f) => out.push(char::from(byte)),
            _ => out += &format!("\\u{unit:04x}"),
        }
    }
    out + "')"
}

#[cfg(test)]
mod tests {
    use super::*;

    const GRAMMAR: &str = "<emu-grammar type=\"definition\">\n    JSONText :\n      JSONWhiteSpace? JSONValue JSONWhiteSpace?\n\n    JSONWhiteSpace :\n      JSONWhiteSpaceChar JSONWhiteSpace?\n\n    \
        JSONWhiteSpaceChar :\n      &lt;U+0009>\n      &lt;U+0020>\n\n    JSONValue :\n      `[` JSONValue `]`\n      `\"` JSONCharacter `\"`\n      `true`\n\n    JSONCharacter :\n      JSONSourceCharacter \
        but not one of `\"` or `\\` or U+0000 through U+001F\n\n    JSONSourceCharacter :\n      &gt; any Unicode code point\n  </emu-grammar>";

    /// spec 015 FR9, spec 004 FR6: a seed writes one text, all of the grammar comes up, and half of the texts have been changed.
    #[test]
    fn texts_of_json_depend_on_the_seed_only() {
        let texts = Texts::of(GRAMMAR).unwrap();
        let of = |seed: u64| String::from_utf16_lossy(&texts.text(&mut Random(seed)).unwrap());
        assert_eq!(of(7), of(7));
        let all: Vec<String> = (0..400).map(of).collect();
        for part in ["true", "\"a\"", "[[", "\t", "[ ", " ]", "\u{fffd}"] {
            assert!(all.iter().any(|text| text.contains(part)), "no text has {part:?}");
        }
        let is_whole = |text: &&String| {
            let inside = text.trim_matches(['[', ']', ' ', '\t']);
            inside == "true"
                || inside.starts_with('"') && inside.ends_with('"') && inside.chars().count() == 3
        };
        let whole = all.iter().filter(is_whole).count();
        assert!((150..320).contains(&whole), "{whole} of 400 texts look whole");
    }

    /// spec 004 FR6: a line has the text as a String of JavaScript, code unit by code unit.
    #[test]
    fn lines_have_every_code_unit() {
        let text: Vec<u16> = [0x5b, 0x27, 0x5c, 0x9, 0xd800, 0x2028, 0x5d].to_vec();
        assert_eq!(line(&text), "tree('[\\'\\\\\\u0009\\ud800\\u2028]')");
    }

    /// spec 004 FR6: a grammar that a text of it would never end is refused, and so is one without a goal.
    #[test]
    fn grammars_of_json_have_texts() {
        let endless =
            GRAMMAR.replace("`true`", "`[` JSONValue").replace("`\"` JSONCharacter `\"`", "JSONValue");
        assert!(Texts::of(&endless.replace("`[` JSONValue `]`", "JSONValue `]`")).is_err());
        assert!(Texts::of("").is_err());
    }
}
