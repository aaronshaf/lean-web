//! The phrasebook: what the words of the tables mean.
//!
//! `spec-data/wgsl/<version>/phrasebook.txt` has the words, and beside them their meaning in Lean, by kinds:
//!
//! ```text
//! [premise]
//! .oneOf {x} {t}
//!   {x:name} is {t:type,}
//!   {x:name} is one of {t:type,}
//! ```
//!
//! `{x:kind}` is a hole for a phrase of another kind, or for one of the words in `KINDS`; `{x:kind,}` for several with commas or “or”
//! between them, `{x:kind&}` with “and”, and `{x:kind*}` for any number, one after the other. `{{` and `}}` are braces of the text, and `{nothing}` stands for no
//! words at all.
//!
//! A cell of a table is a phrase, or several that each start a line or stand behind a full stop. It has to be read whole and in one way,
//! and what was read is printed again from what fills the holes.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use anyhow::{Context as _, Result, bail, ensure};

use crate::book;
use crate::tokens::{Token, shown, tokens};

/// The kinds that the phrasebook does not define.
const KINDS: &[&str] = &["name", "number", "decimal", "sign", "code", "word", "text"];

/// A part of the words of a phrase.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Part {
    /// This word or sign.
    Word(String),
    Hole {
        name: String,
        kind: String,
        many: Many,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Many {
    One,
    /// Several with commas or “or” between them.
    Listed,
    /// Several with commas or “and”.
    Joined,
    /// Any number, one after the other.
    Followed,
}

#[derive(Clone, Debug)]
struct Phrase {
    /// The meaning, with the names of the holes between braces.
    meaning: String,
    parts: Vec<Part>,
    /// The line of the phrasebook that has the words.
    line: usize,
}

/// The phrases of the tables by their kinds: `premise`, `conclusion`.
#[derive(Clone, Debug, Default)]
pub struct Phrases {
    kinds: BTreeMap<String, Vec<Phrase>>,
    /// The names of each enumeration.
    names: BTreeMap<String, Vec<String>>,
}

/// Something that was read.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Read {
    /// What it means, in Lean.
    pub lean: String,
    /// The words that this meaning has.
    pub words: String,
    /// The lines of the phrasebook that say so.
    pub lines: BTreeSet<usize>,
}

/// What can be read at a place, each with the place after it.
type Ways = Vec<(Read, usize)>;

/// A text that is being read, with what was read of it before.
struct Reader<'a> {
    phrases: &'a Phrases,
    tokens: &'a [Token],
    known: HashMap<(&'a str, usize), Ways>,
}

impl Phrases {
    /// Take the kinds of phrases of a phrasebook. `names` are kinds too: what the enumerations have.
    pub fn new(parts: &[book::Part], names: BTreeMap<String, Vec<String>>) -> Result<Phrases> {
        let mut out = Phrases { kinds: BTreeMap::new(), names };
        for part in parts {
            let is_free = !KINDS.contains(&part.name.as_str()) && !out.names.contains_key(&part.name);
            ensure!(is_free, "`[{}]` is something else already", part.name);
            let mut phrases = Vec::new();
            for entry in &part.entries {
                for (line, words) in &entry.words {
                    let phrase = Phrase::read(words, entry.meaning.clone(), *line);
                    phrases.push(phrase.with_context(|| format!("line {line} of the phrasebook"))?);
                }
            }
            out.kinds.insert(part.name.clone(), phrases);
        }
        for phrase in out.kinds.values().flatten() {
            for part in &phrase.parts {
                if let Part::Hole { kind, .. } = part {
                    ensure!(out.has(kind), "line {} of the phrasebook: no kind is `{kind}`", phrase.line);
                }
            }
        }
        Ok(out)
    }

    /// Whether something is a kind.
    pub fn has(&self, kind: &str) -> bool {
        KINDS.contains(&kind) || self.kinds.contains_key(kind) || self.names.contains_key(kind)
    }

    /// Every line with words: whoever reads the page says at the end which of them it has not.
    pub fn lines(&self) -> impl Iterator<Item = usize> {
        self.kinds.values().flatten().map(|phrase| phrase.line)
    }

    /// A text that is one phrase as a whole.
    pub fn one(&self, kind: &str, text: &str) -> Result<Read> {
        let tokens = tokens(text);
        let mut reader = Reader { phrases: self, tokens: &tokens, known: HashMap::new() };
        let mut ways: Vec<Read> =
            reader.ways(kind, 0)?.into_iter().filter(|(_, end)| *end == tokens.len()).map(|w| w.0).collect();
        only(&mut ways, kind, &tokens)
    }

    /// The phrases of a text. Each starts a line or stands behind a full stop, a comma or a semicolon, which belong to the one before.
    pub fn all(&self, kind: &str, text: &str) -> Result<Vec<Read>> {
        let tokens = tokens(text);
        let mut reader = Reader { phrases: self, tokens: &tokens, known: HashMap::new() };
        let sign = |at: usize| tokens.get(at).filter(|token| [".", ",", ";"].contains(&token.text.as_str()));
        let is_start = |at: usize| {
            tokens.get(at).is_none_or(|token| token.starts_line) || at > 0 && sign(at - 1).is_some()
        };
        // For each place, the ways to read what is from there on. Two are enough to know that it is not clear.
        let mut ways: Vec<Vec<Vec<Read>>> = vec![vec![]; tokens.len() + 1];
        ways[tokens.len()] = vec![vec![]];
        for at in (0..tokens.len()).rev() {
            if !is_start(at) {
                continue;
            }
            let mut own: BTreeSet<Vec<Read>> = BTreeSet::new();
            for (read, end) in reader.ways(kind, at)? {
                let mut add = |read: &Read, end: usize| {
                    own.extend(ways[end].iter().map(|rest| [std::slice::from_ref(read), rest].concat()));
                };
                if is_start(end) {
                    add(&read, end);
                }
                if let Some(sign) = sign(end) {
                    let words = format!("{}{}", read.words, sign.text);
                    add(&Read { words, ..read }, end + 1);
                }
            }
            ways[at] = own.into_iter().take(2).collect();
        }
        only(&mut ways.swap_remove(0), kind, &tokens)
    }
}

/// The only way to read some tokens.
fn only<T: Clone + std::fmt::Debug>(ways: &mut Vec<T>, kind: &str, tokens: &[Token]) -> Result<T> {
    match ways.as_slice() {
        [one] => Ok(one.clone()),
        [] => bail!("no phrase of `[{kind}]` has these words: {}", shown(tokens)),
        [one, other, ..] => bail!("`{}` is read as {one:?} and as {other:?}", shown(tokens)),
    }
}

impl Phrase {
    /// Take the words of a phrase apart.
    fn read(words: &str, meaning: String, line: usize) -> Result<Phrase> {
        let mut parts = Vec::new();
        let mut plain = String::new();
        let mut rest = words;
        while let Some(c) = rest.chars().next() {
            rest = &rest[c.len_utf8()..];
            if (c == '{' || c == '}') && rest.starts_with(c) {
                rest = &rest[1..];
                plain.push(c);
                continue;
            }
            ensure!(c != '}', "`}}` closes nothing");
            if c != '{' {
                plain.push(c);
                continue;
            }
            parts.extend(tokens(&plain).into_iter().map(|token| Part::Word(token.text)));
            plain.clear();
            let (inside, after) = rest.split_once('}').context("a hole has no end")?;
            rest = after;
            if inside == "nothing" {
                continue;
            }
            let (name, kind) = inside.split_once(':').context("a hole has a kind")?;
            let ends = [(',', Many::Listed), ('&', Many::Joined), ('*', Many::Followed)];
            let end = ends.into_iter().find_map(|(end, many)| Some((kind.strip_suffix(end)?, many)));
            let (kind, many) = end.unwrap_or((kind, Many::One));
            ensure!(meaning.contains(&format!("{{{name}}}")), "the meaning has no {{{name}}}");
            parts.push(Part::Hole { name: name.to_string(), kind: kind.to_string(), many });
        }
        parts.extend(tokens(&plain).into_iter().map(|token| Part::Word(token.text)));
        ensure!(!parts.is_empty() || words == "{nothing}", "a phrase without words");
        // With a space inside, a brace is Lean's.
        let mut left = meaning.replace("{ ", "").replace(" }", "");
        for part in &parts {
            if let Part::Hole { name, .. } = part {
                left = left.replace(&format!("{{{name}}}"), "");
            }
        }
        ensure!(!left.contains(['{', '}']), "nothing fills a hole of `{meaning}`");
        Ok(Phrase { meaning, parts, line })
    }
}

impl<'a> Reader<'a> {
    /// The ways in which something of a kind stands at a place.
    fn ways(&mut self, kind: &str, at: usize) -> Result<Ways> {
        if KINDS.contains(&kind) {
            return Ok(self.given(kind, at));
        }
        if let Some(names) = self.phrases.names.get(kind) {
            let known = |token: &&Token| names.contains(&token.text);
            let own = self.tokens.get(at).filter(known).map(|token| {
                let lean = format!(".{}", token.text);
                (Read { lean, words: token.text.clone(), lines: BTreeSet::new() }, at + 1)
            });
            return Ok(own.into_iter().collect());
        }
        let (kind, phrases) = self
            .phrases
            .kinds
            .get_key_value(kind)
            .with_context(|| format!("the phrasebook has no `[{kind}]`"))?;
        if let Some(known) = self.known.get(&(kind.as_str(), at)) {
            return Ok(known.clone());
        }
        // A kind that starts with itself would go on for ever; this lets it find nothing there.
        self.known.insert((kind, at), vec![]);
        let mut out = Ways::new();
        for phrase in phrases {
            for (holes, end) in self.fill(&phrase.parts, at)? {
                let mut read = Read {
                    lean: phrase.meaning.clone(),
                    words: String::new(),
                    lines: BTreeSet::from([phrase.line]),
                };
                let mut words = Vec::new();
                let mut holes = holes.into_iter();
                for part in &phrase.parts {
                    match part {
                        Part::Word(word) => words.push(word.clone()),
                        Part::Hole { name, .. } => {
                            let own = holes.next().context("something fills each hole")?;
                            read.lean = read.lean.replace(&format!("{{{name}}}"), &enclosed(&own.lean));
                            words.push(own.words);
                            read.lines.extend(own.lines);
                        }
                    }
                }
                read.words = words.join(" ");
                out.push((read, end));
            }
        }
        out.sort_unstable();
        out.dedup();
        self.known.insert((kind, at), out.clone());
        Ok(out)
    }

    /// The ways to fill the holes of some parts from a place on.
    fn fill(&mut self, parts: &[Part], at: usize) -> Result<Vec<(Vec<Read>, usize)>> {
        let Some((first, rest)) = parts.split_first() else { return Ok(vec![(vec![], at)]) };
        let mut out = Vec::new();
        match first {
            Part::Word(word) => {
                if self.tokens.get(at).is_some_and(|token| token.text == *word) {
                    return self.fill(rest, at + 1);
                }
            }
            Part::Hole { kind, many, .. } => {
                let ways = match many {
                    Many::One => self.ways(kind, at)?,
                    Many::Listed => self.listed(kind, "or", at)?,
                    Many::Joined => self.listed(kind, "and", at)?,
                    Many::Followed => self.followed(kind, at)?,
                };
                for (own, end) in ways {
                    for (holes, end) in self.fill(rest, end)? {
                        out.push(([vec![own.clone()], holes].concat(), end));
                    }
                }
            }
        }
        Ok(out)
    }

    /// One, two and so on, with commas or a word between them: `a`, `a or b`, `a, b, or c`.
    fn listed(&mut self, kind: &str, word: &str, at: usize) -> Result<Ways> {
        let mut out = Ways::new();
        // What was read so far, and whether another one can come.
        let mut open: Vec<(Vec<Read>, String, usize, bool)> = Vec::new();
        for (read, end) in self.ways(kind, at)? {
            open.push((vec![read.clone()], read.words, end, true));
        }
        while let Some((all, words, end, goes_on)) = open.pop() {
            out.push((together(&all, words.clone()), end));
            if !goes_on {
                continue;
            }
            for (between, is_last) in [(&[","][..], false), (&[word], true), (&[",", word], true)] {
                let is_there = |(i, word): (usize, &&str)| {
                    self.tokens.get(end + i).is_some_and(|token| token.text == **word)
                };
                if !between.iter().enumerate().all(is_there) {
                    continue;
                }
                for (read, next) in self.ways(kind, end + between.len())? {
                    let words = format!("{words} {} {}", between.join(" "), read.words);
                    open.push(([all.as_slice(), &[read]].concat(), words, next, !is_last));
                }
            }
        }
        Ok(out)
    }

    /// None, one, two and so on, one after the other.
    fn followed(&mut self, kind: &str, at: usize) -> Result<Ways> {
        let mut out = Ways::new();
        let mut open = vec![(Vec::<Read>::new(), at)];
        while let Some((all, end)) = open.pop() {
            let words = all.iter().map(|read| read.words.as_str()).collect::<Vec<_>>().join(" ");
            out.push((together(&all, words), end));
            for (read, next) in self.ways(kind, end)? {
                if next > end {
                    open.push(([all.as_slice(), &[read]].concat(), next));
                }
            }
        }
        Ok(out)
    }

    /// The kinds that need no phrase.
    fn given(&self, kind: &str, at: usize) -> Ways {
        let rest = self.tokens.get(at..).unwrap_or_default();
        let Some(first) = rest.first() else { return vec![] };
        let read = |lean: String, length: usize| {
            vec![(Read { lean, words: shown(&rest[..length]), lines: BTreeSet::new() }, at + length)]
        };
        match kind {
            "name" => match name(rest) {
                Some((name, length)) => read(format!("{name:?}"), length),
                None => vec![],
            },
            "number" => match first.text.parse::<u64>() {
                Ok(_) => read(first.text.clone(), 1),
                Err(_) => vec![],
            },
            "decimal" => {
                let is_decimal =
                    first.text.starts_with(|c: char| c.is_ascii_digit()) && first.text.parse::<f64>().is_ok();
                if is_decimal { read(decimal(&first.text), 1) } else { vec![] }
            }
            "sign" => {
                let is_sign = |token: &&Token| token.text.len() == 1 && "!~*&-+/%|^=<>".contains(&token.text);
                let signs = rest.iter().take_while(is_sign);
                let length = 1 + signs.skip(1).take_while(|token| token.is_glued).count();
                if is_sign(&first) { read(format!("{:?}", shown(&rest[..length])), length) } else { vec![] }
            }
            "word" => read(format!("{:?}", first.text), 1),
            "text" => read(format!("{:?}", shown(rest)), rest.len()),
            _ => {
                let length =
                    rest.iter().take_while(|token| first.code > 0 && token.code == first.code).count();
                let starts = at == 0 || self.tokens[at - 1].code != first.code;
                if length > 0 && starts {
                    read(format!("{:?}", shown(&rest[..length])), length)
                } else {
                    vec![]
                }
            }
        }
    }
}

/// `2.5` as a fraction.
fn decimal(text: &str) -> String {
    let (whole, part) = text.split_once('.').unwrap_or((text, ""));
    let part = part.trim_end_matches('0');
    let digits = format!("{whole}{part}");
    let digits = digits.trim_start_matches('0');
    let digits = if digits.is_empty() { "0" } else { digits };
    if part.is_empty() { digits.to_string() } else { format!("{digits} / 1{}", "0".repeat(part.len())) }
}

/// The name at the start of some tokens, with what stands below it: `K_{in}` is `K_in`.
fn name(tokens: &[Token]) -> Option<(String, usize)> {
    let first = &tokens.first()?.text;
    // `vec2` and `mat2x2` are names too, whatever numbers are in them.
    let parts = match first.as_str() {
        "vec" => 2,
        "mat" => 4,
        _ => 1,
    };
    if parts > 1 && tokens.len() >= parts && tokens[1..parts].iter().all(|token| token.is_glued) {
        return Some((shown(&tokens[..parts]), parts));
    }
    if !first.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') || first == "_{" {
        return None;
    }
    if tokens.get(1).is_none_or(|next| next.text != "_{") {
        return Some((first.clone(), 1));
    }
    let end = 2 + tokens[2..].iter().position(|token| token.text == "}")?;
    let below: String = tokens[2..end].iter().map(|token| token.text.as_str()).collect();
    Some((format!("{first}_{below}"), end + 1))
}

/// Several as a list of Lean.
fn together(all: &[Read], words: String) -> Read {
    let lean = all.iter().map(|read| read.lean.as_str()).collect::<Vec<_>>().join(", ");
    let lines = all.iter().flat_map(|read| read.lines.iter().copied()).collect();
    Read { lean: format!("[{lean}]"), words, lines }
}

/// A term as an argument: with parentheses, unless it is one word or has its own.
pub fn enclosed(lean: &str) -> String {
    let mut depth = 0;
    let mut is_text = false;
    let mut last = ' ';
    for c in lean.chars() {
        match c {
            '"' if last != '\\' => is_text = !is_text,
            '(' | '[' | '⟨' | '{' if !is_text => depth += 1,
            ')' | ']' | '⟩' | '}' if !is_text => depth -= 1,
            ' ' if !is_text && depth == 0 => return format!("({lean})"),
            _ => {}
        }
        last = c;
    }
    lean.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn phrases(text: &str) -> Result<Phrases> {
        Phrases::new(&book::read(text)?, BTreeMap::from([("Mode".to_string(), vec!["read".to_string()])]))
    }

    const BOOK: &str = r#"# A comment
[type]
.i32
  i32
.vec {n} {t}
  vec{n:size}<{t:type}>
.param {x}
  {x:upper}
.ref {t}
  ref<{t:type}>

[size]
.number {n}
  {n:number}
.param {x}
  {x:upper}

[upper]
"T"
  T
"N"
  N

[premise]
.oneOf {x} {t}
  {x:name} is {t:type,}
  {x:name} is one of {t:type,}
.typed {x} {t}
  {x:name}: {t:type}
.isBig {x}
  {x:name} is a big {{one}}

[pair]
({a}, {b})
  {a:name} {b:sign*}
none
  {nothing}
(m, {m})
  + {m:Mode}
(w, {a})
  = {a:word*}
(t, {t})
  : {t:text}
"#;

    /// spec 067 FR3: a cell is read as phrases, one after the other, and each is printed from its meaning.
    #[test]
    fn a_cell_is_read_as_phrases() {
        let book = phrases(BOOK).unwrap();
        let text = "e: T,\nT is one of i32, vec3<T>, or vecN<ref<i32>>\nK is a big {one}. T is i32 or T";
        let all = book.all("premise", text).unwrap();
        let lean: Vec<&str> = all.iter().map(|read| read.lean.as_str()).collect();
        assert_eq!(
            lean,
            [
                r#".typed "e" (.param "T")"#,
                r#".oneOf "T" [.i32, .vec (.number 3) (.param "T"), .vec (.param "N") (.ref .i32)]"#,
                r#".isBig "K""#,
                r#".oneOf "T" [.i32, .param "T"]"#,
            ]
        );
        assert_eq!(all[2].words, "K is a big { one }.");
        assert_eq!(all[0].lines, BTreeSet::from([8, 20, 29]));
        assert_eq!(book.one("pair", "x + =").unwrap().lean, r#"("x", ["+", "="])"#);
        assert_eq!(book.one("pair", "x +=").unwrap().lean, r#"("x", ["+="])"#);
        assert_eq!(book.one("pair", "").unwrap().lean, "none");
        assert_eq!(book.one("pair", "+ read").unwrap().lean, "(m, .read)");
        assert_eq!(book.one("pair", "= 1.5f +").unwrap().lean, r#"(w, ["1.5f", "+"])"#);
        assert_eq!(book.one("pair", ": a (b c)").unwrap().lean, r#"(t, "a (b c)")"#);
        assert_eq!(book.lines().count(), 17);
    }

    /// spec 067 FR3: what no phrase has, what two have, and what stops in the middle is an error.
    #[test]
    fn a_cell_has_one_reading() {
        let book = phrases(BOOK).unwrap();
        for text in ["e has T", "e: T and more", "e: T x: T", "e: u32", "e: ref<"] {
            assert!(book.all("premise", text).unwrap_err().to_string().contains("no phrase"), "{text}");
        }
        assert!(book.one("premise", "e: T, e: T").is_err());
        assert!(book.all("nothing", "x").is_err());
        let twice =
            phrases(&BOOK.replace("[pair]", ".other {x}\n  {x:name} is a big {{one}}\n[pair]")).unwrap();
        let error = twice.all("premise", "K is a big {one}").unwrap_err().to_string();
        assert!(error.contains("isBig") && error.contains("other"), "{error}");
    }

    /// spec 067 FR3: a phrasebook that says nothing of a hole, or has words without a meaning, is refused.
    #[test]
    fn a_wrong_phrasebook_is_refused() {
        for book in [
            "[a]\n  x\n",
            "x\n  x\n",
            "[a]\n.x\n  {y:name}\n",
            "[a]\n.x {y}\n  {y:other}\n",
            "[a]\n.x {y}\n  y\n",
            "[a]\n[a]\n",
            "[name]\n",
            "[a]\n.x\n  x }\n",
        ] {
            assert!(phrases(book).is_err(), "{book}");
        }
    }

    /// spec 067 FR3: numbers with a point are fractions, and a term with several words gets parentheses.
    #[test]
    fn numbers_and_terms_are_lean() {
        assert_eq!(["2.5", "0.50", "3", "0.0", "10"].map(decimal), ["25 / 10", "5 / 10", "3", "0", "10"]);
        assert_eq!(
            [".a", ".a .b", "(.a .b)", "[.a .b]", r#""a b""#].map(enclosed),
            [".a", "(.a .b)", "(.a .b)", "[.a .b]", r#""a b""#]
        );
    }
}
