//! What the words of a text mean, by a list of meanings (`phrases.txt`). A meaning is a term of Lean, with what it says in our words, and below it
//! stand the wordings that have it. The same wording reads the words of the text and prints them again.
//!
//! ```text
//! [condition]
//! .has $k -- the dictionary has this entry
//!   $k:key is there
//!   @29:3.3.1:4-7 $k:key=4 #1a2b3c4d
//! ```
//!
//! A wording can stand there with its words, where `$k:key` is a place for something of a category. The committed list has none of the words of
//! its text (spec 003 FR14), but the place where they stand: a table, a row of it, a cell, a paragraph there and the words of that, all counted
//! from 1, with a number that is made of the words. `plain` takes them from the text and refuses them when their number is another, and
//! `by_places` makes such a list from one with words.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};

use crate::words::{self, Word};

#[derive(Clone, Debug, PartialEq)]
enum Part {
    Word(String),
    /// A place for something of a category, by the name that the term has for it.
    Hole(String, String),
}

#[derive(Clone, Debug)]
struct Phrase {
    parts: Vec<Part>,
    term: String,
    /// Its line in the list.
    line: usize,
    /// Whether it has read any words.
    is_used: Cell<bool>,
}

/// The phrases by their categories.
pub struct Phrases {
    all: BTreeMap<String, Vec<Phrase>>,
}

/// How words are read: by a phrase, or by what a category of ours is.
#[derive(Clone, Debug, PartialEq)]
pub struct Reading {
    /// The term of Lean.
    pub term: String,
    /// How many words it takes.
    pub length: usize,
    /// The words as the phrases print them.
    pub words: Vec<String>,
    /// Those that a phrase has a place for and its term none: what they say is still to be read.
    pub left: Vec<String>,
}

/// The paragraphs of a text by the places that they have in the list: `29:3.3.1`.
pub type Paragraphs = Vec<(String, Vec<Word>)>;

/// `4` or `4-7`, both counted from 1.
fn span(text: &str) -> Option<(usize, usize)> {
    let (from, to) = text.split_once('-').unwrap_or((text, text));
    let (from, to) = (from.parse().ok()?, to.parse().ok()?);
    (0 < from && from <= to).then_some((from, to))
}

/// Where a wording stands: `@29:3.3.1:4-7 $k:key=4 #1a2b3c4d`.
struct Place<'a> {
    paragraph: &'a str,
    from: usize,
    to: usize,
    /// Each with the words that are in its place, in their order.
    holes: Vec<(&'a str, (usize, usize))>,
    number: u32,
}

/// A line that is a place and nothing else.
fn place(line: &str) -> Result<Place<'_>> {
    let (rest, digits) = line.rsplit_once(" #").context("no number at its end")?;
    let is_number = digits.len() == 8 && digits.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
    ensure!(is_number, "`{digits}` is no number");
    let mut parts = rest.split(' ');
    let first = parts.next().and_then(|first| first.strip_prefix('@')?.rsplit_once(':'));
    let (paragraph, words) = first.context("no place")?;
    let is_paragraph = paragraph.split_once(':').is_some_and(|(table, cell)| {
        let are_numbers = cell.split('.').all(|part| part.parse::<usize>().is_ok());
        !table.is_empty() && are_numbers && matches!(cell.split('.').count(), 2 | 3)
    });
    ensure!(is_paragraph, "`{paragraph}` is no paragraph");
    let (from, to) = span(words).context("no words")?;
    let mut next = from;
    let mut holes = Vec::new();
    for part in parts {
        let hole = part.split_once('=').filter(|(hole, _)| hole.starts_with('$') && hole.contains(':'));
        let (hole, (first, last)) =
            hole.and_then(|(hole, words)| Some((hole, span(words)?))).with_context(|| format!("`{part}`"))?;
        ensure!(next <= first && last <= to, "`{part}` is not in its order");
        holes.push((hole, (first, last)));
        next = last + 1;
    }
    Ok(Place { paragraph, from, to, holes, number: u32::from_str_radix(digits, 16)? })
}

/// The wording that stands at the place of a line.
fn at_its_place(line: &str, paragraphs: &Paragraphs) -> Result<String> {
    let place = place(line)?;
    let found = paragraphs.iter().find(|(own, _)| own == place.paragraph);
    let words = &found.with_context(|| format!("no paragraph {}", place.paragraph))?.1;
    ensure!(place.to <= words.len(), "the paragraph has {} words", words.len());
    let mut out: Vec<String> = Vec::new();
    let mut fixed: Vec<Word> = Vec::new();
    let mut next = place.from;
    let mut add = |out: &mut Vec<String>, words: &[Word]| {
        fixed.extend_from_slice(words);
        out.extend(words.iter().map(|word| word.text.clone()));
    };
    for (hole, (first, last)) in &place.holes {
        add(&mut out, &words[next - 1..first - 1]);
        out.push((*hole).to_string());
        next = last + 1;
    }
    add(&mut out, &words[next - 1..place.to]);
    let number = words::number(&fixed);
    ensure!(number == place.number, "other words stand there: #{number:08x}");
    Ok(out.join(" "))
}

/// The list with the words that stand at its places.
pub fn plain(list: &str, paragraphs: &Paragraphs) -> Result<String> {
    let mut out = String::new();
    for (line, number) in list.lines().zip(1..) {
        match line.strip_prefix("  ").filter(|wording| wording.starts_with('@')) {
            Some(wording) => {
                let words = at_its_place(wording, paragraphs);
                let words = words.with_context(|| format!("phrases.txt, line {number}: `{wording}`"))?;
                out += &format!("  {words}\n");
            }
            None => out += &format!("{line}\n"),
        }
    }
    Ok(out)
}

/// The lines of a list whose wordings have words: all that are not a place and nothing else, or made of holes and signs only.
pub fn with_words(list: &str) -> Vec<usize> {
    let has_words = |wording: &str| {
        let mut words = wording.split_whitespace().filter(|word| !word.starts_with('$'));
        words.any(|word| word.contains(char::is_alphanumeric)) && place(wording).is_err()
    };
    let lines = list.lines().zip(1..);
    lines
        .filter(|(line, _)| line.strip_prefix("  ").is_some_and(has_words))
        .map(|(_, number)| number)
        .collect()
}

/// A list with words as one with the places where they stand first in a text.
pub fn by_places(list: &str, paragraphs: &Paragraphs) -> Result<String> {
    let phrases = Phrases::read(list)?;
    let lines = with_words(list);
    let mut out = String::new();
    for (line, number) in list.lines().zip(1..) {
        if !lines.contains(&number) {
            out += &format!("{line}\n");
            continue;
        }
        let phrase = phrases.all.values().flatten().find(|phrase| phrase.line == number);
        let phrase = phrase.with_context(|| format!("line {number} is no phrase"))?;
        let mut found = paragraphs.iter().flat_map(|(place, words)| {
            let first =
                |from: usize| phrases.ways(phrase, words, from, &RefCell::default()).into_iter().next();
            (0..words.len())
                .find_map(|from| first(from).map(|way| (from, way)))
                .map(|found| (place, words, found))
        });
        let (place, words, (from, way)) =
            found.next().with_context(|| format!("line {number}: `{line}` stands nowhere"))?;
        let span = |(from, to): &(usize, usize)| {
            if from + 1 == *to { to.to_string() } else { format!("{}-{to}", from + 1) }
        };
        let holes = phrase.parts.iter().filter_map(|part| match part {
            Part::Hole(name, of) => Some(format!("${name}:{of}")),
            Part::Word(_) => None,
        });
        let holes: String =
            holes.zip(&way.holes).map(|(hole, own)| format!(" {hole}={}", span(own))).collect();
        let is_fixed = |at: &usize| !way.holes.iter().any(|(from, to)| (from..to).contains(&at));
        let fixed: Vec<Word> = (from..way.at).filter(is_fixed).map(|at| words[at].clone()).collect();
        out += &format!("  @{place}:{}{holes} #{:08x}\n", span(&(from, way.at)), words::number(&fixed));
    }
    Ok(out)
}

impl Phrases {
    /// Read a list whose wordings have their words.
    pub fn read(list: &str) -> Result<Phrases> {
        let mut all: BTreeMap<String, Vec<Phrase>> = BTreeMap::new();
        let mut category = String::new();
        let mut term: Option<String> = None;
        for (line, number) in list.lines().zip(1..) {
            let at = || format!("phrases.txt, line {number}: `{line}`");
            if line.trim().is_empty() || line.starts_with('#') {
                continue;
            }
            if let Some(name) = line.strip_prefix('[').and_then(|rest| rest.strip_suffix(']')) {
                category = name.to_string();
                ensure!(!all.contains_key(name), "{}: there twice", at());
                all.insert(category.clone(), Vec::new());
                term = None;
                continue;
            }
            let Some(wording) = line.strip_prefix("  ") else {
                let (own, says) = line.split_once(" -- ").with_context(at)?;
                ensure!(!says.trim().is_empty(), "{}: it says nothing", at());
                term = Some(own.to_string());
                continue;
            };
            let part = |word: &str| match word.strip_prefix('$') {
                Some(hole) => {
                    let (name, of) = hole.split_once(':').unwrap_or((hole, hole));
                    Part::Hole(name.to_string(), of.to_string())
                }
                None => Part::Word(word.to_string()),
            };
            let phrase = Phrase {
                parts: wording.split_whitespace().map(part).collect(),
                term: term.clone().with_context(|| format!("{} has no meaning", at()))?,
                line: number,
                is_used: Cell::new(false),
            };
            all.get_mut(&category).with_context(|| format!("{} is in no category", at()))?.push(phrase);
        }
        let phrases = Phrases { all };
        for phrase in phrases.all.values().flatten() {
            for part in &phrase.parts {
                if let Part::Hole(_, of) = part {
                    ensure!(phrases.all.contains_key(of) || is_ours(of), "`{of}` is no category");
                }
            }
        }
        Ok(phrases)
    }

    /// The lines of the list that have read nothing so far.
    pub fn unused(&self) -> Vec<usize> {
        self.all.values().flatten().filter(|phrase| !phrase.is_used.get()).map(|phrase| phrase.line).collect()
    }

    /// The one reading of all of these words as something of a category; nothing where there is none, and an error where there are several.
    pub fn whole(&self, category: &str, words: &[Word]) -> Result<Option<Reading>> {
        match self.every(category, words).as_slice() {
            [] => Ok(None),
            [one] => Ok(Some(one.clone())),
            [one, other, ..] => bail!("`{}` or `{}`", one.term, other.term),
        }
    }

    /// Every reading of all of these words as something of a category.
    pub fn every(&self, category: &str, words: &[Word]) -> Vec<Reading> {
        self.beginning(category, words).into_iter().filter(|reading| reading.length == words.len()).collect()
    }

    /// Every reading of the first of these words as something of a category.
    pub fn beginning(&self, category: &str, words: &[Word]) -> Vec<Reading> {
        self.at(category, words, 0, &RefCell::new(BTreeMap::new()))
    }

    /// Every reading of the words from a place on as something of a category.
    fn at(&self, category: &str, words: &[Word], from: usize, memory: &Memory) -> Vec<Reading> {
        if let Some(found) = memory.borrow().get(&(category.to_string(), from)) {
            return found.clone();
        }
        // A phrase that begins with itself finds nothing there the first time.
        memory.borrow_mut().insert((category.to_string(), from), Vec::new());
        let mut found: Vec<Reading> = Vec::new();
        if is_ours(category) {
            found = ours(category, &words[from..]);
        } else {
            // What the list has word for word means what it says there, whatever a phrase with places would make of the words.
            let mut lengths: Vec<usize> = Vec::new();
            let (given, others): (Vec<&Phrase>, Vec<&Phrase>) =
                self.all.get(category).into_iter().flatten().partition(|phrase| phrase.is_given());
            for (phrases, is_given) in [(given, true), (others, false)] {
                for reading in phrases.iter().flat_map(|phrase| self.phrase(phrase, words, from, memory)) {
                    let is_known = !is_given && lengths.contains(&reading.length);
                    if !is_known && !found.contains(&reading) {
                        found.push(reading);
                    }
                }
                lengths = found.iter().map(|reading| reading.length).collect();
            }
        }
        memory.borrow_mut().insert((category.to_string(), from), found.clone());
        found
    }

    fn phrase(&self, phrase: &Phrase, words: &[Word], from: usize, memory: &Memory) -> Vec<Reading> {
        let ways = self.ways(phrase, words, from, memory);
        phrase.is_used.set(phrase.is_used.get() || !ways.is_empty());
        let read = |way: Way| Reading {
            term: phrase.filled(&way.terms),
            length: way.at - from,
            words: way.words,
            left: way.left,
        };
        ways.into_iter().map(read).collect()
    }

    /// The ways to read the words from a place on by a phrase.
    fn ways(&self, phrase: &Phrase, words: &[Word], from: usize, memory: &Memory) -> Vec<Way> {
        let mut ways = vec![Way { at: from, ..Way::default() }];
        for part in &phrase.parts {
            let mut next = Vec::new();
            for way in ways {
                match part {
                    Part::Word(word) => {
                        if words.get(way.at).is_some_and(|own| own.text == *word) {
                            next.push(way.with(None, std::slice::from_ref(word)));
                        }
                    }
                    Part::Hole(name, of) => {
                        let found = self.at(of, words, way.at, memory);
                        let is_said = phrase.term.contains(&format!("${name}")) || name == "_";
                        next.extend(found.iter().map(|reading| {
                            let mut next = way.with(Some((name, &reading.term)), &reading.words);
                            next.left.extend(if is_said {
                                reading.left.clone()
                            } else {
                                reading.words.clone()
                            });
                            next
                        }));
                    }
                }
            }
            ways = next;
        }
        ways
    }
}

/// How far one way to read some words has come: the terms for the places so far, and the words as the phrases print them.
#[derive(Clone, Default)]
struct Way {
    at: usize,
    terms: Vec<(String, String)>,
    /// Where the words of each of them begin and end.
    holes: Vec<(usize, usize)>,
    words: Vec<String>,
    left: Vec<String>,
}

impl Way {
    fn with(&self, term: Option<(&String, &String)>, words: &[String]) -> Way {
        let mut next = self.clone();
        next.at += words.len();
        next.holes.extend(term.map(|_| (self.at, next.at)));
        next.words.extend(words.iter().cloned());
        next.terms.extend(term.map(|(name, term)| (name.clone(), term.clone())));
        next
    }
}

impl Phrase {
    /// Whether all of its words are given.
    fn is_given(&self) -> bool {
        self.parts.iter().all(|part| !matches!(part, Part::Hole(..)))
    }

    /// Its term with those of its places.
    fn filled(&self, terms: &[(String, String)]) -> String {
        // The longer names first, for one can be the beginning of another.
        let mut terms: Vec<_> = terms.iter().collect();
        terms.sort_by_key(|(name, _)| std::cmp::Reverse(name.len()));
        terms.into_iter().fold(self.term.clone(), |term, (name, own)| term.replace(&format!("${name}"), own))
    }
}

type Memory = RefCell<BTreeMap<(String, usize), Vec<Reading>>>;

/// The categories that no phrase defines.
fn is_ours(category: &str) -> bool {
    matches!(
        category,
        "version"
            | "range"
            | "number"
            | "key"
            | "constant"
            | "object"
            | "clause"
            | "remark"
            | "aside"
            | "clause-words"
            | "letters"
            | "lower"
            | "styled"
            | "decimal"
            | "count"
            | "count-element"
            | "one-word"
    )
}

/// The readings of the first words as something of a category of ours.
fn ours(category: &str, words: &[Word]) -> Vec<Reading> {
    let one = |term: String, length: usize| {
        let words = words[..length].iter().map(|word| word.text.clone()).collect();
        vec![Reading { term, length, words, left: vec![] }]
    };
    let Some(first) = words.first() else { return vec![] };
    match category {
        "version" => version(&first.text).map_or(vec![], |term| one(term, 1)),
        "number" if first.text.parse::<i64>().is_ok() => one(first.text.clone(), 1),
        "key"
            if is_name(&first.text)
                && first.text.starts_with(|c: char| c.is_ascii_uppercase() || c.is_ascii_digit()) =>
        {
            one(string(&first.text), 1)
        }
        // `1.0-1.7`
        "range" => match first.text.split_once(['-', '–']).map(|(from, to)| (version(from), version(to))) {
            Some((Some(from), Some(to))) => one(format!("(.versions {from} {to})"), 1),
            _ => vec![],
        },
        // In a sentence only what cannot be a word of it.
        "constant" if is_plain(&first.text) => vec![],
        "constant" | "object" => match object(words) {
            Some((term, length)) => one(term, length),
            None => vec![],
        },
        // A value as the text sets it apart: a name in italics or in bold, a number, a string, or several in brackets.
        "styled" => match object(words) {
            Some((term, _)) if term.starts_with("(.name ") && !first.is_italic && !first.is_bold => vec![],
            Some((term, length)) => one(term, length),
            None => vec![],
        },
        "decimal" => decimal(&first.text).map_or(vec![], |term| one(term, 1)),
        "letters" => one(string(&first.text), 1),
        "lower" if is_plain(&first.text) => one(string(&first.text), 1),
        // `( … )`, with whatever words.
        "remark" if first.text == "(" && !is_condition(words) => {
            let mut depth = 0;
            let end = words.iter().position(|word| {
                depth += match word.text.as_str() {
                    "(" => 1,
                    ")" => -1,
                    _ => 0,
                };
                depth == 0
            });
            end.map_or(vec![], |end| one(String::new(), end + 1))
        }
        // All that is left.
        "aside" if !is_condition(words) => one(String::new(), words.len()),
        // What is before the next comma or the end of the sentence.
        "clause-words" => {
            let mut depth = 0;
            let end = words.iter().position(|word| {
                match word.text.as_str() {
                    "(" => depth += 1,
                    ")" if depth > 0 => depth -= 1,
                    "," | "." | ";" | ")" => return depth == 0,
                    _ => {}
                }
                false
            });
            let end = end.unwrap_or(words.len());
            if is_condition(&words[..end]) { vec![] } else { one(String::new(), end) }
        }
        // `three` or `3`, and `three-element`.
        "count" | "count-element" => {
            const NUMBERS: [&str; 10] =
                ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine"];
            let number = if category == "count" {
                Some(first.text.as_str())
            } else {
                first.text.strip_suffix("-element")
            };
            let number = number.map(str::to_lowercase).unwrap_or_default();
            let number = NUMBERS.iter().position(|own| *own == number).or_else(|| number.parse().ok());
            number.map_or(vec![], |number| one(number.to_string(), 1))
        }
        "one-word"
            if first.text.starts_with(char::is_alphanumeric)
                && !matches!(first.text.as_str(), "of" | "indirect") =>
        {
            one(String::new(), 1)
        }
        // A clause by its number, or a title in quotation marks, or both.
        "clause" => {
            let is_number = first
                .text
                .split('.')
                .all(|part| !part.is_empty() && part.bytes().all(|b| b.is_ascii_alphanumeric()));
            let quoted = |from: usize| {
                let is_quote = |at: usize| {
                    words.get(at).is_some_and(|word| matches!(word.text.as_str(), "\"" | "“" | "”"))
                };
                if is_quote(from) {
                    (from + 1..words.len()).find(|at| is_quote(*at)).map(|at| at + 1)
                } else {
                    None
                }
            };
            let mut found = Vec::new();
            if first.text.contains('.') && is_number {
                found.extend(one(string(&first.text), 1));
                let from = 1 + usize::from(words.get(1).is_some_and(|word| word.text == ","));
                found.extend(quoted(from).into_iter().flat_map(|to| one(string(&first.text), to)));
            }
            found.extend(quoted(0).into_iter().flat_map(|to| one(string(&words[1].text), to)));
            found
        }
        _ => vec![],
    }
}

/// Whether words say when something holds. What stands before them holds only then, and that is no remark.
fn is_condition(words: &[Word]) -> bool {
    const WHEN: [&str; 8] = ["if", "when", "where", "unless", "except", "otherwise", "provided", "depending"];
    let is = |at: usize, text: &str| words.get(at).is_some_and(|word| word.text == text);
    words.iter().enumerate().any(|(at, word)| {
        WHEN.contains(&word.text.as_str())
            || word.text == "only" && is(at + 1, "for")
            || word.text == "case" && is(at + 1, "of")
    })
}

fn version(text: &str) -> Option<String> {
    let (major, minor) = text.split_once('.')?;
    Some(format!("⟨{}, {}⟩", major.parse::<u32>().ok()?, minor.parse::<u32>().ok()?))
}

/// Whether a word has only small letters, as those of a sentence do, and is no value that a sentence names.
fn is_plain(text: &str) -> bool {
    text.bytes().all(|b| b.is_ascii_lowercase()) && !matches!(text, "true" | "false" | "null")
}

fn is_name(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_alphanumeric())
        && text.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
}

/// A string of Lean.
pub fn string(text: &str) -> String {
    let escaped: String =
        text.chars().flat_map(|c| if matches!(c, '"' | '\\') { vec!['\\', c] } else { vec![c] }).collect();
    format!("\"{escaped}\"")
}

/// A value as the text writes it: `[0 0 1]`, `SinglePage`, `1.0`, `true`, `/DeviceRGB`, `(TEMPNEVER)`.
pub fn object(words: &[Word]) -> Option<(String, usize)> {
    let first = words.first()?;
    let text = first.text.as_str();
    match text {
        "[" => {
            let mut items = Vec::new();
            let mut at = 1;
            loop {
                match words.get(at)?.text.as_str() {
                    "]" => return Some((format!("(.array [{}])", items.join(", ")), at + 1)),
                    "," => at += 1,
                    word => {
                        let (term, length) = object(&words[at..])?;
                        // Without its sign a name says here what stands in its place.
                        if term.starts_with("(.name ") && !word.starts_with('/') {
                            return None;
                        }
                        items.push(term);
                        at += length;
                    }
                }
            }
        }
        "(" => {
            let [_, inside, end, ..] = words else { return None };
            let is_string = end.text == ")" && !end.is_apart;
            is_string.then(|| (format!("(.string {}.toUTF8)", string(&inside.text)), 3))
        }
        "true" | "false" => Some((format!("(.boolean {text})"), 1)),
        "null" => Some((".null".to_string(), 1)),
        _ => {
            if let Some(number) = decimal(text) {
                return Some((
                    format!("(.{} {number})", if text.contains('.') { "real" } else { "integer" }),
                    1,
                ));
            }
            let name = text.strip_prefix('/').unwrap_or(text);
            (is_name(name) && name.contains(|c: char| c.is_ascii_alphabetic()))
                .then(|| (format!("(.name {})", string(name)), 1))
        }
    }
}

/// `1`, `0.5` or `-100`, whose sign can be the one of mathematics.
pub fn decimal(text: &str) -> Option<String> {
    let digits = text.strip_prefix(['-', '−']);
    let (whole, part) = digits.unwrap_or(text).split_once('.').unwrap_or((digits.unwrap_or(text), "0"));
    let is_number = |digits: &str| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit());
    let number = if text.contains('.') { format!("{whole}.{part}") } else { whole.to_string() };
    (is_number(whole) && is_number(part))
        .then(|| if digits.is_some() { format!("(-{number})") } else { number })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::words::tests::letters;

    const SMALL: &str = "# A comment.\n[rule]\n.when $c -- one of the cases\n  when $c:case\n.when (.or $c $d) -- one of two\n  when $c:case or \
        $d:case\n\n[case]\n(.has $k) -- it is set\n  $k:key is set\n(.is $k $x) -- it has a value\n  $k:key is $x:constant\n.never -- in no case\n  \
        in none of all\n";

    fn whole(phrases: &Phrases, category: &str, text: &str) -> Result<Option<Reading>> {
        phrases.whole(category, &words::words(&letters(text)))
    }

    /// spec 070 FR3: a phrase reads words as a term and prints them again; what no phrase has is not read, and what two of them read in
    /// different ways is an error. What the list has word for word means what it says there.
    #[test]
    fn phrases_read_words() {
        let phrases = Phrases::read(SMALL).unwrap();
        let read = whole(&phrases, "rule", "when Ab is set or Cd is 3").unwrap().unwrap();
        assert_eq!(read.term, ".when (.or (.has \"Ab\") (.is \"Cd\" (.integer 3)))");
        assert_eq!(read.words.join(" "), "when Ab is set or Cd is 3");
        assert_eq!(whole(&phrases, "rule", "when Ab was set").unwrap(), None);
        let twice = Phrases::read(&format!("{SMALL}.always -- in every case\n  $k:key is set\n")).unwrap();
        assert!(whole(&twice, "rule", "when Ab is set").is_err());
        let given = Phrases::read(&format!("{SMALL}.always -- in every case\n  Ab is set\n")).unwrap();
        assert_eq!(whole(&given, "rule", "when Ab is set").unwrap().unwrap().term, ".when .always");
        assert_eq!(whole(&given, "rule", "when Cd is set").unwrap().unwrap().term, ".when (.has \"Cd\")");
        let both = format!("{SMALL}.always -- in every case\n  Ab is set\n.never -- in none\n  Ab is set\n");
        assert!(whole(&Phrases::read(&both).unwrap(), "rule", "when Ab is set").is_err());
        assert_eq!(phrases.unused(), [14], "only one phrase has read nothing");
        for wrong in ["[a]\n$x -- one\n  $x:nothing\n", ".a -- one\n  b\n", "[a]\n  b\n", "[a]\n.a\n  b\n"] {
            assert!(Phrases::read(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 070 FR3, spec 003 FR14: a list has the places of its words and their number, takes them from the text, and refuses others.
    #[test]
    fn wordings_stand_at_their_places() {
        let paragraph = |text: &str| words::words(&letters(text));
        let paragraphs = vec![
            ("1:2.3.1".to_string(), paragraph("Never in none of all.")),
            ("1:4.3.2".to_string(), paragraph("It holds when Ab is set or when Cd is 3 or Ef is set.")),
        ];
        let list = by_places(SMALL, &paragraphs).unwrap();
        let places: Vec<&str> = list.lines().filter(|line| line.starts_with("  @")).collect();
        let shown: Vec<&str> = places.iter().map(|line| line.rsplit_once(" #").unwrap().0).collect();
        assert_eq!(
            shown,
            [
                "  @1:4.3.2:3-6 $c:case=4-6",
                "  @1:4.3.2:8-15 $c:case=9-11 $d:case=13-15",
                "  @1:4.3.2:4-6 $k:key=4",
                "  @1:4.3.2:9-11 $k:key=9 $x:constant=11",
                "  @1:2.3.1:2-5"
            ]
        );
        assert_eq!(plain(&list, &paragraphs).unwrap(), SMALL);
        assert_eq!((with_words(SMALL).len(), with_words(&list).len()), (5, 0));
        assert_eq!(with_words("[a]\n$a, $b -- two\n  $a:key , $b:key\n"), [0; 0]);
        for (other, why) in [
            (list.replace("1:2.3.1:2-5", "1:2.3.1:1-4"), "other words"),
            (list.replace("1:2.3.1:2-5", "1:2.3.1:2-9"), "has 6 words"),
            (list.replace("1:2.3.1:2-5", "1:9.3.1:2-5"), "no paragraph"),
            (list.replace("$k:key=9 $x:constant=11", "$k:key=11 $x:constant=9"), "not in its order"),
            (list.replace("$k:key=9 $x:constant=11", "$k:key=9 $x:constant=12"), "not in its order"),
        ] {
            let refused = format!("{:#}", plain(&other, &paragraphs).unwrap_err());
            assert!(refused.contains(why), "{refused}");
        }
        assert!(by_places("[a]\n.b -- never\n  nowhere\n", &paragraphs).is_err());
    }

    /// spec 070 FR3, spec 003 FR14: the committed list has none of the words of its text, and nothing else that is no place.
    #[test]
    fn the_list_has_no_words() {
        assert_eq!(with_words(crate::PHRASES), [0; 0]);
        for (wording, is_place) in [
            ("@29:3.3.1:4-7 $k:key=4 #1a2b3c4d", true),
            ("@B.2/1:3.3:4 #1a2b3c4d", true),
            ("$k:key , ( $x:value )", true),
            ("@29:3.3.1:4-7 $k:key=4 #1a2b3c4d and words", false),
            ("@29:3.3.1:4-7 and words #1a2b3c4d", false),
            ("@29:3.3.1:4-7 $k:key=4", false),
            ("@29:3.3.1:4-7 $k:key=4 #1a2b", false),
            ("@29:3.3.1:4-7 $k:key=4-8 #1a2b3c4d", false),
            ("@29:three:4-7 #1a2b3c4d", false),
            ("$k:key has words", false),
        ] {
            assert_eq!(with_words(&format!("  {wording}")).is_empty(), is_place, "{wording}");
        }
    }

    /// spec 070 FR3: a value is an object as a file would have it.
    #[test]
    fn values_are_objects() {
        let read = |text: &str| object(&words::words(&letters(text)));
        for (text, term) in [
            ("[0 0.5 -1]", "(.array [(.integer 0), (.real 0.5), (.integer (-1))])"),
            ("[/Ab null]", "(.array [(.name \"Ab\"), .null])"),
            ("(AB)", "(.string \"AB\".toUTF8)"),
            ("true", "(.boolean true)"),
            ("Ab-c", "(.name \"Ab-c\")"),
        ] {
            assert_eq!(read(text).map(|(term, _)| term).as_deref(), Some(term));
        }
        assert_eq!(read("[0"), None);
        assert_eq!(read("[0 Ab]"), None);
        assert_eq!(decimal("1.2.3"), None);
    }
}
