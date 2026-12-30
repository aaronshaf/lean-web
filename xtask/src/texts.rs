//! `cargo xtask spec-check --inputs`: which of the texts that the specs are about are pinned in `external.toml` (spec 003 FR7,
//! spec 002 FR18). A text is found in a spec by its number, as `RFC 9110` is, or by its title, with its levels, in W3C's list of the
//! web's specifications. An item of a spec's Scope that has neither, nor the name of an input, is told as well: somebody has to look
//! at it.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result};
use serde::Deserialize;
use versions::{DEFAULT_SET, Input, Version, Versions};

use crate::cli::Verdict;
use crate::map;
use crate::repo::Repo;
use crate::specs;
use crate::tree::Tree;

/// The input that is W3C's list.
const LIST: &str = "browser-specs";

/// A text of the list: what is read of it.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Listed {
    pub shortname: String,
    pub title: String,
    short_title: String,
    pub url: String,
    series: Series,
    /// Its level, or its version.
    series_version: Option<String>,
    release: Option<Release>,
    nightly: Option<Nightly>,
    /// `good`, or `discontinued` when nobody works on it any more.
    standing: String,
    /// The texts that it has gone into.
    #[serde(default)]
    obsoleted_by: Vec<String>,
    /// `browser` for what browsers are to have.
    #[serde(default)]
    categories: Vec<String>,
}

/// The levels of one text.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Series {
    shortname: String,
    title: String,
    short_title: Option<String>,
    current_specification: String,
}

/// How a text is published.
#[derive(Clone, Debug, Default, Deserialize)]
struct Release {
    /// The addresses of its pages, when it has several.
    #[serde(default)]
    pages: Vec<String>,
}

/// Where a text is written.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Nightly {
    url: String,
    repository: Option<String>,
    source_path: Option<String>,
    /// The page that is made of it.
    filename: Option<String>,
}

impl Listed {
    /// The repository that it is written in, and the file.
    pub fn source(&self) -> Option<(String, String)> {
        let nightly = self.nightly.as_ref()?;
        nightly.repository.clone().zip(nightly.source_path.clone())
    }

    /// The names of its pages beside the first, as `syndata.html` of CSS 2.
    pub fn other_pages(&self) -> impl Iterator<Item = &str> {
        self.release.iter().flat_map(|release| &release.pages).filter_map(|page| page.rsplit('/').next())
    }

    /// Where its page can be in the branch that a repository publishes: by its address, and beside its source.
    pub fn published(&self) -> Vec<String> {
        let Some((nightly, file)) = self.nightly.as_ref().and_then(|n| Some((n, n.filename.as_ref()?)))
        else {
            return Vec::new();
        };
        // `https://wicg.github.io/background-sync/spec/`: the first part of the path is the repository's.
        let path: Vec<&str> = nightly.url.split('/').skip(4).filter(|part| !part.is_empty()).collect();
        let of_source =
            nightly.source_path.as_ref().and_then(|path| path.rsplit_once('/')).map(|(path, _)| path);
        let mut places = vec![[&path[..], &[file]].concat().join("/")];
        places.extend(of_source.map(|directory| format!("{directory}/{file}")));
        places.push(file.clone());
        places
    }
}

/// A text that a spec names.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Text {
    /// Where it is published, when that is known.
    address: String,
    /// `RFC 9110`, or the title.
    name: String,
    kind: Kind,
}

/// How a text is known.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Number,
    /// By the list.
    Listed(Known),
}

/// What the list says of a text.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Known {
    /// Its short name, with its level if it has one: it is in the addresses of its versions.
    name: String,
    /// The repository that it is written in, and the files there that are the text: its source first, and then where its page can be.
    source: Option<(String, Vec<String>)>,
}

/// What one spec names.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Named {
    has_scope: bool,
    texts: BTreeSet<Text>,
    /// The items of its Scope in which no text was found.
    unknown: Vec<String>,
}

/// Where a name cannot go on.
const MARK: &str = "|";

/// The same, where the text has a comma: levels go on behind it.
const COMMA: &str = ",";

fn is_mark(word: &str) -> bool {
    [MARK, COMMA].contains(&word)
}

/// Words that a title can have or not, and that make a word a title.
#[rustfmt::skip]
const OF_TITLES: [&str; 10] = [
    "Module", "Specification", "specification", "Specifications", "Standard", "standard", "Level", "Version", "API", "APIs",
];

fn is_filler(word: &str) -> bool {
    OF_TITLES.contains(&word) || ["the", "The", "a", "for", "of", "and"].contains(&word)
}

/// The words of a text, with a mark wherever something stands between two of them. Of what is in `code` only the name of a draft is
/// a text's: `draft-ietf-tls-mlkem`.
fn words(text: &str) -> Vec<String> {
    let is_inside =
        |c: char| c.is_alphanumeric() || matches!(c, '-' | '.' | '/' | '#' | '+' | '\'' | '’' | '™');
    let at_the_ends = ['.', '/', '-', '\'', '’', '™'];
    let mut found: Vec<String> = Vec::new();
    for (i, text) in text.split('`').enumerate() {
        let is_code = i % 2 == 1;
        if i > 0 {
            found.push(MARK.to_string());
        }
        for word in text.split_whitespace().filter(|word| !is_code || word.starts_with("draft-")) {
            for part in word.split_inclusive(|c: char| !is_inside(c)) {
                let end = part.chars().next_back().filter(|c| !is_inside(*c));
                let part = part.trim_end_matches(|c| Some(c) == end);
                let word = part.trim_end_matches(at_the_ends);
                let owner = word.strip_suffix("'s").or_else(|| word.strip_suffix("’s"));
                let word = owner.unwrap_or(word).trim_start_matches(at_the_ends);
                if !word.is_empty() {
                    // It is written in both ways.
                    found.push(if word == "Application" { "App" } else { word }.to_string());
                }
                if owner.is_some() || part.ends_with('.') || end.is_some_and(|c| c != ',') {
                    found.push(MARK.to_string());
                } else if end.is_some() {
                    found.push(COMMA.to_string());
                }
            }
        }
    }
    found
}

fn is_level(word: &str) -> bool {
    let is_number = word.chars().all(|c| c.is_ascii_digit() || c == '.');
    word.len() < 5 && is_number && word.starts_with(|c: char| c.is_ascii_digit())
}

/// `2` and `2.0` are one level.
fn is_same_level(one: &str, other: &str) -> bool {
    one.strip_suffix(".0").unwrap_or(one) == other.strip_suffix(".0").unwrap_or(other)
}

/// The levels at the beginning of these words, `3`, `3 and 4`, `3, 4 and 5` or `3 to 5`, and how many words they are.
fn levels(words: &[String]) -> (usize, Vec<String>) {
    let mut found: Vec<String> = Vec::new();
    let (mut taken, mut is_range) = (0, false);
    for (i, word) in words.iter().enumerate() {
        match word.as_str() {
            level if is_level(level) => {
                let from = found.last().and_then(|level| level.parse::<u32>().ok());
                if let (true, Some(from), Ok(to)) = (is_range, from, level.parse::<u32>()) {
                    found.extend((from + 1..to).map(|level| level.to_string()));
                }
                found.push(level.to_string());
                (taken, is_range) = (i + 1, false);
            }
            "and" | "or" | COMMA if !found.is_empty() => {}
            "to" if !found.is_empty() => is_range = true,
            _ => break,
        }
    }
    (taken, found)
}

/// A title's words, without fillers, the level at its end, and what is in parentheses.
fn without_level(title: &str) -> Vec<String> {
    let mut depth = 0;
    let is_outside = |c: &char| {
        depth += i32::from(*c == '(') - i32::from(*c == ')');
        depth == 0 && *c != ')'
    };
    let outside: String = title.chars().filter(is_outside).collect();
    let mut words: Vec<String> =
        words(&outside).into_iter().filter(|word| !is_mark(word) && !is_filler(word)).collect();
    while words.len() > 1 && words.last().is_some_and(|word| is_level(word)) {
        words.pop();
    }
    words
}

/// The names of a text, their words run together: `Web Serial` is `WebSerial`.
fn whole_names(text: &Listed) -> BTreeSet<String> {
    let is_a_browser_s = text.categories.iter().any(|category| category == "browser");
    let mut titles = vec![text.title.as_str(), &text.series.title];
    // Another one has a short name that means something else here, such as AAC.
    if is_a_browser_s && text.standing == "good" {
        let short = Some(text.series.shortname.as_str());
        titles.push(&text.short_title);
        titles.extend(text.series.short_title.as_deref());
        titles.extend(short.filter(|name| name.chars().all(char::is_uppercase)));
    }
    let names = titles.into_iter().map(|title| without_level(title).concat());
    // What is to become an RFC again: `RFC 6265bis`.
    let bis = text.shortname.strip_prefix("rfc").filter(|number| number.ends_with("bis"));
    names.chain(bis.map(|number| format!("RFC{number}"))).filter(|name| name.len() > 2).collect()
}

/// The parts of its title that a text is called by: `Web Authentication`, for what is behind a colon or a dash explains it, and
/// `Image Capture` without the `MediaStream` before it.
fn parts_of_names(text: &Listed) -> BTreeSet<String> {
    let title = text.title.split(": ").next().unwrap_or_default().split(" - ").next().unwrap_or_default();
    let words = without_level(title);
    let common = ["CSS", "Web", "Web-based", "MediaStream", "WAI-ARIA"];
    let is_common = words.len() > 2 && common.contains(&words[0].as_str());
    let without = is_common.then(|| words[1..].concat());
    [Some(words.concat()), without].into_iter().flatten().filter(|name| name.len() > 2).collect()
}

/// The titles of the list, to be found in a spec.
struct Titles {
    listed: Vec<Listed>,
    /// A name of a series, without its level, its words run together. And the texts that it has.
    names: BTreeMap<String, Vec<usize>>,
    /// The short name of a series, where that is of several words: `css-easing`.
    short: BTreeMap<String, Vec<usize>>,
    /// The series that have a level that is pinned, and those levels.
    pinned: BTreeMap<String, BTreeSet<String>>,
}

impl Titles {
    fn new(listed: Vec<Listed>, pins: &[Pin<'_>]) -> Titles {
        // ISO's go by their numbers.
        let is_looked_for =
            |text: &Listed| text.obsoleted_by.is_empty() && !text.url.contains("//www.iso.org/");
        let mut names: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut short: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let mut parts: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for (i, text) in listed.iter().enumerate().filter(|(_, text)| is_looked_for(text)) {
            whole_names(text).into_iter().for_each(|name| names.entry(name).or_default().push(i));
            parts_of_names(text).into_iter().for_each(|name| parts.entry(name).or_default().push(i));
            if text.series.shortname.contains('-') {
                short.entry(text.series.shortname.to_lowercase()).or_default().push(i);
            }
        }
        // A part of a name stands for a text only where no text is called so.
        for (name, texts) in parts {
            names.entry(name).or_insert(texts);
        }
        let mut pinned: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for text in &listed {
            let own = text_of(text);
            let own = Sought::of(&own);
            if pins.iter().any(|pin| own.is(pin)) {
                pinned.entry(text.series.shortname.clone()).or_default().insert(text.shortname.clone());
            }
        }
        Titles { listed, names, short, pinned }
    }

    /// The longest name that stands at the beginning of these words, with the levels that follow it: how many words that takes,
    /// and which texts it is.
    fn at(&self, words: &[String], before: Option<&String>) -> Option<(usize, Vec<Text>)> {
        if is_filler(&words[0]) {
            return None;
        }
        let (mut name, mut short) = (String::new(), String::new());
        let (mut found, mut is_capital) = (None, true);
        for (i, word) in words.iter().enumerate().take(16).take_while(|(_, word)| !is_mark(word)) {
            if is_filler(word) {
                continue;
            }
            is_capital &= word.starts_with(|c: char| c.is_uppercase());
            name.push_str(word);
            short.push_str(if short.is_empty() { "" } else { "-" });
            short.push_str(&word.to_lowercase());
            let by_short_name = || self.short.get(&short).filter(|_| is_capital);
            if let Some(texts) = self.names.get(&name).or_else(by_short_name) {
                found = Some((i + 1, texts));
            }
        }
        let (mut taken, texts) = found?;
        let rest = &words[taken..];
        let fillers = rest.iter().take_while(|word| OF_TITLES.contains(&word.as_str())).count();
        let (more, levels) = levels(&rest[fillers..]);
        // `Selection` is a text, and a word: it is the text where nothing is around it.
        let is_a_word = taken == 1 && words[0].chars().skip(1).all(char::is_lowercase);
        let is_end = |word: Option<&String>| {
            word.is_none_or(|word| is_mark(word) || ["and", "with", "the", "The"].contains(&word.as_str()))
        };
        if is_a_word && fillers == 0 && more == 0 && !(is_end(rest.first()) && is_end(before)) {
            return None;
        }
        // `CSS` is one only with its level.
        let is_a_family = taken == 1 && words[0].chars().all(char::is_uppercase) && more == 0;
        // Without a level it is the one that is pinned, or the current one where none is.
        let is_meant = |text: &&Listed| match (&levels[..], self.pinned.get(&text.series.shortname)) {
            ([], _) if is_a_family && text.series_version.is_some() => false,
            ([], Some(pinned)) => pinned.contains(&text.shortname),
            ([], None) => text.shortname == text.series.current_specification,
            (levels, _) => {
                let version = text.series_version.as_deref().unwrap_or_default();
                levels.iter().any(|level| is_same_level(level, version))
            }
        };
        if more > 0 {
            taken += fillers + more;
        }
        Some((taken, texts.iter().map(|i| &self.listed[*i]).filter(is_meant).map(text_of).collect()))
    }
}

fn text_of(text: &Listed) -> Text {
    // The list has RFCs too, by their titles: `HTTP/2` is RFC 9113, and that is its name here.
    let number = text.shortname.strip_prefix("rfc").filter(|number| number.parse::<u32>().is_ok());
    if let Some(number) = number {
        return Text { address: rfc(number), name: format!("RFC {number}"), kind: Kind::Number };
    }
    let files = |(repository, source)| (repository, [vec![source], text.published()].concat());
    let known = Known { name: text.shortname.to_lowercase(), source: text.source().map(files) };
    Text { address: text.url.clone(), name: text.title.clone(), kind: Kind::Listed(known) }
}

/// W3C's list, as it is pinned.
pub fn list(versions: &Versions) -> Result<Vec<Listed>> {
    let path = versions.set(DEFAULT_SET)?.directory(LIST)?.join("index.json");
    let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    serde_json::from_str(&text).with_context(|| format!("reading {}", path.display()))
}

/// A text that is known by a number, at the beginning of these words, and how many words that is.
fn numbered(words: &[String]) -> Option<(usize, Text)> {
    let first = words.first()?.as_str();
    let second = words.get(1).map_or("", String::as_str);
    let starts_with_a_digit = |word: &str| word.starts_with(|c: char| c.is_ascii_digit());
    let is_number =
        |word: &str| starts_with_a_digit(word) && word.chars().all(|c| c.is_ascii_digit() || c == '-');
    let is_capital = |word: &str| word.len() > 2 && word.chars().all(|c| c.is_ascii_uppercase());
    let of = |taken, name: String, address: String| Some((taken, Text { address, name, kind: Kind::Number }));
    let one = |address: String| of(1, first.to_string(), address);
    let two = |address: String| of(2, format!("{first} {second}"), address);
    match first {
        "RFC" if is_number(second) => return two(rfc(second)),
        "UAX" | "UTS" | "UTR" => {
            let number = second.strip_prefix('#').filter(|number| is_number(number))?;
            return two(format!("https://www.unicode.org/reports/tr{number}/"));
        }
        "FIPS" if is_number(second) => return two("https://csrc.nist.gov/publications/fips".to_string()),
        "SP" if second.starts_with("800-") => {
            return two("https://csrc.nist.gov/publications/sp800".to_string());
        }
        "ISO/IEC" | "ISO" | "IEC" if is_number(second) => return two(String::new()),
        "CIPA" if second.starts_with("DC-") => return two(String::new()),
        "ICC.1" => return one("https://www.color.org/icc_specs2.xalter".to_string()),
        _ => {}
    }
    match first.split_once('-') {
        Some(("draft", _)) => return one(format!("https://datatracker.ietf.org/doc/{first}/")),
        Some(("ECMA", number)) if is_number(number) => {
            let page = "https://ecma-international.org/publications-and-standards/standards";
            return one(format!("{page}/ecma-{number}/"));
        }
        Some(("MS", name)) if is_capital(name) => return one(String::new()),
        _ => {}
    }
    // `T.81`, whether or not `ITU-T` is before it, and `H.264/AVC`. A number of one digit is one of an annex, but for `T.4` and `T.6`.
    let number = first.split('/').next()?;
    let (series, own) = number.split_once('.')?;
    let (sector, shortest) = match series {
        "BT" => ("R", 2),
        "T" => ("T", 1),
        "H" | "G" | "X" => ("T", 2),
        _ => return None,
    };
    if own.chars().take_while(char::is_ascii_digit).count() < shortest {
        return None;
    }
    of(1, format!("ITU-{sector} {number}"), format!("https://www.itu.int/rec/{sector}-REC-{number}"))
}

fn rfc(number: &str) -> String {
    format!("https://www.rfc-editor.org/rfc/rfc{number}.txt")
}

/// The RFCs between this one and the one that these words go on to: `to RFC 8853`.
fn up_to(text: &Text, words: &[String]) -> Vec<Text> {
    let number = |text: &Text| text.name.strip_prefix("RFC ")?.parse::<u32>().ok();
    let last = match words {
        [to, next @ ..] if to == "to" => numbered(next).and_then(|(_, last)| number(&last)),
        _ => None,
    };
    let (Some(from), Some(last)) = (number(text), last) else { return Vec::new() };
    let of = |number: u32| Text {
        address: rfc(&number.to_string()),
        name: format!("RFC {number}"),
        kind: Kind::Number,
    };
    (from + 1..last).map(of).collect()
}

/// ISO's texts that these words go on with after one of them: `, 23000-22` and `and 23003-4` are others, and `to -4` is every part up to it.
/// With how many words that takes.
fn more_of_iso(text: &Text, words: &[String]) -> (usize, Vec<Text>) {
    let Some((body, first)) =
        text.name.split_once(' ').filter(|(body, _)| matches!(*body, "ISO/IEC" | "ISO" | "IEC"))
    else {
        return (0, Vec::new());
    };
    let of =
        |number: &str| Text { address: String::new(), name: format!("{body} {number}"), kind: Kind::Number };
    let part = |number: &str| {
        Some((number.split_once('-')?.0.to_string(), number.split_once('-')?.1.parse::<u32>().ok()?))
    };
    // A year is none: `ISO/IEC 14496-3, 2019`.
    let is_number = |word: &str| {
        part(word).is_some_and(|(standard, _)| {
            standard.len() > 3 && standard.bytes().all(|byte| byte.is_ascii_digit())
        })
    };
    let mut found = Vec::new();
    let mut taken = 0;
    while let [mark, next, ..] = &words[taken..] {
        // `words` leaves the `-` of `-4` out.
        match (mark.as_str(), part(first), next.parse::<u32>().ok()) {
            ("to", Some((standard, from)), Some(to)) => {
                found.extend((from + 1..=to).map(|part| of(&format!("{standard}-{part}"))));
            }
            (COMMA | "and", ..) if is_number(next) => found.push(of(next)),
            _ => break,
        }
        taken += 2;
    }
    (taken, found)
}

/// The texts in a piece of a spec.
fn found(piece: &str, titles: &Titles) -> Vec<Text> {
    let words = words(piece);
    let mut found = Vec::new();
    let mut at = 0;
    while at < words.len() {
        let rest = &words[at..];
        let before = at.checked_sub(1).map(|before| &words[before]);
        if let Some((taken, text)) = numbered(rest) {
            found.extend(up_to(&text, &rest[taken..]));
            let (more, others) = more_of_iso(&text, &rest[taken..]);
            found.push(text);
            found.extend(others);
            at += taken + more;
        } else if let Some((taken, texts)) = titles.at(rest, before) {
            found.extend(texts);
            at += taken;
        } else {
            at += 1;
        }
    }
    found
}

/// The parts of a spec that say what it is about: its Scope or its list of standards, or without one all but how it is shown and
/// why it was decided. And whether it has one.
fn about(text: &str) -> (bool, Vec<&str>) {
    let mut section = "";
    let mut lines: Vec<(&str, &str)> = Vec::new();
    for line in text.lines() {
        section = line.strip_prefix("## ").map_or(section, str::trim);
        // The key words are RFC 2119's in every spec.
        if !section.is_empty() && !line.starts_with('>') {
            lines.push((section, line));
        }
    }
    let is_scope = |section: &str| ["Scope", "Standards"].contains(&section);
    let has_scope = lines.iter().any(|(section, _)| is_scope(section));
    let is_about = |section: &str| match has_scope {
        true => is_scope(section),
        false => !["Verification plan", "Decision log"].contains(&section),
    };
    (has_scope, lines.into_iter().filter(|(section, _)| is_about(section)).map(|(_, line)| line).collect())
}

/// An item of a list in the pieces that semicolons outside of parentheses make.
fn pieces(item: &str) -> Vec<&str> {
    let mut depth = 0;
    let is_between = |c: char| {
        depth += i32::from(c == '(') - i32::from(c == ')');
        c == ';' && depth <= 0
    };
    item.split(is_between).map(str::trim).filter(|piece| !piece.is_empty()).collect()
}

/// The texts that a spec names, and the items of its Scope in which there is none.
fn named(text: &str, titles: &Titles, inputs: &BTreeSet<&str>) -> Named {
    let (has_scope, lines) = about(text);
    let mut named = Named { has_scope, ..Named::default() };
    let mut is_head = true;
    for line in lines {
        // A line of a list is about its texts, and a row of a table about the one in its first cell.
        let is_row = line.starts_with('|');
        let item = match line.strip_prefix("- ") {
            Some(item) => Some(item),
            None if is_row && !is_head && !line.starts_with("|--") => line.split('|').nth(1),
            None => None,
        };
        is_head = !is_row;
        named.texts.extend(found(line, titles));
        for (i, piece) in item.into_iter().flat_map(pieces).enumerate() {
            let (first, whole) = parts_of_item(piece, i == 0);
            let is_known = !found(first, titles).is_empty()
                || found(whole, titles).iter().any(|text| text.kind == Kind::Number)
                || names_an_input(whole, inputs);
            if has_scope && !is_known && whole.starts_with(|c: char| c.is_uppercase() || c == '*') {
                named.unknown.push(whole.chars().take(100).collect());
            }
        }
    }
    named
}

/// What of an item is about its text, and all of it. `**Storage:**` and `**Features** (FR19):` are headings, and what follows them
/// counts. `**GLSL ES 1.00** (for WebGL 1)` is about the first of the two.
fn parts_of_item(piece: &str, is_first: bool) -> (&str, &str) {
    let bold = piece.strip_prefix("**").and_then(|rest| rest.split_once("**")).filter(|_| is_first);
    let Some((name, rest)) = bold else { return (piece, piece) };
    let after = match rest.trim_start().strip_prefix('(').and_then(|rest| rest.split_once(')')) {
        Some((_, after)) => after,
        None => rest,
    };
    match (name.ends_with(':'), after.strip_prefix(':')) {
        (true, _) => (rest.trim(), rest.trim()),
        (false, Some(after)) => (after.trim(), after.trim()),
        (false, None) => (name, piece),
    }
}

/// Whether an item names an input as `external.toml` does: with its first word, as `GIF89a` is `gif89a`, or in parentheses, for a
/// text that no list has: XPath 1.0 (`xpath-1`).
fn names_an_input(item: &str, inputs: &BTreeSet<&str>) -> bool {
    let first = words(item).into_iter().find(|word| !is_mark(word)).unwrap_or_default().to_lowercase();
    let mut in_parentheses = item.split("(`").skip(1).filter_map(|rest| rest.split_once('`'));
    inputs.contains(first.as_str()) || in_parentheses.any(|(name, _)| inputs.contains(name))
}

/// Whether this part of an address is that of a version of the text with this short name: `wd-webcodecs-20261119`, with a status before the name
/// and a level and a date behind it, or `draft-ietf-httpbis-rfc6265bis-22.txt`, with the number of the draft behind it. Any other word in front or
/// behind is of another text's name: `permissions-policy` is not `permissions`, and `css-animations` not `animations`.
fn is_a_version(part: &str, name: &str) -> bool {
    const STATUS: [&str; 13] =
        ["wd", "cr", "crd", "cry", "pr", "per", "rec", "spsd", "note", "dnote", "dry", "disc", "ed"];
    let is_number = |part: &str| !part.is_empty() && part.bytes().all(|byte| byte.is_ascii_digit());
    let is_numbers = |rest: &str| {
        let rest = rest.split('.').next().unwrap_or_default();
        rest.strip_prefix('-').is_some_and(|rest| rest.split('-').all(is_number))
    };
    let after_status = part.split_once('-').filter(|(status, _)| STATUS.contains(status));
    let is_dated = after_status.and_then(|(_, rest)| rest.strip_prefix(name)).is_some_and(is_numbers);
    // The name of a draft has all of it, with its group's.
    is_dated || name.starts_with("draft-") && part.strip_prefix(name).is_some_and(is_numbers)
}

/// The parts of an address behind its scheme, in small letters.
fn parts_of_address(address: &str) -> Vec<String> {
    address.split('/').skip(2).filter(|part| !part.is_empty()).map(str::to_lowercase).collect()
}

/// An input at one version, with what texts are compared with: a thousand of these are, with each of a thousand texts.
struct Pin<'a> {
    name: &'a str,
    version: &'a Version,
    /// The text with a number that its title names first.
    numbered: Option<String>,
    addresses: Vec<Vec<String>>,
}

impl<'a> Pin<'a> {
    fn of(name: &'a str, input: &Input, version: &'a Version) -> Pin<'a> {
        let title = words(&input.title);
        let numbered = (0..title.len()).find_map(|at| numbered(&title[at..])).map(|(_, of)| of.name);
        let addresses = version.addresses().map(|address| parts_of_address(address)).collect();
        Pin { name, version, numbered, addresses }
    }
}

/// A text that is looked for among the inputs.
struct Sought<'a> {
    text: &'a Text,
    /// The name that an input has that is called by the text's number.
    in_one_word: String,
    address: Vec<String>,
}

impl<'a> Sought<'a> {
    fn of(text: &'a Text) -> Sought<'a> {
        Sought {
            text,
            in_one_word: text.name.to_lowercase().replace([' ', '-'], ""),
            address: parts_of_address(&text.address),
        }
    }

    /// Whether an input is this text: by its number, by where it is published, or by the file that it is written in.
    fn is(&self, pin: &Pin<'_>) -> bool {
        let known = match &self.text.kind {
            Kind::Number => {
                return pin.numbered.as_ref() == Some(&self.text.name) || pin.name == self.in_one_word;
            }
            Kind::Listed(known) => known,
        };
        let own = &self.address;
        let (host, last) = (own.first().map_or("", String::as_str), own.last().map_or("", String::as_str));
        let names = [known.name.as_str(), last];
        let is_file = pin.addresses.iter().any(|of| {
            of == own
                || of.iter().any(|part| names.iter().any(|name| !name.is_empty() && is_a_version(part, name)))
                || host.ends_with(".spec.whatwg.org") && of[0] == host
        });
        let version = pin.version;
        let is_source = known.source.as_ref().is_some_and(|(repository, files)| {
            let is_in = |part: &String| {
                files.iter().any(|file| file == part || file.starts_with(&format!("{part}/")))
            };
            version.git.as_ref() == Some(repository)
                && (version.paths.is_empty() || version.paths.iter().any(is_in))
        });
        is_file || is_source
    }
}

/// The same for one of each.
fn is_pinned(text: &Text, name: &str, input: &Input, version: &Version) -> bool {
    Sought::of(text).is(&Pin::of(name, input, version))
}

/// The input that a text is, if it is pinned: by its address, whatever its name is there.
pub fn pinned_as(versions: &Versions, list: &[Listed], address: &str) -> Option<String> {
    let is_it = |text: &&Listed| text.url.trim_end_matches('/') == address.trim_end_matches('/');
    let last = address.trim_end_matches('/').rsplit('/').next().unwrap_or_default().trim_end_matches(".txt");
    let number = last.strip_prefix("rfc").filter(|number| number.parse::<u32>().is_ok());
    let text = match (number, list.iter().find(is_it)) {
        (Some(number), _) => numbered(&["RFC".to_string(), number.to_string()])?.1,
        (None, Some(listed)) => text_of(listed),
        (None, None) => {
            Text { address: address.to_string(), name: String::new(), kind: Kind::Listed(Known::default()) }
        }
    };
    let set = versions.set(DEFAULT_SET).ok()?;
    let found = versions.inputs().find(|(name, input)| {
        set.version(name).is_ok_and(|version| is_pinned(&text, name, input, &input.versions[version]))
    });
    found.map(|(name, _)| name.to_string())
}

/// What the specs of the map name, and which texts of that are pinned.
struct Census {
    of_specs: Vec<(u16, Named)>,
    /// The titles that are pinned, each with its inputs. Two texts can have one, as the two on cookies: a spec is about the one that
    /// is pinned.
    there: BTreeMap<String, BTreeSet<String>>,
}

impl Census {
    fn take(repo: &Repo) -> Result<Census> {
        let tree = Tree::load(repo)?;
        let versions = Versions::load(&repo.root)?;
        let set = versions.set(DEFAULT_SET)?;
        let mut pins: Vec<Pin<'_>> = Vec::new();
        for (name, input) in versions.inputs() {
            pins.push(Pin::of(name, input, &input.versions[set.version(name)?]));
        }
        let titles = Titles::new(list(&versions)?, &pins);
        let inputs: BTreeSet<&str> = pins.iter().map(|pin| pin.name).collect();
        let (specs, _) = specs::read(&tree);
        let of_map: BTreeSet<u16> = map::rows(&tree)?.into_iter().flat_map(|row| row.specs).collect();
        let of_specs: Vec<(u16, Named)> = of_map
            .into_iter()
            .filter_map(|number| specs.get(&number))
            .map(|spec| (spec.number, named(&tree.files[&spec.path], &titles, &inputs)))
            .collect();
        let texts = of_specs.iter().flat_map(|(_, named)| &named.texts).collect::<BTreeSet<_>>();
        let mut there: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for text in texts {
            let sought = Sought::of(text);
            let own: BTreeSet<String> =
                pins.iter().filter(|pin| sought.is(pin)).map(|pin| pin.name.to_string()).collect();
            if !own.is_empty() {
                there.entry(text.name.clone()).or_default().extend(own);
            }
        }
        Ok(Census { of_specs, there })
    }

    fn is_there(&self, text: &Text) -> bool {
        self.there.contains_key(&text.name)
    }
}

/// The addresses of the texts that a spec names and nobody has pinned.
pub fn missing(repo: &Repo, spec: u16) -> Result<Vec<String>> {
    let census = Census::take(repo)?;
    let own = census.of_specs.iter().find(|(number, _)| *number == spec);
    let (_, named) = own.with_context(|| format!("spec 006's map has no spec {spec:03} that is written"))?;
    let missing = named.texts.iter().filter(|text| !census.is_there(text) && !text.address.is_empty());
    Ok(missing.map(|text| text.address.clone()).collect())
}

/// What a spec of the map is about.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct About {
    /// Whether it has a Scope. One without is about what it names anywhere, some of it in passing.
    pub has_scope: bool,
    /// The inputs of the texts that it names.
    pub inputs: BTreeSet<String>,
    /// The names of the texts that nobody has pinned, and the items of its Scope that no list has.
    pub missing: BTreeSet<String>,
}

/// What each spec of the map is about.
pub fn of_specs(repo: &Repo) -> Result<BTreeMap<u16, About>> {
    let census = Census::take(repo)?;
    let of = |named: &Named| {
        let inputs = |text: &Text| census.there.get(&text.name).cloned().unwrap_or_default();
        let missing = named.texts.iter().filter(|text| !census.is_there(text));
        let missing = missing.map(|text| text.name.clone());
        About {
            has_scope: named.has_scope,
            inputs: named.texts.iter().flat_map(inputs).collect(),
            missing: missing.chain(named.unknown.iter().cloned()).collect(),
        }
    };
    Ok(census.of_specs.iter().map(|(spec, named)| (*spec, of(named))).collect())
}

/// Say which texts the specs of the map are about and nobody has pinned, with where each is, and what no list has.
pub fn check(repo: &Repo) -> Result<Verdict> {
    let census = Census::take(repo)?;
    let mut by_text: BTreeMap<&Text, Vec<String>> = BTreeMap::new();
    for (spec, named) in &census.of_specs {
        named.texts.iter().for_each(|text| by_text.entry(text).or_default().push(format!("{spec:03}")));
    }
    let missing: Vec<_> = by_text.iter().filter(|(text, _)| !census.is_there(text)).collect();
    for (Text { address, name, kind }, named_by) in &missing {
        let source = match kind {
            Kind::Listed(Known { source: Some((repository, files)), .. }) => {
                format!(" ({repository}, {})", files[0])
            }
            _ => String::new(),
        };
        println!("not pinned: {name}, spec {}: {address}{source}", named_by.join(", "));
    }
    for (spec, named) in &census.of_specs {
        named.unknown.iter().for_each(|what| println!("in no list, spec {spec:03}: {what}"));
    }
    for (spec, Named { texts, unknown, .. }) in &census.of_specs {
        let there = texts.iter().filter(|text| census.is_there(text)).count();
        println!("spec {spec:03}: {} texts, {there} pinned, {} in no list", texts.len(), unknown.len());
    }
    let (all, specs) = (by_text.len(), census.of_specs.len());
    println!("inputs: {all} texts in {specs} specs, {} of them not pinned", missing.len());
    Ok(Verdict::pass_if(missing.is_empty()))
}

#[cfg(test)]
mod tests {
    use super::*;

    const DEMO: &str = r#"[
        {"shortname": "grid-1", "title": "CSS Grid Layout Module Level 1", "shortTitle": "CSS Grid Layout 1", "seriesVersion": "1",
         "url": "https://www.w3.org/TR/grid-1/", "standing": "good", "categories": ["browser"],
         "series": {"shortname": "css-grid", "title": "CSS Grid Layout", "shortTitle": "CSS Grid Layout",
                    "currentSpecification": "grid-2"}},
        {"shortname": "grid-2", "title": "CSS Grid Layout Module Level 2", "shortTitle": "CSS Grid Layout 2", "seriesVersion": "2",
         "url": "https://www.w3.org/TR/grid-2/", "standing": "good", "categories": ["browser"],
         "series": {"shortname": "css-grid", "title": "CSS Grid Layout", "shortTitle": "CSS Grid Layout",
                    "currentSpecification": "grid-2"}},
        {"shortname": "grid-3", "title": "CSS Grid Layout Module Level 3", "shortTitle": "CSS Grid Layout 3", "seriesVersion": "3",
         "url": "https://www.w3.org/TR/grid-3/", "standing": "good", "categories": ["browser"],
         "series": {"shortname": "css-grid", "title": "CSS Grid Layout", "shortTitle": "CSS Grid Layout",
                    "currentSpecification": "grid-2"}},
        {"shortname": "selection-api", "title": "Selection API", "shortTitle": "Selection API", "standing": "good",
         "url": "https://www.w3.org/TR/selection-api/", "categories": ["browser"],
         "series": {"shortname": "selection-api", "title": "Selection API", "currentSpecification": "selection-api"}},
        {"shortname": "serial", "title": "WebSerial", "shortTitle": "WebSerial", "standing": "good", "categories": ["browser"],
         "url": "https://serial.spec.whatwg.org/",
         "series": {"shortname": "serial", "title": "WebSerial", "currentSpecification": "serial"}},
        {"shortname": "aac-registry", "title": "Symbol Registry", "shortTitle": "AAC", "standing": "good",
         "url": "https://www.w3.org/TR/aac-registry/",
         "series": {"shortname": "aac-registry", "title": "Symbol Registry", "currentSpecification": "aac-registry"}},
        {"shortname": "old", "title": "Old Text", "shortTitle": "Old Text", "standing": "discontinued", "obsoletedBy": ["grid-1"],
         "url": "https://www.w3.org/TR/old/",
         "series": {"shortname": "old", "title": "Old Text", "currentSpecification": "old"}},
        {"shortname": "rfc9113", "title": "HTTP/2", "shortTitle": "HTTP/2", "standing": "good", "categories": ["browser"],
         "url": "https://www.rfc-editor.org/info/rfc9113/",
         "series": {"shortname": "rfc9113", "title": "HTTP/2", "currentSpecification": "rfc9113"}},
        {"shortname": "rfc6265bis", "title": "Cookies", "shortTitle": "Cookies", "standing": "good", "categories": ["browser"],
         "url": "https://datatracker.ietf.org/doc/html/draft-ietf-httpbis-rfc6265bis",
         "series": {"shortname": "rfc6265bis", "title": "Cookies", "currentSpecification": "rfc6265bis"}}
    ]"#;

    fn names(piece: &str) -> Vec<String> {
        let titles = Titles::new(serde_json::from_str(DEMO).unwrap(), &[]);
        found(piece, &titles)
            .into_iter()
            .map(|text| text.name.replace("CSS Grid Layout Module Level", "Grid"))
            .collect()
    }

    /// spec 003 FR7, spec 002 FR18: a text that a spec names is found by its title, with the levels that follow it, or by its number.
    #[test]
    fn texts_are_found_in_a_scope() {
        assert_eq!(names("CSS Grid Layout 1 to 3; more"), ["Grid 1", "Grid 2", "Grid 3"]);
        assert_eq!(names("CSS Grid Layout 1, 2 and 3 with subgrid"), ["Grid 1", "Grid 2", "Grid 3"]);
        assert_eq!(names("the CSS Grid Layout Module Level 3's masonry (§4), and 5 others"), ["Grid 3"]);
        assert_eq!(names("CSS Grid 1"), ["Grid 1"]);
        // Without a level it is the current one.
        assert_eq!(names("CSS Grid Layout (whole)"), ["Grid 2"]);
        assert_eq!(names("Web Serial and the Selection API"), ["WebSerial", "Selection API"]);
        // A word is no text where it stands among others, nor is what another one is called for short, or what went into another.
        assert_eq!(
            names("Selection of what is copied; AAC streams; Old Text; `Selection API`"),
            Vec::<String>::new()
        );
        assert_eq!(names("cookies (RFC 6265bis, §5)"), ["Cookies"]);
        assert_eq!(names("HTTP/2 with its frames"), ["RFC 9113"]);
        assert_eq!(
            names("RFC 8851 to RFC 8853, and `draft-ietf-tls-mlkem`"),
            ["RFC 8852", "RFC 8851", "RFC 8853", "draft-ietf-tls-mlkem"]
        );
        let numbers = "T.81, ITU-T H.264/AVC, BT.709-6, T.4 and T.6, UAX #29, FIPS 203, SP 800-38A, ISO/IEC 14496-12:2022, IEC 61966-2-1, ECMA-402";
        assert_eq!(
            names(numbers),
            [
                "ITU-T T.81",
                "ITU-T H.264",
                "ITU-R BT.709-6",
                "ITU-T T.4",
                "ITU-T T.6",
                "UAX #29",
                "FIPS 203",
                "SP 800-38A",
                "ISO/IEC 14496-12",
                "IEC 61966-2-1",
                "ECMA-402"
            ]
        );
        assert_eq!(names("CSS Grid 2 names the area H.1 and version 3.0 of X"), ["Grid 2"]);
        // ISO's numbers go on without its name.
        assert_eq!(
            names("HEIF and MIAF (ISO/IEC 23008-12, 23000-22), and ISO/IEC 18181-1 to -3"),
            ["ISO/IEC 23008-12", "ISO/IEC 23000-22", "ISO/IEC 18181-1", "ISO/IEC 18181-2", "ISO/IEC 18181-3"]
        );
        assert_eq!(names("ISO/IEC 23003-3 and 23003-4, of 2020"), ["ISO/IEC 23003-3", "ISO/IEC 23003-4"]);
        assert_eq!(names("ISO/IEC 14496-3, 2019, and 5 others"), ["ISO/IEC 14496-3"]);
    }

    /// spec 003 FR7: an item of a Scope that is about no text is told, unless it names the input itself.
    #[test]
    fn what_no_list_has_is_told() {
        let titles = Titles::new(serde_json::from_str(DEMO).unwrap(), &[]);
        let inputs: BTreeSet<&str> = ["xpath-1", "gif89a", "test262"].into();
        let unknown = |scope: &str| named(&format!("# X\n\n## Scope\n\n{scope}\n"), &titles, &inputs).unknown;
        assert_eq!(
            unknown("- **Layout:** CSS Grid Layout 2; Floats and Clears; and the rest."),
            ["Floats and Clears"]
        );
        assert_eq!(unknown("- **Some features** (FR19): Web Serial, others."), Vec::<String>::new());
        assert_eq!(unknown("- **GLSL ES 1.00** (for Web Serial)"), ["**GLSL ES 1.00** (for Web Serial)"]);
        assert_eq!(unknown("- **Dictionaries** (RFC 9842: `Available-Dictionary`)"), Vec::<String>::new());
        assert_eq!(
            unknown("- XPath 1.0 with `document.evaluate`; XPath 1.0 (`xpath-1`)"),
            ["XPath 1.0 with `document.evaluate`"]
        );
        assert_eq!(unknown("- **test262's `test/intl402/`**, every directory"), Vec::<String>::new());
        assert_eq!(unknown("- Its results as code: `test262`"), ["Its results as code: `test262`"]);
        let table = "| Standard | Here |\n|---|---|\n| GIF89a | FR2 |\n| Icons | FR3 |\n";
        assert_eq!(unknown(table), ["Icons"]);
        // Without a Scope the whole text is looked at but for its tests and decisions, and nothing is asked of it.
        let without = "# X\n\n## Terms\n\n- Floats, RFC 9110\n\n## Verification plan\n\nRFC 1\n\n## Decision log\n\nRFC 2\n";
        let own = named(without, &titles, &inputs);
        assert_eq!((own.texts.len(), own.unknown.len()), (1, 0));
    }

    /// spec 003 FR7: a dated address is of the text whose whole short name it has, with a level or without one, and not of one whose name it goes
    /// on with; and a file's name is no text's address.
    #[test]
    fn a_text_is_known_by_its_whole_name() {
        let versions = |file: &str| {
            let external = format!(
                "[demo]\ntitle = \"Demo\"\nused-by = [\"gen\"]\nlatest = {{ fixed = \"a demo\" }}\n[demo.versions.1]\nfiles = {{ a = \"{file}\" }}\n\
                 hash = \"sha256:{}\"\nlicense = \"MIT\"\n",
                "0".repeat(64)
            );
            Versions::parse(std::path::Path::new("."), &external, "[latest]\ndemo = \"1\"\n").unwrap()
        };
        let year = "https://www.w3.org/TR/2026";
        for (file, address, is_it) in [
            (format!("{year}/WD-permissions-20261026/"), "https://www.w3.org/TR/permissions/", true),
            (
                format!("{year}/WD-permissions-policy-1-20261222/"),
                "https://www.w3.org/TR/permissions/",
                false,
            ),
            (
                format!("{year}/WD-permissions-policy-1-20261222/"),
                "https://www.w3.org/TR/permissions-policy-1/",
                true,
            ),
            (format!("{year}/DISC-longtasks-1-20261020/"), "https://wicg.github.io/longtasks/", true),
            (format!("{year}/WD-css-grid-2-20260302/"), "https://www.w3.org/TR/css-grid-1/", false),
            (format!("{year}/WD-css-animations-1-20260302/"), "https://svgwg.org/specs/animations/", false),
            (
                format!("{year}/WD-payment-method-manifest-20171212/"),
                "https://w3c.github.io/manifest/",
                false,
            ),
            (
                "https://www.w3.org/Graphics/GIF/spec-gif89a.txt".into(),
                "https://wicg.github.io/content-index/spec/",
                false,
            ),
            (
                "https://www.ietf.org/archive/id/draft-ietf-tls-mldsa-02.txt".into(),
                "https://datatracker.ietf.org/doc/draft-ietf-tls-mldsa/",
                true,
            ),
        ] {
            let found = pinned_as(&versions(&file), &[], address);
            assert_eq!(found.is_some(), is_it, "{file} and {address}");
        }
    }

    /// Texts of the W3C that its list of what is current does not have: an obsolete one, the last HTML with `keygen`, SMIL Animation, on which SVG Animations rests, and the
    /// Recommendations on XML itself, its namespaces and its style sheets, which HTML links.
    const OLD: [&str; 6] =
        ["css-device-adapt-1", "html51", "smil-animation", "xml", "xml-names", "xml-stylesheet"];

    /// spec 003 FR7: what is pinned is known as such by where it comes from: every text of W3C, WHATWG and the IETF that is pinned.
    #[test]
    fn pinned_texts_are_known() {
        let repo = Repo::find().unwrap();
        let versions = Versions::load(&repo.root).unwrap();
        let Ok(list) = list(&versions) else { return };
        let set = versions.set(DEFAULT_SET).unwrap();
        let mut known = 0;
        for (name, input) in versions.inputs() {
            let version = &input.versions[set.version(name).unwrap()];
            let is_it = |text: &Listed| is_pinned(&text_of(text), name, input, version);
            let is_rfc = name.strip_prefix("rfc").is_some_and(|number| number.parse::<u32>().is_ok());
            let of = |host: &str| version.files.values().any(|address| address.starts_with(host));
            if is_rfc {
                let (_, text) =
                    numbered(&["RFC".to_string(), name.trim_start_matches("rfc").to_string()]).unwrap();
                assert!(is_pinned(&text, name, input, version), "{name}");
            } else if of("https://www.w3.org/TR/20") {
                // The list has what is current, and not every edition that was.
                assert!(list.iter().any(is_it) || OLD.contains(&name), "{name}");
            } else {
                continue;
            }
            known += 1;
        }
        assert!(known > 50, "{known}");
        for (address, name) in [
            ("https://www.rfc-editor.org/rfc/rfc6797.txt", Some("rfc6797")),
            ("https://www.rfc-editor.org/info/rfc6797/", Some("rfc6797")),
            ("https://dom.spec.whatwg.org/", Some("dom")),
            ("https://www.w3.org/TR/geometry-1/", Some("geometry")),
        ] {
            assert_eq!(pinned_as(&versions, &list, address).as_deref(), name, "{address}");
        }
        // One of another level is not.
        let grid = |level: &str| Text {
            address: format!("https://www.w3.org/TR/css-color-{level}/"),
            name: String::new(),
            kind: Kind::Listed(Known::default()),
        };
        let input = versions.inputs().find(|(name, _)| *name == "css-color").unwrap().1;
        let version = &input.versions[set.version("css-color").unwrap()];
        assert!(is_pinned(&grid("4"), "css-color", input, version));
        assert!(
            !is_pinned(&grid("5"), "css-color", input, version)
                && !is_pinned(&grid("hdr-1"), "css-color", input, version)
        );
    }
}
