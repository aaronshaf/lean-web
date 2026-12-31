//! What somebody has looked at in a text and found to ask for Lean that nobody has written yet (spec 006 FR15, spec 004 FR25). A mark says of a sentence what makes it true here, or that it asks
//! for nothing, and has no word for this one. So nobody could tell it from a sentence that nobody had seen: whoever came to a text looked at all of them again, and how many are left to look at
//! was counted wrong.
//!
//! `spec-data/<text>/<version>/seen.txt` has a line for those of a section, by their names, with a number for their words:
//!
//! ```text
//! 5.3/2,4..9 3f9ac01b22d18e71
//! nodes/prose-3 8ad1c5e0b7f2094c
//! ```
//!
//! `cargo xtask mark` writes it, from the rules with `?`. A sentence in it is a unit that waits for its Lean, and does not wait for somebody to look at it; it is no more done than before. When the
//! words of a line are other ones, since its reader takes the text apart in another way, `mark` shows its sentences once more.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};
use units::marks::number_of;

use crate::layout;
use crate::tree::{Finding, Tree};

/// The name of the file in `spec-data/<text>/<version>/`.
pub const FILE: &str = "seen.txt";

/// What a sentence waits for that is in such a file and in which no word binds.
pub const WAITS: &str = "its Lean, as somebody says who has looked at it";

const HEAD: &str = "\
# What somebody has looked at in this text and found to ask for Lean that nobody has written yet: sentences by their names, and a number for the words
# of all that stand in a line (`xtask/src/seen.rs`). `cargo xtask mark` writes it, from the rules with `?`.
";

/// Whether a name stands for several: what is behind its last `/` has `..`, or a comma. A section can have points, and the one of an amendment a comma: `Amendment_1,_6.4.5/2`. A comma in a heading has a
/// space behind it, which is `_` in a name, and separates nothing.
pub fn is_range(name: &str) -> bool {
    separator(name).is_some()
}

/// Where the first number of `5.3/4..9` or `5.3/2,5` ends.
fn separator(name: &str) -> Option<usize> {
    let from = name.rfind('/').map_or(0, |at| at + 1);
    let is_one = |at: &usize| {
        let rest = &name[*at..];
        rest.starts_with("..") || rest.starts_with(',') && !rest.starts_with(",_")
    };
    name.char_indices().map(|(at, _)| at).filter(|at| *at >= from).find(is_one)
}

/// The names of `5.3/4..9`, or of `5.3/2,5,7..9`; none for what is no range.
pub fn range(name: &str) -> Option<Vec<String>> {
    let start = place(&name[..separator(name)?]).0;
    let mut names = Vec::new();
    for part in name[start.len()..].split(',') {
        let (first, last) = part.split_once("..").unwrap_or((part, part));
        let (first, last) = (first.parse::<usize>().ok()?, last.parse::<usize>().ok()?);
        if first > last {
            return None;
        }
        names.extend((first..=last).map(|number| format!("{start}{number}")));
    }
    Some(names)
}

/// A name without the number at its end, and that number.
fn place(name: &str) -> (&str, Option<usize>) {
    let start = name.trim_end_matches(|letter: char| letter.is_ascii_digit());
    let digits = &name[start.len()..];
    let number = digits.parse::<usize>().ok().filter(|number| number.to_string() == digits);
    number.map_or((name, None), |number| (start, Some(number)))
}

/// Several names that differ in the number at their end, in one word: `range` the other way round.
fn in_a_word(start: &str, numbers: &BTreeSet<usize>) -> String {
    let mut runs: Vec<(usize, usize)> = Vec::new();
    for number in numbers {
        match runs.last_mut().filter(|(_, last)| last + 1 == *number) {
            Some((_, last)) => *last = *number,
            None => runs.push((*number, *number)),
        }
    }
    let show = |(first, last): &(usize, usize)| match first == last {
        true => first.to_string(),
        false => format!("{first}..{last}"),
    };
    format!("{start}{}", runs.iter().map(show).collect::<Vec<_>>().join(","))
}

/// The lines of a file, each with its number, the names in it and the number for their words.
fn lines(text: &str) -> impl Iterator<Item = (usize, Result<(Vec<String>, u64)>)> + '_ {
    let read = |line: &str| -> Result<(Vec<String>, u64)> {
        let (names, number) = line.split_once(' ').unwrap_or((line, ""));
        let is_one = number.len() == 16;
        let number = u64::from_str_radix(number, 16).ok().filter(|_| is_one);
        let number = number.with_context(|| format!("`{line}` has no number for its words"))?;
        Ok((range(names).unwrap_or_else(|| vec![names.to_string()]), number))
    };
    let own = text.lines().enumerate().filter(|(_, line)| !line.is_empty() && !line.starts_with('#'));
    own.map(move |(i, line)| (i + 1, read(line)))
}

fn number(words: &[&str]) -> u64 {
    number_of(&words.join("\n"))
}

/// All sentences in a file.
pub fn names(text: &str) -> Result<BTreeSet<String>> {
    let mut found = BTreeSet::new();
    for (at, line) in lines(text) {
        found.extend(line.with_context(|| format!("line {at}"))?.0);
    }
    Ok(found)
}

/// The sentences in a file whose words are still those that somebody has looked at. `words` has them by their names.
pub fn still(text: &str, words: &dyn Fn(&str) -> Option<String>) -> Result<BTreeSet<String>> {
    let mut found = BTreeSet::new();
    for (at, line) in lines(text) {
        let (names, seen) = line.with_context(|| format!("line {at}"))?;
        let own: Option<Vec<String>> = names.iter().map(|name| words(name)).collect();
        let own = own.map(|own| number(&own.iter().map(String::as_str).collect::<Vec<_>>()));
        if own == Some(seen) {
            found.extend(names);
        }
    }
    Ok(found)
}

/// A sentence, by its name and with its words.
type Sentence<'a> = (&'a str, &'a str);

/// Those whose names differ only in the number at their end, by that, with what stands in front of it.
type Section<'a> = (&'a str, BTreeMap<Option<usize>, Sentence<'a>>);

/// The file for these sentences, each with its words, in the order of their text; none without any.
pub fn show(sentences: &[Sentence<'_>]) -> Result<Option<String>> {
    let mut groups: Vec<Section<'_>> = Vec::new();
    for (name, words) in sentences {
        let (start, number) = place(name);
        let is_its =
            |(own, all): &&mut Section<'_>| *own == start && number.is_some() && !all.contains_key(&None);
        match groups.iter_mut().find(is_its) {
            Some((_, all)) => drop(all.insert(number, (*name, *words))),
            None => groups.push((start, [(number, (*name, *words))].into())),
        }
    }
    let mut out = String::from(HEAD);
    let mut add = |names: &str, own: &[Sentence<'_>]| {
        let words: Vec<&str> = own.iter().map(|(_, words)| *words).collect();
        out += &format!("{names} {:016x}\n", number(&words));
    };
    for (start, all) in &groups {
        let own: Vec<Sentence<'_>> = all.values().copied().collect();
        let word = in_a_word(start, &all.keys().flatten().copied().collect());
        let is_read_back = |word: &str, names: &[Sentence<'_>]| {
            let read = range(word).unwrap_or_else(|| vec![word.to_string()]);
            read.iter().map(String::as_str).eq(names.iter().map(|(name, _)| *name))
        };
        if is_read_back(&word, &own) {
            add(&word, &own);
            continue;
        }
        // A number can be written in another way than its own.
        for one in own {
            ensure!(is_read_back(one.0, &[one]), "`{}` reads like several names", one.0);
            add(one.0, &[one]);
        }
    }
    Ok((!sentences.is_empty()).then_some(out))
}

/// What stands in these files, for the versions of texts that the project goes by.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Seen {
    /// By the texts, each name with its file and its line.
    names: BTreeMap<String, BTreeMap<String, (String, usize)>>,
    wrong: Vec<Finding>,
}

impl Seen {
    /// `version` is that of a text.
    pub fn of(tree: &Tree, version: &dyn Fn(&str) -> Option<String>) -> Seen {
        let mut all = Seen::default();
        for (path, text) in &tree.files {
            let (_, inside) = layout::part(path);
            let ["spec-data", name, own, FILE] = inside.split('/').collect::<Vec<_>>()[..] else { continue };
            if version(name).is_none_or(|version| version != own) {
                continue;
            }
            let names = all.names.entry(name.to_string()).or_default();
            for (at, line) in lines(text) {
                match line {
                    Ok((own, _)) => names.extend(own.into_iter().map(|name| (name, (path.clone(), at)))),
                    Err(why) => all.wrong.push(Finding::new(path, at, format!("{why:#} (spec 006 FR15)"))),
                }
            }
        }
        all
    }

    /// Whether somebody has looked at a sentence.
    pub fn has(&self, text: &str, name: &str) -> bool {
        let of = |all: &BTreeMap<String, _>| match name.contains(' ') {
            true => all.contains_key(&name.replace(' ', "_")),
            false => all.contains_key(name),
        };
        self.names.get(text).is_some_and(of)
    }

    /// What is wrong with these files, for texts that have these sentences: lines that nobody can read, and names of none. A text that nobody has asked about is not there.
    pub fn wrong(&self, there: &BTreeMap<&str, BTreeSet<&str>>) -> Vec<Finding> {
        let mut found = self.wrong.clone();
        for (text, names) in &self.names {
            let Some(own) = there.get(text.as_str()) else { continue };
            let own: BTreeSet<String> = own.iter().map(|name| name.replace(' ', "_")).collect();
            for (name, (path, at)) in names.iter().filter(|(name, _)| !own.contains(*name)) {
                let what = format!(
                    "{text} has no `{name}`: its reader takes it apart in another way now, and `cargo xtask mark` with any file of rules for it leaves such lines out (spec 006 FR15)"
                );
                found.push(Finding::new(path, *at, what));
            }
        }
        found
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 006 FR15: what was looked at has a line for each section and reads back as it was, also where a name has a comma or no number, and only as long as the words are the same.
    #[test]
    fn what_was_looked_at_has_a_line_for_each_section() {
        let all = [
            ("5.3/2", "b"),
            ("5.3/4", "d"),
            ("5.3/5", "e"),
            ("5.3/6", "f"),
            ("nodes/prose-1", "p"),
            ("nodes/requirement-1", "r"),
            ("nodes/prose-2", "q"),
            ("concept-tree", "t"),
            ("A.1/007", "seven"),
            ("Part_5,_B/2", "x"),
            ("Part_5,_B/3", "y"),
            ("5.30/1", "z"),
        ];
        let shown = show(&all).unwrap().unwrap();
        let names: Vec<&str> = shown.lines().skip(2).map(|line| line.split(' ').next().unwrap()).collect();
        let expected = [
            "5.3/2,4..6",
            "nodes/prose-1..2",
            "nodes/requirement-1",
            "concept-tree",
            "A.1/007",
            "Part_5,_B/2..3",
            "5.30/1",
        ];
        assert_eq!(names, expected);
        // A heading with commas is no list, whether or not its sentences have numbers.
        for (name, all) in [
            ("a/b:_C,_D/1..2", vec!["a/b:_C,_D/1", "a/b:_C,_D/2"]),
            ("a/b:_C,_D,_line_3,5", vec!["a/b:_C,_D,_line_3", "a/b:_C,_D,_line_5"]),
        ] {
            assert_eq!(range(name).unwrap(), all);
        }
        assert!(!is_range("a/b:_C,_D/1") && !is_range("a/b:_C,_D,_line_3") && is_range("5.3/1,a"));
        let of = |other: Option<(&str, &str)>| {
            let words = |name: &str| {
                let own = all.iter().find(|(own, _)| *own == name).map(|(_, words)| *words);
                let other = other.filter(|(own, _)| *own == name).map(|(_, words)| words);
                other.or(own).filter(|words| !words.is_empty()).map(str::to_string)
            };
            still(&shown, &words).unwrap()
        };
        let whole: BTreeSet<String> = all.iter().map(|(name, _)| name.to_string()).collect();
        assert_eq!(of(None), whole);
        // One with other words, or one that is gone, has its whole line looked at again.
        for other in [("5.3/5", "other"), ("5.3/5", "")] {
            let left: BTreeSet<String> =
                whole.iter().filter(|name| !name.starts_with("5.3/")).cloned().collect();
            assert_eq!(of(Some(other)), left);
        }
        assert_eq!(show(&[]).unwrap(), None);
        assert!(show(&[("a/1,2", "x")]).is_err());
        for wrong in ["5.3/2\n", "5.3/2 12\n", "5.3/2 zzzzzzzzzzzzzzzz\n"] {
            assert!(still(&format!("# x\n{wrong}"), &|_| None).is_err(), "{wrong}");
        }
    }

    /// spec 004 FR25: a file is for the version that the project goes by, a name in it has to be one of a sentence, and a space in a name is written with `_`.
    #[test]
    fn what_was_looked_at_is_of_a_version() {
        let line = |name: &str| format!("{name} 0000000000000000\n");
        let tree = Tree::of(&[
            ("spec-data/a/1/seen.txt", &line("1/1..2")),
            ("spec-data/a/2/seen.txt", &line("1/3..4")),
            ("subprojects/b/spec-data/b/1/seen.txt", &format!("{}{}", line("Part_5/1"), "1/9\n")),
            ("spec-data/a/2/marks.txt", "1/1 reader\n"),
        ]);
        let version = |name: &str| (name != "c").then(|| if name == "a" { "2" } else { "1" }.to_string());
        let seen = Seen::of(&tree, &version);
        assert!(seen.has("a", "1/3") && !seen.has("a", "1/1") && !seen.has("c", "1/3"));
        assert!(seen.has("b", "Part 5/1") && !seen.has("b", "Part 5/2"));
        let there = BTreeMap::from([("a", BTreeSet::from(["1/3"])), ("c", BTreeSet::from(["1/1"]))]);
        let found: Vec<String> = seen.wrong(&there).iter().map(ToString::to_string).collect();
        assert_eq!(found.len(), 2, "{found:?}");
        assert!(
            found[0].starts_with("subprojects/b/spec-data/b/1/seen.txt:2: `1/9` has no number"),
            "{found:?}"
        );
        assert!(found[1].starts_with("spec-data/a/2/seen.txt:1: a has no `1/4`"), "{found:?}");
    }
}
