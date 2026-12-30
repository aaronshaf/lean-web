//! `cargo xtask mark` (spec 006 FR15): marks for the many sentences of a text that ask for nothing, by rules that somebody writes while reading it. About half of what a
//! text says explains something or introduces what stands under it, and texts repeat themselves: each of HTML's elements has the same box.
//!
//! Whoever marks a text reads the next sentences that no rule is about, some three hundred at a time, writes rules for them into a file, and starts the command again:
//! nothing that somebody has looked at comes a second time. The file stands outside of the repository, which has the marks themselves (`crates/units`). A line of it is
//!
//! ```text
//! D := out what a server does is a choice
//! 5.3/2 R
//! 5.3/4..9 R
//! 1.1* R
//! [Accessibility considerations:] A
//! = The following example* => R
//! ! A lid of a box* => A
//! 5.4/1 ?
//! ```
//!
//! a short name for a mark beside those of `SHORT`, as `R` is `reader`; a sentence, some that stand behind each other, or all whose names begin so, but `1.1*` is not `1.10`;
//! all that stands under a heading with these words, up to the next one that has a rule, if only `.`; and what has these words, where `*` is anything: `=` is for prose, and
//! `!` for what asks for something in so many
//! words, which a pattern would hit too easily. `?` is for a sentence that somebody has looked at and that does something: it stays open. A name is stronger than words,
//! words than a heading, and that than the beginning of a name; among rules of a kind the last one holds.
//!
//! The marks follow from the rules: one that these made and that no rule makes any more goes away. What they made stands beside them, in `<rules>.made`. Any other mark
//! stays, and only a rule with the name of its sentence takes its place.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::PathBuf;

use anyhow::{Context as _, Result, bail, ensure};

use crate::cli::{Args, Verdict};
use crate::coverage::{self, grouped};
use crate::generate;
use crate::repo::Repo;

/// What leaves a sentence open that somebody has looked at.
const OPEN: &str = "?";

/// What a heading has whose sentences each have a rule of their own: it only ends what stands under the one before it.
const END: &str = ".";

/// What needs one letter, for it is there by the hundred. A file of rules can have more of them.
const SHORT: [(&str, &str); 7] = [
    ("R", "reader"),
    ("H", "head"),
    ("A", "out it asks something of authors, and nothing of who reads what they make"),
    ("S", "out it says how standards are to be written"),
    ("C", "out it says what others may consider"),
    ("U", "out it is about a user interface, which no program can see"),
    (
        "T",
        "out it asks something of tools that check or write documents, or of user agents that are no browser",
    ),
];

/// The mark of what has none, and what takes one away.
const NONE: &str = "-";

/// How many sentences are shown that no rule is about, and how many letters of each.
const NEXT: usize = 300;
const LETTERS: usize = 300;

/// How many letters stand under a mark, and of how many sentences that a pattern has caught anew the beginnings are shown.
const BEGINNING: usize = 72;
const SHOWN: usize = 3;

/// A sentence as its reader lists it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Sentence<'a> {
    name: &'a str,
    kind: &'a str,
    waits: &'a str,
    mark: &'a str,
    words: &'a str,
}

impl<'a> Sentence<'a> {
    fn read(line: &'a str) -> Result<Sentence<'a>> {
        let mut cells = line.splitn(5, '\t');
        let mut next = || {
            cells.next().with_context(|| format!("no sentence with its kind, state, mark and words: {line}"))
        };
        Ok(Sentence { name: next()?, kind: next()?, waits: next()?, mark: next()?, words: next()?.trim() })
    }

    /// Whether it can have a mark. A list of steps has an entry instead, and so has a helper.
    fn is_one(&self) -> bool {
        !["algorithm", "helper"].contains(&self.kind)
    }

    /// Whether nothing accounts for it yet: no comment, no reading and no mark.
    fn is_open(&self) -> bool {
        let is_open = |waits: &str| !waits.is_empty() && !waits.starts_with("a second reader");
        self.mark == NONE && !self.waits.starts_with('(') && self.waits.split("; ").any(is_open)
    }

    fn is_prose(&self) -> bool {
        self.kind == "prose"
    }

    fn beginning(&self, most: usize) -> &'a str {
        let Some((end, _)) = self.words.char_indices().nth(most) else { return self.words };
        self.words[..end].rsplit_once(' ').map_or(&self.words[..end], |(own, _)| own)
    }
}

/// What rules say, each with the number of its line.
#[derive(Debug, Default)]
struct Rules {
    names: BTreeMap<String, (usize, String)>,
    /// `5.3/4..9` with all that it names.
    ranges: Vec<(usize, String, Vec<String>)>,
    starts: Vec<(usize, String, String)>,
    headings: BTreeMap<String, (usize, String)>,
    /// For prose, and for what asks for something in so many words.
    prose: Vec<(usize, String, String)>,
    asked: Vec<(usize, String, String)>,
    /// The lines as they are written.
    lines: BTreeMap<usize, String>,
}

/// The rule that holds for a sentence: its line, what it gives, and whether it names the sentence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct By<'a> {
    at: usize,
    mark: &'a str,
    is_name: bool,
}

/// Whether words are those of a pattern, in which `*` is anything.
fn fits(pattern: &str, words: &str) -> bool {
    let mut parts = pattern.split('*');
    let first = parts.next().unwrap_or_default();
    let Some(mut rest) = words.strip_prefix(first) else { return false };
    let parts: Vec<&str> = parts.collect();
    let Some((last, middle)) = parts.split_last() else { return rest.is_empty() };
    for part in middle {
        let Some(at) = rest.find(part) else { return false };
        rest = &rest[at + part.len()..];
    }
    rest.ends_with(last)
}

/// Whether a name begins so. `1.1` is the beginning of `1.1/2` and of `1.1.3`, and not of `1.10`.
fn begins(name: &str, start: &str) -> bool {
    let is_digit = |text: Option<char>| text.is_some_and(|letter| letter.is_ascii_digit());
    name.strip_prefix(start)
        .is_some_and(|rest| !(is_digit(start.chars().next_back()) && is_digit(rest.chars().next())))
}

/// The names from `5.3/4` to `9`.
fn range(first: &str, last: &str) -> Option<Vec<String>> {
    let at = first.rfind(|letter: char| !letter.is_ascii_digit()).map_or(0, |at| at + 1);
    let (from, to) = (first[at..].parse::<usize>().ok()?, last.parse::<usize>().ok()?);
    (from <= to).then(|| (from..=to).map(|number| format!("{}{number}", &first[..at])).collect())
}

impl Rules {
    fn read(text: &str) -> Result<Rules> {
        let lines =
            || text.lines().enumerate().filter(|(_, line)| !line.trim().is_empty() && !line.starts_with('#'));
        let mut short: BTreeMap<&str, &str> = SHORT.iter().copied().collect();
        short.extend(lines().filter_map(|(_, line)| line.split_once(" := ")));
        let (mut rules, mut wrong) = (Rules::default(), Vec::new());
        for (i, line) in lines().filter(|(_, line)| !line.contains(" := ")) {
            rules.lines.insert(i + 1, line.to_string());
            if let Err(why) = rules.add(i + 1, line, &short) {
                wrong.push(format!("line {}: {why:#}", i + 1));
            }
        }
        ensure!(wrong.is_empty(), "{}", wrong.join("\n"));
        Ok(rules)
    }

    fn add(&mut self, at: usize, line: &str, short: &BTreeMap<&str, &str>) -> Result<()> {
        let split = |rest: &str, by: &str| -> Result<(String, String)> {
            let (about, mark) = rest.rsplit_once(by).with_context(|| format!("no mark: `{line}`"))?;
            let mark = short.get(mark).copied().unwrap_or(mark);
            // A word of one letter is a short name that nobody has given, and `.` is for headings.
            ensure!(
                mark == OPEN || mark.chars().count() > 1,
                "`{mark}` is no mark: `{mark} := <mark>` says what it is short for"
            );
            Ok((about.to_string(), mark.to_string()))
        };
        if let Some(rest) = line.strip_prefix("= ") {
            let (words, mark) = split(rest, " => ")?;
            self.prose.push((at, words, mark));
        } else if let Some(rest) = line.strip_prefix("! ") {
            let (words, mark) = split(rest, " => ")?;
            self.asked.push((at, words, mark));
        } else if let Some(rest) = line.strip_prefix('[') {
            let ends = rest.strip_suffix("] .").map(|words| (words.to_string(), END.to_string()));
            let (words, mark) = ends.map_or_else(|| split(rest, "] "), Ok)?;
            self.headings.insert(words, (at, mark));
        } else {
            let (name, rest) = line.split_once(' ').with_context(|| format!("no mark: `{line}`"))?;
            let (_, mark) = split(&format!("{name}\t{rest}"), "\t")?;
            if let Some(start) = name.strip_suffix('*') {
                self.starts.push((at, start.to_string(), mark));
            } else if let Some((first, last)) = name.split_once("..") {
                let names = range(first, last).with_context(|| format!("`{name}` is no range"))?;
                self.names.extend(names.iter().map(|name| (name.clone(), (at, mark.clone()))));
                self.ranges.push((at, name.to_string(), names));
            } else {
                self.names.insert(name.to_string(), (at, mark));
            }
        }
        Ok(())
    }

    /// The rule that holds for a sentence, which stands under a heading that has one, or under none.
    fn about(&self, sentence: &Sentence<'_>, heading: Option<&str>) -> Option<By<'_>> {
        fn one(at: usize, mark: &str) -> By<'_> {
            By { at, mark, is_name: false }
        }
        let by_words = if sentence.is_prose() { &self.prose } else { &self.asked };
        let words = by_words.iter().rev().find(|(_, words, _)| fits(words, sentence.words));
        let under = heading.and_then(|heading| self.headings.get(heading)).filter(|(_, mark)| *mark != END);
        let start = self.starts.iter().rev().find(|(_, start, _)| begins(sentence.name, start));
        let name = self.names.get(sentence.name).map(|(at, mark)| By { is_name: true, ..one(*at, mark) });
        name.or_else(|| words.map(|(at, _, mark)| one(*at, mark)))
            .or_else(|| under.map(|(at, mark)| one(*at, mark)))
            .or_else(|| start.map(|(at, _, mark)| one(*at, mark)))
    }
}

/// What rules make of a text.
#[derive(Debug, Default, PartialEq, Eq)]
struct Made<'a> {
    /// The marks that they give, those that are there already too.
    marks: BTreeMap<&'a str, &'a str>,
    /// What is another one than in the text: a new mark, or `-` for one that goes away.
    changes: Vec<(Sentence<'a>, &'a str)>,
    /// How many were looked at and stay open.
    seen: usize,
    /// Those that no rule is about.
    open: Vec<Sentence<'a>>,
    /// What each rule that does not name its sentence has caught that had no mark, by its line.
    caught: BTreeMap<usize, Vec<Sentence<'a>>>,
    /// The names in rules of which there is no sentence that nothing accounts for.
    idle: Vec<String>,
}

impl<'a> Made<'a> {
    /// `before` are the marks that rules have made before, by the names.
    fn of(rules: &'a Rules, sentences: &[Sentence<'a>], before: &BTreeMap<String, String>) -> Made<'a> {
        let mut made = Made::default();
        let mut used = BTreeSet::new();
        // The heading with a rule that the next sentences stand under, in its section.
        let mut under: Option<(&str, &str)> = None;
        for sentence in sentences.iter().filter(|sentence| sentence.is_one()) {
            let section = sentence.name.split('/').next().unwrap_or_default();
            if rules.headings.contains_key(sentence.words) {
                under = Some((section, sentence.words));
            }
            let is_under = |(own, heading): &(&str, &str)| {
                *own == section && *heading != sentence.words && sentence.is_prose()
            };
            let is_ours = before.get(sentence.name).is_some_and(|mark| mark == sentence.mark);
            let by = rules.about(sentence, under.filter(is_under).map(|(_, heading)| heading));
            let is_named = by.is_some_and(|by| by.is_name);
            // What a comment accounts for, or a mark that somebody has written by hand, is no rule's matter but that of one with its name.
            if !(sentence.is_open() || is_ours || is_named && sentence.mark != NONE) {
                continue;
            }
            if is_named {
                used.insert(sentence.name);
            }
            match by {
                None if is_ours => {
                    made.changes.push((*sentence, NONE));
                    made.open.push(*sentence);
                }
                None => made.open.push(*sentence),
                Some(By { mark: OPEN, .. }) => {
                    made.seen += 1;
                    if sentence.mark != NONE {
                        made.changes.push((*sentence, NONE));
                    }
                }
                Some(By { at, mark, is_name }) => {
                    made.marks.insert(sentence.name, mark);
                    if sentence.mark != mark {
                        made.changes.push((*sentence, mark));
                    }
                    if !is_name && sentence.mark == NONE {
                        made.caught.entry(at).or_default().push(*sentence);
                    }
                }
            }
        }
        let in_ranges: BTreeSet<&String> = rules.ranges.iter().flat_map(|(_, _, names)| names).collect();
        let is_idle = |name: &&String| !used.contains(name.as_str()) && !in_ranges.contains(name);
        made.idle.extend(rules.names.keys().filter(is_idle).cloned());
        let ranges = rules
            .ranges
            .iter()
            .filter(|(_, _, names)| !names.iter().any(|name| used.contains(name.as_str())));
        made.idle.extend(ranges.map(|(_, range, _)| range.clone()));
        made
    }

    /// The marks that change, as the reader of the text takes them, each with what this one wants to see under it for its words and their beginning.
    fn given(&self, under: &dyn Fn(&str, &str) -> Option<String>) -> String {
        let mut out = String::new();
        for (sentence, mark) in &self.changes {
            let _ = writeln!(out, "{} {mark}", sentence.name);
            if let Some(under) = under(sentence.words, sentence.beginning(BEGINNING)) {
                let _ = writeln!(out, "  {under}");
            }
        }
        out
    }

    /// What `<rules>.made` has.
    fn record(&self) -> String {
        self.marks.iter().map(|(name, mark)| format!("{name} {mark}\n")).collect()
    }

    /// What has become of it, for who writes the rules: how much, what the patterns have caught, and what comes next.
    fn show(&self, text: &str, rules: &Rules, from: Option<&str>, next: usize) -> Result<String> {
        let gone = self.changes.iter().filter(|(_, mark)| *mark == NONE).count();
        let mut out = format!(
            "{text}: {} marks by these rules, {} of them new or other ones; {gone} go away; {} were looked at and stay open; no rule is about {}\n",
            grouped(self.marks.len()),
            grouped(self.changes.len() - gone),
            grouped(self.seen),
            grouped(self.open.len())
        );
        for (at, caught) in &self.caught {
            let line = rules.lines.get(at).context("the rule stands in one of them")?;
            let _ = writeln!(out, "  line {at}, `{line}`: {} new", caught.len());
            // A pattern is too wide anywhere, and what stands under a heading goes too far at its end.
            let last = caught.last().filter(|_| caught.len() > SHOWN);
            for sentence in caught.iter().take(SHOWN).chain(last) {
                let _ = writeln!(out, "    {} {}", sentence.name, sentence.beginning(BEGINNING * 2));
            }
        }
        if !self.idle.is_empty() {
            let _ = writeln!(
                out,
                "  no such sentence, or one that something accounts for: {}",
                self.idle.join(", ")
            );
        }
        let mut open = self.open.iter();
        if let Some(from) = from {
            ensure!(
                open.any(|sentence| sentence.name == from),
                "no rule is about all but these, and `{from}` is none of them"
            );
        }
        let shown: Vec<_> = open.take(next).collect();
        if !shown.is_empty() {
            let _ = writeln!(
                out,
                "\nThe next {} that no rule is about, with `!` in front of what asks for something in so many words:",
                shown.len()
            );
        }
        for sentence in shown {
            let sign = if sentence.is_prose() { "" } else { "! " };
            let _ = writeln!(out, "{}\t{sign}{}", sentence.name, sentence.beginning(LETTERS));
        }
        Ok(out)
    }
}

pub fn mark(repo: &Repo, args: &Args) -> Result<Verdict> {
    let [text, file] = &args.positional[..] else { bail!("`mark <text> <rules>`") };
    let next = args.value("next").map_or(Ok(NEXT), str::parse).context("`--next` takes a number")?;
    let place = PathBuf::from(file);
    let written = std::fs::read_to_string(&place).with_context(|| format!("reading {file}"))?;
    let rules = Rules::read(&written).with_context(|| format!("in {file}"))?;
    let record = PathBuf::from(format!("{file}.made"));
    let before = if record.is_file() { std::fs::read_to_string(&record)? } else { String::new() };
    let before: BTreeMap<String, String> = before
        .lines()
        .filter_map(|line| line.split_once(' '))
        .map(|(name, mark)| (name.to_string(), mark.to_string()))
        .collect();
    // A mark can name generated Lean, and git has none of it.
    generate::write_silently(repo)?;
    let reader = coverage::Marker::of(repo, text)?;
    let list = reader.list()?;
    let sentences = list.lines().map(Sentence::read).collect::<Result<Vec<_>>>()?;
    let made = Made::of(&rules, &sentences, &before);
    let shown = made.show(text, &rules, args.value("from"), next)?;
    if !record.is_file() && sentences.iter().any(|sentence| sentence.mark != NONE) {
        println!(
            "{} is not there, so nobody knows which marks rules have made: those that are there stay, but where a rule names their sentence",
            record.display()
        );
    }
    if !made.changes.is_empty() {
        let given = repo.path("target/marks.txt");
        std::fs::create_dir_all(given.parent().context("a file is in a directory")?)?;
        std::fs::write(&given, made.given(&|words, beginning| reader.under(words, beginning)))?;
        reader.take(&given)?.iter().for_each(|line| println!("{line}"));
    }
    std::fs::write(&record, made.record()).with_context(|| format!("writing {}", record.display()))?;
    print!("{shown}");
    Ok(Verdict::Pass)
}

#[cfg(test)]
mod tests {
    use super::*;

    const LIST: &str = "\
1.1/1\tprose\tsomebody to look at it\t-\tA box is a thing.
1.1/2\trequirement\ta sentence that says what must be\t-\tA lid MUST be blue.
1.10/1\tprose\tsomebody to look at it\t-\tThe following example has a box.
1.10/2\tprose\tsomebody to look at it\t-\tThe following example has a lid, too.
2/1\tprose\tsomebody to look at it\t-\tFor authors:
2/2\tprose\tsomebody to look at it\t-\tUse a box.
2/3\trequirement\ta sentence that says what must be\t-\tA lid MUST be used.
2/4\tprose\t\t-\tA lid is a thing.
2/5\tprose\ta second reader\tNet.lid\tA lid is on a box.
2/6\tprose\t(it explains, and asks for nothing)\treader\tIt is so.
steps\talgorithm\ta table\t-\tTo open a box
";

    fn sentences(list: &str) -> Vec<Sentence<'_>> {
        list.lines().map(|line| Sentence::read(line).unwrap()).collect()
    }

    /// What rules make of a list, with what they had made before: the changes, what is open, and what was looked at.
    fn made(rules: &str, list: &str, before: &[(&str, &str)]) -> (Vec<String>, Vec<String>, usize) {
        let rules = Rules::read(rules).unwrap();
        let before = before.iter().map(|(name, mark)| (name.to_string(), mark.to_string())).collect();
        let sentences = sentences(list);
        let made = Made::of(&rules, &sentences, &before);
        let changes = made.changes.iter().map(|(sentence, mark)| format!("{} {mark}", sentence.name));
        (changes.collect(), made.open.iter().map(|own| own.name.to_string()).collect(), made.seen)
    }

    /// spec 006 FR15: each form of a rule is about the sentences that it says, the stronger one holds, and what nobody has looked at is what is left.
    #[test]
    fn rules_say_what_a_sentence_is() {
        let all = ["1.1/1", "1.1/2", "1.10/1", "1.10/2", "2/1", "2/2", "2/3"];
        assert_eq!(made("# nothing\n", LIST, &[]), (vec![], all.map(str::to_string).to_vec(), 0));
        let of = |rules: &str| made(rules, LIST, &[]).0;
        assert_eq!(of("1.1/1 R\n"), ["1.1/1 reader"]);
        assert_eq!(of("1.10/1..2 R\n1.10/2 H\n"), ["1.10/1 reader", "1.10/2 head"]);
        // The beginning of a number is no number.
        assert_eq!(of("1.1* R\n"), ["1.1/1 reader", "1.1/2 reader"]);
        // Words are those of prose, unless the rule says that it is for the others.
        assert_eq!(of("= The following example* => R\n"), ["1.10/1 reader", "1.10/2 reader"]);
        assert_eq!(of("= A lid MUST* => R\n"), [""; 0]);
        assert_eq!(of("! A lid MUST* used. => out so\n"), ["2/3 out so"]);
        // What stands under a heading, but not what asks for something there.
        assert_eq!(of("D := out a server does it\n[For authors:] D\n"), ["2/2 out a server does it"]);
        assert_eq!(
            of("[For authors:] A\n"),
            ["2/2 out it asks something of authors, and nothing of who reads what they make"]
        );
        assert_eq!(of("[For authors:] H\n[Use a box.] .\n1.10/1 R\n"), ["1.10/1 reader"]);
        // A name, words, a heading, a beginning; and the last of a kind.
        let strong = "2* H\n[For authors:] text x\n= Use* => R\n= Use a* => choice\n2/2 issue y\n";
        for (gone, mark) in [
            ("none", "issue y"),
            ("2/2 ", "choice"),
            ("= Use a", "reader"),
            ("= Use", "text x"),
            ("[", "head"),
        ] {
            let rules: String = strong
                .lines()
                .filter(|line| *line != gone)
                .fold(String::new(), |out, line| out + line + "\n");
            let kept: Vec<&str> = rules.lines().collect();
            let end = kept.iter().position(|line| line.starts_with(gone)).unwrap_or(kept.len());
            let first = if gone == "none" { kept.len() } else { end };
            let of = of(&(kept[..first].join("\n") + "\n"));
            assert!(of.contains(&format!("2/2 {mark}")), "{gone}: {of:?}");
        }
        let (changes, open, seen) = made("1.1/1 ?\n1.10* R\n2* R\n", LIST, &[]);
        assert_eq!((changes.len(), open, seen), (5, vec!["1.1/2".to_string()], 1));
        for (wrong, why) in [
            ("5.3/2\n", "no mark"),
            ("5.3/2 D\n", "`D := <mark>`"),
            ("5.3/2 .\n", "`.` is no mark"),
            ("5.3/9..2 R\n", "is no range"),
            ("= The words\n", "no mark"),
        ] {
            let error = format!("{:#}", Rules::read(&format!("# rules\n{wrong}")).unwrap_err());
            assert!(error.starts_with("line 2: ") && error.contains(why), "{wrong}: {error}");
        }
    }

    /// spec 006 FR15: marks follow from the rules, so one goes away that no rule makes any more. A mark of another hand stays, as long as no rule names its sentence, and
    /// what a comment accounts for needs none.
    #[test]
    fn marks_follow_from_their_rules() {
        let marked = LIST
            .replace("1.10/1\tprose\tsomebody to look at it\t-", "1.10/1\tprose\ta second reader\treader");
        let ours = [("1.10/1", "reader")];
        let of = |rules: &str, before: &[(&str, &str)]| made(rules, &marked, before);
        assert_eq!(of("1.10/1 R\n", &ours).0, [""; 0]);
        assert_eq!(of("1.10/1 H\n", &ours).0, ["1.10/1 head"]);
        let (changes, open, _) = of("# none\n", &ours);
        assert_eq!(changes, ["1.10/1 -"]);
        assert!(open.contains(&"1.10/1".to_string()));
        assert_eq!(of("1.10/1 ?\n", &ours).0, ["1.10/1 -"]);
        // Somebody else has marked it, or has changed the mark since.
        assert_eq!(of("# none\n", &[]).0, [""; 0]);
        assert_eq!(of("= The following* => H\n", &[("1.10/1", "head")]).0, ["1.10/2 head"]);
        assert_eq!(of("1.10/1 H\n", &[]).0, ["1.10/1 head"]);
        assert_eq!(made("2/4..5 R\n= A lid is* => R\n2/6 H\n", LIST, &[]).0, ["2/5 reader", "2/6 head"]);
        assert_eq!(made("= A lid is* => R\n", LIST, &[]).0, [""; 0]);
    }

    /// spec 006 FR15: who writes the rules sees what the patterns have caught, which names are about nothing, and the next sentences.
    #[test]
    fn what_rules_catch_is_shown() {
        let rules = Rules::read("= The following* => R\n9/1 R\n2/4..5 R\n9/2..3 R\n").unwrap();
        let sentences = sentences(LIST);
        let made = Made::of(&rules, &sentences, &BTreeMap::new());
        let shown = made.show("rfc1", &rules, Some("1.1/1"), 2).unwrap();
        for line in [
            "rfc1: 3 marks by these rules, 3 of them new or other ones; 0 go away; 0 were looked at and stay open; no rule is about 5",
            "  line 1, `= The following* => R`: 2 new",
            "    1.10/1 The following example has a box.",
            "  no such sentence, or one that something accounts for: 9/1, 9/2..3",
            "1.1/2\t! A lid MUST be blue.",
            "2/1\tFor authors:",
        ] {
            assert!(shown.lines().any(|own| own == line), "{line}\n{shown}");
        }
        assert!(!shown.contains("Use a box"), "{shown}");
        assert!(made.show("rfc1", &rules, Some("1.10/1"), 2).is_err());
        assert_eq!(made.given(&|_, _| None), "1.10/1 reader\n1.10/2 reader\n2/5 reader\n");
        let given = made.given(&|_, beginning| Some(beginning.to_string()));
        assert!(given.starts_with("1.10/1 reader\n  The following example has a box.\n"));
        assert_eq!(made.record(), "1.10/1 reader\n1.10/2 reader\n2/5 reader\n");
        // Also what stands under a heading or has the beginning of a name, with the last one that it has taken: where the heading ends nobody has said.
        let list: String =
            (1..=6).map(|i| format!("3/{i}\tprose\tsomebody to look at it\t-\tSentence {i}.\n")).collect();
        let sentences: Vec<_> = list.lines().map(|line| Sentence::read(line).unwrap()).collect();
        for (text, number) in [("[Sentence 1.] A", 5), ("3* R", 6)] {
            let rules = Rules::read(text).unwrap();
            let shown = Made::of(&rules, &sentences, &BTreeMap::new()).show("rfc1", &rules, None, 0).unwrap();
            assert!(shown.contains(&format!("  line 1, `{text}`: {number} new\n")), "{shown}");
            assert!(shown.ends_with("    3/6 Sentence 6.\n") && !shown.contains("    3/5 "), "{shown}");
        }
    }
}
