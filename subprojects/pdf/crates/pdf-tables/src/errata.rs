//! What the corrections of ISO 32000-2 do that say something instead of standing in the text, and what its remarks are (`errata.txt`).

use std::collections::{BTreeMap, BTreeSet};
use std::ops::RangeInclusive;

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::edits::{Edit, Run};
use pdf_text::structure::Tagged;

use crate::grammars::{self, Rule};

/// What is said of the corrections of ISO 32000-2.
pub const ALL: &str = include_str!("errata.txt");

/// How the corrections begin that say what to do, and what stands in the parentheses at the end of one that says how something looks. One
/// that does has to be in the list.
const SPEAKING: [&str; 10] =
    ["Replace ", "Append ", "Insert ", "Add ", "Make ", "Move ", "Correct ", "Change ", "Change/", "EDITOR"];
const LOOKS: [&str; 9] = [
    "bold",
    "italic",
    "superscript",
    "subscript",
    "insert ",
    "missing ",
    "separated ",
    "digit ",
    "perspective",
];

/// What a remark says that a table has.
#[derive(Clone, Debug, PartialEq)]
pub enum Change {
    /// A row, behind the one with a key or at the end: the cells.
    Row { table: String, behind: Option<String>, cells: Vec<String>, object: u32 },
    /// Every entry came with this version.
    Since { table: String, version: String },
    /// The table is in this clause.
    Clause { table: String, clause: String },
    /// A row, by its number from 1, is several: of each cell the paragraph that it has, by the cell and the paragraph in it.
    Torn { table: String, row: usize, rows: Vec<Vec<Option<(usize, usize)>>> },
    /// A paragraph is two: the row, the cell, the paragraph, and the word that the second one begins with, from 1.
    Cut { table: String, at: [usize; 4] },
    /// What a cell has is the rest of another one: the row and the cell of both, from 1.
    Rest { table: String, from: [usize; 2], of: [usize; 2] },
}

/// What the remarks say.
#[derive(Debug, Default)]
pub struct Remarks {
    /// What they change in tables.
    pub changes: Vec<Change>,
    /// The tables whose head is another one where they go on.
    pub heads: BTreeSet<String>,
    /// The pages, from 1, whose last paragraph goes on on the next one, where no word there says so.
    pub goes_on: BTreeSet<usize>,
    /// Those that put something into the text that is in no table, by the number of their object: sentences with what they say, and grammars.
    pub sentences: Vec<(u32, String)>,
    pub grammars: Vec<(u32, Rule)>,
}

/// The lines below `[name]`, but for those that are empty or comments.
fn part<'a>(errata: &'a str, name: &str) -> Result<Vec<&'a str>> {
    let mut lines = errata.lines().skip_while(|line| line.strip_prefix('[') != Some(&format!("{name}]")));
    ensure!(lines.next().is_some(), "errata.txt has no `[{name}]`");
    let own = lines.take_while(|line| !line.starts_with('['));
    Ok(own.filter(|line| !line.is_empty() && !line.starts_with('#')).collect())
}

/// Do what the corrections say that say what to do, and sort the remarks.
pub fn apply(tagged: &mut Tagged, errata: &str) -> Result<Remarks> {
    let pages = part(errata, "no structure")?;
    let strays: Vec<String> = tagged.strays().keys().map(|page| (page + 1).to_string()).collect();
    ensure!(
        strays == pages,
        "there is text without structure on the pages {strays:?}, and errata.txt has {pages:?}"
    );
    let mut corrections = lines(&part(errata, "corrections")?)?;
    let mut undone = Vec::new();
    for edit in &mut tagged.edits {
        let what = corrections.remove(&edit.object);
        let words = edit.words();
        ensure!(
            what.is_some() || !speaks(&words),
            "the correction {} says something: errata.txt has no line for it",
            edit.object
        );
        for one in what.unwrap_or_default().split(", ").filter(|one| !one.is_empty()) {
            if one == "not done" {
                undone.push(edit.object);
            } else {
                change(edit, one).with_context(|| format!("errata.txt: {} {one}", edit.object))?;
            }
        }
    }
    undone.into_iter().for_each(|object| tagged.undo(object));
    ensure!(
        corrections.is_empty(),
        "errata.txt has corrections that the text has not: {:?}",
        corrections.keys()
    );
    let mut listed = lines(&part(errata, "remarks")?)?;
    let heads = part(errata, "other heads")?.into_iter().map(str::to_string).collect();
    let goes_on = part(errata, "goes on")?.into_iter().map(str::parse).collect::<Result<_, _>>()?;
    let changes = part(errata, "torn rows")?.into_iter();
    let changes = changes.map(|line| torn(line).with_context(|| format!("errata.txt: `{line}`")));
    let cuts = part(errata, "new paragraphs")?.into_iter();
    let cuts = cuts.map(|line| cut(line).with_context(|| format!("errata.txt: `{line}`")));
    let rests = part(errata, "torn cells")?.into_iter();
    let rests = rests.map(|line| rest(line).with_context(|| format!("errata.txt: `{line}`")));
    let mut found = Remarks {
        heads,
        goes_on,
        changes: changes.chain(cuts).chain(rests).collect::<Result<_>>()?,
        ..Remarks::default()
    };
    for remark in &tagged.remarks {
        let what = listed.remove(&remark.object);
        let what =
            what.with_context(|| format!("errata.txt has no line for the remark {}", remark.object))?;
        let mut words = what.split(' ');
        let kind = words.next().unwrap_or_default();
        match (kind, words.collect::<Vec<_>>().as_slice()) {
            ("note" | "editors" | "reference" | "page", []) => {}
            ("text", []) => found.sentences.push((remark.object, remark.text.clone())),
            ("grammar", []) => {
                let file = remark.file.as_deref().context("a grammar without its file")?;
                let rule = grammars::read(std::str::from_utf8(file)?);
                let rule = rule.with_context(|| format!("the file of the remark {}", remark.object))?;
                found.grammars.push((remark.object, rule));
            }
            ("row", ["of", table, behind @ ..]) => {
                let cells = row(&remark.text).with_context(|| format!("the remark {}", remark.object))?;
                let behind = behind.split_first().map(|(_, key)| key.join(" "));
                found.changes.push(Change::Row {
                    table: (*table).to_string(),
                    behind,
                    cells,
                    object: remark.object,
                });
            }
            ("page", ["of", table, "in", clause]) => {
                found
                    .changes
                    .push(Change::Clause { table: (*table).to_string(), clause: (*clause).to_string() });
            }
            ("since", [version, "in", table]) => {
                found
                    .changes
                    .push(Change::Since { table: (*table).to_string(), version: (*version).to_string() });
            }
            _ => bail!("errata.txt: nobody knows `{what}`"),
        }
    }
    ensure!(listed.is_empty(), "errata.txt has remarks that the text has not: {:?}", listed.keys());
    Ok(found)
}

fn lines(all: &[&str]) -> Result<BTreeMap<u32, String>> {
    let mut found = BTreeMap::new();
    for line in all {
        let (number, what) = line.split_once(' ').with_context(|| format!("errata.txt: `{line}`"))?;
        let old = found.insert(number.parse()?, what.to_string());
        ensure!(old.is_none(), "errata.txt has {number} twice");
    }
    Ok(found)
}

/// `295:4.3.6:24`
fn cut(line: &str) -> Result<Change> {
    let (table, at) = line.split_once(':').context("no place")?;
    let at = at.split(['.', ':']).map(str::parse).collect::<Result<Vec<usize>, _>>()?;
    let at = at.try_into().ok().context("it is not four numbers")?;
    Ok(Change::Cut { table: table.to_string(), at })
}

/// `377 24.1 22.1`
fn rest(line: &str) -> Result<Change> {
    let [table, from, of] = line.split(' ').collect::<Vec<_>>()[..] else { bail!("it is not three words") };
    let cell = |cell: &str| -> Result<[usize; 2]> {
        let (row, cell) = cell.split_once('.').context("a row without a cell")?;
        Ok([row.parse()?, cell.parse()?])
    };
    Ok(Change::Rest { table: table.to_string(), from: cell(from)?, of: cell(of)? })
}

/// `377 32 1.1 2.1 / - 2.2`
fn torn(line: &str) -> Result<Change> {
    let mut words = line.splitn(3, ' ');
    let mut next = || words.next().context("it is too short");
    let (table, row, rows) = (next()?.to_string(), next()?.parse()?, next()?);
    let cell = |cell: &str| match cell {
        "-" => Ok(None),
        _ => {
            let (cell, paragraph) = cell.split_once('.').context("a cell without a paragraph")?;
            Ok(Some((cell.parse()?, paragraph.parse()?)))
        }
    };
    let rows = rows.split(" / ").map(|row| row.split(' ').map(cell).collect()).collect::<Result<_>>()?;
    Ok(Change::Torn { table, row, rows })
}

/// Whether a correction says what to do or how it looks.
fn speaks(words: &str) -> bool {
    let end = words.trim_end().strip_suffix(')').and_then(|words| words.rsplit_once('('));
    SPEAKING.iter().any(|word| words.starts_with(word))
        || end.is_some_and(|(_, inside)| LOOKS.iter().any(|word| inside.contains(word)))
}

fn change(edit: &mut Edit, what: &str) -> Result<()> {
    let number = |text: &str| text.parse::<usize>().with_context(|| format!("`{text}` is no number"));
    match what {
        "nothing" => edit.text.clear(),
        "inside a word" => edit.is_part = true,
        "paragraph" => {
            let gap = Run { text: "\n\n".to_string(), ..Run::default() };
            edit.text.insert(0, gap.clone());
            edit.text.push(gap);
        }
        "but the remark" => {
            let words = edit.words();
            let from = words.rfind('(').context("it has no parentheses")?;
            ensure!(words.trim_end().ends_with(')'), "it has no parentheses at its end");
            keep(edit, 0..=words[..from].trim_end().chars().count().saturating_sub(1));
        }
        _ if what.starts_with("lines from ") => keep_lines(edit, number(&what[11..])?..=usize::MAX)?,
        _ if what.starts_with("line ") => {
            let one = number(&what[5..])?;
            keep_lines(edit, one..=one)?;
        }
        _ => bail!("nobody knows what that is"),
    }
    Ok(())
}

/// Only some of its lines, which count from 1. One without letters does not count.
fn keep_lines(edit: &mut Edit, lines: RangeInclusive<usize>) -> Result<()> {
    let words: Vec<char> = edit.words().chars().collect();
    let is_end = |c: char| matches!(c, '\r' | '\n' | '\u{2028}');
    let (mut from, mut to) = (None, 0);
    let mut line = 0;
    for (at, c) in words.iter().enumerate().filter(|(_, c)| !c.is_whitespace()) {
        let begins = words[..at].iter().rev().find(|before| is_end(**before) || !before.is_whitespace());
        line += usize::from(begins.is_none_or(|before| is_end(*before)));
        if lines.contains(&line) {
            from.get_or_insert(at);
            to = at;
        }
        let _ = c;
    }
    keep(edit, from.context("it has fewer lines")?..=to);
    Ok(())
}

/// Only some of its characters.
fn keep(edit: &mut Edit, characters: RangeInclusive<usize>) {
    let mut at = 0;
    for run in &mut edit.text {
        run.text = run
            .text
            .chars()
            .filter(|_| {
                at += 1;
                characters.contains(&(at - 1))
            })
            .collect();
    }
    edit.text.retain(|run| !run.text.is_empty());
}

/// The cells of a row that a remark describes: `Key: … Type: … Value: …`, each on a line of its own.
fn row(text: &str) -> Result<Vec<String>> {
    let mut cells: Vec<String> = Vec::new();
    for line in text
        .lines()
        .flat_map(|line| line.split(['\r', '\u{2028}']))
        .map(str::trim)
        .filter(|line| !line.is_empty())
    {
        let titles: &[&str] = match cells.len() {
            0 => &["Key:", "Parameter:"],
            1 => &["Type:"],
            2 => &["Value:"],
            _ => &[],
        };
        if let Some(rest) = titles.iter().find_map(|title| line.strip_prefix(title)) {
            cells.push(rest.trim().to_string());
        } else if let Some(last) = cells.last_mut() {
            last.push(' ');
            last.push_str(line);
        }
    }
    ensure!(cells.len() == 3, "it has no row");
    Ok(cells)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn done(text: &str, what: &str) -> String {
        let runs = text.split('~').map(|text| Run { text: text.to_string(), ..Run::default() }).collect();
        let mut edit = Edit {
            object: 1,
            subject: String::new(),
            page: 0,
            struck: Vec::new(),
            text: runs,
            at: None,
            is_before: false,
            is_part: false,
            state: String::new(),
        };
        what.split(", ").for_each(|one| change(&mut edit, one).unwrap());
        edit.words()
    }

    /// spec 070 FR3: of a correction that says what to do, only what stands in the text is put in.
    #[test]
    fn corrections_do_what_they_say() {
        assert_eq!(done("Do this:\r\rone ~two\rthree", "lines from 2"), "one two\rthree");
        assert_eq!(done("one\rA remark.", "line 1"), "one");
        assert_eq!(done("a (b) c ~(in red)", "but the remark"), "a (b) c");
        assert_eq!(done("(in red)", "nothing"), "");
        assert_eq!(done("Do this:\rone (in red)", "lines from 2, but the remark, paragraph"), "\n\none\n\n");
    }

    /// spec 070 FR3: one that says what to do is known by its words, so that none is put into the text unseen.
    #[test]
    fn what_speaks_is_known() {
        assert!(speaks("Replace all of it:\rone") && speaks("one (bold face)") && speaks("A (digit 1)"));
        assert!(!speaks("one (see 7.8)") && !speaks("Replacement of one"));
    }

    /// spec 070 FR3: a remark can have a whole row.
    #[test]
    fn a_remark_has_a_row() {
        let cells = row("Add this:\rKey: Ab\rType: name or\rarray\r\rValue: (Free) One.\rTwo.").unwrap();
        assert_eq!(cells, ["Ab", "name or array", "(Free) One. Two."]);
        assert!(row("Key: Ab\rType: name").is_err());
    }
}
