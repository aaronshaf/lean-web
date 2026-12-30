//! What the reader does not read of a web standard yet, as a numbered list, and what somebody says that it means (spec 002 FR18).
//!
//! `web todo <standard>` writes the list to `target/todo/<standard>.tsv`, and `web todo <standard> <from> <to>` prints a part of it.
//! A sentence that comes several times is there once. A step with several sentences has a letter for each that is not read.
//! `web say <standard> <part> <file>` takes lines `<number> <notation>` or `<number><letter> <notation>`, and puts each into
//! `phrasebook-<part>.txt` as a phrase with the sentence as its words. What is general belongs into the phrasebook by hand.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use anyhow::{Context, Result, bail, ensure};

use crate::parse;
use crate::term::Term;

/// One entry of the list.
pub struct Todo {
    pub id: String,
    pub place: String,
    pub text: String,
    /// The sentences that are not read, each with the words where its readings end.
    pub lost: Vec<(String, String)>,
    /// How many steps are under it.
    pub under: usize,
    /// What its links mean.
    pub meant: String,
}

fn file(standard: &str) -> PathBuf {
    PathBuf::from("target/todo").join(format!("{standard}.tsv"))
}

/// Write the list: each sentence once, with how often it comes.
pub fn write(standard: &str, entries: Vec<Todo>) -> Result<()> {
    let mut order: Vec<Todo> = Vec::new();
    let mut known: BTreeMap<String, usize> = BTreeMap::new();
    let mut times: Vec<usize> = Vec::new();
    for entry in entries {
        match known.get(&entry.text) {
            Some(&at) => times[at] += 1,
            None => {
                known.insert(entry.text.clone(), order.len());
                times.push(1);
                order.push(entry);
            }
        }
    }
    let mut out = String::new();
    for (i, (entry, times)) in order.iter().zip(&times).enumerate() {
        let Todo { id, place, text, lost, under, meant } = entry;
        out += &format!(
            "{i}\t\t{id}\t{place}\t{times}\t{under}\t{text}\t{}\t{meant}\n",
            lost.first().map_or("", |(_, at)| at)
        );
        if lost.len() > 1 || lost.first().is_some_and(|(sentence, _)| sentence != text) {
            for (n, (sentence, at)) in lost.iter().enumerate() {
                out += &format!("{i}\t{}\t{id}\t{place}\t{times}\t{under}\t{sentence}\t{at}\t\n", letter(n));
            }
        }
    }
    let path = file(standard);
    std::fs::create_dir_all(path.parent().expect("it is in a directory"))?;
    std::fs::write(&path, out)?;
    println!(
        "{standard}: {} steps are not read, {} different ones: {}",
        times.iter().sum::<usize>(),
        order.len(),
        path.display()
    );
    Ok(())
}

fn letter(n: usize) -> String {
    char::from_u32(u32::from(b'a') + n as u32 % 26).map(String::from).unwrap_or_default()
}

fn rows(standard: &str) -> Result<Vec<Vec<String>>> {
    let path = file(standard);
    let text = std::fs::read_to_string(&path)
        .with_context(|| format!("no {}: `web todo {standard}` writes it", path.display()))?;
    Ok(text.lines().map(|line| line.split('\t').map(str::to_string).collect()).collect())
}

/// Print the entries from one number to another, or those of the algorithms whose id has the words.
pub fn show(standard: &str, range: &[&str]) -> Result<()> {
    let rows = rows(standard)?;
    let numbers: Option<(usize, usize)> = match range {
        [from, to] => from.parse().ok().zip(to.parse().ok()),
        _ => None,
    };
    let mut last = String::new();
    let mut shown: BTreeSet<&str> = BTreeSet::new();
    // The sentences of each step that are not read, by their letters.
    let mut parts: BTreeMap<&str, Vec<(&str, &str)>> = BTreeMap::new();
    for row in rows.iter().filter(|row| !row[1].is_empty()) {
        parts.entry(&row[0]).or_default().push((&row[1], &row[6]));
    }
    for row in rows.iter().filter(|row| row[1].is_empty()) {
        let [number, _, id, place, times, under, text, at, meant] = row.as_slice() else {
            bail!("not a line of the list: {row:?}")
        };
        let is_wanted = match numbers {
            Some((from, to)) => (from..to).contains(&number.parse()?),
            None => range.iter().any(|words| id.contains(words)),
        };
        if !is_wanted {
            continue;
        }
        if *id != last {
            println!("## {id}");
            last.clone_from(id);
        }
        let times = if times == "1" { String::new() } else { format!("×{times} ") };
        let under = if under == "0" { "" } else { " …" };
        // A step with several sentences has a letter in front of each that is not read.
        let mut text = text.clone();
        for (letter, sentence) in parts.get(number.as_str()).into_iter().flatten() {
            if let Some(at) = text.find(sentence) {
                text.insert_str(at, &format!("⟨{letter}⟩"));
            }
        }
        // Where the reader stopped, in a long one.
        let at = if parts.contains_key(number.as_str()) || text.len() < 90 {
            String::new()
        } else {
            format!(" ⟶ {at}")
        };
        println!("{number} [{place}] {times}{text}{under}{at}");
        let new: Vec<&str> = meant.split("; ").filter(|one| !one.is_empty() && shown.insert(one)).collect();
        if !new.is_empty() {
            println!("    {}", new.join("; "));
        }
    }
    Ok(())
}

/// Put what the lines of a file say into the phrasebook of a part.
///
/// An alias has to be in the sentence or defined by the step, or have a `!` in front of the line that says it comes from the steps before. When the
/// text has the sentence several times, `!!` says that it does so everywhere.
pub fn say(
    standard: &str,
    book: &std::path::Path,
    answers: &str,
    known_names: &BTreeSet<String>,
) -> Result<()> {
    let rows = rows(standard)?;
    let words: BTreeMap<String, &str> =
        rows.iter().map(|row| (format!("{}{}", row[0], row[1]), row[6].as_str())).collect();
    let mut problems = Vec::new();
    // Operations that nothing defines yet.
    let mut new: BTreeMap<String, String> = BTreeMap::new();
    let mut entries: Vec<(String, String)> = Vec::new();
    for line in std::fs::read_to_string(answers)?
        .lines()
        .filter(|line| !line.trim().is_empty() && !line.starts_with('#'))
    {
        let (line, is_from_before) = line.strip_prefix('!').map_or((line, false), |rest| (rest, true));
        let (line, is_so_everywhere) = line.strip_prefix('!').map_or((line, false), |rest| (rest, true));
        let (number, meaning) =
            line.split_once(' ').with_context(|| format!("`<number> <notation>`: {line}"))?;
        let Some(sentence) = words.get(number) else {
            problems.push(format!("{number}: the list has no such number"));
            continue;
        };
        match parse::line(meaning) {
            Ok((step, _)) => {
                let mut calls = BTreeSet::new();
                called(&step, &mut calls);
                let unknown: Vec<&String> =
                    calls.iter().filter(|name| !known_names.contains(*name)).collect();
                if !unknown.is_empty() {
                    new.entry(format!("{unknown:?}")).or_insert_with(|| number.to_string());
                }
                let mut lines = [crate::term::Line::of(step)];
                let aliases = crate::aliases::undefined(&[], &mut lines);
                let strange: Vec<&String> = aliases
                    .iter()
                    .filter(|alias| {
                        !sentence.contains(&format!("_{alias}_"))
                            && !["thisObject", "givenValue"].contains(&alias.as_str())
                            && !crate::bulk::IMPLIED.contains(&alias.as_str())
                    })
                    .collect();
                if !strange.is_empty() && !is_from_before {
                    problems.push(format!("{number}: {strange:?} are not in the sentence\n  {sentence}"));
                    continue;
                }
                // The words get this meaning wherever the text has them.
                let times: usize = rows
                    .iter()
                    .filter(|row| row[6] == **sentence)
                    .map(|row| row[4].parse().unwrap_or(1))
                    .sum();
                if !strange.is_empty() && times > 1 && !is_so_everywhere {
                    problems.push(format!("{number}: {strange:?} come from the steps before, and the text says it {times} times: give the whole step its meaning\n  {sentence}"));
                    continue;
                }
                entries.push((meaning.to_string(), sentence.to_string()));
            }
            Err(e) => problems.push(format!("{number}: {e:#}\n  {sentence}")),
        }
    }
    let mut out = std::fs::read_to_string(book)
        .unwrap_or_else(|_| format!("# What sentences of `{standard}` say, one by one.\n"));
    let known: Vec<String> =
        out.lines().filter_map(|line| line.strip_prefix("  ")).map(str::to_string).collect();
    out += "\n[line]\n";
    let mut added = 0;
    for (meaning, sentence) in entries {
        if known.contains(&sentence) {
            problems.push(format!("the phrasebook has it already: {sentence}"));
            continue;
        }
        added += 1;
        out += &format!("{meaning}\n  {sentence}\n");
    }
    if added > 0 {
        std::fs::write(book, out)?;
    }
    println!("{added} sentences are in {}", book.display());
    if !new.is_empty() {
        println!(
            "nothing defines yet: {}",
            new.iter().map(|(names, at)| format!("{names} ({at})")).collect::<Vec<_>>().join(", ")
        );
    }
    ensure!(problems.is_empty(), "{} are not:\n{}", problems.len(), problems.join("\n"));
    Ok(())
}

/// The operations that a term calls.
fn called(term: &Term, out: &mut BTreeSet<String>) {
    if let Term::Node("call", parts) = term {
        out.insert(parts[0].text().to_string());
    }
    term.parts().iter().for_each(|part| called(part, out));
}
