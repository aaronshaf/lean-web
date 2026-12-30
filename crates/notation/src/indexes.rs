//! The tables of the Encoding Standard as Lean (spec 020 FR1): the encodings with their names and labels (§4.2), and the indexes (§5, §9), which are files beside
//! the page. The page says which encoding has which file, so nothing here lists them.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context, Result, ensure};

use crate::edition;
use notation::whatwg::{Element, Node};

/// The text whose tables these are.
pub const TEXT: &str = "encoding";

/// The index whose entries are the first ones of ranges, which is asked in another way than the others (§5).
const RANGES: &str = "index-gb18030-ranges";

/// A cell: its words, and what its links lead to.
struct Cell {
    words: String,
    links: Vec<String>,
}

/// The tables of the page by the heading that they stand under, each with its rows; a cell of several rows is in each of them.
fn tables(element: &Element, heading: &mut String, out: &mut BTreeMap<String, Vec<Vec<Cell>>>) {
    for node in &element.children {
        let Node::Element(child) = node else { continue };
        if matches!(child.name.as_str(), "h1" | "h2" | "h3" | "h4" | "h5" | "h6") {
            *heading = child.attribute("id").to_string();
        }
        match child.name.as_str() {
            "table" => rows(child, &mut Vec::new(), out.entry(heading.clone()).or_default()),
            _ => tables(child, heading, out),
        }
    }
}

fn rows(table: &Element, above: &mut Vec<(usize, Element)>, out: &mut Vec<Vec<Cell>>) {
    for node in &table.children {
        let Node::Element(child) = node else { continue };
        if child.name != "tr" {
            rows(child, above, out);
            continue;
        }
        let mut own = child.children.iter().filter_map(|node| match node {
            Node::Element(cell) => Some(cell),
            Node::Text(_) => None,
        });
        let mut cells: Vec<(usize, Element)> = Vec::new();
        loop {
            match above.get(cells.len()).filter(|(more, _)| *more > 0) {
                Some((more, cell)) => cells.push((more - 1, cell.clone())),
                None => match own.next() {
                    Some(cell) => {
                        cells.push((cell.attribute("rowspan").parse().unwrap_or(1) - 1, cell.clone()))
                    }
                    None => break,
                },
            }
        }
        out.push(cells.iter().map(|(_, cell)| read(cell)).collect());
        *above = cells;
    }
}

fn read(cell: &Element) -> Cell {
    fn walk(element: &Element, out: &mut Cell) {
        for node in &element.children {
            match node {
                Node::Text(text) => out.words.push_str(text),
                // The cell of windows-1252 has a note in it, which is no part of the name.
                Node::Element(child) if notation::whatwg::is_a_note(child) => {}
                Node::Element(child) => {
                    let link = child.attribute(if child.name == "dfn" { "id" } else { "href" });
                    if matches!(child.name.as_str(), "a" | "dfn") {
                        out.links.push(link.trim_start_matches('#').to_string());
                    }
                    walk(child, out);
                }
            }
        }
    }
    let mut out = Cell { words: String::new(), links: Vec::new() };
    walk(cell, &mut out);
    out.words = out.words.split_whitespace().collect::<Vec<_>>().join(" ");
    out
}

/// The entries of an index: each line that is no comment has a pointer and a code point in it.
fn entries(text: &str) -> Result<Vec<(u32, u32)>> {
    let mut out: Vec<(u32, u32)> = Vec::new();
    for line in text.lines().map(str::trim).filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let mut parts = line.split_whitespace();
        let (pointer, point) = (parts.next().unwrap_or_default(), parts.next().unwrap_or_default());
        let point = point.strip_prefix("0x").with_context(|| format!("no code point in `{line}`"))?;
        let one = (pointer.parse()?, u32::from_str_radix(point, 16)?);
        ensure!(out.last().is_none_or(|last| last.0 < one.0), "the pointers are not in order at `{line}`");
        out.push(one);
    }
    ensure!(!out.is_empty(), "an index without entries");
    Ok(out)
}

/// The module with all of it. `value_of` gives the enumerated value that stands for a definition of the text.
pub fn module(
    page: &Element,
    directory: &Path,
    value_of: impl Fn(&str) -> Option<String>,
    namespace: &str,
) -> Result<String> {
    let value = |id: &str| value_of(id).with_context(|| format!("no value for the definition `{id}`"));
    let mut all = BTreeMap::new();
    tables(page, &mut String::new(), &mut all);
    let table = |heading: &str| all.get(heading).with_context(|| format!("no table under `{heading}`"));

    // §4.2: a name and one label in each row.
    let (mut names, mut labels) = (BTreeMap::new(), Vec::new());
    for row in table("names-and-labels")? {
        let [name, label] = row.as_slice() else { continue };
        let (Some(id), Some(text)) =
            (name.links.first(), label.words.strip_prefix('"').and_then(|text| text.strip_suffix('"')))
        else {
            continue;
        };
        names.insert(value(id)?, name.words.clone());
        labels.push((text.to_string(), value(id)?));
    }
    let known: BTreeSet<&String> = labels.iter().map(|(label, _)| label).collect();
    ensure!(known.len() == labels.len() && !labels.is_empty(), "a label is there twice, or there is none");
    ensure!(known.iter().all(|label| **label == label.to_ascii_lowercase()), "a label has a capital letter");

    // §5 and §9: an index and its file in each row. A single-byte encoding is the name of its index.
    let (mut indexes, mut ranges): (Vec<(String, String)>, Option<String>) = (Vec::new(), None);
    for row in table("indexes")?.iter().chain(table("legacy-single-byte-encodings")?) {
        let [name, file, ..] = row.as_slice() else { continue };
        let (Some(id), Some(file)) = (name.links.first(), file.links.first()) else { continue };
        match id.as_str() {
            RANGES => ranges = Some(file.clone()),
            _ => indexes.push((value(id)?, file.clone())),
        }
    }
    let ranges = ranges.context("no index with ranges")?;
    let of_file =
        |file: &str| entries(&edition::read(&directory.join(file))?).with_context(|| format!("in {file}"));

    let mut out =
        String::from("-- Generated by `cargo xtask gen` from the Encoding Standard. Do not edit.\n");
    out.push_str(
        "import Ecma.Notation.Name\nimport Ecma.Notation.Utf16\nimport EcmaEngine.Unicode.Table\n\n",
    );
    out.push_str("/-! The encodings with their names and labels, and the indexes, as the text and its files have them. -/\n\n");
    let _ = write!(
        out,
        "namespace {namespace}.Indexes\n\nopen Ecma EcmaEngine.Unicode\n\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 16777216\n"
    );
    let mut written: BTreeMap<&str, usize> = BTreeMap::new();
    for (_, file) in &indexes {
        if written.contains_key(file.as_str()) {
            continue;
        }
        let n = written.len();
        let all = of_file(file)?;
        let points: BTreeMap<u32, Vec<u32>> =
            all.iter().map(|(pointer, point)| (*pointer, vec![*point])).collect();
        let mut pointers: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
        for (pointer, point) in &all {
            pointers.entry(*point).or_default().push(*pointer);
        }
        let _ = write!(
            out,
            "\n/-- `{file}`: the code point of each pointer. -/\ndef points{n} : Table :=\n  {}\n\n/-- `{file}`: the pointers of each code point, in order. -/\ndef pointers{n} : Table :=\n  {}\n",
            unicode::lean::table(&points),
            unicode::lean::table(&pointers)
        );
        written.insert(file, n);
    }
    out.push_str("\n/-- Each index with the code points of its pointers and the pointers of its code points. -/\ndef indexes : List (Name × Table × Table) := [\n");
    let lines: Vec<String> = indexes
        .iter()
        .map(|(name, file)| {
            let n = written[file.as_str()];
            format!("  (n%{name:?}, points{n}, pointers{n})")
        })
        .collect();
    let _ = writeln!(out, "{}]", lines.join(",\n"));
    let pairs: Vec<String> =
        of_file(&ranges)?.iter().map(|(pointer, point)| format!("({pointer}, {point:#x})")).collect();
    let _ = writeln!(
        out,
        "\n/-- `{ranges}`: the first pointer of each range and its code point. -/\ndef ranges : List (Nat × Nat) := [\n  {}]",
        pairs.chunks(12).map(|chunk| chunk.join(", ")).collect::<Vec<_>>().join(",\n  ")
    );
    let lines: Vec<String> =
        names.iter().map(|(value, name)| format!("  (n%{value:?}, u%{name:?})")).collect();
    let _ = writeln!(
        out,
        "\n/-- The encodings, each with its name. -/\ndef names : List (Name × Utf16) := [\n{}]",
        lines.join(",\n")
    );
    let lines: Vec<String> =
        labels.iter().map(|(label, value)| format!("  (u%{label:?}, n%{value:?})")).collect();
    let _ = writeln!(
        out,
        "\n/-- The labels, each with its encoding. -/\ndef labels : List (Utf16 × Name) := [\n{}]",
        lines.join(",\n")
    );
    let _ = write!(out, "\nend {namespace}.Indexes\n");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 020 FR1: an index has the pointers and the code points of its file, and a file with a line that is no entry is refused.
    #[test]
    fn an_index_is_read_line_by_line() {
        let text = "# Date: 2024\n\n   0\t0x0080\t\n  36\t0x20AC\tx (y)\n";
        assert_eq!(entries(text).unwrap(), [(0, 0x80), (36, 0x20AC)]);
        assert!(
            entries("1\tx").is_err() && entries("2\t0x1\n1\t0x2").is_err() && entries("# only\n").is_err()
        );
    }

    /// spec 020 FR1: a cell of several rows says its words in each of them, without a note that stands in it, and a definition is known by its id.
    #[test]
    fn a_cell_of_several_rows_is_in_each() {
        let page = notation::whatwg::page(
            "<h2 id=a>A</h2><table><tr><td rowspan=2><a href=#x>X</a><p class=note>See <a href=#z>below</a>.</p><td>\"<code>p</code>\"<tr><td>\"q\"<tr><td><dfn id=y>Y</dfn><td>r</table>",
        )
        .unwrap();
        let mut all = BTreeMap::new();
        tables(&page, &mut String::new(), &mut all);
        let shown: Vec<String> = all["a"]
            .iter()
            .map(|row| {
                row.iter()
                    .map(|cell| format!("{}[{}]", cell.words, cell.links.join(" ")))
                    .collect::<Vec<_>>()
                    .join("|")
            })
            .collect();
        assert_eq!(shown, ["X[x]|\"p\"[]", "X[x]|\"q\"[]", "Y[y]|r[]"]);
    }
}
