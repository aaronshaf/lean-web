//! The files that `fonts-tables take` writes into `spec-data/opentype/<version>/` and `gen` reads: what the pages give formally, the rows
//! of every table that describes a structure, and those of every table that gives numbers a meaning. The files of `spec-data/cff/` have the
//! rows of Adobe's notes in the same form.
//!
//! ```text
//! gpos | GPOS Header, version 1.0
//!   uint16 | majorVersion | is 1
//!   Offset16 | scriptListOffset | to ScriptList table | from GPOS table
//! ```

use std::collections::BTreeMap;
use std::fmt::Write as _;

use anyhow::{Context as _, Result, ensure};

/// A table of a page: its page and its caption.
pub type Place = (String, String);
/// The rows of tables, each as cells: a type and a name, for an offset what is there and from where it counts, both in the words of the
/// page, and for a version with a major part the numbers that the page has for it; or a number or a tag, and what it stands for.
pub type Tables = BTreeMap<Place, Vec<Vec<String>>>;

const HEAD: &str = "# Rows of the tables on the pages of the OpenType specification, written by `fonts-tables take` and not by hand (spec 064 FR23).\n\
    # Not under the license of the rest of the repository: see LICENSE.md.\n";

/// The words before the cells behind the type and the name.
fn marks(row: &[String]) -> &'static [&'static str] {
    match () {
        () if is_offset(&row[0]) => &["to ", "from "],
        () if is_version(&row[0], &row[1]) => &["is "],
        () => &[],
    }
}

/// The text of a file with these tables, in their order.
pub fn text(tables: &[(Place, Vec<Vec<String>>)]) -> String {
    let mut out = HEAD.to_string();
    for ((page, caption), rows) in tables {
        let _ = writeln!(out, "\n{}", format!("{page} | {caption}").trim_end());
        for row in rows {
            let _ = write!(out, "  {}", row[..2].join(" | "));
            for (mark, cell) in marks(row).iter().zip(&row[2..]).filter(|(_, cell)| !cell.is_empty()) {
                let _ = write!(out, " | {mark}{cell}");
            }
            // A row of a type without a name ends with nothing.
            out.truncate(out.trim_end().len());
            out.push('\n');
        }
    }
    out
}

/// The tables that a file has.
pub fn tables(text: &str) -> Result<Tables> {
    let mut found = Tables::new();
    let mut open: Option<Place> = None;
    let is_said = |line: &str| !line.is_empty() && !line.starts_with('#');
    for (line, number) in text.lines().zip(1..).filter(|(line, _)| is_said(line)) {
        if let Some(line) = line.strip_prefix("  ") {
            let place = open.as_ref().with_context(|| format!("line {number} is under no table"))?;
            found.get_mut(place).expect("it was put there").push(row(line));
        } else {
            let place = place(line).with_context(|| format!("line {number}"))?;
            ensure!(
                found.insert(place.clone(), Vec::new()).is_none(),
                "line {number}: `{line}` is there twice"
            );
            open = Some(place);
        }
    }
    Ok(found)
}

/// `<page> | <caption>`: a table that stands under the title of its page has no caption.
pub fn place(line: &str) -> Result<Place> {
    let (page, caption) = line.split_once(" |").context("a place is `<page> | <caption>`")?;
    Ok((page.to_string(), caption.trim_start().to_string()))
}

fn row(line: &str) -> Vec<String> {
    let mut row: Vec<String> =
        line.split(" |").map(|cell| cell.strip_prefix(' ').unwrap_or(cell).to_string()).collect();
    let marks = marks(&row);
    if !marks.is_empty() {
        let marked = row.split_off(2);
        let after = |mark: &str| marked.iter().find_map(|cell| cell.strip_prefix(mark)).unwrap_or_default();
        row.extend(marks.iter().map(|mark| after(mark).to_string()));
    }
    row
}

/// `Offset16`, and not `GlyphIdOffsetPair`, which is a record.
pub fn is_offset(type_: &str) -> bool {
    type_.starts_with("Offset")
}

/// A version with a major part, which has to be known to who reads the structure: `majorVersion`, and `Version16Dot16` with it in its upper
/// half. A version that is one number is none: it says as much as a minor one.
pub fn is_version(type_: &str, name: &str) -> bool {
    name == "majorVersion" || type_ == "Version16Dot16"
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR23: the rows of `take` are read as they were, and a line that belongs to nothing is refused.
    #[test]
    fn taken_rows_are_read() {
        let place = |caption: &str| ("head".to_string(), caption.to_string());
        let rows = |rows: &[&[&str]]| -> Vec<Vec<String>> {
            rows.iter().map(|row| row.iter().map(|cell| (*cell).to_string()).collect()).collect()
        };
        let own = [
            (
                place("B table"),
                rows(&[
                    &["Offset16", "a", "A table, or B", "B table"],
                    &["Offset32", "b", "", "head table"],
                    &["uint16", "majorVersion", "2"],
                    &["Version16Dot16", "version", ""],
                ]),
            ),
            (
                place(""),
                rows(&[
                    &["uint16", "n"],
                    &["Offset16", "c", "C", ""],
                    &["Offset16", "(reserved)", "", ""],
                    &["Tag", ""],
                ]),
            ),
        ];
        let text = text(&own);
        assert_eq!(text.lines().filter(|line| line.ends_with(' ')).count(), 0);
        let read = tables(&text).unwrap();
        assert_eq!(read, own.into_iter().collect());
        for bad in ["  uint16 | n\n", "head | a\nhead | a\n", "head\n"] {
            assert!(tables(bad).is_err(), "{bad}");
        }
    }
}
