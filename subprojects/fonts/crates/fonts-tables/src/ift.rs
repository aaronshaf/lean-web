//! What Incremental Font Transfer has in tables that Lean needs: how many children a node of a set of characters has (§5.3.3), the formats of patches (§6.1), the features that shapers use
//! without being asked (Appendix A), and the examples of its URL templates (§5.3.4). `take` writes the rows into `ift.txt`, and `gen` makes `Gen/Incremental.lean` from it.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};

use crate::woff::rows;

const HEAD: &str = "\
# The tables of Incremental Font Transfer that Lean needs, written by `fonts-tables take` and not by hand (spec 064 FR25).
# Not under the license of the rest of the repository: see LICENSE.md.
";

/// The tables: what stands in front of each on the page, how many cells its rows have, and which of them are taken.
const TABLES: [(&str, usize, &[usize]); 5] = [
    ("Branch Factor Encoding</dfn>", 4, &[0, 1, 2, 3]),
    ("The following format numbers are used", 3, &[0, 1, 2]),
    ("Layout Features used by Default in Shapers", 2, &[0, 1]),
    ("Some example inputs and the corresponding expansions", 4, &[0, 1, 2, 3]),
    ("In the following examples expansion is expected to fail", 4, &[0, 1, 2, 3]),
];

/// What `ift.txt` has of the page.
pub fn take(page: &str) -> Result<String> {
    let mut out = HEAD.to_string();
    for (caption, cells, taken) in TABLES {
        let _ = write!(out, "\n{}\n", name(caption));
        for row in rows(page, caption)? {
            ensure!(row.len() == cells, "a row of `{caption}` has {} cells: {}", row.len(), row.join(" | "));
            let _ = writeln!(
                out,
                "  {}",
                taken.iter().map(|at| row[*at].as_str()).collect::<Vec<_>>().join(" | ")
            );
        }
    }
    Ok(out)
}

fn name(caption: &str) -> &str {
    caption.split('<').next().unwrap_or(caption)
}

/// The rows of a table in `ift.txt`.
fn part<'a>(text: &'a str, caption: &str) -> Result<Vec<Vec<&'a str>>> {
    let heading = format!("\n{}\n", name(caption));
    let from = text.find(&heading).with_context(|| format!("no rows of `{caption}`"))? + heading.len();
    Ok(text[from..]
        .lines()
        .take_while(|line| line.starts_with("  "))
        .map(|row| row.trim().split(" | ").collect())
        .collect())
}

/// Bytes that are written as an array of C: numbers, and letters between quotation marks.
fn bytes(cell: &str) -> Result<String> {
    let inner = cell
        .strip_prefix('[')
        .and_then(|cell| cell.strip_suffix(']'))
        .with_context(|| format!("`{cell}` is no array"))?;
    let of = |item: &str| -> Result<u32> {
        let item = item.trim();
        if let Some(letter) = item.strip_prefix('\'').and_then(|item| item.strip_suffix('\'')) {
            let mut letters = letter.chars();
            return match (letters.next(), letters.next()) {
                (Some(letter), None) => Ok(letter as u32),
                _ => bail!("`{item}` is not one letter"),
            };
        }
        match item.strip_prefix("0x") {
            Some(digits) => Ok(u32::from_str_radix(digits, 16)?),
            None => item.parse().with_context(|| format!("`{item}` is no number")),
        }
    };
    let all = inner.split(", ").map(of).collect::<Result<Vec<_>>>()?;
    Ok(format!("[{}]", all.iter().map(u32::to_string).collect::<Vec<_>>().join(", ")))
}

/// The module of the rows.
pub fn module(text: &str) -> Result<String> {
    let [branches, formats, features, examples, failing] = TABLES.map(|(caption, ..)| part(text, caption));
    let mut out = "/-! # Tables of Incremental Font Transfer\n\nWritten by `fonts-tables gen` from what `ift.txt` has of the text, and not by hand. -/\n\nnamespace Fonts.Incremental\n\n".to_string();
    out += "/-- \"Branch Factor Encoding\" (§5.3.3): how many children a node has and how high a tree can be, by the number in the two lowest bits of the header. -/\ndef branches : List (Nat × Nat) := [";
    let mut all = Vec::new();
    for (at, row) in branches?.iter().enumerate() {
        ensure!(
            row[0].parse::<usize>()? * 2 + row[1].parse::<usize>()? == at,
            "the branch factors are not in the order of their bits"
        );
        all.push(format!("({}, {})", row[2], row[3]));
    }
    out += &all.join(", ");
    out += "]\n\n/-- \"Formats Summary\" (§6.1): the number of each format, its name, and what its patches invalidate. -/\ndef formats : List (Nat × String × String) := [";
    let all: Vec<String> = formats?
        .iter()
        .map(|row| {
            let name =
                row[1].rsplit_once(|c: char| c.is_ascii_digit()).map_or(row[1], |(_, name)| name).trim();
            format!("({}, \"{name}\", \"{}\")", row[0], row[2])
        })
        .collect();
    out += &all.join(", ");
    out += "]\n\n/-- \"Layout Features used by Default in Shapers\" (Appendix A). -/\ndef shaperFeatures : List String := [\n";
    let all: Vec<String> = features?.iter().map(|row| format!("\"{:<4}\"", row[0])).collect();
    ensure!(all.iter().all(|tag| tag.len() == 6), "a feature whose tag is longer than 4 letters");
    out += &all.chunks(16).map(|line| format!("  {}", line.join(", "))).collect::<Vec<_>>().join(",\n");
    out += "]\n\n/-- The examples of URL templates (§5.3.4): the template, the identifier as a number or as bytes, and the address that comes out, or that none does. -/\ndef templateExamples : List (List Nat × (Nat ⊕ List Nat) × Option String) := [\n";
    let mut all = Vec::new();
    for (rows, works) in [(examples?, true), (failing?, false)] {
        for row in rows {
            let id = match row[2] {
                "Integer" => format!(".inl {}", row[1].replace(',', "")),
                "String" => format!(".inr {}", bytes(row[1])?),
                other => bail!("`{other}` is no kind of an identifier"),
            };
            let end = if works { format!("some \"{}\"", row[3]) } else { "none".to_string() };
            all.push(format!("  ({}, {id}, {end})", bytes(row[0])?));
        }
    }
    out += &all.join(",\n");
    out += "]\n\nend Fonts.Incremental\n";
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR25: letters, numbers and hexadecimal ones of an array, and nothing else.
    #[test]
    fn arrays_of_c_are_read() {
        assert_eq!(bytes("[4, 'f', '/', 0x85]").unwrap(), "[4, 102, 47, 133]");
        for wrong in ["4, 5", "['ab']", "[x]"] {
            assert!(bytes(wrong).is_err(), "{wrong}");
        }
    }
}
