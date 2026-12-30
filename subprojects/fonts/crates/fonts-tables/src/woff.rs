//! The two tables of WOFF 2.0 that its decoder looks something up in: the tags that have a number (§4.1), and the 128 ways to write how far a point is from the
//! one before it (§5.2). `take` writes their rows into `woff2.txt`, and `gen` makes `Gen/Woff.lean` from it.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, ensure};

const HEAD: &str = "\
# The two tables of WOFF 2.0 that a decoder needs, written by `fonts-tables take` and not by hand (spec 064 FR12).
# Not under the license of the rest of the repository: see LICENSE.md.
";

const MODULE: &str = "\
/-! # Tables of WOFF 2.0

Written by `fonts-tables gen` from what `woff2.txt` has of the text, and not by hand. -/

namespace Fonts.Woff.Two

/-- \"Known Table Tags\" (WOFF 2.0 §4.1): the tag that each number stands for. 63 says that a tag follows. -/
def knownTags : Array String :=
";

/// The cells of the rows of the table behind a caption, without marks. An empty cell has what stands above it.
pub fn rows(page: &str, caption: &str) -> Result<Vec<Vec<String>>> {
    let from = page.find(caption).with_context(|| format!("no table `{caption}`"))?;
    let end = page[from..].find("</table>").with_context(|| format!("`{caption}` has no end"))?;
    let mut above: Vec<String> = Vec::new();
    let mut out = Vec::new();
    for row in page[from..from + end].split("<tr").skip(1) {
        let mut cells = Vec::new();
        for cell in row.split("<td").skip(1) {
            let inner = cell.split_once('>').context("a cell without its bracket")?.1;
            let inner = inner.split("</td").next().unwrap_or_default();
            let mut text = String::new();
            let mut is_mark = false;
            for c in inner.chars() {
                match c {
                    '<' => is_mark = true,
                    '>' => is_mark = false,
                    _ if !is_mark => text.push(c),
                    _ => {}
                }
            }
            cells.push(text.split_whitespace().collect::<Vec<_>>().join(" "));
        }
        if cells.is_empty() {
            continue;
        }
        for (at, cell) in cells.iter_mut().enumerate() {
            if cell.is_empty() {
                *cell = above
                    .get(at)
                    .cloned()
                    .with_context(|| format!("an empty cell of `{caption}` has nothing above it"))?;
            }
        }
        above.clone_from(&cells);
        out.push(cells);
    }
    Ok(out)
}

/// What `woff2.txt` has of a page.
pub fn take(page: &str) -> Result<String> {
    let mut out = HEAD.to_string();
    let mut tags: Vec<(usize, String)> = Vec::new();
    for row in rows(page, "Known Table Tags</th>")? {
        ensure!(row.len() % 2 == 0, "a row of tags without a pair");
        for pair in row.chunks(2) {
            tags.push((
                pair[0].parse().with_context(|| format!("`{}` is no number", pair[0]))?,
                pair[1].clone(),
            ));
        }
    }
    tags.sort();
    ensure!(
        tags.len() == 64 && tags.iter().enumerate().all(|(at, (number, _))| at == *number),
        "the tags are not 0 to 63"
    );
    out += "\nKnown Table Tags\n";
    for (number, tag) in &tags {
        let _ = writeln!(out, "  {number} | {tag}");
    }
    let triplets = rows(page, "Triplet Encoding</th>")?;
    ensure!(triplets.len() == 128, "{} triplets, not 128", triplets.len());
    out += "\nTriplet Encoding\n";
    for (at, row) in triplets.iter().enumerate() {
        ensure!(
            row.len() == 8 && row[0] == at.to_string(),
            "row {at} of the triplets is `{}`",
            row.join(" | ")
        );
        let _ = writeln!(out, "  {}", row.join(" | "));
    }
    Ok(out)
}

/// The module of the rows.
pub fn module(text: &str) -> Result<String> {
    let part = |name: &str| -> Result<Vec<Vec<&str>>> {
        let from = text.find(&format!("\n{name}\n")).with_context(|| format!("no rows of `{name}`"))?;
        let rows = text[from + name.len() + 2..].lines().take_while(|line| line.starts_with("  "));
        Ok(rows.map(|row| row.trim().split(" | ").collect()).collect())
    };
    let mut out = MODULE.to_string();
    let tags: Vec<String> = part("Known Table Tags")?
        .iter()
        .map(|row| format!("\"{:<4}\"", if row[0] == "63" { "" } else { row[1] }))
        .collect();
    let lines: Vec<String> = tags.chunks(12).map(|line| line.join(", ")).collect();
    let _ = write!(out, "  #[{}]\n\n", lines.join(",\n    "));
    out += "/-- \"Triplet Encoding\" (WOFF 2.0 §5.2): for each number the bytes with those of the flag, the bits of x and of y, what is added to both, and whether they are below 0. A\nrow without a value has 0 for it. -/\n";
    out += "def triplets : Array (Nat × Nat × Nat × Nat × Nat × Bool × Bool) :=\n";
    let number = |cell: &str| if cell == "N/A" { "0".to_string() } else { cell.to_string() };
    let sign = |cell: &str| -> Result<&str> {
        match cell {
            "+" | "N/A" => Ok("false"),
            "-" => Ok("true"),
            other => anyhow::bail!("`{other}` is no sign"),
        }
    };
    let mut rows = Vec::new();
    for row in part("Triplet Encoding")? {
        ensure!(row.len() == 8, "a triplet of {} cells", row.len());
        let numbers: Vec<String> = row[1..6].iter().map(|cell| number(cell)).collect();
        rows.push(format!("({}, {}, {})", numbers.join(", "), sign(row[6])?, sign(row[7])?));
    }
    let lines: Vec<String> = rows.chunks(4).map(|line| line.join(", ")).collect();
    let _ = write!(out, "  #[{}]\n\nend Fonts.Woff.Two\n", lines.join(",\n    "));
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR12: an empty cell of a table has what the one above it has, and the numbers are complete.
    #[test]
    fn empty_cells_have_what_is_above() {
        let page = "<caption>T</caption><tr><th>a</th></tr><tr><td>0</td><td><b>x</b></td></tr><tr><td>1</td><td>\n</td></tr></table>";
        assert_eq!(rows(page, "T</caption").unwrap(), [["0", "x"], ["1", "x"]]);
        assert!(rows("<caption>T</caption><tr><td></td></tr></table>", "T</caption").is_err());
        assert!(take(page).is_err());
    }
}
