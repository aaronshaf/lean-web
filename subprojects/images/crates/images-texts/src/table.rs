//! Tables as they stand in the paragraphs of `page`: read into their cells and printed again, line by line.
//!
//! ```text
//! +---+---+
//! | Name | Size |
//! +===+===+
//! | Red x | 4 bytes |
//! +---+---+
//! | Color type 0 ||
//! +===+===+
//! ```
//!
//! A row of titles has a double line below it. A cell that goes over two columns ends with two bars, and one that goes on in the next row
//! has `^^` there. A bar in a cell is `\|`.

use anyhow::{Context as _, Result, ensure};
use rfc_text::pages::Paragraph;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Table {
    pub rows: Vec<Row>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    /// Whether all of its cells are titles.
    pub is_title: bool,
    pub cells: Vec<Cell>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cell {
    /// Its lines, with a line break between them.
    pub text: String,
    /// How many columns it goes over.
    pub columns: usize,
}

/// What stands in a row for a cell of the row above that goes on.
pub const GOES_ON: &str = "^^";

/// A bar in a cell, and how it is written so that it ends none.
const BAR: (&str, &str) = ("|", "\\|");
/// The same for a moment in which it is no bar.
const HIDDEN: &str = "\u{1}";

impl Row {
    pub fn of(is_title: bool, cells: &[&str]) -> Row {
        let cell = |text: &&str| Cell { text: (*text).to_string(), columns: 1 };
        Row { is_title, cells: cells.iter().map(cell).collect() }
    }

    /// The texts of its cells.
    pub fn texts(&self) -> Vec<&str> {
        self.cells.iter().map(|cell| cell.text.as_str()).collect()
    }

    pub fn width(&self) -> usize {
        self.cells.iter().map(|cell| cell.columns).sum()
    }

    fn lines(&self) -> Vec<String> {
        let texts: Vec<Vec<String>> = self
            .cells
            .iter()
            .map(|cell| cell.text.lines().map(|line| line.replace(BAR.0, BAR.1)).collect())
            .collect();
        let height = texts.iter().map(Vec::len).max().unwrap_or(0).max(1);
        let line = |i: usize| {
            let cells = self.cells.iter().zip(&texts).map(|(cell, lines)| {
                let text = lines.get(i).filter(|text| !text.is_empty());
                let text = text.map(|text| format!(" {text}")).unwrap_or_default();
                format!("{text} {}", "|".repeat(cell.columns))
            });
            format!("|{}", cells.collect::<String>())
        };
        (0..height).map(line).collect()
    }
}

impl Table {
    /// The table that a paragraph draws.
    pub fn read(paragraph: &Paragraph) -> Result<Table> {
        let is_rule = |line: &str| line.starts_with('+') && line.chars().all(|c| "+-=".contains(c));
        let mut lines = paragraph.lines.iter().map(String::as_str);
        ensure!(lines.next().is_some_and(is_rule), "a table begins with a line of its box");
        let (mut rows, mut open) = (Vec::new(), Vec::new());
        for line in lines {
            if is_rule(line) {
                ensure!(!open.is_empty(), "two lines of the box have no row between them");
                rows.push(Row { is_title: line.contains('='), cells: row(&std::mem::take(&mut open))? });
            } else {
                open.push(line);
            }
        }
        ensure!(open.is_empty() && !rows.is_empty(), "a table ends with a line of its box");
        let table = Table { rows };
        let width = table.rows[0].width();
        ensure!(table.rows.iter().all(|row| row.width() == width), "the rows have different widths");
        ensure!(table.print() == paragraph.lines, "the table is printed as {:#?}", table.print());
        Ok(table)
    }

    /// Its lines.
    pub fn print(&self) -> Vec<String> {
        let width = self.rows.first().map_or(0, Row::width);
        let rule = |is_title: bool| format!("+{}", if is_title { "===+" } else { "---+" }.repeat(width));
        let rows = self.rows.iter().flat_map(|row| row.lines().into_iter().chain([rule(row.is_title)]));
        [rule(false)].into_iter().chain(rows).collect()
    }

    /// The rows below a row with these titles.
    pub fn below(&self, titles: &[&str]) -> Result<Vec<Vec<&str>>> {
        let (first, rest) = self.rows.split_first().context("a table without rows")?;
        ensure!(
            first.is_title && first.texts() == titles,
            "the titles are {:?}, and not {titles:?}",
            first.texts()
        );
        rows(rest)
    }

    /// The rows of a table without titles.
    pub fn rows(&self) -> Result<Vec<Vec<&str>>> {
        rows(&self.rows)
    }
}

/// Rows that have no titles, and whose cells have one column each.
fn rows(rows: &[Row]) -> Result<Vec<Vec<&str>>> {
    let is_plain = |row: &Row| !row.is_title && row.cells.iter().all(|cell| cell.columns == 1);
    ensure!(rows.iter().all(is_plain), "a row in the middle of the table is one of titles");
    Ok(rows.iter().map(Row::texts).collect())
}

/// The cells of the lines of a row.
fn row(lines: &[&str]) -> Result<Vec<Cell>> {
    let mut found: Vec<Cell> = Vec::new();
    for (n, line) in lines.iter().enumerate() {
        let line = line.replace(BAR.1, HIDDEN);
        let mut rest = line.strip_prefix('|').with_context(|| format!("`{line}` is no line of a row"))?;
        let mut i = 0;
        while !rest.is_empty() {
            let (text, after) = rest.split_once('|').with_context(|| format!("`{line}` ends in a cell"))?;
            let bars = after.len() - after.trim_start_matches('|').len();
            let cell = Cell { text: text.trim().replace(HIDDEN, BAR.0), columns: 1 + bars };
            rest = &after[bars..];
            match found.get_mut(i) {
                Some(above) if n > 0 => {
                    ensure!(above.columns == cell.columns, "`{line}` has other cells than the line above it");
                    if !cell.text.is_empty() {
                        above.text += "\n";
                        above.text += &cell.text;
                    }
                }
                _ => {
                    ensure!(n == 0, "`{line}` has more cells than the line above it");
                    found.push(cell);
                }
            }
            i += 1;
        }
        ensure!(i == found.len(), "`{line}` has fewer cells than the line above it");
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    const DRAWN: &str = "+---+---+\n| Name | Size |\n+===+===+\n| Color type 0 ||\n| (first) ||\n+===+===+\n| a \\| b | 4 bytes |\n+---+---+\n\
                         | ^^ | |\n| | of c |\n+---+---+";

    fn paragraph(text: &str) -> Paragraph {
        Paragraph::of(text.lines().map(str::to_string).collect())
    }

    /// spec 066 FR18, spec 003 FR8: a table is read into its cells and printed as it is, with lines in cells and cells over two columns.
    #[test]
    fn tables_have_cells() {
        let table = Table::read(&paragraph(DRAWN)).unwrap();
        let widths: Vec<usize> = table.rows.iter().map(|row| row.cells.len()).collect();
        assert_eq!(widths, [2, 1, 2, 2]);
        assert_eq!(table.rows[1].cells[0], Cell { text: "Color type 0\n(first)".into(), columns: 2 });
        assert_eq!(table.rows[2].texts(), ["a | b", "4 bytes"]);
        assert!(table.rows[0].is_title && table.rows[1].is_title && !table.rows[2].is_title);
        assert!(table.rows().is_err() && table.below(&["Name", "Size"]).is_err());
    }

    /// spec 066 FR18: what a table does not have is refused: a bar too few, two lines without a row, an open end.
    #[test]
    fn other_drawings_are_refused() {
        for (from, to) in [
            ("| Name | Size |", "| Name | Size"),
            ("| Name | Size |", "| Name | Size | More |"),
            ("| (first) ||", "| (first) |"),
            ("| Name | Size |\n", ""),
            ("| a \\| b |", "|  a \\| b |"),
            ("\n| | of c |\n+---+---+", "\n| | of c |"),
            ("+---+---+\n| Name", "| Name"),
        ] {
            assert!(DRAWN.contains(from), "{from}");
            assert!(Table::read(&paragraph(&DRAWN.replacen(from, to, 1))).is_err(), "{to}");
        }
    }
}
