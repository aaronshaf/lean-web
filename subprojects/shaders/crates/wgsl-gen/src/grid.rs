//! The cells of a table, each in all places that it covers.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};
use notation::whatwg::Element;

use crate::page::{Block, elements, words_of_cell};

/// A cell.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cell {
    /// Its number in the table: a cell that covers several places is there once.
    pub number: usize,
    /// Its words, with marks around the pieces of code.
    pub text: String,
    /// The notes and examples in it, which are for the reader only.
    pub asides: Vec<String>,
}

pub struct Row {
    /// What the text calls the rule that the row has: `boolean negation`.
    pub name: String,
    pub cells: Vec<Cell>,
}

pub struct Grid {
    /// `logical-expr/2`: its section, and its number there.
    pub place: String,
    /// §8.7.
    pub section: String,
    pub caption: String,
    pub rows: Vec<Row>,
}

impl Grid {
    pub fn read(block: &Block) -> Result<Grid> {
        let mut rows = Vec::new();
        find_rows(block.element, &mut rows);
        let mut out = Grid {
            place: format!("{}/{}", block.section.id, block.number),
            section: block.section.number.clone(),
            caption: elements(block.element)
                .find(|child| child.name == "caption")
                .map_or(String::new(), |caption| words_of_cell(caption).text),
            rows: vec![],
        };
        // The cells that reach into the rows to come, by their column: how many more rows they are in.
        let mut open: BTreeMap<usize, (Cell, usize)> = BTreeMap::new();
        let mut number = 0;
        for row in rows {
            let mut cells: BTreeMap<usize, Cell> = BTreeMap::new();
            let mut next: BTreeMap<usize, (Cell, usize)> = BTreeMap::new();
            for (column, (cell, left)) in std::mem::take(&mut open) {
                if left > 1 {
                    next.insert(column, (cell.clone(), left - 1));
                }
                cells.insert(column, cell);
            }
            let mut column = 0;
            for element in elements(row) {
                ensure!(
                    matches!(element.name.as_str(), "td" | "th"),
                    "{}: <{}> in a row",
                    out.place,
                    element.name
                );
                let span = |name: &str| -> Result<usize> {
                    let text = element.attribute(name);
                    if text.is_empty() {
                        Ok(1)
                    } else {
                        text.parse().with_context(|| format!("{name}={text}"))
                    }
                };
                let own = words_of_cell(element);
                let cell = Cell { number, text: own.text, asides: own.asides };
                number += 1;
                while cells.contains_key(&column) {
                    column += 1;
                }
                for _ in 0..span("colspan")? {
                    ensure!(!cells.contains_key(&column), "{}: two cells are in one place", out.place);
                    if span("rowspan")? > 1 {
                        next.insert(column, (cell.clone(), span("rowspan")? - 1));
                    }
                    cells.insert(column, cell.clone());
                    column += 1;
                }
            }
            ensure!(cells.keys().copied().eq(0..cells.len()), "{}: a place without a cell", out.place);
            out.rows.push(Row {
                name: row.attribute("data-algorithm").to_string(),
                cells: cells.into_values().collect(),
            });
            open = next;
        }
        ensure!(open.is_empty(), "{}: a cell reaches below the last row", out.place);
        // Where a row ends before the first one does, nothing is there: in the table of §13.3.1.1 the cell above is one row too short.
        let width = out.rows.first().context("a table without a row")?.cells.len();
        for row in &mut out.rows {
            ensure!(row.cells.len() <= width, "{}: a row is wider than the first one", out.place);
            while row.cells.len() < width {
                row.cells.push(Cell { number, text: String::new(), asides: vec![] });
                number += 1;
            }
        }
        Ok(out)
    }
}

fn find_rows<'a>(element: &'a Element, out: &mut Vec<&'a Element>) {
    for child in elements(element) {
        match child.name.as_str() {
            "tr" => out.push(child),
            "thead" | "tbody" => find_rows(child, out),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::page::{Kind, Page};

    fn read(html: &str) -> Result<Grid> {
        let page = Page::read(&format!("<h2 class=heading data-level=1 id=a>1. A</h2>{html}"))?;
        Grid::read(&page.blocks()?.of(Kind::Table).next().unwrap())
    }

    /// spec 067 FR3: a cell is in every place that it covers, and there once.
    #[test]
    fn cells_cover_their_places() {
        let grid = read(
            "<table><caption>C</caption><thead><tr><th>a<th>b<th>c<tbody><tr data-algorithm='x y'><td rowspan=2>1\
             <td colspan=2>2<p class=note>N</p><tr><td>3<td><code>4</code></table>",
        );
        let grid = grid.unwrap();
        let numbers: Vec<Vec<usize>> =
            grid.rows.iter().map(|row| row.cells.iter().map(|cell| cell.number).collect()).collect();
        assert_eq!(numbers, [[0, 1, 2], [3, 4, 4], [3, 5, 6]]);
        assert_eq!((grid.place.as_str(), grid.section.as_str(), grid.caption.as_str()), ("a/1", "1", "C"));
        assert_eq!((grid.rows[1].name.as_str(), grid.rows[1].cells[2].text.as_str()), ("x y", "2"));
        assert_eq!(grid.rows[1].cells[1].asides, ["N"]);
        assert_eq!(grid.rows[2].cells[2].text, "\u{1}4\u{2}");
    }

    /// spec 067 FR3: a row can end before the first one does.
    #[test]
    fn a_row_can_be_short() {
        let grid = read("<table><tr><td>1<td>2<tr><td>3</table>").unwrap();
        assert_eq!(grid.rows[1].cells[1], Cell { number: 3, text: String::new(), asides: vec![] });
    }

    /// spec 067 FR3: a table with a hole or with a cell that reaches out of it is refused.
    #[test]
    fn a_wrong_table_is_refused() {
        for html in [
            "<table></table>",
            "<table><tr><td>1<tr><td>2<td>3</table>",
            "<table><tr><td rowspan=3>1<tr></table>",
            "<table><tr><td>1<td rowspan=2>2<tr><td colspan=2>3</table>",
            "<table><tr><td rowspan=x>1</table>",
        ] {
            assert!(read(html).is_err(), "{html}");
        }
    }
}
