//! The tables of a text in AsciiDoc, each cell in all places that it covers.

use anyhow::{Context as _, Result, ensure};

use crate::adoc::words;

/// A cell. One that covers several places is in each of them, with the same number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cell {
    pub number: usize,
    /// As it is written, with the marks of the form.
    pub text: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Table {
    pub caption: String,
    pub rows: Vec<Vec<Cell>>,
}

/// What stands before the sign `|` of a cell: how many columns and rows it covers, `2.3+^.^|`, or how often it is there, `4*|`.
struct Specification {
    columns: usize,
    rows: usize,
    times: usize,
}

/// The number that a text begins with, and what is behind it.
fn number(text: &str) -> (Option<usize>, &str) {
    let digits = text.bytes().take_while(u8::is_ascii_digit).count();
    (text[..digits].parse().ok(), &text[digits..])
}

fn specification(text: &str) -> Option<Specification> {
    let (columns, mut rest) = number(text);
    let mut rows = None;
    if let Some((Some(own), behind)) = rest.strip_prefix('.').map(number) {
        (rows, rest) = (Some(own), behind);
    }
    let mut out = Specification { columns: 1, rows: 1, times: 1 };
    if columns.is_some() || rows.is_some() {
        if let Some(behind) = rest.strip_prefix('+') {
            (out.columns, out.rows, rest) = (columns.unwrap_or(1), rows.unwrap_or(1), behind);
        } else {
            (out.times, rest) = (columns?, rest.strip_prefix('*')?);
        }
    }
    const ALIGNED: [char; 3] = ['<', '^', '>'];
    let rest = rest.trim_start_matches(ALIGNED);
    let rest = rest.strip_prefix('.').map_or(rest, |behind| behind.trim_start_matches(ALIGNED));
    (rest.is_empty() || matches!(rest, "a" | "e" | "h" | "l" | "m" | "s" | "v")).then_some(out)
}

/// How many columns the attributes of a table say: `[cols="h,18*",width="85%"]`.
fn columns(attributes: &str) -> Result<Option<usize>> {
    let Some((_, behind)) = attributes.split_once("cols=\"") else { return Ok(None) };
    let own = behind.split('"').next().unwrap_or_default();
    let count = own.split(',').map(|column| match column.split_once('*') {
        Some((times, _)) => times.trim().parse().with_context(|| format!("the columns {own}")),
        None => Ok(1),
    });
    Ok(Some(count.sum::<Result<usize>>()?))
}

impl Table {
    pub fn read(attributes: &str, caption: &str, lines: &[String]) -> Result<Table> {
        let mut cells: Vec<(Specification, String)> = Vec::new();
        let mut in_first_line = 0;
        for line in lines {
            let mut rest = line.as_str();
            while let Some((before, behind)) = rest.split_once('|') {
                let start = before.rfind(char::is_whitespace).map_or(0, |i| i + 1);
                let (before, own) = match specification(&before[start..]) {
                    Some(own) => (&before[..start], own),
                    None => (before, Specification { columns: 1, rows: 1, times: 1 }),
                };
                match cells.last_mut() {
                    Some((_, text)) => *text += before,
                    None => ensure!(before.trim().is_empty(), "words before the first cell: {before}"),
                }
                cells.push((own, String::new()));
                rest = behind;
            }
            if let Some((_, text)) = cells.last_mut() {
                *text += rest;
                text.push('\n');
            }
            if in_first_line == 0 {
                in_first_line = cells.iter().map(|(own, _)| own.columns * own.times).sum();
            }
        }
        let width = columns(attributes)?.unwrap_or(in_first_line);
        ensure!(width > 0, "a table without columns: {caption}");
        let mut rows: Vec<Vec<Option<Cell>>> = Vec::new();
        let mut number = 0;
        for (own, text) in cells {
            for _ in 0..own.times {
                // The first place that is free, in a new row where none is.
                let free = rows
                    .iter()
                    .enumerate()
                    .find_map(|(i, row)| Some((i, row.iter().position(Option::is_none)?)));
                let (row, column) = free.unwrap_or((rows.len(), 0));
                rows.resize(rows.len().max(row + own.rows), vec![None; width]);
                ensure!(column + own.columns <= width, "in {caption}, a cell leaves its row: {text}");
                number += 1;
                let cell = Cell { number, text: text.trim().to_string() };
                for place in rows[row..row + own.rows]
                    .iter_mut()
                    .flat_map(|row| &mut row[column..column + own.columns])
                {
                    ensure!(place.is_none(), "in {caption}, two cells are in one place: {text}");
                    *place = Some(cell.clone());
                }
            }
        }
        let empty = || Cell { number: 0, text: String::new() };
        let whole = |row: Vec<Option<Cell>>| row.into_iter().map(|cell| cell.unwrap_or_else(empty)).collect();
        Ok(Table { caption: caption.to_string(), rows: rows.into_iter().map(whole).collect() })
    }

    /// Its caption and its cells, each once.
    pub fn words(&self) -> String {
        let mut out = vec![self.caption.clone()];
        let mut last = 0;
        for cell in self.rows.iter().flatten().filter(|cell| !cell.text.is_empty()) {
            if cell.number > last {
                last = cell.number;
                out.push(words(&cell.text));
            }
        }
        out.join(" | ")
    }

    /// The cells of a piece of a row, each once, with how many columns of it that covers.
    pub fn once(row: &[Cell]) -> Vec<(usize, &Cell)> {
        row.chunk_by(|a, b| a.number == b.number).map(|own| (own.len(), &own[0])).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR8: a cell is in all places that it covers, a row can be one line or several, and what stands before `|` is no word of the cell before it.
    #[test]
    fn a_cell_covers_columns_and_rows() -> Result<()> {
        let lines = ["^| *a* 2+^.^| b", ".2+| c ^| 1 >| 2 more", "2*| 3"].map(str::to_string);
        let table = Table::read("[cols=\"1,2*1\"]", "", &lines)?;
        let of = |row: &Vec<Cell>| row.iter().map(|cell| cell.text.clone()).collect::<Vec<_>>().join(",");
        assert_eq!(table.rows.iter().map(of).collect::<Vec<_>>(), ["*a*,b,b", "c,1,2 more", "c,3,3"]);
        let once = Table::once(&table.rows[0]);
        assert_eq!(
            once.iter().map(|(count, own)| (*count, &*own.text)).collect::<Vec<_>>(),
            [(1, "*a*"), (2, "b")]
        );
        Ok(())
    }
}
