//! Tables with lines around their cells, from what a page paints. A cell is what no line divides, so it can go over several rows and columns.
//!
//! Many tables have no line between some of their rows: what stands there is in one cell, line by line, and `Table::by_lines` takes these apart
//! where the cells beside each other have lines at the same heights.

use anyhow::{Result, ensure};

use crate::content::{Glyph, Rule, Shown};
use crate::lines::{Line, is_blank, lines, middle};

#[derive(Clone, Debug, PartialEq)]
pub struct Cell {
    pub row: usize,
    pub column: usize,
    /// How many rows and columns it goes over.
    pub rows: usize,
    pub columns: usize,
    pub lines: Vec<Line>,
}

impl Cell {
    /// Its lines, with a space between them.
    pub fn text(&self) -> String {
        self.lines.iter().map(|line| line.text().replace("   ", " ")).collect::<Vec<_>>().join(" ")
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Table {
    pub place: Rule,
    pub rows: usize,
    pub columns: usize,
    /// From the top to the bottom, and from the left to the right.
    pub cells: Vec<Cell>,
}

/// Lines that are so near to each other are one: those of two boxes that stand next to each other are drawn twice.
const SAME: f64 = 3.5;

/// So far can a line end from another one that it goes to.
const NEAR: f64 = 2.0;

/// A line, by the place that it has across, and from where to where it goes.
#[derive(Clone, Copy, Debug)]
struct Stroke {
    at: f64,
    from: f64,
    to: f64,
}

/// The strokes of black lines, across and down: thin shapes that are filled, and the parts of a line that is drawn, each by itself, as the sides of a box
/// are. Pieces that follow each other are one.
fn strokes(shown: &Shown) -> [Vec<Stroke>; 2] {
    let mut found: [Vec<Stroke>; 2] = [Vec::new(), Vec::new()];
    let pieces = shown.painted.iter().filter(|painted| !painted.is_white).flat_map(|painted| {
        let parts = |outline: &Vec<(f64, f64)>| match painted.is_filled {
            true => vec![outline.clone()],
            false => outline.windows(2).map(<[_]>::to_vec).collect(),
        };
        painted.outlines.iter().flat_map(parts).collect::<Vec<_>>()
    });
    for ends in pieces {
        let of = |of: fn(&(f64, f64)) -> f64| {
            let all = ends.iter().map(of);
            (all.clone().fold(f64::MAX, f64::min), all.fold(f64::MIN, f64::max))
        };
        let ((left, right), (top, bottom)) = (of(|at| at.0), of(|at| at.1));
        let (width, height) = (right - left, bottom - top);
        // Pieces at the corners are as wide as they are high, and belong to both.
        if ends.len() > 1 && height < 1.5 {
            found[0].push(Stroke { at: (top + bottom) / 2.0, from: left, to: right });
        }
        if ends.len() > 1 && width < 1.5 {
            found[1].push(Stroke { at: (left + right) / 2.0, from: top, to: bottom });
        }
    }
    found.map(|mut all| {
        all.sort_by(|a, b| a.at.total_cmp(&b.at).then(a.from.total_cmp(&b.from)));
        let mut whole: Vec<Stroke> = Vec::new();
        for next in all {
            let own = whole.iter_mut().find(|own| {
                (own.at - next.at).abs() < 0.3 && next.from < own.to + 1.0 && own.from < next.to + 1.0
            });
            match own {
                Some(own) => (own.from, own.to) = (own.from.min(next.from), own.to.max(next.to)),
                None => whole.push(next),
            }
        }
        whole.retain(|stroke| stroke.to - stroke.from > 8.0);
        whole
    })
}

/// The places of some strokes, those that are near to each other as one.
fn places(strokes: &[Stroke]) -> Vec<f64> {
    let mut all: Vec<f64> = strokes.iter().map(|stroke| stroke.at).collect();
    all.sort_by(f64::total_cmp);
    let mut found: Vec<Vec<f64>> = Vec::new();
    for at in all {
        match found.last_mut().filter(|own| at - own[0] < SAME) {
            Some(own) => own.push(at),
            None => found.push(vec![at]),
        }
    }
    found.iter().map(|own| own.iter().sum::<f64>() / own.len() as f64).collect()
}

/// The tables of a page, from the top to the bottom. The glyphs that they have are taken from it.
pub fn take(shown: &mut Shown) -> Result<Vec<Table>> {
    let [across, down] = strokes(shown);
    // Strokes that touch each other belong together.
    let touch = |a: &Stroke, b: &Stroke| {
        a.from - NEAR < b.at && b.at < a.to + NEAR && b.from - NEAR < a.at && a.at < b.to + NEAR
    };
    let mut found = Vec::new();
    let (mut left_across, mut left_down) = (across, down);
    while let Some(first) = left_down.pop() {
        let (mut own_across, mut own_down): (Vec<Stroke>, Vec<Stroke>) = (Vec::new(), vec![first]);
        loop {
            let (more, rest): (Vec<Stroke>, Vec<Stroke>) =
                left_across.into_iter().partition(|a| own_down.iter().any(|b| touch(a, b)));
            left_across = rest;
            own_across.extend(&more);
            let is_near = |a: &Stroke, b: &Stroke| {
                (a.at - b.at).abs() < SAME && a.from < b.to + SAME && b.from < a.to + SAME
            };
            let (others, rest): (Vec<Stroke>, Vec<Stroke>) = left_down.into_iter().partition(|b| {
                own_across.iter().any(|a| touch(a, b)) || own_down.iter().any(|own| is_near(own, b))
            });
            left_down = rest;
            own_down.extend(&others);
            if more.is_empty() && others.is_empty() {
                break;
            }
        }
        let (rows, columns) = (places(&own_across), places(&own_down));
        if rows.len() > 1 && columns.len() > 1 {
            found.push((rows, columns, own_across, own_down));
        }
    }
    found.sort_by(|a, b| a.0[0].total_cmp(&b.0[0]).then(a.1[0].total_cmp(&b.1[0])));
    found
        .iter()
        .filter_map(|(rows, columns, across, down)| table(shown, rows, columns, across, down).transpose())
        .collect()
}

/// The table between these lines, if something is written in it.
fn table(
    shown: &mut Shown,
    ys: &[f64],
    xs: &[f64],
    across: &[Stroke],
    down: &[Stroke],
) -> Result<Option<Table>> {
    let (rows, columns) = (ys.len() - 1, xs.len() - 1);
    let is_between = |strokes: &[Stroke], at: f64, middle: f64| {
        strokes
            .iter()
            .any(|stroke| (stroke.at - at).abs() < SAME && stroke.from < middle && middle < stroke.to)
    };
    let half = |all: &[f64], i: usize| (all[i] + all[i + 1]) / 2.0;
    let is_wall = |row: usize, column: usize| is_between(down, xs[column + 1], half(ys, row));
    let is_floor = |row: usize, column: usize| is_between(across, ys[row + 1], half(xs, column));
    let place = Rule { left: xs[0], right: xs[columns], top: ys[0], bottom: ys[rows] };
    let is_in = |glyph: &Glyph, place: &Rule| {
        let (x, y) = (middle(glyph), glyph.base - glyph.size / 4.0);
        place.left < x && x < place.right && place.top < y && y < place.bottom
    };
    if !shown.glyphs.iter().any(|glyph| !is_blank(glyph) && is_in(glyph, &place)) {
        return Ok(None);
    }
    let mut taken = vec![vec![false; columns]; rows];
    let mut cells = Vec::new();
    for row in 0..rows {
        for column in 0..columns {
            if taken[row][column] {
                continue;
            }
            let wide = (column..columns).find(|c| *c + 1 == columns || is_wall(row, *c)).unwrap_or(column)
                + 1
                - column;
            let high = (row..rows).find(|r| *r + 1 == rows || is_floor(*r, column)).unwrap_or(row) + 1 - row;
            for own_row in &mut taken[row..row + high] {
                for is_taken in &mut own_row[column..column + wide] {
                    ensure!(!*is_taken, "two cells of a table have the same place");
                    *is_taken = true;
                }
            }
            let place =
                Rule { left: xs[column], right: xs[column + wide], top: ys[row], bottom: ys[row + high] };
            let (own, others): (Vec<Glyph>, Vec<Glyph>) =
                std::mem::take(&mut shown.glyphs).into_iter().partition(|glyph| is_in(glyph, &place));
            shown.glyphs = others;
            let own = Shown { glyphs: own, width: shown.width, height: shown.height, ..Shown::default() };
            cells.push(Cell { row, column, rows: high, columns: wide, lines: lines(&own) });
        }
    }
    Ok(Some(Table { place, rows, columns, cells }))
}

impl Table {
    /// The cells of a row that begin in it.
    pub fn row(&self, row: usize) -> impl Iterator<Item = &Cell> {
        self.cells.iter().filter(move |cell| cell.row == row)
    }

    /// The rows that a row has without lines between them, each as the texts of its cells: one for each line of the cell with the most. A cell with
    /// as many lines has one in each, though its letters may be set closer. Of the others each line belongs to the nearest row.
    pub fn by_lines(&self, row: usize) -> Vec<Vec<String>> {
        let cells: Vec<&Cell> = self.row(row).collect();
        let text = |line: &Line| line.text().replace("   ", " ");
        // The first one of the longest says where the rows are.
        let count = cells.iter().map(|cell| cell.lines.len()).max().unwrap_or(0);
        let Some(first) = cells.iter().find(|cell| cell.lines.len() == count) else { return vec![] };
        let mut found = vec![vec![String::new(); cells.len()]; count];
        for (column, cell) in cells.iter().enumerate() {
            for (i, line) in cell.lines.iter().enumerate() {
                // The nearest one: a line that goes on below its row is nearer to that than to the next one.
                let far = |own: &Line| (own.base - line.base).abs();
                let nearest = || first.lines.iter().enumerate().min_by(|a, b| far(a.1).total_cmp(&far(b.1)));
                let at = if cell.lines.len() == count { i } else { nearest().map_or(0, |(at, _)| at) };
                let own = &mut found[at][column];
                if !own.is_empty() {
                    own.push(' ');
                }
                *own += &text(line);
            }
        }
        found
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::*;
    use crate::content::Painted;
    use crate::font::Font;

    /// A page with these thin lines, each by its two ends, and these texts, each by where its middle is.
    fn page(lines: &[[f64; 4]], texts: &[(f64, f64, &str)]) -> Shown {
        let mut shown = Shown::default();
        for [left, top, right, bottom] in lines {
            let (l, r, t, b) = (left - 0.1, right + 0.1, top - 0.1, bottom + 0.1);
            let outlines = vec![vec![(l, t), (r, t), (r, b), (l, b)]];
            shown.painted.push(Painted {
                outlines,
                is_filled: true,
                has_holes: false,
                width: 0.0,
                is_white: false,
            });
        }
        for (x, y, text) in texts {
            let half = 2.0 * text.len() as f64;
            shown.glyphs.push(Glyph {
                text: (*text).to_string(),
                left: x - half,
                right: x + half,
                base: *y,
                size: 8.0,
                font: Rc::new(Font::plain("Times-Roman")),
                quarters: 0,
                is_artifact: false,
                mark: None,
            });
        }
        shown
    }

    /// Three columns of 50 and three rows of 20 from (10, 10) on. The first cell goes over two rows, the one beside it over two columns, and the last
    /// row is of two lines without one between them.
    fn drawn() -> Shown {
        let across = [
            [10.0, 10.0, 160.0, 10.0],
            [60.0, 30.0, 160.0, 30.0],
            [10.0, 50.0, 160.0, 50.0],
            [10.0, 90.0, 160.0, 90.0],
        ];
        let down = [
            [10.0, 10.0, 10.0, 90.0],
            [60.0, 10.0, 60.0, 90.0],
            [110.0, 30.0, 110.0, 90.0],
            [160.0, 10.0, 160.0, 90.0],
        ];
        let texts = [
            (35.0, 32.0, "Key"),
            (110.0, 22.0, "Both"),
            (85.0, 42.0, "a"),
            (135.0, 42.0, "b"),
            (35.0, 64.0, "K"),
            (85.0, 64.0, "1"),
            (135.0, 64.0, "2"),
            (35.0, 80.0, "L"),
            (85.0, 80.0, "3"),
            (135.0, 80.0, "4"),
            (50.0, 120.0, "Below"),
        ];
        page(&[across, down].concat(), &texts)
    }

    /// spec 004 FR25: a cell is what no line divides, over as many rows and columns as that is, and what stands outside stays on the page.
    #[test]
    fn cells_are_between_lines() {
        let mut shown = drawn();
        let tables = take(&mut shown).unwrap();
        assert_eq!(tables.len(), 1);
        let cells: Vec<_> =
            tables[0].cells.iter().map(|c| (c.row, c.column, c.rows, c.columns, c.text())).collect();
        let own = |row, column, rows, columns, text: &str| (row, column, rows, columns, text.to_string());
        let expected = [
            own(0, 0, 2, 1, "Key"),
            own(0, 1, 1, 2, "Both"),
            own(1, 1, 1, 1, "a"),
            own(1, 2, 1, 1, "b"),
            own(2, 0, 1, 1, "K L"),
            own(2, 1, 1, 1, "1 3"),
            own(2, 2, 1, 1, "2 4"),
        ];
        assert_eq!(cells, expected);
        assert_eq!(tables[0].by_lines(2), [["K", "1", "2"], ["L", "3", "4"]]);
        assert_eq!(shown.glyphs.iter().map(|glyph| glyph.text.as_str()).collect::<Vec<_>>(), ["Below"]);
    }

    /// spec 004 FR25: the lines of a table can be one path, and a line that stands between two rows belongs to the nearer one alone.
    #[test]
    fn lines_can_be_one_path() {
        let mut shown = drawn();
        let outlines: Vec<Vec<(f64, f64)>> = std::mem::take(&mut shown.painted)
            .into_iter()
            .map(|painted| vec![painted.outlines[0][0], painted.outlines[0][2]])
            .collect();
        let outlines = outlines.into_iter().map(|ends| {
            // The middle of the thin shape, as a line.
            let (a, b) = (ends[0], ends[1]);
            match b.0 - a.0 > b.1 - a.1 {
                true => vec![(a.0 + 0.1, a.1 + 0.1), (b.0 - 0.1, a.1 + 0.1)],
                false => vec![(a.0 + 0.1, a.1 + 0.1), (a.0 + 0.1, b.1 - 0.1)],
            }
        });
        let outlines = outlines.collect();
        shown.painted.push(Painted {
            outlines,
            is_filled: false,
            has_holes: false,
            width: 0.5,
            is_white: false,
        });
        let whole = take(&mut shown).unwrap();
        let cells = |tables: &[Table]| tables[0].cells.iter().map(Cell::text).collect::<Vec<_>>();
        assert_eq!((whole.len(), cells(&whole)), (1, cells(&take(&mut drawn()).unwrap())));
        let mut near = drawn();
        near.glyphs.retain(|glyph| glyph.text != "1" && glyph.text != "3");
        let mut between = near.glyphs[0].clone();
        (between.text, between.left, between.right, between.base) = ("x".to_string(), 80.0, 90.0, 71.0);
        near.glyphs.push(between);
        assert_eq!(take(&mut near).unwrap()[0].by_lines(2), [["K", "x", "2"], ["L", "", "4"]]);
    }

    /// spec 004 FR25: lines that are drawn twice or in pieces are one, white ones are none, and a box without a text is no table.
    #[test]
    fn lines_are_whole() {
        let mut shown = drawn();
        let first = shown.painted.remove(0);
        for (from, to) in [(10.0, 80.0), (80.3, 160.0)] {
            let outlines = vec![vec![(from, 9.9), (to, 9.9), (to, 10.1), (from, 10.1)]];
            shown.painted.push(Painted { outlines, ..first.clone() });
        }
        shown.painted.push(Painted {
            is_white: true,
            outlines: vec![vec![(10.0, 70.0), (160.0, 70.0), (160.0, 70.2)]],
            ..first
        });
        assert_eq!(take(&mut shown).unwrap(), take(&mut drawn()).unwrap());
        let mut empty = drawn();
        empty.glyphs.retain(|glyph| glyph.text == "Below");
        assert_eq!((take(&mut empty).unwrap(), empty.glyphs.len()), (vec![], 1));
    }
}
