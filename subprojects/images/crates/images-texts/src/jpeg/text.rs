//! A Recommendation of the ITU as sections with paragraphs, as `rfc_text::reading` reads them: its tables and its drawings are paragraphs of their
//! own, at their place in the text.
//!
//! - A table is drawn in a box (`crate::table`). Where a row has no line below it, the lines of its cells are the rows.
//! - A flow chart has a line for each of its boxes: its number, what it is, what stands in it, and where one goes from there (`super::charts`).
//! - Another drawing has a line for each of its pieces of text. What is drawn in it is not read.
//!
//! In T.81 the letters of drawings have another font than all others, so it is known which ones are theirs.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};
use pdf_text::charts::{Chart, Kind, charts};
use pdf_text::content::{Glyph, Rule, Shown};
use pdf_text::font::Font;
use pdf_text::lines::{lines, middle};
use pdf_text::{Document, Names, tables};
use rfc_text::pages::Paragraph;
use rfc_text::{Number, Rfc, Section};
use units::sentences::Form;

use crate::table::{Cell, GOES_ON, Row, Table};

/// Something that stands apart from the lines of a page.
#[derive(Clone, Debug)]
struct Apart {
    form: Form,
    lines: Vec<String>,
}

/// What stands in a line in the place of something that stands apart: this sign, and a number.
const PLACE: char = '\u{E000}';

/// Between the texts of a box, as they stand in one line of a chart.
pub const BREAK: &str = " / ";

/// The text of a PDF, by its sections.
pub fn read(bytes: Vec<u8>, names: &Names) -> Result<Rfc> {
    let mut apart: Vec<Apart> = Vec::new();
    let document = Document::read_without(bytes, names, |_, shown| take(shown, &mut apart))?;
    // The list of editions in front of a newer Recommendation has a number that is none of a section.
    let missing: Vec<&String> = document.missing.iter().filter(|name| !name.contains("ITU-T T.")).collect();
    ensure!(missing.is_empty(), "sections are not found: {missing:?}");
    let paragraphs = |blocks: &[pdf_text::document::Block]| -> Vec<Paragraph> {
        let mut found: Vec<Paragraph> = Vec::new();
        for block in blocks {
            let mut open: Vec<String> = Vec::new();
            let close = |open: &mut Vec<String>, found: &mut Vec<Paragraph>| {
                if !open.is_empty() {
                    found.push(Paragraph { lines: std::mem::take(open), form: Some(Form::Prose) });
                }
            };
            for line in &block.lines {
                let text = line.line.text();
                match text
                    .trim()
                    .strip_prefix(PLACE)
                    .and_then(|number| apart.get(number.parse::<usize>().ok()?))
                {
                    Some(own) => {
                        close(&mut open, &mut found);
                        found.push(Paragraph { lines: own.lines.clone(), form: Some(own.form) });
                    }
                    None => open.push(text),
                }
            }
            close(&mut open, &mut found);
        }
        found
    };
    let mut sections: Vec<Section> = Vec::new();
    for (i, own) in document.sections.iter().enumerate() {
        sections.push(Section {
            name: own.name.clone(),
            number: own.number.as_ref().and_then(|number| Number::parse(&number.to_string())),
            title: own.title.clone(),
            line: i,
            paragraphs: paragraphs(&own.blocks),
            has_sections: false,
        });
    }
    for i in 1..sections.len() {
        let pair = sections[i].number.as_ref().zip(sections[i - 1].number.as_ref());
        sections[i - 1].has_sections = pair.is_some_and(|(own, before)| own.is_below(before));
    }
    let front = paragraphs(&document.front);
    let all: Vec<&Paragraph> =
        sections.iter().flat_map(|section| &section.paragraphs).chain(&front).collect();
    for own in &apart {
        let is_it = |one: &&&Paragraph| one.form == Some(own.form) && one.lines == own.lines;
        let is_there =
            all.iter().filter(is_it).count() >= apart.iter().filter(|other| other.lines == own.lines).count();
        ensure!(is_there, "a table or drawing is not in the text: {:?}", own.lines);
    }
    Ok(Rfc { sections, missing: Vec::new(), renamed: Vec::new(), front })
}

/// Takes the tables and the drawings of a page out of its glyphs, and puts a sign in the place of each.
fn take(shown: &mut Shown, apart: &mut Vec<Apart>) -> Result<()> {
    let mut found: Vec<(Rule, Apart)> = Vec::new();
    if let Ok((all, left)) = charts(shown)
        && !all.is_empty()
    {
        for chart in &all {
            found.push((
                bounds(chart.nodes.iter().map(|node| node.place)),
                Apart { form: Form::Code, lines: drawn(chart)? },
            ));
        }
        shown.glyphs = left;
    }
    // The letters of other drawings, and the numbers that production gave to all of them.
    let glyphs = std::mem::take(&mut shown.glyphs);
    let (of_drawings, others): (Vec<Glyph>, Vec<Glyph>) = glyphs.into_iter().partition(is_of_a_drawing);
    shown.glyphs = others;
    let of_drawings = of_drawings.into_iter().filter(|glyph| !is_of_a_shade(glyph)).collect();
    let (width, height) = (shown.width, shown.height);
    let mut own =
        Shown { glyphs: of_drawings, painted: shown.painted.clone(), width, height, ..Shown::default() };
    // Numbers in the cells of a drawing are a table: the zig-zag order is one. Boxes with parameters stand in one row.
    let glyphs = own.glyphs.clone();
    let is_table = |table: &tables::Table| {
        table.rows > 1
            && table.cells.len() == table.rows * table.columns
            && table.cells.iter().all(|cell| cell.lines.len() == 1)
    };
    let numbers: Vec<tables::Table> =
        tables::take(&mut own).unwrap_or_default().into_iter().filter(is_table).collect();
    let is_in = |glyph: &Glyph, place: &Rule| {
        let (x, y) = (middle(glyph), glyph.base - glyph.size / 4.0);
        place.left < x && x < place.right && place.top < y && y < place.bottom
    };
    own.glyphs =
        glyphs.into_iter().filter(|glyph| !numbers.iter().any(|table| is_in(glyph, &table.place))).collect();
    for table in &numbers {
        found.push((table.place, Apart { form: Form::Notation, lines: boxed(table)? }));
    }
    // From one drawing to the next one there is text.
    let bases: Vec<f64> = lines(shown).iter().map(|line| line.base).collect();
    let mut parts: BTreeMap<usize, Vec<(Rule, String)>> = BTreeMap::new();
    for line in lines(&own) {
        let part = bases.iter().filter(|base| **base < line.base).count();
        for cell in line.cells.iter().filter(|cell| !is_of_production(&cell.text)) {
            let place =
                Rule { left: cell.left, right: cell.right, top: line.base - line.size, bottom: line.base };
            parts.entry(part).or_default().push((place, cell.text.trim().to_string()));
        }
    }
    for own in parts.into_values() {
        let (places, lines): (Vec<Rule>, Vec<String>) = own.into_iter().unzip();
        found.push((bounds(places.into_iter()), Apart { form: Form::Notation, lines }));
    }
    for table in tables::take(shown)? {
        found.push((table.place, Apart { form: Form::Notation, lines: boxed(&table)? }));
    }
    found.sort_by(|a, b| a.0.top.total_cmp(&b.0.top));
    for (place, own) in found {
        shown.glyphs.push(sign(&place, apart.len()));
        apart.push(own);
    }
    Ok(())
}

/// Whether a glyph is of a drawing, by its font: the cover has the same one in other sizes.
fn is_of_a_drawing(glyph: &Glyph) -> bool {
    let font = |name: &str| glyph.font.name.starts_with(name);
    font("Helvetica") && glyph.size < 9.0 || font("Courier") || is_of_a_shade(glyph)
}

/// Whether a glyph is a piece of a gray area. These are signs of a font that has nothing else.
fn is_of_a_shade(glyph: &Glyph) -> bool {
    glyph.font.name.starts_with('#') && glyph.size < 5.0
}

/// `TISO1000-93/d036`, which stands in the corner of a drawing.
fn is_of_production(text: &str) -> bool {
    text.trim().starts_with("TISO")
}

fn bounds(places: impl Iterator<Item = Rule>) -> Rule {
    let empty = Rule { left: f64::MAX, right: f64::MIN, top: f64::MAX, bottom: f64::MIN };
    places.fold(empty, |all, own| Rule {
        left: all.left.min(own.left),
        right: all.right.max(own.right),
        top: all.top.min(own.top),
        bottom: all.bottom.max(own.bottom),
    })
}

/// The sign for something, at its middle, where no line of the text is.
fn sign(place: &Rule, number: usize) -> Glyph {
    Glyph {
        text: format!("{PLACE}{number}"),
        left: place.left,
        right: place.right,
        base: (place.top + place.bottom) / 2.0,
        size: 9.0,
        font: std::rc::Rc::new(Font::plain("Times-Roman")),
        quarters: 0,
        is_artifact: false,
        mark: None,
    }
}

/// The lines of a chart.
fn drawn(chart: &Chart) -> Result<Vec<String>> {
    let line = |(i, node): (usize, &pdf_text::charts::Node)| {
        let kind = match node.kind {
            Kind::Terminal => "end",
            Kind::Step => "step",
            Kind::Call => "call",
            Kind::Question => "question",
        };
        let ways: Vec<String> = chart
            .ways
            .iter()
            .filter(|way| way.from == i)
            .map(|way| {
                way.label.as_ref().map(|label| format!("{label} ")).unwrap_or_default() + &way.to.to_string()
            })
            .collect();
        ensure!(
            !node.lines.iter().any(|line| line.contains(BREAK) || line.contains('→')),
            "a box has a sign of ours"
        );
        Ok(format!("{i} {kind}: {} → {}", node.lines.join(BREAK), ways.join(", ")).trim_end().to_string())
    };
    chart.nodes.iter().enumerate().map(line).collect()
}

/// A table in its box. A cell that goes on in the next row has `^^` there.
fn boxed(table: &tables::Table) -> Result<Vec<String>> {
    let mut rows: Vec<Row> = Vec::new();
    let is_above = |cell: &tables::Cell, row: usize| cell.row < row && row < cell.row + cell.rows;
    for row in 0..table.rows {
        let mut own: Vec<(&tables::Cell, bool)> = table
            .cells
            .iter()
            .filter(|cell| cell.row == row || is_above(cell, row))
            .map(|cell| (cell, cell.row < row))
            .collect();
        own.sort_by_key(|(cell, _)| cell.column);
        let width: usize = own.iter().map(|(cell, _)| cell.columns).sum();
        ensure!(width == table.columns, "a row of a table has {width} columns of {}", table.columns);
        // Rows without a line between them: each begins with something in the first cell.
        let is_plain = own.iter().all(|(cell, goes_on)| !goes_on && cell.rows == 1);
        let by_lines = table.by_lines(row);
        let is_begun = by_lines.iter().all(|line| line.first().is_some_and(|text| !text.is_empty()));
        let texts = match is_plain && by_lines.len() > 1 && is_begun {
            true => by_lines,
            false => vec![own.iter().filter(|(_, goes_on)| !goes_on).map(|(cell, _)| cell.text()).collect()],
        };
        for line in texts {
            let mut texts = line.into_iter();
            let cells = own.iter().map(|(cell, goes_on)| {
                let text = if *goes_on { Some(GOES_ON.to_string()) } else { texts.next() };
                Ok(Cell { text: text.context("a cell without a text")?, columns: cell.columns })
            });
            rows.push(Row { is_title: false, cells: cells.collect::<Result<_>>()? });
        }
    }
    let printed = Table { rows }.print();
    let read = Table::read(&Paragraph::of(printed.clone()))?;
    ensure!(read.print() == printed, "a table is read as another one");
    Ok(printed)
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use pdf_text::content::Painted;

    use super::*;

    /// A shape with these corners, or a thin one along a line.
    fn shape(ends: &[(f64, f64)], is_white: bool) -> Painted {
        Painted { outlines: vec![ends.to_vec()], is_filled: true, has_holes: false, width: 0.0, is_white }
    }

    fn line([left, top, right, bottom]: [f64; 4]) -> Painted {
        let (l, r, t, b) = (left - 0.1, right + 0.1, top - 0.1, bottom + 0.1);
        shape(&[(l, t), (r, t), (r, b), (l, b)], false)
    }

    /// The letters of some words around a place.
    fn glyph(text: &str, (x, base): (f64, f64), font: &str) -> Glyph {
        let half = 2.0 * text.chars().count() as f64;
        Glyph {
            text: text.to_string(),
            left: x - half,
            right: x + half,
            base,
            size: 8.0,
            font: Rc::new(Font::plain(font)),
            quarters: 0,
            is_artifact: false,
            mark: None,
        }
    }

    /// spec 066 FR18: a chart is taken from a page as lines of code, and a table as one in its box. The letters of another drawing are a drawing, but for numbers in cells,
    /// which are a table. What is left is the text, with a sign at the place of each.
    #[test]
    fn drawings_stand_apart() {
        let mut shown = Shown { width: 400.0, height: 600.0, ..Shown::default() };
        // A chart: an end, a step and an end.
        shown.painted.extend([line([100.0, 40.0, 100.0, 60.0]), line([100.0, 90.0, 100.0, 110.0])]);
        for (y, is_round, text) in [(30.0, true, "Do_it"), (75.0, false, "K = 1"), (120.0, true, "Done")] {
            let (l, r, t, b) = (70.0, 130.0, y - 15.0, y + 15.0);
            let mut ends = vec![(l, t), (r, t), (r, b), (l, b)];
            if is_round {
                ends = vec![(l, y), (l + 9.0, t), (r - 9.0, t), (r, y), (r - 9.0, b), (l + 9.0, b)];
            }
            shown.painted.push(shape(&ends, true));
            shown.glyphs.push(glyph(text, (100.0, y + 3.0), "Helvetica"));
        }
        // A table with rows that have no line between them, and one of numbers in the font of drawings.
        for (top, font) in [(200.0, "Times-Roman"), (300.0, "Helvetica")] {
            shown.painted.extend([0.0, 20.0, 60.0].map(|y| line([50.0, top + y, 150.0, top + y])));
            shown.painted.extend([50.0, 100.0, 150.0].map(|x| line([x, top, x, top + 60.0])));
            let is_text = font == "Times-Roman";
            let texts =
                if is_text { ["Name", "Size", "A", "1", "B", "2"] } else { ["7", "8", "9", "10", "", ""] };
            for (i, text) in texts.into_iter().enumerate().filter(|(_, text)| !text.is_empty()) {
                let at = (if i % 2 == 0 { 75.0 } else { 125.0 }, top + 14.0 + 20.0 * (i / 2) as f64);
                shown.glyphs.push(glyph(text, at, font));
            }
        }
        shown.glyphs.push(glyph("Some words", (100.0, 400.0), "Times-Roman"));
        shown.glyphs.push(glyph("Left", (100.0, 450.0), "Helvetica"));
        shown.glyphs.push(glyph("TISO1000-93/d001", (100.0, 460.0), "Helvetica"));
        let mut apart = Vec::new();
        take(&mut shown, &mut apart).unwrap();
        let found: Vec<(Form, Vec<String>)> = apart.into_iter().map(|own| (own.form, own.lines)).collect();
        let own = |form: Form, lines: &[&str]| {
            (form, lines.iter().map(|line| line.to_string()).collect::<Vec<_>>())
        };
        let expected = [
            own(Form::Code, &["0 end: Do_it → 1", "1 step: K = 1 → 2", "2 end: Done →"]),
            own(
                Form::Notation,
                &[
                    "+---+---+",
                    "| Name | Size |",
                    "+---+---+",
                    "| A | 1 |",
                    "+---+---+",
                    "| B | 2 |",
                    "+---+---+",
                ],
            ),
            own(Form::Notation, &["+---+---+", "| 7 | 8 |", "+---+---+", "| 9 | 10 |", "+---+---+"]),
            own(Form::Notation, &["Left"]),
        ];
        assert_eq!(found, expected);
        let left: Vec<&str> = shown.glyphs.iter().map(|glyph| glyph.text.as_str()).collect();
        assert_eq!(left, ["Some words", "\u{E000}0", "\u{E000}1", "\u{E000}2", "\u{E000}3"]);
    }
}
