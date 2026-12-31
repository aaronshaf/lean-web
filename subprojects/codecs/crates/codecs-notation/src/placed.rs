//! VP9's specification, a PDF that says nothing of its structure, as blocks like those of AV1's Markdown. What a line is follows from where it stands, how far it is
//! below the line before it, and its letters. AV1's specification was made from this one, so what reads that one (`read`, `processes`) reads this one as well.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Result, ensure};
use pdf_text::Names;
use pdf_text::document::{Document, Placed};

use crate::markdown::{Block, Kind, Section};
use crate::pdfs::{self, How};
use crate::spec;
use crate::text::{self, Text};

/// The file of the text.
const FILE: &str = "vp9-bitstream-specification.pdf";

/// Where the text begins on a page with an even number and on one with an odd number, in points.
const MARGINS: [f64; 2] = [37.0, 71.0];

/// What stands lower on a page is its foot.
const FOOT: f64 = 785.0;

/// The letters of a note are smaller than those of the text, those of the table of levels are larger, and those of formulas larger still.
const NOTE: f64 = 9.4;
const LEVELS: std::ops::Range<f64> = 10.0..10.5;
const FORMULA: f64 = 12.0;

/// The lines of a paragraph stand closer to each other than this, those of code further apart, but closer than two paragraphs, and those of one formula closer than
/// two of them, and so do the rows of a table.
const CLOSE: f64 = 12.7;
const CODE: f64 = 15.5;
const PARTS: f64 = 20.0;
const ROWS: f64 = 26.0;

/// The descriptor of an element stands so far to the right of it at least.
const DESCRIPTOR: f64 = 200.0;

/// A line by its place.
struct Row<'a> {
    own: &'a Placed,
    /// From the margin.
    left: i64,
    /// From the line before it on its page; nothing for the first one of a page.
    gap: Option<f64>,
}

impl Row<'_> {
    fn text(&self) -> String {
        let cells: Vec<&str> = self.own.line.cells.iter().map(|cell| cell.text.trim()).collect();
        cells.join(" ")
    }

    fn cells(&self) -> usize {
        self.own.line.cells.len()
    }

    fn is_note(&self) -> bool {
        self.own.line.size < NOTE
    }

    fn is_formula(&self) -> bool {
        self.own.line.size > FORMULA && !self.own.line.is_bold
    }

    fn is_of_levels(&self) -> bool {
        LEVELS.contains(&self.own.line.size)
    }

    /// The mark of an item, and what stands behind it: `*` for a dash.
    fn mark(&self) -> Option<(String, String)> {
        let text = self.text();
        let (first, rest) = text.split_once(' ')?;
        let is_number = |own: &str| own.len() < 3 && own.bytes().all(|b| b.is_ascii_digit());
        let is_letter = |own: &str| own.len() == 1 && own.bytes().all(|b| b.is_ascii_lowercase());
        let is_mark = first.strip_suffix('.').is_some_and(|own| is_number(own) || is_letter(own));
        match first {
            "−" => Some(("*".into(), rest.trim().into())),
            _ if is_mark && !rest.is_empty() => Some((first.into(), rest.trim().into())),
            _ => None,
        }
    }

    /// Whether it gives something a value, and says nothing else: `ctx = size_group_lookup[ MiSize ]`.
    fn is_assignment(&self) -> bool {
        let text = self.text();
        let Some((to, _)) = text.split_once('=') else { return false };
        let mut depth = 0;
        let is_place = to.trim_end_matches(['+', '-', '|', '&', '^', ' ']).chars().all(|c| {
            depth += i32::from(c == '[') - i32::from(c == ']');
            depth > 0 || c.is_ascii_alphanumeric() || matches!(c, '_' | '[' | ']') || c == ' ' && depth > 0
        });
        let is_name = to.starts_with(|c: char| c.is_ascii_alphabetic());
        is_name && is_place && self.mark().is_none() && !text.ends_with('.')
    }

    /// Whether a table of syntax begins here: `name( a, b ) {`, and beside it the head of the column of descriptors.
    fn begins_syntax(&self) -> bool {
        let cells = &self.own.line.cells;
        cells.len() > 1
            && cells.last().is_some_and(|cell| cell.text.trim() == "Type")
            && self.text().contains('{')
    }
}

/// How many braces a line opens more than it closes.
fn braces(line: &str) -> i32 {
    line.chars().map(|c| i32::from(c == '{') - i32::from(c == '}')).sum()
}

/// The sections of the text.
pub fn sections(document: &Document, file: &'static str) -> Result<Vec<Section>> {
    ensure!(document.missing.is_empty(), "sections are not found: {:?}", document.missing);
    let mut all = Vec::new();
    for own in &document.sections {
        let number = own.number.as_ref().map(ToString::to_string).unwrap_or_default();
        let title = if own.number.is_none() { own.name.clone() } else { own.title.clone() };
        let mut before = own.heading.last();
        let mut rows = Vec::new();
        for line in own.blocks.iter().flat_map(|block| &block.lines).filter(|own| own.line.base < FOOT) {
            let gap = before
                .filter(|before| before.page == line.page)
                .map(|before| line.line.base - before.line.base);
            let left = (line.line.left() - MARGINS[line.page % 2]).round() as i64;
            rows.push(Row { own: line, left, gap });
            before = Some(line);
        }
        let source = format!("{number} {title}");
        let heading = Block { kind: Kind::Heading, line: own.page, depth: 0, source, units: None };
        let blocks = std::iter::once(heading).chain(cut(&rows)).collect();
        all.push(Section { number, title, file, blocks });
    }
    Ok(all)
}

/// The blocks of some lines.
fn cut(rows: &[Row]) -> Vec<Block> {
    let mut all: Vec<Block> = Vec::new();
    let mut at = 0;
    while at < rows.len() {
        let row = &rows[at];
        let (kind, end) = kind(rows, at);
        let own = &rows[at..end];
        let source = match kind {
            Kind::Syntax => syntax(own),
            Kind::Table if row.is_of_levels() => levels(own),
            Kind::Table => table(own),
            Kind::Code => own
                .iter()
                .map(|row| format!("{}{}\n", " ".repeat(row.left.max(0) as usize), code(&row.text())))
                .collect(),
            Kind::Note | Kind::Picture => own.iter().map(|row| row.text() + "\n").collect(),
            _ => prose(own),
        };
        // What stands in the same place at the beginning of the next page is the same piece.
        let is_same = matches!(kind, Kind::Code) && at > 0 && row.gap.is_none();
        match all.last_mut().filter(|last| is_same && last.kind == kind) {
            Some(last) => last.source.push_str(&source),
            None => {
                let depth = row.left.max(0) as usize;
                all.push(Block { kind, line: row.own.page, depth, source, units: None });
            }
        }
        at = end;
    }
    all
}

/// What the block is that begins at a line, and where it ends.
fn kind(rows: &[Row], at: usize) -> (Kind, usize) {
    let row = &rows[at];
    let until =
        |ends: &dyn Fn(usize) -> bool| (at + 1..rows.len()).find(|&end| ends(end)).unwrap_or(rows.len());
    if row.is_note() {
        return (Kind::Note, until(&|end| !rows[end].is_note() || rows[end].text().starts_with("NOTE")));
    }
    if row.is_formula() {
        let is_part = |own: &Row| own.is_formula() && own.gap.is_some_and(|gap| gap < PARTS);
        return (Kind::Picture, until(&|end| !is_part(&rows[end])));
    }
    if row.is_of_levels() {
        return (Kind::Table, until(&|end| !rows[end].is_of_levels()));
    }
    if row.begins_syntax() {
        let mut depth = 0;
        let end = (at..rows.len()).find(|&end| {
            depth += braces(&rows[end].text());
            depth <= 0
        });
        return (Kind::Syntax, end.map_or(rows.len(), |end| end + 1));
    }
    // The head of the descriptors alone stands above an example of everything that a table of syntax can have, up to the end of its section.
    if row.text() == "Type" {
        return (Kind::Syntax, rows.len());
    }
    let is_head = row.own.line.is_bold && row.cells() > 1;
    if is_head || row.cells() > 4 && row.mark().is_none() {
        // A line of the text has one cell and begins at the margin.
        let ends = |end: usize| {
            let own = &rows[end];
            own.is_note()
                || own.left <= 0 && own.cells() == 1
                || own.mark().is_some()
                || own.begins_syntax()
                || own.gap.is_some_and(|gap| gap > ROWS)
        };
        return (Kind::Table, until(&ends));
    }
    if is_code(rows, at) {
        let mut depth = braces(&row.text());
        let ends = |end: usize, is_open: bool| {
            let own = &rows[end];
            let is_near = own.gap.map_or(is_code(rows, end), |gap| gap < CODE);
            own.is_note() || !(is_near && own.mark().is_none() || is_open && own.left > 0)
        };
        let mut end = at + 1;
        while end < rows.len() && !ends(end, depth > 0) {
            depth += braces(&rows[end].text());
            end += 1;
        }
        return (Kind::Code, end);
    }
    let mut last = row.text();
    let mut end = at + 1;
    while end < rows.len() {
        let own = &rows[end];
        let is_near = match own.gap {
            Some(gap) => gap < CLOSE,
            // A sentence that goes on over the page.
            None => {
                !last.ends_with(['.', ':', ',', ';'])
                    && !is_code(rows, end)
                    && !(own.own.line.is_bold && own.cells() > 1)
            }
        };
        if !is_near || own.mark().is_some() || own.is_note() || own.begins_syntax() {
            break;
        }
        last = own.text();
        end += 1;
    }
    (Kind::Prose, end)
}

/// Whether a line is one of a piece of code: the next one is as far away as lines of code are from each other, or it gives something a value.
fn is_code(rows: &[Row], at: usize) -> bool {
    let row = &rows[at];
    let is_apart = rows.get(at + 1).and_then(|next| next.gap).is_some_and(|gap| gap > CLOSE && gap < CODE);
    let is_plain = row.left > 0 && row.mark().is_none() && !row.is_note();
    // The loop that decodes a tree has more room between its lines than any other piece.
    let is_alone = row.is_assignment()
        || row.text() == "}"
        || row.text() == "do {"
        || row.text().starts_with("} while (");
    is_plain && (is_apart && rows[at + 1].mark().is_none() || is_alone)
}

/// Signs of the notation as C has them.
fn code(text: &str) -> String {
    text.replace(['−', '–'], "-")
}

/// A table of syntax as AV1's text has one: a bar before each line and before its descriptor, and two `@` before an element.
fn syntax(rows: &[Row]) -> String {
    const ELEMENT: &str = concat!("@", "@");
    let mut out = String::new();
    for row in rows {
        let cells = &row.own.line.cells;
        let has_type = cells.len() > 1 && cells[cells.len() - 1].left > cells[0].left + DESCRIPTOR;
        let (own, aside) = if has_type { cells.split_at(cells.len() - 1) } else { (&cells[..], &cells[..0]) };
        let text = own.iter().map(|cell| cell.text.trim()).collect::<Vec<_>>().join(" ");
        let text = code(&text).replace('|', "\\|");
        match aside.first().map(|cell| cell.text.trim()) {
            Some("Type") => out.push_str(&format!("| {text} | **Type**\n")),
            Some(how) => out.push_str(&format!("| {ELEMENT}{text} | {how}\n")),
            None => out.push_str(&format!("| {text} |\n")),
        }
    }
    out
}

fn written(lines: &[Vec<String>]) -> String {
    let line =
        |own: &Vec<String>| own.iter().map(|cell| cell.replace('|', "\\|")).collect::<Vec<_>>().join(" | ");
    lines.iter().map(|own| format!("| {}\n", line(own))).collect()
}

/// A table with a line for each of its rows. It has as many columns as its head has cells; a line that has not all of them goes on with the row that is closer to it.
fn table(rows: &[Row]) -> String {
    let count = rows[0].cells();
    // Where each column is, by the lines that have all.
    let mut columns: Vec<(f64, f64)> = vec![(f64::MAX, f64::MIN); count];
    for row in rows.iter().filter(|row| row.cells() == count) {
        for (column, cell) in columns.iter_mut().zip(&row.own.line.cells) {
            *column = (column.0.min(cell.left), column.1.max(cell.right));
        }
    }
    let column = |left: f64, right: f64| {
        let shared = |&(from, to): &(f64, f64)| right.min(to) - left.max(from);
        (0..count).max_by(|&a, &b| shared(&columns[a]).total_cmp(&shared(&columns[b]))).unwrap_or(0)
    };
    let mut lines: Vec<Vec<String>> = Vec::new();
    // The cells of a line that stands above the row that it belongs to.
    let mut above: Vec<(usize, String)> = Vec::new();
    let add = |line: &mut Vec<String>, cells: &mut dyn Iterator<Item = (usize, String)>| {
        cells.for_each(|(i, text)| line[i] = format!("{} {text}", line[i]).trim().to_string());
    };
    for (at, row) in rows.iter().enumerate() {
        let is_whole = row.cells() == count;
        let cells = row.own.line.cells.iter().enumerate();
        let cells = cells.map(|(i, cell)| {
            (if is_whole { i } else { column(cell.left, cell.right) }, cell.text.trim().to_string())
        });
        let cells: Vec<(usize, String)> = cells.collect();
        if !cells.iter().any(|own| own.0 == 0) {
            let next = rows.get(at + 1).and_then(|next| next.gap);
            let is_above = lines.is_empty() || row.gap.zip(next).is_some_and(|(gap, next)| next + 1.0 < gap);
            match lines.last_mut().filter(|_| !is_above) {
                Some(last) => add(last, &mut cells.into_iter()),
                None => above.extend(cells),
            }
            continue;
        }
        let mut line = vec![String::new(); count];
        add(&mut line, &mut above.drain(..).chain(cells));
        lines.push(line);
    }
    written(&lines)
}

/// The table of levels: its head stands upright, a column behind the other, and comes behind the rows of its page. No cell of a row has a space.
fn levels(rows: &[Row]) -> String {
    let mut head: Vec<(f64, String)> = Vec::new();
    for row in rows.iter().filter(|row| row.own.line.is_bold) {
        match head.last_mut().filter(|(base, _)| row.own.line.base - base < 28.0) {
            Some((base, own)) => {
                *own = format!("{own} {}", row.text());
                *base = row.own.line.base;
            }
            None => head.push((row.own.line.base, row.text())),
        }
    }
    let mut lines = vec![head.into_iter().map(|(_, own)| own).collect::<Vec<_>>()];
    for row in rows.iter().filter(|row| !row.own.line.is_bold) {
        let text = row.text().replace(" × ", "×");
        lines.push(text.split_whitespace().map(str::to_string).collect());
    }
    written(&lines)
}

/// A paragraph, an item of a list with its mark. A section that it names is a link: `[section 8.5.1]`.
fn prose(rows: &[Row]) -> String {
    let (mark, first) = match rows[0].mark() {
        Some((mark, rest)) => (format!("{mark} "), rest),
        None => (String::new(), rows[0].text()),
    };
    let lines: Vec<String> = std::iter::once(first).chain(rows[1..].iter().map(Row::text)).collect();
    format!("{}{mark}{}\n", " ".repeat(rows[0].left.max(0) as usize), linked(&lines.join("\n")))
}

/// The number of a section at the beginning of some words: `8.8.3`, `B.2`, `7`.
fn number(own: &str) -> &str {
    let length = own.find(|c: char| !(c.is_ascii_alphanumeric() || c == '.')).unwrap_or(own.len());
    let own = own[..length].trim_end_matches('.');
    let is_digits = |part: &str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
    let (first, rest) = own.split_once('.').unwrap_or((own, ""));
    let is_annex = first.len() == 1 && first.bytes().all(|b| b.is_ascii_uppercase()) && !rest.is_empty();
    let is_number = (is_digits(first) || is_annex) && (rest.is_empty() || rest.split('.').all(is_digits));
    if is_number { own } else { "" }
}

/// Words with a link in the place of each section that they name: `section 8.8.1`, and `specified in 8.8.3`.
fn linked(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    loop {
        let found = ["section ", "section\n", "Section ", "specified in ", "specified in\n"]
            .iter()
            .filter_map(|words| {
                // Where the word is missing, the number has a point: `specified in 8.8.3`.
                let is_section = words.contains("ection");
                rest.match_indices(words).find_map(|(at, _)| {
                    let number = number(&rest[at + words.len()..]);
                    (!number.is_empty() && (is_section || number.contains('.')))
                        .then_some((at, *words, number))
                })
            });
        let Some((at, words, number)) = found.min_by_key(|(at, ..)| *at) else { break };
        out.push_str(&rest[..at]);
        if words.starts_with("specified") {
            out.push_str(words);
        }
        out.push_str(&format!("[section {number}]"));
        rest = &rest[at + words.len() + number.len()..];
    }
    out + rest
}

/// Everything that a section and those below it say, a paragraph in a line with its place, for who reads it.
pub fn printed(sections: &[Section], from: &str) -> String {
    let mut out = String::new();
    let is_in = |own: &&Section| own.number == from || own.number.starts_with(&format!("{from}."));
    for section in sections.iter().filter(is_in) {
        out.push_str(&format!("== {} {}\n", section.number, section.title));
        let mut counts = BTreeMap::new();
        for block in section.blocks.iter().filter(|block| block.kind != Kind::Heading) {
            let count = counts.entry(format!("{:?}", block.kind)).or_insert(0);
            *count += 1;
            let text = block.source.trim();
            let is_words = matches!(block.kind, Kind::Prose | Kind::Note);
            let text = if is_words { text.replace('\n', " ") } else { format!("\n{text}") };
            out.push_str(&format!("{}{count}: {text}\n", &format!("{:?}", block.kind)[..1]));
        }
    }
    out
}

/// VP9's specification, from its directory.
pub fn read(directory: &Path, names: &Names) -> Result<Text> {
    let sections = pdfs::read(&directory.join(FILE), FILE, How::Placed, names)?;
    text::read(&spec::VP9, sections)
}

#[cfg(test)]
mod tests {
    use super::*;
    use pdf_text::lines::{Cell, Line};

    /// A line by how far it is below the one before it, the size of its letters, whether it is bold, and its cells with their places from the margin.
    type Own<'a> = (f64, f64, bool, &'a [(f64, &'a str)]);

    /// What these lines are cut into: the kind of each block and what it has.
    fn blocks(lines: &[Own]) -> Vec<(Kind, String)> {
        let mut base = 100.0;
        let placed: Vec<Placed> = lines
            .iter()
            .map(|(gap, size, is_bold, cells)| {
                base += gap;
                let cell = |&(left, text): &(f64, &str)| {
                    let left = MARGINS[0] + left;
                    Cell { text: text.into(), left, right: left + 5.0 * text.len() as f64, is_bold: *is_bold }
                };
                let line = Line {
                    cells: cells.iter().map(cell).collect(),
                    base,
                    size: *size,
                    is_bold: *is_bold,
                    is_italic: false,
                    is_fixed: false,
                    is_turned: false,
                    bold: 0,
                    italic: 0,
                    plain: 0,
                    is_artifact: false,
                };
                Placed { line, page: 2 }
            })
            .collect();
        let rows: Vec<Row> = placed
            .iter()
            .zip(lines)
            .map(|(own, (gap, ..))| {
                let left = (own.line.left() - MARGINS[0]).round() as i64;
                Row { own, left, gap: Some(*gap) }
            })
            .collect();
        cut(&rows).into_iter().map(|own| (own.kind, own.source)).collect()
    }

    /// spec 068 FR7: a line of VP9's text is what its place, its distance and its letters make it: a paragraph with the sections that it names as links, an item
    /// of a list, a table of syntax, a piece of code with its depth, and a note.
    #[test]
    fn lines_are_blocks_by_their_places() {
        const TEXT: f64 = 9.96;
        let own = blocks(&[
            (24.0, TEXT, false, &[(0.0, "The mill is specified in 8.8.3 and")]),
            (12.0, TEXT, false, &[(0.0, "grinds by section 7.2:")]),
            (18.0, TEXT, false, &[(18.0, "− Sheep is counted.")]),
            (24.0, TEXT, true, &[(0.0, "mill( a ) {"), (400.0, "Type")]),
            (14.0, TEXT, false, &[(18.0, "wool"), (400.0, "f(1)")]),
            (14.0, TEXT, false, &[(18.0, "b = a || 1")]),
            (14.0, TEXT, false, &[(0.0, "}")]),
            (24.0, TEXT, false, &[(36.0, "if ( a ) {")]),
            (14.0, TEXT, false, &[(54.0, "b = −1")]),
            (14.0, TEXT, false, &[(36.0, "}")]),
            (24.0, 8.0, false, &[(36.0, "NOTE – It is late.")]),
        ]);
        let element = concat!("| @", "@wool | f(1)");
        let syntax = format!("| mill( a ) {{ | **Type**\n{element}\n| b = a \\|\\| 1 |\n| }} |\n");
        assert_eq!(
            own,
            [
                (
                    Kind::Prose,
                    "The mill is specified in [section 8.8.3] and\ngrinds by [section 7.2]:\n".to_string()
                ),
                (Kind::Prose, format!("{}* Sheep is counted.\n", " ".repeat(18))),
                (Kind::Syntax, syntax),
                (Kind::Code, format!("{0}if ( a ) {{\n{1}b = -1\n{0}}}\n", " ".repeat(36), " ".repeat(54))),
                (Kind::Note, "NOTE – It is late.\n".to_string()),
            ]
        );
    }

    /// spec 068 FR7: a table has as many columns as its head, and what stands in the second line of a cell belongs to its row.
    #[test]
    fn rows_have_the_columns_of_their_head() {
        const TEXT: f64 = 9.96;
        let own = blocks(&[
            (24.0, TEXT, true, &[(0.0, "sheep"), (100.0, "wool"), (200.0, "Description")]),
            (18.0, TEXT, false, &[(0.0, "0"), (100.0, "NONE"), (200.0, "It was")]),
            (12.0, TEXT, false, &[(200.0, "shorn")]),
            (18.0, TEXT, false, &[(0.0, "1"), (100.0, "MUCH"), (200.0, "a | b")]),
        ]);
        let table = "| sheep | wool | Description\n| 0 | NONE | It was shorn\n| 1 | MUCH | a \\| b\n";
        assert_eq!(own, [(Kind::Table, table.to_string())]);
    }
}
