//! Fields drawn below a ruler of bits:
//!
//! ```text
//!  0                   1
//!  0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5
//! +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
//! |   Type = 1    |  Chunk Flags  |
//! +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
//! \                               \
//! /             Value             /
//! +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
//! ```
//!
//! A bit has two, three or four columns. A bar stands at a bit and nowhere else, so how many bits a field has is counted and not guessed.
//! What is read is printed again, and has the words of the text with every bar and side in its column.

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, ensure};

use crate::pages::{Paragraph, indentation};
use crate::phrases::number;

/// What stands between two bars, and in the lines below it for as long as it goes on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cell {
    /// Its words, of all its lines.
    pub words: String,
    /// The first bit of it, and the one behind it, in its first line.
    pub first: usize,
    pub end: usize,
    /// How many lines it has.
    pub lines: usize,
    /// Whether it goes on for as long as something else says: one of its sides is none, or `/`, `\\`, `:` or `~`, or it begins or ends inside of
    /// a line and has several.
    pub is_open: bool,
}

/// One line: its two sides, its bars by their bits, what the cells have there, and what stands outside of the box.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Line {
    sides: (String, String),
    bars: Vec<usize>,
    cells: Vec<String>,
    beside: (String, String),
}

/// A line of a row, or one of the box as it is in the text.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Drawn {
    Line(Line),
    Border(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Drawing {
    /// How many bits a line has.
    pub width: usize,
    /// The cells of each row, in the order in which one reads them.
    pub rows: Vec<Vec<Cell>>,
    lines: Vec<Drawn>,
    /// The column of the box, and how many of them a bit has.
    left: usize,
    step: usize,
    /// The lines above the box, which count its bits, and those below it.
    above: Vec<String>,
    below: Vec<String>,
}

/// Where the box is that this line is a border of, how many columns a bit has, and how many bits there are.
fn border(line: &str) -> Option<(usize, usize, usize)> {
    let left = line.find("+-").or(line.find("+="))?;
    let own = &line[left..];
    let own = &own[..own.find(|c: char| !"+-=".contains(c)).unwrap_or(own.len())];
    let own = own.trim_end_matches('-').trim_end_matches('=');
    let bits: Vec<&str> = own.strip_prefix('+')?.strip_suffix('+')?.split('+').collect();
    let step = bits[0].len() + 1;
    let is_ruled = (2..=4).contains(&step) && bits.iter().all(|bit| bit.len() + 1 == step);
    (is_ruled && bits.len().is_multiple_of(8)).then_some((left, step, bits.len()))
}

/// The words of a line, and its bars with their columns.
fn signs(line: &str) -> (Vec<&str>, Vec<usize>) {
    let words = line.split([' ', '|']).filter(|word| !word.is_empty()).collect();
    (words, line.match_indices('|').map(|(at, _)| at).collect())
}

/// Whether a line has numbers and nothing else, as those above a box.
fn has_numbers(line: &str) -> bool {
    let is_one = |word: &str| {
        word.trim_start_matches('+').parse::<u64>().is_ok() || word.starts_with('(') && word.ends_with(')')
    };
    !line.trim().is_empty() && line.split_whitespace().all(is_one)
}

impl Drawing {
    /// Whether a paragraph has a box with bits.
    pub fn is_one(paragraph: &Paragraph) -> bool {
        paragraph.lines.iter().any(|line| border(line).is_some())
    }

    /// The drawing of a paragraph, and the number of the line with which it begins: there can be words above it.
    pub fn read(paragraph: &Paragraph) -> Result<(Drawing, usize)> {
        let lines = &paragraph.lines;
        let first = lines.iter().position(|line| border(line).is_some()).context("no box with bits")?;
        let (left, step, width) = border(&lines[first]).context("no box with bits")?;
        let start = first - lines[..first].iter().rev().take_while(|line| has_numbers(line)).count();
        ensure!(
            start == 0 || lines[start - 1].ends_with([':', '.']),
            "`{}` is above the box",
            lines[start].trim()
        );
        let (above, below) = (lines[start..first].to_vec(), Vec::new());
        let mut own = Drawing { width, rows: Vec::new(), lines: Vec::new(), left, step, above, below };
        own.count()?;
        let last = lines.iter().rposition(|line| own.edge(line).is_some()).unwrap_or(first);
        for (i, line) in lines.iter().enumerate().skip(first) {
            if own.edge(line).is_some() {
                own.lines.push(Drawn::Border(line.clone()));
            } else if i > last && line.chars().nth(left).is_none_or(|c| c == ' ') {
                own.below.push(line.clone());
            } else {
                ensure!(own.below.is_empty(), "`{}` is below the box", line.trim());
                own.lines.push(Drawn::Line(own.line(line).with_context(|| format!("`{}`", line.trim()))?));
            }
        }
        own.cells()?;
        ensure!(!own.rows.is_empty(), "a box without a row");
        let sides = own
            .lines
            .iter()
            .filter_map(|part| if let Drawn::Line(line) = part { Some(&line.sides) } else { None });
        let sides = sides.flat_map(|(one, other)| [one, other]).filter_map(|side| side.chars().next());
        let kinds: BTreeSet<char> = sides
            .filter(|side| "/\\:~".contains(*side))
            .map(|side| if side == '\\' { '/' } else { side })
            .collect();
        ensure!(kinds.len() < 2, "its sides are open in several ways");
        let printed = own.print();
        ensure!(printed.len() == lines.len() - start, "{} lines were read as {}", lines.len(), printed.len());
        for (read, line) in printed.iter().zip(&lines[start..]) {
            ensure!(signs(read) == signs(line), "`{line}` was read as `{read}`");
        }
        Ok((own, start))
    }

    fn right(&self) -> usize {
        self.left + self.width * self.step
    }

    /// Holds the numbers above the box to its bits: each one stands over its own. A text can have none, or number the bytes.
    fn count(&self) -> Result<()> {
        let Some((last, before)) = self.above.split_last() else { return Ok(()) };
        let starts =
            last.char_indices().filter(|(at, c)| *c != ' ' && (*at == 0 || last[..*at].ends_with(' ')));
        let words: Vec<(usize, &str)> =
            starts.map(|(at, _)| (at, last[at..].split(' ').next().unwrap_or_default())).collect();
        let bytes: Vec<&str> =
            words.iter().map(|(_, word)| *word).filter(|word| word.starts_with('+')).collect();
        if before.is_empty() && !bytes.is_empty() {
            let is_each = bytes.iter().enumerate().all(|(i, word)| *word == format!("+{i}"));
            ensure!(is_each && bytes.len() * 8 == self.width, "`{}` does not count its bytes", last.trim());
            return Ok(());
        }
        // A box can end before the numbers do.
        ensure!(words.len() >= self.width, "`{}` does not count {} bits", last.trim(), self.width);
        for (i, (at, word)) in words.iter().enumerate() {
            let is_over =
                i >= self.width || (self.left + i * self.step..self.left + (i + 1) * self.step).contains(at);
            ensure!(*word == (i % 10).to_string() && is_over, "`{word}` does not stand over bit {i}");
        }
        let tens: Vec<&str> = before.iter().flat_map(|line| line.split_whitespace()).collect();
        let is_each = tens.iter().enumerate().all(|(i, word)| *word == ((i + 10) / 10).to_string());
        let is_tens = tens.iter().enumerate().all(|(i, word)| *word == i.to_string());
        let is_all =
            tens.is_empty() || tens.len() == words.len().div_ceil(10) || tens.len() + 10 == words.len();
        ensure!(
            before.len() < 2 && is_all && (is_each || is_tens),
            "`{}` are no tens of bits",
            tens.join(" ")
        );
        Ok(())
    }

    /// Whether two paragraphs draw the same: the same words between the same bits, with the same beside them. How many empty lines something has
    /// that goes on for as long as something else says, and how the lines of the box look, says nothing, and neither do dots in it.
    pub(crate) fn is_same(one: &Paragraph, other: &Paragraph) -> bool {
        let says = |own: &Paragraph| {
            let (mut own, start) = Drawing::read(own).ok()?;
            for cell in own.rows.iter_mut().flatten().filter(|cell| cell.is_open) {
                cell.lines = 1;
                // Dots only say that there is more, and that is said by the sides too.
                if cell.words.bytes().all(|b| b == b'.') {
                    cell.words.clear();
                }
            }
            let beside = own.lines.iter().filter_map(|part| match part {
                Drawn::Line(line) => Some(line.beside.0.trim().to_string() + "|" + line.beside.1.trim()),
                Drawn::Border(_) => None,
            });
            let beside: Vec<String> = beside.filter(|own| own != "|").collect();
            Some((own.width, own.rows, beside, own.below, start))
        };
        says(one).is_some_and(|own| says(other) == Some(own))
    }

    /// Whether this line of the paragraph is one of its box.
    pub(crate) fn has_edge(paragraph: &Paragraph, line: usize) -> bool {
        Drawing::read(paragraph).is_ok_and(|(own, _)| own.edge(&paragraph.lines[line]).is_some())
    }

    /// Between which bits a line of the box is, when a line is one: from the left to the right, or only over a part of a row that ends there.
    fn edge(&self, line: &str) -> Option<(usize, usize)> {
        let own: Vec<char> = line.chars().skip(self.left).take(self.right() + 1 - self.left).collect();
        let is_sign = |at: usize| own.get(at).is_some_and(|c| "+-=".contains(*c));
        let first = if own.first() == Some(&'+') {
            0
        } else {
            (1..own.len()).find(|at| own[*at] == '+' && is_sign(at + 1))?
        };
        let last = (first..own.len())
            .take_while(|at| is_sign(*at) || own[*at] == '|' && *at + 1 == own.len())
            .last()?;
        // Outside of it are the sides of the row, and nothing else.
        let is_side = |at: usize| {
            own[at] == ' ' || (at == 0 || at == self.right() - self.left) && "|/\\:~".contains(own[at])
        };
        let is_one = last >= first + self.step
            && first.is_multiple_of(self.step)
            && (0..first).chain(last + 1..own.len()).all(is_side);
        is_one.then_some((first / self.step, last.div_ceil(self.step)))
    }

    fn line(&self, line: &str) -> Result<Line> {
        const SIDES: [char; 6] = ['|', '/', '\\', ':', '~', ' '];
        let (left, right) = (self.left, self.right());
        let count = line.chars().count().max(right + 1);
        let signs: Vec<char> = line.chars().chain(std::iter::repeat(' ')).take(count).collect();
        let text = |from: usize, to: usize| signs[from..to].iter().collect::<String>().trim().to_string();
        // Dots can go over a side.
        let dots = |at: usize| {
            let from = at - signs[..at].iter().rev().take_while(|c| **c == '.').count();
            let to = at + signs[at..].iter().take_while(|c| **c == '.').count();
            if to > at { (from, to) } else { (at, at + 1) }
        };
        // The side of a row that is open can stand a column too far to the left.
        let is_short = signs[right] == ' ' && "/\\".contains(signs[right - 1]);
        let (own, other) = (dots(left), if is_short { (right - 1, right + 1) } else { dots(right) });
        let sides = (
            signs[own.0..own.1].iter().collect::<String>(),
            signs[other.0..other.1].iter().collect::<String>(),
        );
        let is_side = |side: &str| side.starts_with('.') || side.chars().all(|c| SIDES.contains(&c));
        ensure!(is_side(&sides.0) && is_side(sides.1.trim_end()), "it has no sides");
        let mut bars = vec![left];
        bars.extend((own.1..other.0).filter(|at| signs[*at] == '|'));
        for at in &bars {
            ensure!((at - left).is_multiple_of(self.step), "a bar stands at no bit");
        }
        // A row can be shorter than the box.
        let is_short = sides.1 == " "
            && bars.len() > 1
            && bars.last().is_some_and(|last| text(last + 1, right).is_empty());
        if !is_short {
            bars.push(right);
        }
        let inside = |i: usize| {
            (
                if i == 0 { own.1 } else { bars[i] + 1 },
                if bars[i + 1] == right { other.0 } else { bars[i + 1] },
            )
        };
        let cells = (0..bars.len() - 1).map(|i| text(inside(i).0, inside(i).1)).collect();
        let bars = bars.iter().map(|at| (at - left) / self.step).collect();
        let outside = |from: usize, to: usize| signs[from..to].iter().collect::<String>();
        Ok(Line { sides, bars, cells, beside: (outside(0, own.0), outside(other.1, count)) })
    }

    /// Puts together what the cells of the rows have.
    fn cells(&mut self) -> Result<()> {
        let mut rows: Vec<Vec<Cell>> = Vec::new();
        // The cells of the row that is being read, those of its last line, and the edge that is above the next line.
        let mut row: Vec<Cell> = Vec::new();
        let mut known: Option<Vec<usize>> = None;
        let mut edge = None;
        for part in &self.lines {
            let line = match part {
                Drawn::Border(line) => {
                    let own = self.edge(line).context("no line of the box")?;
                    let is_end = known.as_ref().is_some_and(|bars| own.0 == 0 && bars.last() == Some(&own.1));
                    if own == (0, self.width) || is_end {
                        ensure!(!row.is_empty() || rows.is_empty(), "`{}` has no row above it", line.trim());
                        rows.extend((!row.is_empty()).then(|| std::mem::take(&mut row)));
                        known = None;
                    }
                    ensure!(edge.is_none(), "`{}` is below another line", line.trim());
                    edge = Some(own);
                    continue;
                }
                Drawn::Line(line) => line,
            };
            let shown = || line.cells.join(" | ");
            let is_open = |i: usize| {
                let is_straight = |side: &str| side == "|";
                i == 0 && !is_straight(&line.sides.0)
                    || i + 2 == line.bars.len()
                        && line.bars[i + 1] == self.width
                        && !is_straight(&line.sides.1)
            };
            let new = |i: usize| Cell {
                words: line.cells[i].clone(),
                first: line.bars[i],
                end: line.bars[i + 1],
                lines: 1,
                is_open: is_open(i),
            };
            let count = line.cells.len();
            // The first cell of this line that goes on with one of the row, and that one.
            let goes_on = match (&known, edge) {
                (None, _) => None,
                // Every cell goes on.
                (Some(bars), None) => {
                    ensure!(*bars == line.bars, "the lines of `{}` have other bars", shown());
                    let first = row.len() - count;
                    for i in 0..count {
                        row[first + i].goes_on(&line.cells[i], is_open(i));
                    }
                    continue;
                }
                // The part before the edge goes on, or that behind it.
                (Some(_), Some((from, to))) => {
                    let is_it = if from > 0 {
                        to == self.width && line.bars[1] == from
                    } else {
                        row.last().is_some_and(|cell| cell.first == to)
                    };
                    ensure!(is_it, "nobody knows what goes on in `{}`", shown());
                    Some(row.len() - 1)
                }
            };
            if let Some(last) = goes_on {
                row[last].goes_on(&line.cells[0], true);
            }
            row.extend(
                (usize::from(goes_on.is_some())..count)
                    .filter(|i| goes_on.is_none() || !line.is_outside(*i))
                    .map(new),
            );
            (known, edge) = (Some(line.bars.clone()), None);
        }
        rows.extend((!row.is_empty()).then_some(row));
        self.rows = rows;
        Ok(())
    }

    /// The lines of the text, without the spaces before all of them.
    pub fn picture(&self) -> Vec<String> {
        let lines = self.print();
        let least =
            lines.iter().filter(|line| !line.is_empty()).map(|line| indentation(line)).min().unwrap_or(0);
        lines.iter().map(|line| line[least.min(line.len())..].to_string()).collect()
    }

    /// The lines of the drawing.
    pub fn print(&self) -> Vec<String> {
        let line = |line: &Line| {
            let mut out = format!("{:left$}", line.beside.0, left = self.left);
            out += &line.sides.0;
            for (i, bars) in line.bars.windows(2).enumerate() {
                let (from, is_last) = (out.chars().count(), bars[1] == self.width);
                let to = self.left + bars[1] * self.step - if is_last { line.sides.1.len() - 1 } else { 0 };
                out += &format!("{:^width$}", line.cells[i], width = to.saturating_sub(from));
                out += if is_last { &line.sides.1 } else { "|" };
            }
            format!("{out}{}", line.beside.1).trim_end().to_string()
        };
        let part = |part: &Drawn| match part {
            Drawn::Border(own) => own.clone(),
            Drawn::Line(own) => line(own),
        };
        self.above
            .iter()
            .cloned()
            .chain(self.lines.iter().map(part))
            .chain(self.below.iter().cloned())
            .collect()
    }
}

impl Line {
    /// Whether a cell is no part of the box: behind a row that ends inside of a line.
    fn is_outside(&self, i: usize) -> bool {
        i + 1 == self.cells.len() && self.sides.1 == " " && self.cells[i].is_empty()
    }
}

impl Cell {
    fn goes_on(&mut self, words: &str, is_open: bool) {
        let words: Vec<&str> = self.words.split_whitespace().chain(words.split_whitespace()).collect();
        self.words = words.join(" ");
        self.lines += 1;
        self.is_open |= is_open;
    }
}

/// A field that is drawn once, or a group of fields that is drawn several times: `Gap Ack Block #1 Start`, `Gap Ack Block #1 End`, …,
/// `Gap Ack Block #N End`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Part {
    One(Field),
    /// What stands before the number of each, where all of them have it: `Gap Ack Block`; and the last number, or how many are drawn when they have
    /// none. There is no last one when dots stand behind it, or between some without numbers.
    Many {
        name: Option<String>,
        fields: Vec<Field>,
        last: Option<String>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    /// `(optional)`, `(a_rwnd)`
    pub note: Option<String>,
    /// How many bits it has, unless something else says it.
    pub bits: Option<usize>,
    pub value: Option<Value>,
}

/// What stands behind `=`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    /// `= 0xC1`, with the number as it is written.
    Is(u64, String),
    /// `= Variable`
    Variable,
    /// `= N`: how often the group is there whose last number this is.
    Count(String),
    /// `= 16 + 2 * N`
    Sum(u64, u64, String),
}

/// The number of a cell among others with its name: `#1`, `-1`, `N`, `#N-1`.
fn index(word: &str) -> Option<&str> {
    let own = word.strip_prefix(['#', '-']).unwrap_or(word);
    let first = own.strip_suffix("-1").unwrap_or(own);
    let is_letter = matches!(first, "N" | "M" | "n");
    (is_letter || !own.is_empty() && own.len() < 3 && own.bytes().all(|b| b.is_ascii_digit())).then_some(own)
}

/// Holds the numbers of a group to counting: `1`, `2`, `...`, `N-1`, `N`. Without the dots, `N-1` is there.
fn is_counted(numbers: &[&str]) -> Result<()> {
    let begins = |word: &str| word.starts_with(['N', 'M', 'n']);
    let shown = || format!("`{}` does not count", numbers.join(" "));
    let count = numbers.iter().take_while(|word| **word != "..." && !begins(word)).count();
    let is_one = |(i, word): (usize, &&str)| *word == (i + 1).to_string();
    ensure!(numbers[..count].iter().enumerate().all(is_one), "{}", shown());
    let rest = &numbers[count..];
    let has_dots = rest.first() == Some(&"...");
    let is_end = match rest[usize::from(has_dots)..] {
        [] => true,
        [last] => has_dots && begins(last) && last.len() == 1,
        [before, last] => begins(last) && last.len() == 1 && before == format!("{last}-1"),
        _ => false,
    };
    ensure!(is_end, "{}", shown());
    Ok(())
}

/// A name without its number, what of it stands before that, and the number.
fn numbered(name: &str) -> Option<(String, String, String)> {
    let words: Vec<&str> = name.split(' ').collect();
    let (at, word) = words
        .iter()
        .enumerate()
        .skip(1)
        .find_map(|(i, word)| index(word).map(|own| (i, own)))
        .or_else(|| {
        // `Stream-1`, `Response#1`
        let (i, word) =
            words.iter().enumerate().find(|(_, word)| word.contains(['#', '-']) && split(word).is_some())?;
        Some((i, split(word)?.1))
    })?;
    let stem = split(words[at]).map(|(stem, _)| stem);
    let before: Vec<&str> = words[..at].iter().copied().chain(stem).collect();
    let all: Vec<&str> = before.iter().copied().chain(words[at + 1..].iter().copied()).collect();
    Some((all.join(" "), before.join(" "), word.to_string()))
}

/// `Stream-1` as `Stream` and `1`; `N-1` is a number itself.
fn split(word: &str) -> Option<(&str, &str)> {
    let at = word.find(['#', '-']).filter(|at| *at > 0 && index(word).is_none())?;
    Some((&word[..at], index(&word[at..])?))
}

impl Field {
    fn of(cell: &Cell, width: usize) -> Result<Field> {
        let (own, value) = match cell.words.split_once('=') {
            Some((own, value)) => (own.trim(), Some(Value::read(value.trim())?)),
            None => (cell.words.as_str(), None),
        };
        // `(Reserved)` is a name.
        let note = own.strip_suffix(')').and_then(|own| own.rsplit_once(" ("));
        let (name, note) = match note {
            Some((name, note)) => (name, Some(note.to_string())),
            None => (own.strip_prefix('(').and_then(|own| own.strip_suffix(')')).unwrap_or(own), None),
        };
        let bits = cell.end - cell.first;
        ensure!(cell.is_open || cell.lines == 1 || bits == width, "`{name}` has several lines beside others");
        let bits = (!cell.is_open).then_some(bits * cell.lines);
        Ok(Field { name: name.to_string(), note, bits, value })
    }

    /// Whether it only says that there are more of those before it.
    fn is_more(&self) -> bool {
        self.name.is_empty() || self.name.bytes().all(|b| b == b'.')
    }
}

impl Value {
    fn read(text: &str) -> Result<Value> {
        let is_letter = |text: &str| matches!(text, "N" | "M" | "n");
        if text == "Variable" {
            return Ok(Value::Variable);
        }
        if is_letter(text) {
            return Ok(Value::Count(text.into()));
        }
        if let Some((first, rest)) = text.split_once(" + ") {
            let (one, other) = rest.split_once(" * ").with_context(|| format!("`{text}` is no sum"))?;
            let (each, letter) = if is_letter(other) { (one, other) } else { (other, one) };
            ensure!(is_letter(letter), "`{text}` is no sum");
            return Ok(Value::Sum(number(first)?, number(each)?, letter.into()));
        }
        Ok(Value::Is(number(text)?, text.into()))
    }
}

impl Drawing {
    /// Its fields, in their order.
    pub fn parts(&self) -> Result<Vec<Part>> {
        let cells = self.rows.iter().flatten().map(|cell| Field::of(cell, self.width));
        let all: Vec<Field> = cells.collect::<Result<_>>()?;
        let named: Vec<Option<(String, String, String)>> =
            all.iter().map(|field| numbered(&field.name)).collect();
        // A number is one when another field has the same name with another number.
        let is_one_of = |i: usize| {
            let own = named[i].as_ref();
            own.is_some_and(|own| named.iter().flatten().any(|other| other.0 == own.0 && other.2 != own.2))
        };
        let plain = |i: usize| {
            if is_one_of(i) {
                named[i].as_ref().map_or(String::new(), |own| own.0.clone())
            } else {
                all[i].name.clone()
            }
        };
        let same = |i: usize, j: usize| {
            let is_same = |one: &Field, other: &Field| {
                // The first one can be there always, and the others not.
                let has_note =
                    one.note == other.note || one.note.is_none() && other.note.as_deref() == Some("optional");
                (one.bits, &one.value) == (other.bits, &other.value) && has_note
            };
            plain(i) == plain(j) && is_same(&all[i], &all[j])
        };
        let mut found: Vec<Part> = Vec::new();
        let mut i = 0;
        while i < all.len() {
            // How many fields a group has that begins here, and is there once more.
            let number = |i: usize| named[i].as_ref().filter(|_| is_one_of(i)).map(|own| own.2.as_str());
            let is_group = |count: usize| {
                let next = (i + count..all.len()).find(|j| !all[*j].is_more());
                let is_apart = next.is_some_and(|next| next > i + count);
                let is_same =
                    |next: usize| next + count <= all.len() && (0..count).all(|k| same(i + k, next + k));
                let is_first =
                    |count: usize| (i..i + count).all(|j| number(j).is_some() && number(j) == number(i));
                let is_new = |next: usize| number(next).is_some() && number(next) != number(i);
                next.is_some_and(|next| {
                    is_same(next) && (is_first(count) && is_new(next) || is_apart || all[i].bits.is_none())
                })
            };
            let count = (1..=all.len() - i).filter(|_| !all[i].is_more()).find(|count| is_group(*count));
            let Some(count) = count else {
                ensure!(!all[i].is_more(), "nobody knows of what there are more");
                found.push(Part::One(all[i].clone()));
                i += 1;
                continue;
            };
            let first = i;
            let mut last = first;
            while i < all.len() {
                if all[i].is_more() {
                    i += 1;
                } else if i + count <= all.len() && (0..count).all(|k| same(first + k, i + k)) {
                    last = i;
                    i += count;
                } else {
                    break;
                }
            }
            let before = |j: usize| named[j].as_ref().filter(|_| is_one_of(j)).map(|own| own.1.clone());
            let name =
                before(first).filter(|own| (first..first + count).all(|j| before(j).as_ref() == Some(own)));
            let fields = (first..first + count).map(|j| {
                let name_of = |own: &String| {
                    plain(j).strip_prefix(own.as_str()).map(|rest| rest.trim_start().to_string())
                };
                let rest = name.as_ref().and_then(name_of).filter(|rest| !rest.is_empty());
                Field { name: rest.unwrap_or_else(|| plain(j)), ..all[j].clone() }
            });
            // Each field of the group counts.
            for k in 0..count {
                let mut at = 0;
                let own = (first..i).filter(|j| {
                    let is_own = all[*j].is_more() || at % count == k;
                    at += usize::from(!all[*j].is_more());
                    is_own
                });
                let own = own.filter_map(|j| if all[j].is_more() { Some("...") } else { number(j) });
                is_counted(&own.collect::<Vec<_>>())?;
            }
            let is_same = |j: usize| number(j) == number(last);
            ensure!((last..last + count).all(is_same), "`{}` has another number", all[last].name);
            let has_dots = |mut fields: std::ops::Range<usize>| fields.any(|j| all[j].is_more());
            let last = match number(last) {
                Some(own) if !has_dots(last + count..i) => Some(own.to_string()),
                None if !has_dots(first..i) => Some(((i - first) / count).to_string()),
                _ => None,
            };
            let fields = fields.collect();
            found.push(Part::Many { name, fields, last });
        }
        self.sums(&found)?;
        Ok(found)
    }

    /// Holds what the values say of groups to these: `= N`, and `= 16 + 2 * N`.
    fn sums(&self, parts: &[Part]) -> Result<()> {
        let bytes = |field: &Field| field.bits.filter(|bits| bits % 8 == 0).map(|bits| bits as u64 / 8);
        let group = |letter: &str| {
            let is_it = |part: &&Part| matches!(part, Part::Many { last: Some(last), .. } if last == letter);
            let Some(Part::Many { fields, .. }) = parts.iter().find(is_it) else { return None };
            Some(fields)
        };
        let mut fixed = Some(0);
        for part in parts {
            if let Part::One(field) = part {
                fixed = fixed.zip(field.bits).map(|(sum, bits)| sum + bits as u64);
            }
        }
        let mut counted = BTreeSet::new();
        for part in parts {
            let Part::One(Field { name, value: Some(value), .. }) = part else { continue };
            match value {
                Value::Count(letter) => {
                    ensure!(counted.insert(letter), "two fields count {letter}");
                    group(letter)
                        .with_context(|| format!("`{name}` counts {letter}, and nothing has that number"))?;
                }
                Value::Sum(first, each, letter) => {
                    let fields = group(letter)
                        .with_context(|| format!("`{name}`: nothing has the number {letter}"))?;
                    let size: Option<u64> = fields.iter().map(bytes).sum();
                    ensure!(fixed == Some(first * 8) && size == Some(*each), "`{name}` is another sum");
                }
                Value::Is(..) | Value::Variable => {}
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EDGE: &str = "+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+";

    fn paragraph(lines: &str) -> Paragraph {
        Paragraph::of(lines.lines().map(|line| line.replace("EDGE", EDGE)).collect())
    }

    fn read(lines: &str) -> Drawing {
        Drawing::read(&paragraph(lines)).unwrap().0
    }

    fn why(lines: &str) -> String {
        let read = Drawing::read(&paragraph(lines)).and_then(|(own, _)| own.parts());
        format!("{:#}", read.unwrap_err())
    }

    fn one(name: &str, bits: Option<usize>, value: Option<Value>) -> Part {
        Part::One(Field { name: name.into(), note: None, bits, value })
    }

    /// spec 069 FR1, spec 003 FR8: how many bits a field has is where its bars stand, below numbers that count them. A field over several
    /// lines has all of their bits, and one between `/` and `\` has as many as something else says.
    #[test]
    fn fields_have_the_bits_between_their_bars() {
        let own = read(
            "  0                   1\n  0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5\n EDGE\n |   Type = 1    |  Res  |I|U|B|E|\n EDGE\n |                               |\n \
             |           TSN (tsn)           |\n EDGE\n \\                               \\\n /             Data              /\n EDGE",
        );
        assert_eq!((own.width, own.rows.len()), (16, 3));
        let note =
            Part::One(Field { name: "TSN".into(), note: Some("tsn".into()), bits: Some(32), value: None });
        assert_eq!(
            own.parts().unwrap(),
            [
                one("Type", Some(8), Some(Value::Is(1, "1".into()))),
                one("Res", Some(4), None),
                one("I", Some(1), None),
                one("U", Some(1), None),
                one("B", Some(1), None),
                one("E", Some(1), None),
                note,
                one("Data", None, None),
            ]
        );
    }

    /// spec 069 FR1, spec 003 FR8: a bit has two, three or four columns; the numbers above can be missing, count each ten, or name the bytes; and
    /// words can stand beside the box, or above it.
    #[test]
    fn boxes_have_several_forms() {
        let three = "+--+--+--+--+--+--+--+--+";
        let of_three = format!("  0  1  2  3  4  5  6  7\n{three}\n|QR|   Opcode  |AA|TC|\n{three}");
        assert_eq!(
            read(&of_three).rows[0].iter().map(|cell| cell.end - cell.first).collect::<Vec<_>>(),
            [1, 4, 1, 1]
        );
        let four = "+---+---+---+---+---+---+---+---+";
        let of_four = format!(
            "  0   1   2   3   4   5   6   7\n{four}\n| H |     Length (7+)       |   | 5 bytes\n+---+-----------------------+---+"
        );
        assert_eq!(
            read(&of_four).rows[0].iter().map(|cell| cell.end - cell.first).collect::<Vec<_>>(),
            [1, 6, 1]
        );
        let bytes = format!(
            "            +0 (MSB)                            +1 (LSB)\n    {four}---+---+---+---+---+---+---+---+\n 0: |                             CODE                              |\n    {four}---+---+---+---+---+---+---+---+"
        );
        assert_eq!(read(&bytes).parts().unwrap(), [one("CODE", Some(16), None)]);
        let above =
            Paragraph::of(format!("Each has this format:\n{of_three}").lines().map(str::to_string).collect());
        assert_eq!(Drawing::read(&above).unwrap().1, 1);
        // Part of a line, and nothing below the last one.
        let short = read("  0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5\n EDGE\n |  Message Type |\n +-+-+-+-+-+-+-+-+");
        assert_eq!(short.parts().unwrap(), [one("Message Type", Some(8), None)]);
        let open = read(" EDGE\n |     Type      | Text        ...");
        assert_eq!(open.parts().unwrap(), [one("Type", Some(8), None), one("Text", None, None)]);
    }

    /// spec 069 FR1, spec 003 FR8: a field can end and another one begin inside of a line that they share.
    #[test]
    fn fields_can_share_a_line() {
        let own = read(
            " EDGE\n |            First              |\n |               +-+-+-+-+-+-+-+-+\n |               |     Next      |\n EDGE",
        );
        let shown: Vec<_> = own.rows[0]
            .iter()
            .map(|cell| (cell.words.as_str(), cell.first, cell.end, cell.is_open))
            .collect();
        assert_eq!(shown, [("First", 0, 16, true), ("Next", 8, 16, false)]);
    }

    /// spec 069 FR1, spec 003 FR8: fields with numbers are a group that is there several times, and the last number is the one that another field
    /// counts, or by which a length is said.
    #[test]
    fn numbered_fields_are_groups() {
        let blocks = " EDGE\n |  Blocks = N   |  Length = 2 + 2 * N  |\n EDGE\n |  Block #1 Start |  Block #1 End |\n EDGE\n /              ...              /\n EDGE\n |  Block #N Start |  Block #N End |\n EDGE";
        let blocks = blocks
            .replace("|  Length = 2 + 2 * N  |", "| L = 2 + 2 * N |")
            .replace("|  Block #1 Start |  Block #1 End |", "|  Block 1 From | Block 1 To    |")
            .replace("|  Block #N Start |  Block #N End |", "|  Block N From | Block N To    |");
        let field = |name: &str| Field { name: name.into(), note: None, bits: Some(8), value: None };
        assert_eq!(
            read(&blocks).parts().unwrap(),
            [
                one("Blocks", Some(8), Some(Value::Count("N".into()))),
                one("L", Some(8), Some(Value::Sum(2, 2, "N".into()))),
                Part::Many {
                    name: Some("Block".into()),
                    fields: vec![field("From"), field("To")],
                    last: Some("N".into())
                },
            ]
        );
        for (from, to, reason) in [
            ("2 + 2 * N", "4 + 2 * N", "`L` is another sum"),
            ("2 + 2 * N", "2 + 2 * M", "nothing has the number M"),
            ("Blocks = N", "Blocks = M", "nothing has that number"),
            ("Block N To", "Other N To", "nobody knows of what there are more"),
        ] {
            let found = why(&blocks.replace(from, to));
            assert!(found.contains(reason), "{to}: {found}");
        }
        let stream = " EDGE\n |  Stream-1     |     Sequence-1|\n EDGE\n \\                               /\n EDGE\n |  Stream-N     |     Sequence-N|\n EDGE";
        assert!(
            matches!(&read(stream).parts().unwrap()[..], [Part::Many { name: None, fields, last: Some(last) }] if fields.len() == 2 && last == "N")
        );
    }

    /// spec 069 FR1, spec 003 FR8: a drawing whose bars or numbers stand elsewhere is refused.
    #[test]
    fn what_stands_at_no_bit_is_refused() {
        let right = "  0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5\n EDGE\n |     Type      |    Length     |\n EDGE\n";
        assert!(Drawing::read(&paragraph(right)).is_ok());
        for (from, to, reason) in [
            ("Type      |", "Type     | ", "a bar stands at no bit"),
            ("7 8 9", "7 9 9", "`9` does not stand over bit 8"),
            ("  0 1", "    0 1", "`0` does not stand over bit 0"),
            ("4 5\n", "4\n", "does not count 16 bits"),
            ("|     Type", "#     Type", "it has no sides"),
            (" EDGE\n |", " EDGE\n EDGE\n |", "is below another line"),
            ("|    Length     |", "|    Length = x |", "`x`"),
        ] {
            let found = why(&right.replacen(from, to, 1));
            assert!(found.contains(reason), "{to}: {found}");
        }
        assert!(!Drawing::is_one(&paragraph("+-------+-------+\n| Name  | Value |\n+-------+-------+")));
    }
}
