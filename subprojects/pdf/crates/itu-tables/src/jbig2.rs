//! JBIG2: the tables of ITU-T T.88 that its decoder looks things up in: where the adaptive pixels are by themselves (table 5), the ranges of whole numbers
//! (table A.1), the fifteen standard tables of words (annex B.5) and the estimates of the arithmetic coder (table E.1).
//!
//! Every cell is printed back from what was read of it. The words of the standard tables are also made from their lengths, as B.3 says, and have to be the
//! ones that are printed; and the ranges of a table follow each other without a gap, but where the text says otherwise itself.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::tables::{Cell, Table};
use units::marks::number_of;

/// The titles by which the tables are found, as numbers of their words, for these may not stand here (spec 003 FR14).
struct Titles {
    nominal: u64,
    integers: u64,
    /// What stands in front of a table of words that has none for no number, and of one that has.
    has_none: [u64; 2],
    words: u64,
    estimates: u64,
}

const TITLES: Titles = Titles {
    nominal: 0x6f54_1463_ac20_03dc,
    integers: 0xa08c_3588_ac85_64d3,
    has_none: [0x88df_f74c_7966_f59d, 0x88df_f64c_7966_f3ea],
    words: 0xbb8c_2e01_5d1f_c40f,
    estimates: 0x852e_d66d_ec2d_e0a6,
};

/// How many standard tables there are (B.1 to B.15).
const STANDARDS: usize = 15;

/// Where the text's own ranges overlap: the row of table B.7 that begins at the first number ends at the second one, and by its bits it has one number less
/// (docs/spec-issues/jbig2-tables-and-steps.md).
const OVERLAPS: [(i64, i64); 1] = [(-64, -32)];

/// The minus of the text, which one table has as a hyphen in one place.
fn plain(text: &str) -> String {
    text.replace(['–', '−'], "-")
}

fn integer(text: &str) -> Result<i64> {
    let text = plain(text);
    let value: i64 = text.parse().with_context(|| format!("`{text}` is no number"))?;
    ensure!(value.to_string() == text, "`{text}` is read as {value}");
    Ok(value)
}

/// The first and the last number of a line, of which one can be endless.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Range {
    Between(i64, i64),
    From(i64),
    UpTo(i64),
    None,
}

impl Range {
    fn read(text: &str) -> Result<Range> {
        let text = plain(text);
        Ok(match text.split_once(" . . . ") {
            None if text == "OOB" => Range::None,
            None => Range::Between(integer(&text)?, integer(&text)?),
            Some((first, "∞")) => Range::From(integer(first)?),
            Some(("-∞", last)) => Range::UpTo(integer(last)?),
            Some((first, last)) => Range::Between(integer(first)?, integer(last)?),
        })
    }
}

/// What stands in the last column: a word, and then the number less another one with so many bits, `10 + (VAL – 16) encoded as 8 bits`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Encoding {
    word: String,
    /// What is subtracted, whether from the number or the other way round, and how many bits it has.
    offset: Option<(i64, bool, usize)>,
}

impl Encoding {
    /// `is_absolute`: numbers below 0 are written with their sign turned (table A.1), and not counted from the end of their range.
    fn print(&self, is_absolute: bool) -> String {
        let Some((base, is_down, bits)) = self.offset else { return self.word.clone() };
        let own = match (is_down, is_absolute) {
            (false, _) if base == 0 => "VAL".to_string(),
            (false, _) if base < 0 => format!("(VAL + {})", -base),
            (false, _) => format!("(VAL - {base})"),
            (true, true) => format!("(-VAL - {})", -base),
            (true, false) => format!("({base} - VAL)"),
        };
        let bits = if bits == 1 { "1 bit".to_string() } else { format!("{bits} bits") };
        format!("{} + {own} encoded as {bits}", self.word)
    }

    /// The word of a line, whose range and number of bits are known.
    fn read(text: &str, range: Range, bits: usize, is_absolute: bool) -> Result<Encoding> {
        let text = plain(text);
        let word = text.split(' ').next().unwrap_or_default().to_string();
        ensure!(!word.is_empty() && word.bytes().all(|b| b"01".contains(&b)), "`{text}` begins with no word");
        let offset = match range {
            Range::None => None,
            _ if bits == 0 => None,
            // In table A.1 the range below 0 is counted from its end, which is nearest to 0.
            Range::Between(first, last) if is_absolute && last < 0 => {
                (first != last).then_some((last, true, bits))
            }
            Range::Between(first, _) | Range::From(first) => Some((first, false, bits)),
            Range::UpTo(last) => Some((last, true, bits)),
        };
        let own = Encoding { word, offset };
        ensure!(own.print(is_absolute) == text, "`{text}` is read as `{}`", own.print(is_absolute));
        Ok(own)
    }
}

/// How many bits tell the numbers of a range apart.
fn bits_of(range: Range) -> Result<usize> {
    match range {
        Range::Between(first, last) => {
            let count = u64::try_from(last - first + 1).context("a range that goes down")?;
            ensure!(count.is_power_of_two(), "{first} to {last} are {count} numbers");
            Ok(count.trailing_zeros() as usize)
        }
        Range::From(_) | Range::UpTo(_) => Ok(32),
        Range::None => Ok(0),
    }
}

/// A line of a table of words: its range, the length of its word, and how many bits stand behind it.
type Line = (Range, usize, usize);

/// The words of some lengths, as B.3 makes them: in the order of the lines, the shorter ones first.
fn words(lengths: &[usize]) -> Vec<String> {
    let mut found = vec![String::new(); lengths.len()];
    let mut next = 0u64;
    for length in 1..=lengths.iter().copied().max().unwrap_or(0) {
        next *= 2;
        for (i, own) in lengths.iter().enumerate() {
            if *own == length {
                found[i] = format!("{next:0length$b}");
                next += 1;
            }
        }
    }
    found
}

/// One of the standard tables: its lines from the first one on, then the endless ones, and then the one for no number.
fn standard(table: &Table, has_none: bool) -> Result<Vec<Line>> {
    let column = |column: usize| -> Result<Vec<String>> {
        let cell =
            table.row(1).find(|cell| cell.column == column).with_context(|| format!("no column {column}"))?;
        Ok(cell.lines.iter().map(|line| line.text().trim().to_string()).collect())
    };
    let (ranges, lengths, bits, encodings) = (column(0)?, column(1)?, column(2)?, column(3)?);
    ensure!(ranges.len() == lengths.len() && ranges.len() == encodings.len(), "columns of other lengths");
    let mut lines = Vec::new();
    for (i, text) in ranges.iter().enumerate() {
        let range = Range::read(text)?;
        let length: usize = lengths[i].parse()?;
        // The line for no number has nothing in this column.
        let own = match (range, bits.get(i)) {
            (Range::None, None) => 0,
            (_, Some(bits)) => bits.parse()?,
            _ => bail!("`{text}` has no number of bits"),
        };
        match range {
            Range::Between(first, last) if OVERLAPS.contains(&(first, last)) => {
                ensure!(bits_of(Range::Between(first, last - 1))? == own, "`{text}` has {own} bits");
            }
            _ => ensure!(bits_of(range)? == own, "`{text}` has {own} bits"),
        }
        let encoding = Encoding::read(&encodings[i], range, own, false)?;
        ensure!(encoding.word.len() == length, "`{}` has {length} digits", encoding.word);
        lines.push((range, length, own));
    }
    // Each word is the one that its length gives it.
    let made = words(&lines.iter().map(|(_, length, _)| *length).collect::<Vec<_>>());
    for (own, printed) in made.iter().zip(&encodings) {
        ensure!(printed.split(' ').next() == Some(own), "`{printed}` begins with another word than {own}");
    }
    // One number after the other, from the first line to the last one, and the endless ranges at both ends.
    let mut next = None;
    let (mut first, mut upper, mut lower, mut none) = (None, None, None, false);
    for (range, _, own) in &lines {
        match *range {
            Range::Between(from, _) => {
                ensure!(next.is_none_or(|next| next == from), "a gap in front of {from}");
                ensure!(upper.is_none() && lower.is_none() && !none, "{from} stands behind an endless range");
                first = first.or(Some(from));
                next = Some(from + (1i64 << own));
            }
            Range::From(from) => ensure!(upper.replace(from).is_none(), "two endless ranges up"),
            Range::UpTo(to) => ensure!(
                lower.replace(to).is_none() && upper.is_none(),
                "an endless range behind the other one"
            ),
            Range::None => ensure!(!std::mem::replace(&mut none, true), "two lines without a number"),
        }
    }
    ensure!(
        upper.is_none_or(|upper| Some(upper) == next),
        "the endless range begins at {upper:?}, and not at {next:?}"
    );
    ensure!(
        lower.is_none_or(|lower| Some(lower + 1) == first),
        "the endless range ends at {lower:?}, in front of {first:?}"
    );
    ensure!(none == has_none, "a table that says {has_none} has {none}");
    Ok(lines)
}

/// The ranges of table A.1, without their signs: the first number and how many bits it has. Each range is there twice, once below 0.
fn integers(table: &Table) -> Result<Vec<(i64, usize)>> {
    let mut found: Vec<(i64, usize)> = Vec::new();
    let mut below: Vec<(i64, usize)> = Vec::new();
    let text = |row: usize, column: usize| -> Result<String> {
        Ok(table.row(row).find(|cell| cell.column == column).context("an empty cell")?.text())
    };
    let mut words = Vec::new();
    for row in 1..table.rows {
        let range = Range::read(&text(row, 0)?)?;
        let bits = bits_of(range)?;
        let encoding = Encoding::read(&text(row, 1)?, range, bits, true)?;
        match range {
            Range::Between(_, last) if last < 0 => below.push((-last, bits)),
            Range::Between(first, _) => found.push((first, bits)),
            Range::From(first) => found.push((first, bits)),
            Range::UpTo(last) => below.push((-last, bits)),
            Range::None => {}
        }
        words.push((range, encoding.word));
    }
    // Below 0 the first range is written in two parts, for its 0 stands for no number: 1, and then 2 and 3.
    ensure!(
        below[..2] == [(1, 0), (2, 1)] && found[0] == (0, 2),
        "the first range is {found:?} and {below:?}"
    );
    ensure!(below[2..] == found[1..], "below 0 are {below:?}");
    ensure!(found.windows(2).all(|two| two[0].0 + (1i64 << two[0].1) == two[1].0), "a gap in {found:?}");
    // The word of a range is its sign, a 1 for each range in front of it, and a 0 but for the last one.
    for (range, word) in &words {
        let (sign, least) = match *range {
            Range::Between(_, last) if last < 0 => ("1", -last),
            Range::Between(first, _) | Range::From(first) => ("0", first),
            Range::UpTo(last) => ("1", -last),
            Range::None => ("1", 0),
        };
        let i = found.iter().rposition(|(first, _)| *first <= least).context("no range")?;
        let mut own = format!("{sign}{}{}", "1".repeat(i), if i + 1 < found.len() { "0" } else { "" });
        // In the first range two bits follow, and what they are is part of the word where only one number, or two, is meant.
        match *range {
            Range::Between(-1, -1) => own += "01",
            Range::Between(-3, -2) => own += "1",
            Range::None => own += "00",
            _ => {}
        }
        ensure!(*word == own, "{range:?} has the word {word}, and not {own}");
    }
    Ok(found)
}

/// The estimates of table E.1: how much of the interval is the less probable one's, the next estimate after either, and whether the two change their places.
fn estimates(table: &Table) -> Result<Vec<(u32, usize, usize, bool)>> {
    let mut found = Vec::new();
    for (i, row) in table.by_lines(2).into_iter().enumerate() {
        let [index, own, binary, decimal, more, less, is_switched] = &row[..] else {
            bail!("a row of {} cells", row.len())
        };
        ensure!(*index == i.to_string(), "the estimate {index} is the number {i}");
        let qe = u32::from_str_radix(own.strip_prefix("0x").context("no hexadecimal number")?, 16)?;
        ensure!(format!("0x{qe:04X}") == *own && format!("{qe:016b}") == *binary, "{own} is not {binary}");
        // It is of an interval in which 0x8000 stands for 0.75 (E.2.5), and the table divides by the whole number below that.
        let probability = f64::from(qe) / (4.0 / 3.0 * 32768.0f64).floor();
        ensure!(format!("{probability:.6}") == *decimal, "{own} is {probability:.6} and not {decimal}");
        found.push((qe, more.parse()?, less.parse()?, is_switched == "1"));
        ensure!(["0", "1"].contains(&is_switched.as_str()), "`{is_switched}` is neither 0 nor 1");
    }
    let count = found.len();
    ensure!(
        found.iter().all(|(_, more, less, _)| *more < count && *less < count),
        "an estimate leads out of the table"
    );
    Ok(found)
}

/// The places of the adaptive pixels: the template, whether it is the extended one, and the places in the order of their numbers.
type Nominal = (usize, bool, Vec<(i64, i64)>);

fn nominal(table: &Table) -> Result<Vec<Nominal>> {
    let text = |row: usize, column: usize| -> Result<String> {
        Ok(table.row(row).find(|cell| cell.column == column).context("an empty cell")?.text())
    };
    let mut found = Vec::new();
    for column in (2..table.columns).step_by(2) {
        let template: usize = text(0, column)?.parse()?;
        let is_extended = text(1, column)? == "1";
        let mut places = Vec::new();
        let mut is_over = false;
        for row in 2..table.rows - 1 {
            // The first two columns say which pixel this is, and its two coordinates have a cell each.
            let [x, y] = [text(row, 0)?, text(row, 1)?].map(|name| name.replace(['_', '^', '{', '}'], ""));
            ensure!(
                x == format!("GBATX{}", row - 1) && y == format!("GBATY{}", row - 1),
                "the row {row} is of {x} and {y}"
            );
            let own = [text(row, column)?, text(row, column + 1)?];
            if own == ["NA", "NA"] {
                is_over = true;
            } else {
                ensure!(!is_over, "a place behind one that is not there");
                places.push((integer(&own[0])?, integer(&own[1])?));
            }
        }
        found.push((template, is_extended, places));
    }
    let shape: Vec<(usize, bool, usize)> =
        found.iter().map(|(own, extended, places)| (*own, *extended, places.len())).collect();
    ensure!(
        shape == [(0, true, 12), (0, false, 4), (1, false, 1), (2, false, 1), (3, false, 1)],
        "the columns are {shape:?}"
    );
    Ok(found)
}

/// The module, from all tables of the text.
pub fn module(tables: &[Table]) -> Result<String> {
    of_titles(tables, &TITLES, STANDARDS)
}

/// The module from tables with these titles, of which so many are standard ones.
fn of_titles(tables: &[Table], titles: &Titles, count: usize) -> Result<String> {
    let title = |table: &Table| number_of(&table.row(0).map(Cell::text).collect::<Vec<_>>().join("\n"));
    let one = |own: u64| -> Result<&Table> {
        let found: Vec<&Table> = tables.iter().filter(|table| title(table) == own).collect();
        ensure!(found.len() == 1, "{} tables have the title {own:#018x}", found.len());
        Ok(found[0])
    };
    // In front of each table of words stands one with a single row that says whether it has a word for no number.
    let mut standards = Vec::new();
    for (i, table) in tables.iter().enumerate().filter(|(_, table)| title(table) == titles.words) {
        let has_none =
            i.checked_sub(1).and_then(|i| titles.has_none.iter().position(|own| *own == title(&tables[i])));
        let has_none =
            has_none.with_context(|| format!("nothing in front of the table {}", standards.len() + 1))? == 1;
        let number = standards.len() + 1;
        standards.push(standard(table, has_none).with_context(|| format!("table B.{number}"))?);
    }
    ensure!(standards.len() == count, "{} standard tables", standards.len());
    let mut out = String::from(
        "namespace Pdf.Jbig2.Gen\n\n/-- What a line of a table of words stands for: a range, one that goes on below or above, or no number. -/\n\
         inductive Kind where\n  | range\n  | lower\n  | upper\n  | none\nderiving Repr, DecidableEq, Inhabited\n\n\
         /-- A line: the least number of its range, or the largest one where it goes on below; how long its word is; and how many bits stand behind that. -/\n\
         structure Line where\n  kind : Kind\n  least : Int\n  wordLength : Nat\n  rangeLength : Nat\nderiving Repr, DecidableEq, Inhabited\n\n\
         /-- Where the adaptive pixels are by themselves: of a template, and whether it is the extended one, as how far right and down (T.88, table 5). -/\n\
         def nominal : List (Nat × Bool × List (Int × Int)) := [",
    );
    let signed = |own: i64| if own < 0 { format!("({own})") } else { own.to_string() };
    for (i, (template, is_extended, places)) in nominal(one(titles.nominal)?)?.iter().enumerate() {
        let places: Vec<String> = places.iter().map(|(x, y)| format!("({x}, {y})")).collect();
        let _ = write!(
            out,
            "{}({template}, {is_extended}, [{}])",
            if i == 0 { "\n  " } else { ",\n  " },
            places.join(", ")
        );
    }
    out.push_str(
        "]\n\n/-- The ranges of whole numbers without their signs: the least one, and how many bits it has (T.88, table A.1, Figure A.1). -/\n\
         def integers : List (Nat × Nat) := [",
    );
    let ranges: Vec<String> =
        integers(one(titles.integers)?)?.iter().map(|(first, bits)| format!("({first}, {bits})")).collect();
    let _ = write!(
        out,
        "{}]\n\n/-- The standard tables, B.1 to B.15 (T.88, B.5). -/\ndef tables : List (List Line) := [",
        ranges.join(", ")
    );
    for (i, lines) in standards.iter().enumerate() {
        out.push_str(if i == 0 { "\n  [" } else { ",\n  [" });
        for (j, (range, length, bits)) in lines.iter().enumerate() {
            let (kind, least) = match *range {
                Range::Between(first, _) => ("range", first),
                Range::From(first) => ("upper", first),
                Range::UpTo(last) => ("lower", last),
                Range::None => ("none", 0),
            };
            let before = if j == 0 {
                ""
            } else if j % 4 == 0 {
                ",\n    "
            } else {
                ", "
            };
            let _ = write!(out, "{before}⟨.{kind}, {}, {length}, {bits}⟩", signed(least));
        }
        out.push(']');
    }
    out.push_str(
        "]\n\n/-- The estimates of the arithmetic coder: how much of the interval is the less probable decision's, the next estimate behind the more probable one\n\
         and behind the other, and whether they change their places then (T.88, table E.1). -/\ndef estimates : List (Nat × Nat × Nat × Bool) := [",
    );
    for (i, (qe, more, less, is_switched)) in estimates(one(titles.estimates)?)?.iter().enumerate() {
        let before = if i == 0 {
            "\n  "
        } else if i % 5 == 0 {
            ",\n  "
        } else {
            ", "
        };
        let _ = write!(out, "{before}(0x{qe:04X}, {more}, {less}, {is_switched})");
    }
    out.push_str("]\n\nend Pdf.Jbig2.Gen\n");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fax::tests::table;

    /// The lines of a cell.
    type Lines<'a> = &'a [&'a str];

    /// A table by its rows, and how many columns it has. A `/` stands for the words between a number and how many bits it has.
    fn rows(columns: usize, own: &[&[Lines]]) -> Table {
        let row = |(i, row): (usize, &&[Lines])| -> Vec<(usize, usize, usize, Vec<String>)> {
            let texts = |lines: &Lines| lines.iter().map(|text| text.replace('/', "encoded as")).collect();
            row.iter().enumerate().map(|(j, lines)| (i, j, 1, texts(lines))).collect()
        };
        let cells: Vec<_> = own.iter().enumerate().flat_map(row).collect();
        let lines: Vec<Vec<&str>> =
            cells.iter().map(|(.., lines)| lines.iter().map(String::as_str).collect()).collect();
        let cells: Vec<(usize, usize, usize, Lines)> = cells
            .iter()
            .zip(&lines)
            .map(|((i, j, columns, _), lines)| (*i, *j, *columns, &lines[..]))
            .collect();
        table(own.len(), columns, &cells)
    }

    /// The titles of the tables here, which are our own.
    fn titles() -> Titles {
        let of = |titles: &[&str]| number_of(&titles.join("\n"));
        Titles {
            nominal: of(&["T", "0", "0", "1", "2", "3"]),
            integers: of(&["N", "Word"]),
            has_none: [of(&["None", "0"]), of(&["None", "1"])],
            words: of(&["N", "Length", "Bits", "Word"]),
            estimates: of(&["I", "Q", "Next"]),
        }
    }

    /// Where the adaptive pixels are: twelve, four and one of each other template, in rows and pairs of columns.
    fn places() -> Table {
        let counts = [12, 4, 1, 1, 1];
        let mut cells: Vec<(usize, usize, String)> = vec![(0, 0, "T".into())];
        for (i, (template, is_extended)) in [(0, 1), (0, 0), (1, 0), (2, 0), (3, 0)].into_iter().enumerate() {
            cells.push((0, 2 + 2 * i, format!("{template}")));
            cells.push((1, 2 + 2 * i, format!("{is_extended}")));
        }
        for row in 0..12 {
            cells.push((2 + row, 0, format!("GBATX^{}", row + 1)));
            cells.push((2 + row, 1, format!("GBATY_{{{}}}", row + 1)));
            for (i, count) in counts.into_iter().enumerate() {
                let is_there = row < count;
                cells.push((
                    2 + row,
                    2 + 2 * i,
                    if is_there { format!("{}", 10 * i + row) } else { "NA".into() },
                ));
                cells.push((2 + row, 3 + 2 * i, if is_there { format!("–{}", i + 1) } else { "NA".into() }));
            }
        }
        cells.push((14, 0, "(a note)".into()));
        let lines: Vec<[&str; 1]> = cells.iter().map(|(.., text)| [text.as_str()]).collect();
        let cells: Vec<(usize, usize, usize, Lines)> = cells
            .iter()
            .zip(&lines)
            .map(|((row, column, _), lines)| (*row, *column, 1, &lines[..]))
            .collect();
        table(15, 12, &cells)
    }

    const HEAD: &[Lines] = &[&["N"], &["Length"], &["Bits"], &["Word"]];

    /// All tables, with these ones as the only standard ones, each behind what says whether it has a word for no number.
    fn all(standards: &[(&str, &[Lines])]) -> Vec<Table> {
        let mut found = vec![
            places(),
            rows(
                2,
                &[
                    &[&["N"], &["Word"]],
                    &[&["0 . . . 3"], &["00 + VAL / 2 bits"]],
                    &[&["–1"], &["1001"]],
                    &[&["–3 . . . –2"], &["101 + (–VAL – 2) / 1 bit"]],
                    &[&["4 . . . ∞"], &["01 + (VAL – 4) / 32 bits"]],
                    &[&["–∞ . . . –4"], &["11 + (–VAL – 4) / 32 bits"]],
                    &[&["OOB"], &["1000"]],
                ],
            ),
        ];
        for (has_none, own) in standards {
            found.push(rows(2, &[&[&["None"], &[has_none]]]));
            found.push(rows(4, &[HEAD, own]));
        }
        let estimates: [&[Lines]; 3] = [
            &[&["I"], &["Q"], &["Next"]],
            &[],
            &[
                &["0", "1"],
                &["0x4000", "0x2000"],
                &["0100000000000000", "0010000000000000"],
                &["0.375006", "0.187503"],
                &["1", "1"],
                &["0", "0"],
                &["1", "0"],
            ],
        ];
        found.push(rows(7, &estimates));
        found
    }

    const UP: &[Lines] = &[
        &["0 . . . 1", "2 . . . 3", "4 . . . ∞"],
        &["1", "2", "2"],
        &["1", "1", "32"],
        &["0 + VAL / 1 bit", "10 + (VAL – 2) / 1 bit", "11 + (VAL – 4) / 32 bits"],
    ];
    const BOTH: &[Lines] = &[
        &["–1 . . . 0", "–∞ . . . –2", "1 . . . ∞", "OOB"],
        &["2", "2", "2", "2"],
        &["1", "32", "32"],
        &["00 + (VAL + 1) / 1 bit", "01 + (–2 – VAL) / 32 bits", "10 + (VAL – 1) / 32 bits", "11"],
    ];

    /// spec 070 FR6, spec 003 FR8: the tables of the text become one module, each number as it stands there.
    #[test]
    fn jbig2_tables_become_lean() {
        let lean = of_titles(&all(&[("0", UP), ("1", BOTH)]), &titles(), 2).unwrap();
        for part in [
            "(0, true, [(0, -1), (1, -1), (2, -1), ",
            "(0, false, [(10, -2), (11, -2), (12, -2), (13, -2)])",
            "(3, false, [(40, -5)])",
            "def integers : List (Nat × Nat) := [(0, 2), (4, 32)]",
            "[⟨.range, 0, 1, 1⟩, ⟨.range, 2, 2, 1⟩, ⟨.upper, 4, 2, 32⟩]",
            "[⟨.range, (-1), 2, 1⟩, ⟨.lower, (-2), 2, 32⟩, ⟨.upper, 1, 2, 32⟩, ⟨.none, 0, 2, 0⟩]",
            "(0x4000, 1, 0, true), (0x2000, 1, 0, false)",
        ] {
            assert!(lean.contains(part), "no `{part}` in\n{lean}");
        }
    }

    /// spec 070 FR6, spec 003 FR8: a table of words is refused that says something else in two places: another word than its lengths give it, a gap between
    /// two ranges, another number of bits than a range has, and none for no number where one has to be.
    #[test]
    fn jbig2_tables_agree_with_themselves() {
        let refuses = |has_none: &str, column: usize, own: Lines| {
            let mut table = UP.to_vec();
            table[column] = own;
            of_titles(&all(&[(has_none, &table)]), &titles(), 1).is_err()
        };
        assert!(!refuses("0", 1, UP[1]));
        assert!(refuses("1", 1, UP[1]));
        assert!(refuses("0", 0, &["0 . . . 1", "3 . . . 4", "4 . . . ∞"]));
        assert!(refuses("0", 1, &["2", "1", "2"]));
        assert!(refuses("0", 2, &["1", "2", "32"]));
        // Two words that stand the other way round, and a number that begins at another one than its range.
        assert!(refuses("0", 3, &["0 + VAL / 1 bit", "11 + (VAL – 2) / 1 bit", "10 + (VAL – 4) / 32 bits"]));
        assert!(refuses("0", 3, &["0 + VAL / 1 bit", "10 + (VAL – 1) / 1 bit", "11 + (VAL – 4) / 32 bits"]));
        assert!(of_titles(&all(&[("0", UP)]), &titles(), 2).is_err());
    }
}
