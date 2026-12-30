//! What RFCs draw: tables in a box, columns below a line of dashes, and bytes (spec 003 FR8). Each is read into its cells and
//! printed again, and what is printed has the words of the text in the lines of the text. So no line is passed over, and no word
//! is in two cells or in none. How many spaces are between the words is not compared, for that is how a text is laid out.

use std::ops::Range;

use anyhow::{Context as _, Result, bail, ensure};

use crate::pages::Paragraph;

/// The words of a line, where a bar is a word of its own.
fn words(line: &str) -> Vec<String> {
    line.replace('|', " | ").split_whitespace().map(str::to_string).collect()
}

/// Holds what was read, as it is printed, to the lines that it was read from.
pub fn hold(printed: &[String], lines: &[String]) -> Result<()> {
    let filled =
        |lines: &[String]| lines.iter().map(|line| words(line)).filter(|words| !words.is_empty()).collect();
    let (printed, text): (Vec<_>, Vec<_>) = (filled(printed), filled(lines));
    for (read, line) in printed.iter().zip(&text) {
        ensure!(read == line, "`{}` was read as `{}`", line.join(" "), read.join(" "));
    }
    ensure!(printed.len() == text.len(), "{} lines were read as {}", text.len(), printed.len());
    Ok(())
}

/// The text of a cell that has several lines. A name can go on in the next one: `Repeated_`, `Offset1`.
fn put_together(lines: &[String]) -> String {
    lines.iter().filter(|line| !line.is_empty()).fold(String::new(), |text, line| {
        let is_apart = !text.is_empty() && !text.ends_with(['_', '-']);
        text + if is_apart { " " } else { "" } + line
    })
}

/// A table in a box, whose rows are apart by lines:
///
/// ```text
/// +=======+===========+
/// | Value | Name      |
/// +=======+===========+
/// |   0   | Raw_Block |
/// +-------+-----------+
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Boxed {
    /// The cells of the first row.
    pub head: Vec<String>,
    pub rows: Vec<Vec<String>>,
    /// The lines of the cells: by row, line and column.
    lines: Vec<Vec<Vec<String>>>,
    /// How wide the columns are, and which of the lines between the rows are double ones.
    widths: Vec<usize>,
    is_double: Vec<bool>,
}

impl Boxed {
    pub fn read(paragraph: &Paragraph) -> Result<Boxed> {
        let text: Vec<&str> = paragraph.lines.iter().map(|line| line.trim()).collect();
        let is_rule =
            |line: &str| line.len() > 2 && line.starts_with('+') && line.chars().all(|c| "+-=".contains(c));
        ensure!(
            is_rule(text[0]) && is_rule(text[text.len() - 1]),
            "a table begins and ends with a line of its box"
        );
        let widths: Vec<usize> = text[0].trim_matches('+').split('+').map(str::len).collect();
        let (mut lines, mut is_double) = (Vec::new(), Vec::new());
        for line in text {
            if is_rule(line) {
                is_double.push(line.contains('='));
                lines.push(Vec::new());
                continue;
            }
            let inside = line.strip_prefix('|').and_then(|line| line.strip_suffix('|'));
            let cells = inside.with_context(|| format!("`{line}` is no row of a table"))?.split('|');
            let cells: Vec<String> = cells.map(|cell| cell.trim().to_string()).collect();
            ensure!(
                cells.len() == widths.len(),
                "`{line}` has {} cells, and not {}",
                cells.len(),
                widths.len()
            );
            lines.last_mut().context("a row before the box")?.push(cells);
        }
        // After the last line there is nothing.
        lines.pop();
        ensure!(lines.iter().all(|row| !row.is_empty()), "two lines of the box have no row between them");
        let mut rows = lines.iter().map(|row| {
            let column = |i: usize| row.iter().map(|cells| cells[i].clone()).collect::<Vec<_>>();
            (0..widths.len()).map(|i| put_together(&column(i))).collect::<Vec<_>>()
        });
        let head = rows.next().context("no rows")?;
        let table = Boxed { head, rows: rows.collect(), lines, widths, is_double };
        hold(&table.print(), &paragraph.lines)?;
        Ok(table)
    }

    /// The lines of the table.
    pub fn print(&self) -> Vec<String> {
        let rule = |is_double: &bool| {
            let sign = if *is_double { "=" } else { "-" };
            self.widths.iter().fold("+".to_string(), |line, width| line + &sign.repeat(*width) + "+")
        };
        let row = |cells: &Vec<String>| format!("| {} |", cells.join(" | "));
        let mut out = Vec::new();
        for (is_double, lines) in self.is_double.iter().zip(&self.lines) {
            out.push(rule(is_double));
            out.extend(lines.iter().map(row));
        }
        out.extend(self.is_double.last().map(rule));
        out
    }
}

/// A table in a box in which every line is a row, and a line without words is between two groups of them:
///
/// ```text
/// +-------------+----------------+
/// | CipherSuite | Identifier     |
/// +-------------+----------------+
/// | A           | { 0xC0, 0x06 } |
/// | B           | { 0xC0, 0x08 } |
/// +-------------+----------------+
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lined {
    /// The cells of the first line.
    pub head: Vec<String>,
    pub rows: Vec<Vec<String>>,
}

impl Lined {
    /// `Boxed::read` holds what it reads to the text.
    pub fn read(paragraph: &Paragraph) -> Result<Lined> {
        let table = Boxed::read(paragraph)?;
        let [head, rows] = &table.lines[..] else {
            bail!("a table with {} rows between lines", table.lines.len())
        };
        ensure!(head.len() == 1, "a head of {} lines", head.len());
        Ok(Lined { head: head[0].clone(), rows: rows.clone() })
    }

    /// The rows between lines without words.
    pub fn groups(&self) -> impl Iterator<Item = &[Vec<String>]> {
        self.rows.split(|row| row.iter().all(String::is_empty))
    }
}

/// Columns below a line of dashes:
///
/// ```text
///      Extra              Extra
/// Code Bits Lengths  Code Bits Lengths
/// ---- ---- -------  ---- ---- -------
///  0    0     0       2    1    2,3
///  1    0     1
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Columns {
    /// The heading of each column, whose words can be in several lines.
    pub head: Vec<String>,
    /// Every line with its cells; one that has none in a column is empty there.
    pub rows: Vec<Vec<String>>,
    /// The words of the heading by its lines, and the dashes.
    above: Vec<Vec<String>>,
    dashes: Vec<usize>,
}

impl Columns {
    pub fn read(paragraph: &Paragraph) -> Result<Columns> {
        let is_rule = |line: &str| line.contains("--") && line.chars().all(|c| c == '-' || c == ' ');
        let at = paragraph.lines.iter().position(|line| is_rule(line)).context("no line of dashes")?;
        let places = places(&paragraph.lines[at]);
        // A column reaches to the middle of the space between its dashes and the next ones.
        let ends: Vec<usize> = places.windows(2).map(|pair| pair[0].end + pair[1].start).collect();
        let cells = |line: &String| -> Vec<String> {
            let mut cells = vec![String::new(); places.len()];
            for place in self::places(line) {
                let middle = place.start + place.end;
                let cell = &mut cells[ends.iter().take_while(|end| **end < middle).count()];
                if !cell.is_empty() {
                    cell.push(' ');
                }
                *cell += &line[place];
            }
            cells
        };
        let above: Vec<Vec<String>> = paragraph.lines[..at].iter().map(cells).collect();
        let head = (0..places.len()).map(|i| {
            let lines: Vec<String> = above.iter().map(|cells| cells[i].clone()).collect();
            put_together(&lines)
        });
        let table = Columns {
            head: head.collect(),
            rows: paragraph.lines[at + 1..].iter().map(cells).collect(),
            above,
            dashes: places.iter().map(Range::len).collect(),
        };
        ensure!(!table.rows.is_empty(), "no rows below the dashes");
        hold(&table.print(), &paragraph.lines)?;
        Ok(table)
    }

    /// Whether every row has something in every column. A cell that is empty can be one whose words stand nearer to another column, so
    /// whoever reads a table has to know of it.
    pub fn is_full(&self) -> bool {
        self.rows.iter().all(|row| row.iter().all(|cell| !cell.is_empty()))
    }

    /// The lines of the columns.
    pub fn print(&self) -> Vec<String> {
        let dashes = self.dashes.iter().map(|count| "-".repeat(*count)).collect::<Vec<_>>().join(" ");
        let lines = self.above.iter().map(|cells| cells.join(" "));
        lines.chain([dashes]).chain(self.rows.iter().map(|cells| cells.join(" "))).collect()
    }

    /// The rows of a table that stands in several parts side by side, each with the same `count` columns: those of the first part,
    /// and then those of the next one.
    pub fn side_by_side(&self, count: usize) -> Result<Vec<&[String]>> {
        let parts = self.head.chunks(count);
        ensure!(self.head.len().is_multiple_of(count), "{} columns are no parts of {count}", self.head.len());
        let mut found = Vec::new();
        for i in 0..parts.len() {
            let own: Vec<&[String]> = self.rows.iter().map(|row| &row[i * count..(i + 1) * count]).collect();
            let has = own.iter().take_while(|cells| cells.iter().all(|cell| !cell.is_empty())).count();
            let is_ended = own[has..].iter().all(|cells| cells.iter().all(String::is_empty));
            ensure!(is_ended, "part {} has a gap", i + 1);
            found.extend(own.into_iter().take(has));
        }
        Ok(found)
    }
}

/// Where the words of a line are. It has no characters but those of ASCII.
fn places(line: &str) -> Vec<Range<usize>> {
    let mut places: Vec<Range<usize>> = Vec::new();
    for (i, _) in line.char_indices().filter(|(_, c)| *c != ' ') {
        match places.last_mut() {
            Some(last) if last.end == i => last.end = i + 1,
            _ => places.push(i..i + 1),
        }
    }
    places
}

/// Bytes, as RFC 1950 to 1952 and those after them draw them: a box of three dashes is one byte, and one of `=` a number of them
/// that something else says.
///
/// ```text
///   0   1   2   3   4...
/// +---+---+---+---+================================+
/// |  LEN  | NLEN  |... LEN bytes of literal data...|
/// +---+---+---+---+================================+
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bytes {
    /// The name of each part, and how many bytes it has when that is fixed.
    pub parts: Vec<(String, Option<usize>)>,
    /// Whether the bytes have their numbers above them, and whether more of them are said to come.
    has_numbers: bool,
    has_more: bool,
}

/// The parts of a drawing as a reader expects them: each with its name, and how many bytes it has when that is fixed.
pub type Parts<'a> = &'a [(&'a str, Option<usize>)];

/// What stands behind bytes that others follow.
const MORE: &str = "(more-->)";

impl Bytes {
    pub fn read(paragraph: &Paragraph) -> Result<Bytes> {
        let text: Vec<&str> = paragraph.lines.iter().map(|line| line.trim_end()).collect();
        let (has_numbers, box_) = match &text[..] {
            [above, names, below] if above == below => (false, (*above, *names)),
            [_, above, names, below] if above == below => (true, (*above, *names)),
            _ => bail!("{} lines are no drawing of bytes", text.len()),
        };
        let start = box_.0.find('+').context("no box")?;
        let (rule, line) = (&box_.0[start..], box_.1.get(start..).context("no names in the box")?);
        let inside = line.get(..rule.len()).context("the names end before the box")?;
        let after = line[rule.len()..].trim();
        ensure!(after.is_empty() || after == MORE, "`{after}` stands behind the box");
        let bars: Vec<usize> = inside.match_indices('|').map(|(i, _)| i).collect();
        ensure!(bars.first() == Some(&0) && bars.last() == Some(&(rule.len() - 1)), "the box is open");
        let mut parts = Vec::new();
        for bars in bars.windows(2) {
            let (own, name) = (&rule[bars[0] + 1..bars[1]], inside[bars[0] + 1..bars[1]].trim());
            let count = if own.bytes().all(|b| b == b'=') {
                None
            } else {
                ensure!(own.split('+').all(|one| one == "---"), "`{own}` are no bytes");
                Some(own.split('+').count())
            };
            parts.push((name.to_string(), count));
        }
        let bytes = Bytes { parts, has_numbers, has_more: after == MORE };
        hold(&bytes.print(), &paragraph.lines)?;
        Ok(bytes)
    }

    /// The lines of the drawing.
    pub fn print(&self) -> Vec<String> {
        let rule = |(name, count): &(String, Option<usize>)| match count {
            Some(count) => vec!["---"; *count].join("+"),
            None => "=".repeat(name.len()),
        };
        let rule = format!("+{}+", self.parts.iter().map(rule).collect::<Vec<_>>().join("+"));
        let names = self.parts.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>().join(" | ");
        let fixed: usize = self.parts.iter().filter_map(|(_, count)| *count).sum();
        let numbers = (0..fixed).map(|i| i.to_string());
        let rest = self.parts.iter().any(|(_, count)| count.is_none()).then(|| format!("{fixed}..."));
        let numbers = numbers.chain(rest).collect::<Vec<_>>().join(" ");
        let more = if self.has_more { MORE } else { "" };
        let numbers = self.has_numbers.then_some(numbers);
        numbers.into_iter().chain([rule.clone(), format!("| {names} | {more}"), rule]).collect()
    }

    /// Whether these are its parts.
    pub fn has(&self, parts: Parts) -> bool {
        self.parts.iter().map(|(name, count)| (name.as_str(), *count)).eq(parts.iter().copied())
    }

    /// Whether other bytes are said to follow: `(more-->)`.
    pub fn has_more(&self) -> bool {
        self.has_more
    }

    /// Whether the bytes have their numbers above them. They are those from 0 on, so nothing depends on them, and a text has them in some
    /// drawings and not in others.
    pub fn has_numbers(&self) -> bool {
        self.has_numbers
    }

    /// Where a part begins, in bytes, and how many it has.
    pub fn place(&self, name: &str) -> Result<(usize, usize)> {
        let mut start = 0;
        for (own, count) in &self.parts {
            let count = count.with_context(|| format!("nobody knows where what follows `{own}` begins"))?;
            if own == name {
                return Ok((start, count));
            }
            start += count;
        }
        bail!("no bytes are called `{name}`")
    }
}

/// What an arrow points at, by its place in a line, and what stands at its end.
pub type Arrow = (usize, String);

/// Bytes that are drawn by their eight bits, with what is said above them and, by arrows, below them.
///
/// ```text
///   0        1
/// +--------+--------+
/// |00001000|00000010|
/// +--------+--------+
///  ^        ^
///  |        + more significant byte = 2 x 256
///  + less significant byte = 8
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bits {
    /// The bits of each byte, that with the number 7 first. A letter is a bit that can be 0 or 1.
    pub bytes: Vec<String>,
    pub above: Vec<String>,
    pub below: Vec<String>,
    /// Where the box begins in its lines.
    start: usize,
}

impl Bits {
    pub fn read(paragraph: &Paragraph) -> Result<Bits> {
        let is_rule = |line: &String| line.trim().starts_with("+--------+");
        let at = paragraph.lines.iter().position(is_rule).context("no box of eight bits")?;
        let start = crate::pages::indentation(&paragraph.lines[at]);
        let row = paragraph.lines.get(at + 1).context("no bits in the box")?.trim();
        let inside =
            row.strip_prefix('|').and_then(|row| row.strip_suffix('|')).context("the box is open")?;
        let bytes: Vec<String> = inside.split('|').map(str::to_string).collect();
        let is_byte = |byte: &String| byte.len() == 8 && byte.bytes().all(|b| b.is_ascii_alphanumeric());
        ensure!(bytes.iter().all(is_byte), "`{inside}` are not eight bits each");
        let (above, below) =
            (paragraph.lines[..at].to_vec(), paragraph.lines.get(at + 3..).unwrap_or_default().to_vec());
        let bits = Bits { bytes, above, below, start };
        hold(&bits.print(), &paragraph.lines)?;
        Ok(bits)
    }

    /// The lines of the drawing.
    pub fn print(&self) -> Vec<String> {
        let rule = format!("+{}", "--------+".repeat(self.bytes.len()));
        let bits = format!("|{}|", self.bytes.join("|"));
        self.above
            .iter()
            .cloned()
            .chain([rule.clone(), bits, rule])
            .chain(self.below.iter().cloned())
            .collect()
    }

    /// The arrows below the bytes, from left to right. The bit with the number `n` in the byte `i` of the drawing, whose first one is 0, is
    /// at `9 * i + 8 - n`.
    pub fn arrows(&self) -> Result<Vec<Arrow>> {
        let start = self.start;
        let own = |line: &String| line.get(start..).unwrap_or_default().trim_end().to_string();
        let lines: Vec<String> = self.below.iter().map(own).collect();
        let first = lines.first().context("no arrows below the bytes")?;
        let mut open: Vec<usize> = first.match_indices('^').map(|(at, _)| at).collect();
        let points = |signs: &[usize], sign: char| {
            let mut line = vec![' '; signs.last().map_or(0, |last| last + 1)];
            signs.iter().for_each(|at| line[*at] = sign);
            line.into_iter().collect::<String>()
        };
        ensure!(*first == points(&open, '^'), "`{first}` has something else than arrows");
        ensure!(lines.get(1) == Some(&points(&open, '|')), "the arrows do not go on for one line");
        let mut found = Vec::new();
        for line in &lines[2..] {
            let (last, before) = open.split_last().context("a line below all arrows")?;
            let lines = points(&open, '|');
            // The last one of those that are open ends here.
            let said = line.strip_prefix(&lines[..*last]).and_then(|rest| rest.strip_prefix('+'));
            let said = said.with_context(|| format!("`{line}` ends no arrow"))?;
            let text =
                said.trim_start_matches('-').strip_prefix(' ').context("nothing at the end of an arrow")?;
            found.push((*last, text.to_string()));
            open = before.to_vec();
        }
        ensure!(open.is_empty(), "{} arrows have no end", open.len());
        found.reverse();
        Ok(found)
    }

    /// The bytes, when all of their bits are given.
    pub fn values(&self) -> Result<Vec<u8>> {
        let value =
            |byte: &String| u8::from_str_radix(byte, 2).with_context(|| format!("`{byte}` is not given"));
        self.bytes.iter().map(value).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn paragraph(text: &str) -> Paragraph {
        Paragraph::of(text.trim_start_matches('\n').lines().map(str::to_string).collect())
    }

    const BOX: &str = "
      +=======+===========+
      | Value | Repeated_ |
      |       |  Offset1  |
      +=======+===========+
      |   0   | Raw_Block |
      +-------+-----------+
      | 1..3  | two words |
      +-------+-----------+";

    /// spec 069 FR1, spec 003 FR8: a table in a box can have a row in each line, and lines without words between groups of them.
    #[test]
    fn lines_can_be_rows() {
        let text = "  +-------+------+\n  | Suite | Code |\n  +-------+------+\n  | A     | 1    |\n  | B     | 2    |\n  |       |      |\n  | C     | 3    |\n  +-------+------+";
        let table = Lined::read(&paragraph(text)).unwrap();
        assert_eq!(table.head, ["Suite", "Code"]);
        let groups: Vec<usize> = table.groups().map(<[_]>::len).collect();
        assert_eq!((groups, table.rows[3][1].as_str()), (vec![2, 1], "3"));
        // With a line between all rows it is the other kind.
        let other = text.replace("  |       |      |", "  +-------+------+");
        assert!(Lined::read(&paragraph(&other)).is_err());
    }

    /// spec 003 FR8: a table in a box is read by its rows, and one that has something else in it is refused.
    #[test]
    fn boxes_have_rows() {
        let table = Boxed::read(&paragraph(BOX)).unwrap();
        assert_eq!(table.head, ["Value", "Repeated_Offset1"]);
        assert_eq!(table.rows, [["0", "Raw_Block"], ["1..3", "two words"]]);
        for (from, to) in [
            ("|   0   | Raw_Block |", "|   0   | Raw_Block"),
            ("|   0   | Raw_Block |", "|   0   | Raw | Block |"),
            ("|   0   | Raw_Block |", "0 Raw_Block"),
            ("+=======+===========+\n      |   0", "      |   0"),
            ("|\n      +-------+-----------+\n      | 1", "|\n      +---+---------------+\n      | 1"),
        ] {
            assert!(BOX.contains(from), "{from}");
            let table = Boxed::read(&paragraph(&BOX.replacen(from, to, 1)));
            // A line of the box that is missing makes one row of two: the rows are others then.
            assert!(table.is_err() || table.unwrap().rows.len() != 2, "{to}");
        }
    }

    const COLUMNS: &str = "
           Extra              Extra
      Code Bits Lengths  Code Bits Lengths
      ---- ---- -------  ---- ---- -------
       0    0     0       2    1    2,3
       1    0     1       3   24    1025..16793840
       2    0     7";

    /// spec 003 FR8: a cell belongs to the column whose dashes are nearest, and tables side by side are one.
    #[test]
    fn columns_are_below_their_dashes() {
        let table = Columns::read(&paragraph(COLUMNS)).unwrap();
        assert_eq!(table.head, ["Code", "Extra Bits", "Lengths", "Code", "Extra Bits", "Lengths"]);
        assert_eq!(table.rows[1], ["1", "0", "1", "3", "24", "1025..16793840"]);
        let rows = table.side_by_side(3).unwrap();
        let codes: Vec<&str> = rows.iter().map(|row| row[0].as_str()).collect();
        assert_eq!(codes, ["0", "1", "2", "2", "3"]);
        assert!(table.side_by_side(4).is_err());
        let with_gap =
            Columns::read(&paragraph(&COLUMNS.replace(" 0    0     0 ", "            0 "))).unwrap();
        assert!(with_gap.side_by_side(3).is_err() && !with_gap.is_full());
        // Two words that are nearer to one column leave the other one empty.
        let shifted = Columns::read(&paragraph("Code Bits\n---- ----\n3 4")).unwrap();
        assert!(
            !shifted.is_full()
                && Columns::read(&paragraph("Code Bits\n---- ----\n 3    4")).unwrap().is_full()
        );
        assert!(
            Columns::read(&paragraph("Code\n 0")).is_err()
                && Columns::read(&paragraph("Code\n----")).is_err()
        );
    }

    const DRAWING: &str = "
             0   1   2   3...
           +---+---+---+==========+
           |CMF|  LEN  |...LEN ...| (more-->)
           +---+---+---+==========+";

    /// spec 003 FR8: a box of three dashes is a byte, and one of `=` has a length of its own.
    #[test]
    fn bytes_are_boxes_of_three_dashes() {
        let bytes = Bytes::read(&paragraph(DRAWING)).unwrap();
        let part = |name: &str, count| (name.to_string(), count);
        assert_eq!(bytes.parts, [part("CMF", Some(1)), part("LEN", Some(2)), part("...LEN ...", None)]);
        assert_eq!(bytes.place("LEN").unwrap(), (1, 2));
        assert!(bytes.place("...LEN ...").is_err() && bytes.place("FLG").is_err());
        for (from, to) in [
            ("0   1   2   3...", "0   1   2   4..."),
            ("(more-->)", "(less-->)"),
            ("|CMF|  LEN  |", "|CMF   LEN  |"),
            ("|CMF|", "|CM|F"),
        ] {
            assert!(DRAWING.contains(from), "{from}");
            let read = Bytes::read(&paragraph(&DRAWING.replacen(from, to, 1)));
            // Where a bar is missing, two parts are one of three bytes.
            assert!(read.is_err() || read.unwrap().parts != bytes.parts, "{to}");
        }
    }

    /// spec 003 FR8: bits are drawn in boxes of eight.
    #[test]
    fn bits_are_boxes_of_eight() {
        let text =
            "\n  0        1\n+--------+--------+\n|00001000|00000010|\n+--------+--------+\n ^\n + eight";
        let bits = Bits::read(&paragraph(text)).unwrap();
        assert_eq!((bits.values().unwrap(), bits.above.len(), bits.below.len()), (vec![8, 2], 1, 2));
        let pattern = Bits::read(&paragraph(&text.replace("00000010", "110sssss"))).unwrap();
        assert!(pattern.values().is_err() && pattern.bytes[1] == "110sssss");
        for (from, to) in
            [("|00000010|", "|0000001|"), ("|00000010|", "|00000010"), ("+\n|", "+--------+\n|")]
        {
            assert!(Bits::read(&paragraph(&text.replacen(from, to, 1))).is_err(), "{to}");
        }
    }

    /// spec 003 FR8: what is printed has the words of the text, in its lines.
    #[test]
    fn what_was_read_is_held_to_the_text() {
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        assert!(hold(&lines("a b\nc|d"), &lines("  a   b\n\n c | d ")).is_ok());
        assert!(hold(&lines("a b c"), &lines("a b\nc")).is_err());
        assert!(hold(&lines("a b"), &lines("a c")).is_err() && hold(&lines("a"), &lines("a\nb")).is_err());
    }
}
