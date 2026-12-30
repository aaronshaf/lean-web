//! The drawings of GIF89a's blocks: a row for each byte, with the name of what begins there and its type beside it.
//!
//! ```text
//!       7 6 5 4 3 2 1 0        …
//!      +---------------+
//!   0  |               |       Extension Introducer          Byte
//!      +---------------+
//!   1  |               |       Delay Time                    Unsigned
//!      +-             -+
//!   2  |               |
//!      +---------------+
//! ```
//!
//! A line that is whole ends a field, and one with a gap goes on with it. A box of `=` has as many bytes as it needs. Bars inside of a byte part it, and the
//! names of these parts stand below the drawing, each with its bits.
//!
//! What is read is printed again and held to the drawing.

use anyhow::{Context as _, Result, bail, ensure};

/// What the type beside a field says of its bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `Byte`
    Byte,
    /// `Unsigned`: two bytes, the lower one first.
    Unsigned,
    /// `3 Bytes`
    Bytes(usize),
    /// `Data Sub-blocks`
    SubBlocks,
    /// `See below`: a byte whose bits are fields of their own.
    Packed,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub kind: Kind,
    /// Where it stands in its box, and how many bytes it has there.
    pub from: usize,
    pub count: usize,
    /// For a byte whose bits are fields of their own, these: each with its name and how many bits it has.
    pub bits: Vec<(String, usize)>,
}

/// A box, whose bytes are counted from 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    /// Whether it has as many bytes as it needs (`=`).
    pub is_open: bool,
    pub fields: Vec<Field>,
}

const BITS: &str = "7 6 5 4 3 2 1 0";
const TITLES: [&str; 2] = ["Field Name", "Type"];
const PACKED: &str = "<Packed Fields>";

/// A line of a box: its number, what is between its bars, and what stands beside it.
struct Row {
    number: String,
    inside: String,
    beside: Vec<String>,
}

/// The columns beside a box, which have two spaces between them at least.
fn columns(text: &str) -> Vec<String> {
    text.split("  ").map(str::trim).filter(|word| !word.is_empty()).map(str::to_string).collect()
}

fn row(line: &str) -> Result<Row> {
    let begin = line.find(['|', '/', '+']).with_context(|| format!("`{line}` has no box"))?;
    let inside =
        line.get(begin..begin + 17).with_context(|| format!("the box in `{line}` has not 8 bits"))?;
    let number = line[..begin].trim().to_string();
    Ok(Row { number, inside: inside.to_string(), beside: columns(&line[begin + 17..]) })
}

impl Kind {
    fn read(text: &str) -> Result<Kind> {
        Ok(match text {
            "Byte" => Kind::Byte,
            "Unsigned" => Kind::Unsigned,
            "Data Sub-blocks" => Kind::SubBlocks,
            "See below" => Kind::Packed,
            _ => {
                let count = text.strip_suffix(" Bytes").and_then(|count| count.parse().ok());
                Kind::Bytes(count.with_context(|| format!("nobody knows the type `{text}`"))?)
            }
        })
    }

    /// How many bytes it says, if it does.
    fn count(self) -> Option<usize> {
        match self {
            Kind::Byte | Kind::Packed => Some(1),
            Kind::Unsigned => Some(2),
            Kind::Bytes(count) => Some(count),
            Kind::SubBlocks => None,
        }
    }
}

/// How many bits the parts of a byte have, by the bars between them: `| |     | |     |` is 1, 3, 1 and 3.
fn parts(inside: &str) -> Vec<usize> {
    let bars: Vec<usize> = inside.match_indices('|').map(|(i, _)| i).collect();
    bars.windows(2).map(|pair| (pair[1] - pair[0]) / 2).collect()
}

/// The boxes of a drawing, in their order.
pub fn read(lines: &[String]) -> Result<Vec<Block>> {
    let mut lines = lines.iter().map(String::as_str).filter(|line| !line.trim().is_empty()).peekable();
    let first = lines.next().context("an empty drawing")?;
    let titles = columns(first);
    let is_right = titles.first().is_some_and(|own| own == BITS) && titles[1..] == TITLES;
    ensure!(is_right, "`{first}` are no titles of a drawing");
    let mut blocks: Vec<Block> = Vec::new();
    // Whether the box is open, and the field whose end is not there yet: its name and type, where it begins, and how many bytes it has so far.
    let mut is_inside = false;
    let mut open: Option<(Vec<String>, usize, usize, Vec<usize>)> = None;
    let mut next = 0;
    // Whether lines were left out right before this one.
    let has_gap = std::cell::Cell::new(false);
    while let Some(line) = lines.peek() {
        if line.trim_start().starts_with(PACKED) {
            break;
        }
        let line = lines.next().context("there is one")?;
        let row = row(line)?;
        match row.inside.as_str() {
            "+---------------+" | "+===============+" => {
                ensure!(
                    row.number.is_empty() && row.beside.is_empty(),
                    "`{line}` has something beside a rule"
                );
                let is_open = row.inside.contains('=');
                if !is_inside {
                    blocks.push(Block { is_open, fields: Vec::new() });
                    next = 0;
                    // A box right below the one before it goes on with it.
                } else {
                    let block = blocks.last_mut().context("a box")?;
                    ensure!(block.is_open == is_open, "`{line}` ends a box of another kind");
                    if let Some((beside, from, count, inside)) = open.take() {
                        block.fields.push(field(beside, from, count, &inside)?);
                    }
                }
                let goes_on = lines.peek().is_some_and(|line| {
                    let text = line
                        .trim_start()
                        .trim_start_matches(|c: char| c.is_ascii_digit() || c == 'N')
                        .trim_start();
                    text.starts_with('|') || text.starts_with('/')
                });
                is_inside = goes_on;
            }
            "+-             -+" | "+-   . . . .   -+" => {
                ensure!(
                    open.is_some() || blocks.last().is_some_and(|block| block.is_open),
                    "`{line}` goes on with nothing"
                );
                // `up to`: lines are left out here.
                if row.inside.contains('.') {
                    has_gap.set(true);
                }
            }
            inside => {
                let is_part = inside.starts_with(['|', '/']) && inside.ends_with(['|', '/']);
                ensure!(is_inside && is_part, "`{line}` is no line of a box");
                if let Ok(number) = row.number.parse::<usize>() {
                    // A box that has as many bytes as it needs has not a line for each.
                    let has_gap = has_gap.replace(false) || blocks.last().is_some_and(|block| block.is_open);
                    ensure!(has_gap || number == next, "byte {number} stands where byte {next} should");
                    next = number + 1;
                }
                match &mut open {
                    None => open = Some((row.beside, next.saturating_sub(1), 1, parts(inside))),
                    Some((beside, from, count, _)) => {
                        // The last number says how many bytes there are, also of those that have no line.
                        *count = if row.number.parse::<usize>().is_ok() { next - *from } else { *count };
                        // The name of some fields stands beside one of their later bytes.
                        ensure!(beside.is_empty() || row.beside.is_empty(), "`{line}` has a second name");
                        if beside.is_empty() {
                            *beside = row.beside;
                        }
                    }
                }
            }
        }
    }
    ensure!(!is_inside && open.is_none(), "a box without an end");
    let packed: Vec<&str> = lines.collect();
    if !packed.is_empty() {
        let bits = bits(&packed)?;
        let mut all: Vec<&mut Field> = blocks
            .iter_mut()
            .flat_map(|block| &mut block.fields)
            .filter(|own| own.kind == Kind::Packed)
            .collect();
        let [own] = &mut all[..] else { bail!("{} bytes have parts", all.len()) };
        let drawn: Vec<usize> = own.bits.iter().map(|(_, count)| *count).collect();
        let named: Vec<usize> = bits.iter().map(|(_, count)| *count).collect();
        ensure!(drawn == named, "the drawing has parts of {drawn:?} bits, and below it are {named:?}");
        own.bits = bits;
    }
    let fields = blocks.iter().flat_map(|block| &block.fields);
    ensure!(
        fields.clone().all(|own| (own.kind == Kind::Packed)
            == (own.bits.len() > 1 && own.bits.iter().all(|(name, _)| !name.is_empty()))),
        "a byte has parts without names"
    );
    Ok(blocks)
}

/// `Local Color Table Flag        1 Bit`, one in each line, the first behind `<Packed Fields>  =`.
fn bits(lines: &[&str]) -> Result<Vec<(String, usize)>> {
    let mut found = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let line = if i == 0 {
            let rest =
                line.trim_start().strip_prefix(PACKED).and_then(|rest| rest.trim_start().strip_prefix('='));
            rest.with_context(|| format!("`{line}` does not begin the parts of a byte"))?
        } else {
            line
        };
        let columns = columns(line);
        let [name, count] = &columns[..] else { bail!("`{line}` is no part of a byte") };
        let number = count.strip_suffix(" Bits").or_else(|| count.strip_suffix(" Bit"));
        let number = number
            .and_then(|number| number.parse().ok())
            .with_context(|| format!("`{count}` are no bits"))?;
        found.push((name.clone(), number));
    }
    let sum: usize = found.iter().map(|(_, count)| count).sum();
    ensure!(sum == 8, "the parts of a byte have {sum} bits");
    Ok(found)
}

fn field(beside: Vec<String>, from: usize, count: usize, inside: &[usize]) -> Result<Field> {
    let [name, kind] = &beside[..] else { bail!("{beside:?} are no name and type") };
    let kind = Kind::read(kind)?;
    // `Data Values` are bytes, up to 255 of them, for which the drawing has not a line each.
    let is_many = kind == Kind::Byte && count == 255;
    ensure!(
        is_many || kind.count().is_none_or(|own| own == count),
        "`{name}` has {count} bytes, and its type says {:?}",
        kind.count()
    );
    let is_whole = inside == [8];
    ensure!(is_whole != (kind == Kind::Packed), "`{name}` is a byte in {} parts", inside.len());
    let bits =
        if is_whole { Vec::new() } else { inside.iter().map(|count| (String::new(), *count)).collect() };
    Ok(Field { name: name.clone(), kind, from, count, bits })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(text: &str) -> Vec<String> {
        text.lines().map(str::to_string).collect()
    }

    fn head() -> String {
        format!("      {BITS}        {}                    {}\n", TITLES[0], TITLES[1])
    }

    /// spec 066 FR18: a field has the bytes between two whole lines, a byte with bars has the parts that are named below, and boxes follow each other.
    #[test]
    fn drawings_have_fields() {
        let text = format!(
            "{}     +---------------+\n  0  |               |       One                           Byte\n     +---------------+\n\n     +---------------+\n\
             \x20 0  | |     | |     |       <Packed Fields>               See below\n     +---------------+\n  1  |               |       Two                           Unsigned\n\
             \x20    +-             -+\n  2  |               |\n     +---------------+\n\n     +===============+\n     |               |\n\
             \x20 N  |               |       Data                          Data Sub-blocks\n     |               |\n     +===============+\n\n\
             \x20    <Packed Fields>  =      A Flag                        1 Bit\n                             Some                          3 Bits\n\
             \x20                            B Flag                        1 Bit\n                             More                          3 Bits",
            head()
        );
        let blocks = read(&lines(&text)).unwrap();
        let shown: Vec<Vec<(&str, Kind, usize, usize)>> = blocks
            .iter()
            .map(|block| block.fields.iter().map(|own| (&*own.name, own.kind, own.from, own.count)).collect())
            .collect();
        assert_eq!(shown[0], [("One", Kind::Byte, 0, 1)]);
        assert_eq!(shown[1], [("<Packed Fields>", Kind::Packed, 0, 1), ("Two", Kind::Unsigned, 1, 2)]);
        assert_eq!((shown[2][0].0, shown[2][0].1, blocks[2].is_open), ("Data", Kind::SubBlocks, true));
        let bits: Vec<(&str, usize)> =
            blocks[1].fields[0].bits.iter().map(|(name, count)| (&**name, *count)).collect();
        assert_eq!(bits, [("A Flag", 1), ("Some", 3), ("B Flag", 1), ("More", 3)]);
        for (old, new) in [
            ("1 Bit\n", "2 Bits\n"),
            ("Unsigned", "Byte"),
            ("  1  |", "  3  |"),
            ("Data Sub-blocks", "Bytes"),
            ("| |     | |", "| |   |   |"),
        ] {
            assert!(read(&lines(&text.replacen(old, new, 1))).is_err(), "{old} {new}");
        }
    }
}
