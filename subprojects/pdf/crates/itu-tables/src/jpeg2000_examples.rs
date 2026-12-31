//! The examples of ITU-T T.800 as Lean, for the tests: they stand in no source, for they are the text's own (spec 003 FR14). A picture of 13 by 17 samples with what
//! both filters make of it on two levels (J.4), a whole codestream with every decision of its arithmetic coder, what these give, and its samples (J.10), the
//! places of tiles (B.4), and packet lengths (table A.36).

use std::fmt::Write as _;

use anyhow::{Context as _, Result, ensure};
use pdf_text::tables::{Cell, Table};

fn plain(text: &str) -> String {
    text.replace(['–', '−'], "-")
}

/// The bytes that the text shows in groups of hexadecimal digits behind an offset in octal, `00000 FF4F FF51`, up to where it goes on otherwise.
fn stream(lines: &[String]) -> Result<Vec<u8>> {
    let mut found = Vec::new();
    for line in lines {
        let words: Vec<&str> = line.split_whitespace().collect();
        let Some((offset, groups)) = words.split_first() else { continue };
        let Ok(at) = usize::from_str_radix(offset, 8) else { continue };
        let is_group = |word: &str| word.len() == 4 && word.bytes().all(|b| b.is_ascii_hexdigit());
        if offset.len() != 5 || !groups.iter().all(|word| is_group(word)) {
            continue;
        }
        ensure!(at == found.len(), "the bytes at {at} stand behind {}", found.len());
        for group in groups {
            found.extend(u16::from_str_radix(group, 16)?.to_be_bytes());
        }
    }
    Ok(found)
}

/// The numbers of a line that has nothing else, `-26, -22`.
fn numbers(lines: &[String]) -> Vec<Vec<i64>> {
    let of = |line: &String| -> Option<Vec<i64>> {
        let own: Vec<i64> =
            line.split(',').map(|word| plain(word.trim()).parse().ok()).collect::<Option<_>>()?;
        (own.len() > 1).then_some(own)
    };
    lines.iter().filter_map(of).collect()
}

/// A table of numbers whose first row and column count them: how many stand in a row, and all of them row by row.
fn grid(table: &Table) -> Result<(usize, Vec<i64>)> {
    let mut found = Vec::new();
    for row in 1..table.rows {
        let cells: Vec<String> = table.row(row).map(Cell::text).map(|text| plain(text.trim())).collect();
        ensure!(
            cells.len() == table.columns && cells[0] == (row - 1).to_string(),
            "the row {row} is {cells:?}"
        );
        for text in &cells[1..] {
            found.push(text.parse().with_context(|| format!("`{text}` is no number"))?);
        }
    }
    Ok((table.columns - 1, found))
}

/// What is said of each decision: the label of its context and its bit. A cell can have several of them.
fn decisions(table: &Table) -> Result<Vec<(usize, u8)>> {
    let mut found = Vec::new();
    for row in 1..table.rows {
        let column = |i: usize| -> Vec<String> {
            let cell = table.row(row).find(|cell| cell.column == i);
            cell.map(|cell| cell.lines.iter().map(|line| line.text().trim().to_string()).collect())
                .unwrap_or_default()
        };
        let (labels, bits) = (column(0), column(2));
        ensure!(labels.len() == bits.len(), "{labels:?} and {bits:?}");
        for (label, bit) in labels.iter().zip(&bits) {
            found.push((label.parse()?, bit.parse()?));
        }
    }
    Ok(found)
}

fn list<T: ToString>(all: &[T], in_a_line: usize) -> String {
    let rows: Vec<String> = all
        .chunks(in_a_line)
        .map(|own| own.iter().map(ToString::to_string).collect::<Vec<_>>().join(", "))
        .collect();
    rows.join(",\n  ")
}

/// What stands in brackets of a kind, one after the other.
fn within(text: &str, open: char, close: char) -> Vec<&str> {
    text.split(open).skip(1).filter_map(|rest| rest.split_once(close).map(|(own, _)| own)).collect()
}

/// Whole numbers between commas, or nothing where something else stands there.
fn whole(text: &str) -> Option<Vec<u32>> {
    text.split(',').map(|word| word.trim().parse().ok()).collect()
}

/// Runs of the digits 0 and 1, with the spaces between them, outside of brackets.
fn codes(text: &str) -> Vec<String> {
    let mut depth = 0;
    let outside: String = text
        .chars()
        .map(|c| {
            depth += i32::from(c == '(') - i32::from(c == ')');
            if depth == 0 && "01 ".contains(c) { c } else { '|' }
        })
        .collect();
    outside.split('|').map(|run| run.replace(' ', "")).filter(|run| run.len() > 2).collect()
}

fn quoted(all: &[String]) -> String {
    all.iter().map(|own| format!("\"{own}\"")).collect::<Vec<_>>().join(", ")
}

/// The examples of annexes B and D and of J.3: tiles (B.4), a tag tree (B.10.2), lengths (B.10.7), a header (table B.5), the order of the bits of a column
/// (table D.6), and what the irreversible filters make of a single 1 (tables J.1 and J.2).
fn smaller(tables: &[(usize, Table)], lines: &impl Fn(&str) -> Result<Vec<String>>) -> Result<String> {
    let begins = |table: &Table, letters: &str| {
        table.row(0).next().is_some_and(|cell| cell.text().starts_with(letters))
    };
    let mut out = String::new();
    let tiles = lines("B.4")?.join(" ");
    let pairs: Vec<Vec<u32>> =
        within(&tiles, '(', ')').into_iter().filter_map(whole).filter(|own| own.len() == 2).collect();
    let edges: Vec<Vec<u32>> = within(&tiles, '{', '}').into_iter().filter_map(whole).collect();
    // The numbers of the four columns stand there first, and then their edges, left and right, and those of the rows.
    ensure!(
        pairs.len() > 3 && edges.len() == 5 && edges.iter().all(|own| own.len() == 4),
        "{pairs:?} and {edges:?}"
    );
    let _ = write!(
        out,
        "\n/-- All pairs of numbers of an example of tiles, in their order, and the left and right sides of its columns and the upper and lower ones of its rows\n\
         (T.800, B.4). -/\ndef tilePairs : List (Nat × Nat) := [\n  {}]\ndef tileEdges : List (List Nat) := [{}]\n",
        list(&pairs.iter().map(|own| format!("({}, {})", own[0], own[1])).collect::<Vec<_>>(), 14),
        edges[1..].iter().map(|own| format!("[{}]", list(own, 4))).collect::<Vec<_>>().join(", ")
    );
    let tree = codes(&lines("B.10.2")?.join(" "));
    ensure!(tree.len() >= 3, "the codes of a tag tree are {tree:?}");
    let _ = write!(
        out,
        "\n/-- The bits for the first three numbers of a tag tree (T.800, B.10.2). -/\ndef treeCodes : List String := [{}]\n",
        quoted(&tree[..3])
    );
    for (name, section, count) in [("oneLength", "B.10.7.1", 4), ("manyLengths", "B.10.7.2", 5)] {
        let own = codes(&lines(section)?.join(" "));
        ensure!(own.len() == count, "the codes of {section} are {own:?}");
        let _ = write!(
            out,
            "\n/-- The bits for lengths (T.800, {section}). -/\ndef {name} : List String := [{}]\n",
            quoted(&own)
        );
    }
    // A header: its bits, and what each row says of a code-block, by its column and row: how many bit-planes are missing, how many passes it has, how many bytes.
    let mut packets = vec![(String::new(), Vec::new())];
    for (_, table) in tables.iter().filter(|(_, table)| begins(table, "Bit stream")) {
        for row in 1..table.rows {
            let cells: Vec<String> = table.row(row).map(Cell::text).collect();
            let [bits, meaning] = &cells[..] else { continue };
            let bits: String = bits.chars().filter(|c| "01".contains(*c)).collect();
            if bits.is_empty() && !meaning.contains("0)") && !meaning.contains("data") {
                packets.push((String::new(), Vec::new()));
            }
            let Some((own, said)) = packets.last_mut() else { continue };
            own.push_str(&bits);
            let words: Vec<&str> = meaning
                .split(|c: char| c == ',' || c.is_whitespace())
                .filter(|word| !word.is_empty())
                .collect();
            let number = |i: usize| -> Option<u32> { words.get(i)?.parse().ok() };
            let what = |word: &str| -> Option<usize> {
                ["bit-planes", "coding", "byte"].iter().position(|own| word.starts_with(own))
            };
            // `Code-block 0, 0 … 3 bit-planes`: the number stands in front of what it counts.
            let found = (3..words.len()).find_map(|i| Some((what(words[i])?, number(i - 1)?)));
            if let (Some(x), Some(y), Some((kind, count))) = (number(1), number(2), found) {
                said.push(format!("({x}, {y}, {kind}, {count})"));
            }
        }
    }
    ensure!(
        packets.len() == 2 && packets.iter().all(|(bits, said)| !bits.is_empty() && !said.is_empty()),
        "{packets:?}"
    );
    let shown: Vec<String> =
        packets.iter().map(|(bits, said)| format!("(\"{bits}\", [{}])", said.join(", "))).collect();
    let _ = write!(
        out,
        "\n/-- The headers of two packets of a precinct with three code-blocks in a row and two rows, up to the end of its first sub-band, and what they say of a block\n\
         by its column and its row: a 0 for how many bit-planes are missing, a 1 for how many passes come and a 2 for how many bytes (T.800, table B.5). -/\n\
         def headers : List (String × List (Nat × Nat × Nat × Nat)) := [\n  {}]\n",
        shown.join(",\n  ")
    );
    let order =
        tables.iter().find(|(_, table)| begins(table, "Coding passes")).context("no table of passes")?;
    let cell = |row: usize, column: usize| -> String {
        plain(&order.1.row(row).find(|cell| cell.column == column).map(Cell::text).unwrap_or_default())
    };
    let values: Vec<i64> = (1..5).map(|i| Ok(cell(0, i).trim().parse()?)).collect::<Result<_>>()?;
    let rows: Vec<String> = (3..order.1.rows)
        .map(|row| {
            let own = (1..5).map(|i| {
                cell(row, i)
                    .chars()
                    .next()
                    .filter(char::is_ascii_digit)
                    .map_or("none".into(), |c| format!("some {c}"))
            });
            format!("[{}]", own.collect::<Vec<_>>().join(", "))
        })
        .collect();
    ensure!(rows.len() % 3 == 1, "{} passes", rows.len());
    let _ = write!(
        out,
        "\n/-- Four coefficients below each other, and in which pass each of their bits is coded, from the first pass on (T.800, table D.6). -/\n\
         def column : List Int := [{}]\ndef columnPasses : List (List (Option Nat)) := [\n  {}]\n",
        list(&values, 4),
        rows.join(",\n  ")
    );
    // Two tables with a low-pass filter above a high-pass one, by the distance from the middle or by the place.
    let responses: Vec<&Table> = tables
        .iter()
        .map(|(_, table)| table)
        .filter(|table| begins(table, "n") && table.rows == 11)
        .collect();
    ensure!(responses.len() == 2, "{} tables of impulse responses", responses.len());
    for (name, table, what) in [("analysis", responses[0], "J.1"), ("synthesis", responses[1], "J.2")] {
        let mut filters = Vec::new();
        for row in 0..table.rows {
            let cells: Vec<String> = table.row(row).map(|cell| plain(&cell.text())).collect();
            ensure!(cells.len() == 3, "{cells:?}");
            if cells[0].trim() == "n" {
                filters.push(Vec::new());
                continue;
            }
            // In 10⁻¹⁵, and one of them has a space too many.
            let digits: String = cells[2].chars().filter(|c| !c.is_whitespace() && *c != '.').collect();
            let value: i64 = digits.parse().with_context(|| cells[2].clone())?;
            for word in cells[0].split(',') {
                let places = match word.trim().strip_prefix('±') {
                    Some(own) => vec![-own.parse::<i64>()?, own.parse()?],
                    None => vec![word.trim().parse()?],
                };
                filters
                    .last_mut()
                    .context("no filter")?
                    .extend(places.into_iter().map(|place| (place, value)));
            }
        }
        ensure!(filters.len() == 2, "{} filters", filters.len());
        filters.iter_mut().for_each(|own| own.sort_unstable());
        let shown: Vec<String> = filters
            .iter()
            .map(|own| {
                own.iter().map(|(place, value)| format!("({place}, {value})")).collect::<Vec<_>>().join(", ")
            })
            .collect();
        let _ = write!(
            out,
            "\n/-- The impulse responses of the irreversible {name} filters, the low-pass and the high-pass one, by their places and in 10⁻¹⁵ (T.800, table {what}). -/\n\
             def {name} : List (List (Int × Int)) := [\n  [{}]]\n",
            shown.join("],\n  [")
        );
    }
    Ok(out)
}

/// The module, from the tables of the pages of these examples and the lines of a section.
pub fn module(tables: &[(usize, Table)], lines: impl Fn(&str) -> Result<Vec<String>>) -> Result<String> {
    let mut out = String::from("namespace Pdf.Jpeg2000.Examples\n");
    // The picture, and then the seven sub-bands by the 9-7 filter and by the 5-3 filter, each a table of its own.
    let begins = |table: &Table, letters: &str| {
        table.row(0).next().is_some_and(|cell| cell.text().starts_with(letters))
    };
    let source = tables.iter().position(|(_, table)| begins(table, "I(x")).context("no picture")?;
    let bands: Vec<&(usize, Table)> =
        tables[source + 1..].iter().take_while(|(_, table)| begins(table, "a_")).collect();
    ensure!(bands.len() == 14, "{} sub-bands", bands.len());
    let (wide, all) = grid(&tables[source].1)?;
    let _ = write!(
        out,
        "\n/-- The samples of a component, {wide} in a row (T.800, table J.3). -/\ndef picture : List Int := [\n  {}]\n",
        list(&all, 26)
    );
    for (name, own) in ["irreversible", "reversible"].iter().zip(bands.chunks(7)) {
        let mut rows = Vec::new();
        for (_, table) in own {
            let (wide, all) = grid(table)?;
            rows.push(format!("({wide}, [{}])", list(&all, all.len())));
        }
        let _ = write!(
            out,
            "\n/-- What the {name} filter makes of it on two levels, rounded: the sub-bands from the lowest one on, each with how many coefficients stand in a row\n\
             (T.800, tables J.4 to J.17). -/\ndef {name} : List (Nat × List Int) := [\n  {}]\n",
            rows.join(",\n  ")
        );
    }
    let whole = stream(&lines("J.10")?)?;
    ensure!(
        whole.starts_with(&[0xFF, 0x4F]) && whole.ends_with(&[0xFF, 0xD9]),
        "the codestream has {} bytes",
        whole.len()
    );
    // Its parts are shown once more where they are explained.
    let bytes: Vec<String> = whole.iter().map(|byte| format!("0x{byte:02X}")).collect();
    let _ = write!(
        out,
        "\n/-- A codestream (T.800, J.10). -/\ndef stream : List UInt8 := [\n  {}]\n",
        list(&bytes, 20)
    );
    let of_coder: Vec<&(usize, Table)> = tables.iter().filter(|(_, table)| begins(table, "CTX")).collect();
    ensure!(of_coder.len() == 3, "{} tables of decisions", of_coder.len());
    let mut first = decisions(&of_coder[0].1)?;
    first.extend(decisions(&of_coder[1].1)?);
    for (name, own, table) in [("first", first, "J.22"), ("second", decisions(&of_coder[2].1)?, "J.23")] {
        let own: Vec<String> = own.iter().map(|(label, bit)| format!("({label}, {bit})")).collect();
        let _ = write!(
            out,
            "\n/-- The decisions of its {name} code-block, each with the label of its context (T.800, table {table}). -/\ndef {name}Decisions : List (Nat × Nat) := [\n  {}]\n",
            list(&own, 16)
        );
    }
    let coefficients = numbers(&lines("J.10.4")?);
    let samples = numbers(&lines("J.10.5")?);
    ensure!(coefficients.len() == 2 && samples.len() == 1, "{coefficients:?} and {samples:?}");
    let _ = write!(
        out,
        "\n/-- The coefficients of both, and the samples (T.800, J.10.4, J.10.5). -/\ndef firstCoefficients : List Int := [{}]\ndef secondCoefficients : List Int := [{}]\n\
         def samples : List Int := [{}]\n",
        list(&coefficients[0], 99),
        list(&coefficients[1], 99),
        list(&samples[0], 99)
    );
    out += &smaller(tables, &lines)?;
    out += "\nend Pdf.Jpeg2000.Examples\n";
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fax::tests::table;

    fn lines(all: &[&str]) -> Vec<String> {
        all.iter().map(|line| line.to_string()).collect()
    }

    /// spec 070 FR7, spec 003 FR8: bytes in groups are taken in the order of their offsets, which are octal, and nothing else that has digits is.
    #[test]
    fn groups_of_digits_are_a_stream() {
        let shown = lines(&["Its bytes:", "00000 FF4F FF51", "00004 0029", "1 2 3", "00004x 0000"]);
        assert_eq!(stream(&shown).unwrap(), [0xFF, 0x4F, 0xFF, 0x51, 0, 0x29]);
        let long: Vec<String> = (0..3).map(|i| format!("{:05o} 0001 0002 0003 0004", 8 * i)).collect();
        assert_eq!(stream(&long).unwrap().len(), 24);
        // One that begins anew, or leaves some out.
        assert!(stream(&lines(&["00000 FF4F", "00000 FF4F"])).is_err());
        assert!(stream(&lines(&["00000 FF4F", "00004 FF4F"])).is_err());
    }

    /// spec 070 FR7, spec 003 FR8: a line of numbers has nothing else, and a table of numbers counts its rows.
    #[test]
    fn numbers_stand_in_lines_and_tables() {
        assert_eq!(numbers(&lines(&["–26, –22, 7", "a, 1", "5"])), [[-26, -22, 7]]);
        let of = |first: &[&str]| {
            let cells: [(usize, usize, usize, &[&str]); 6] = [
                (0, 0, 1, &["a"]),
                (0, 1, 1, &["0"]),
                (1, 0, 1, first),
                (1, 1, 1, &["–3"]),
                (2, 0, 1, &["1"]),
                (2, 1, 1, &["4"]),
            ];
            grid(&table(3, 2, &cells))
        };
        assert_eq!(of(&["0"]).unwrap(), (1, vec![-3, 4]));
        assert!(of(&["1"]).is_err());
    }

    /// spec 070 FR7, spec 003 FR8: a decision has a label and a bit, and a cell can have several.
    #[test]
    fn decisions_are_read_by_their_lines() {
        let of = |bits: &[&str]| {
            let cells: [(usize, usize, usize, &[&str]); 6] = [
                (0, 0, 1, &["L"]),
                (0, 1, 1, &["what"]),
                (0, 2, 1, &["D"]),
                (1, 0, 1, &["17", "0"]),
                (1, 1, 1, &["a", "b"]),
                (1, 2, 1, bits),
            ];
            decisions(&table(2, 3, &cells))
        };
        assert_eq!(of(&["1", "0"]).unwrap(), [(17, 1), (0, 0)]);
        assert!(of(&["1"]).is_err());
    }

    /// spec 070 FR7, spec 003 FR8: digits in brackets are explanations of those before them, and no codes.
    #[test]
    fn codes_stand_outside_of_brackets() {
        assert_eq!(codes("they are 01111 (0 or 1) and 0 0 1 (as 001)."), ["01111", "001"]);
        assert_eq!(codes("one 1, two 10"), Vec::<String>::new());
        assert_eq!(within("a (1, 2) b (3) c", '(', ')'), ["1, 2", "3"]);
        assert_eq!((whole("1, 20"), whole("1, x")), (Some(vec![1, 20]), None));
        assert_eq!(
            (list(&[1, 2, 3], 2), quoted(&["01".into(), "1".into()])),
            ("1, 2,\n  3".into(), "\"01\", \"1\"".into())
        );
    }
}
