//! Fax: the code words of ITU-T T.4 and T.6, from their tables (T.4: 2 to 5; T.6: 1 to 4). Both texts print them, and they are held to each other.
//!
//! What is read is printed again as it stands in the table, and the runs have to be all that there are, so that no line of a table can be lost.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::tables::{Cell, Table};
use units::marks::number_of;

/// A code word: its bits as a number, and how many there are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Word {
    length: usize,
    bits: u32,
}

impl Word {
    fn read(text: &str) -> Result<Word> {
        let is_word = !text.is_empty() && text.len() <= 24 && text.bytes().all(|b| matches!(b, b'0' | b'1'));
        ensure!(is_word, "`{text}` is no code word");
        let word = Word { length: text.len(), bits: u32::from_str_radix(text, 2)? };
        ensure!(word.print() == text, "`{text}` is read as `{}`", word.print());
        Ok(word)
    }

    fn print(&self) -> String {
        format!("{:0width$b}", self.bits, width = self.length)
    }

    fn lean(&self) -> String {
        format!("{}, 0b{}", self.length, self.print())
    }

    /// Itself and then another one.
    fn then(&self, next: &Word) -> Word {
        Word { length: self.length + next.length, bits: self.bits << next.length | next.bits }
    }
}

/// How a line can go on (table 4 of T.4, table 1 of T.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Pass,
    Horizontal,
    /// How far to the right.
    Vertical(i32),
}

/// What the tables of one of the two texts say.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fax {
    /// The runs of white and of black, each with its word; then those for both.
    runs: [Vec<(usize, Word)>; 2],
    long: Vec<(usize, Word)>,
    modes: Vec<(Mode, Word)>,
    /// What stands before three bits that name another way of coding, in a line that is coded by the one above it.
    extension: Word,
    /// The three bits for pictures as they are.
    raw: Word,
    /// Patterns of the picture, 0 for white, and how many white elements stand before the end of that way.
    patterns: Vec<(Word, Word)>,
    exits: Vec<(usize, Word)>,
    /// Only T.4 has these: the end of a line, and the extension in a line that is coded by itself.
    of_t4: Option<(Word, Word)>,
}

fn head(table: &Table) -> Vec<String> {
    table.row(0).map(Cell::text).collect()
}

/// The titles by which tables are found, each as the number of its words: these may not stand here (spec 003 FR14), and `itu-tables show <text>`
/// prints both.
pub struct Titles {
    pub runs: u64,
    pub long: u64,
    pub modes: u64,
    /// Only that of the first cell: beside it stand the words into the mode.
    pub raw: u64,
    /// What the two extensions of T.4 are for: the first one for a line that is coded by the one above it.
    pub extensions: u64,
}

/// Those of T.4 and T.6.
pub const TITLES: Titles = Titles {
    runs: 0x08de_3207_950e_db89,
    long: 0xa491_5b46_f912_4200,
    modes: 0xcc0c_0df9_4520_5a11,
    raw: 0x88f3_f7af_b5fe_138c,
    extensions: 0xddfb_fe39_493c_5b06,
};

pub fn number(texts: &[String]) -> u64 {
    number_of(&texts.join("\n"))
}

/// The lines of a cell, one by one.
fn lines(table: &Table, row: usize, column: usize) -> Result<Vec<String>> {
    let cell = table.row(row).find(|cell| cell.column == column);
    let cell = cell.with_context(|| format!("no cell {row}.{column}"))?;
    Ok(cell.lines.iter().map(|line| line.text().trim().to_string()).collect())
}

/// These runs and no others, in their order.
fn are_all(found: &[(usize, Word)], expected: impl Iterator<Item = usize>) -> Result<()> {
    let found: Vec<usize> = found.iter().map(|(run, _)| *run).collect();
    ensure!(found == expected.collect::<Vec<_>>(), "the runs of a table are {found:?}");
    Ok(())
}

impl Fax {
    /// From all tables of a text.
    pub fn read(tables: &[Table], titles: &Titles) -> Result<Fax> {
        let with =
            |title: u64| tables.iter().filter(|table| number(&head(table)) == title).collect::<Vec<_>>();
        let one = |title: u64| -> Result<&Table> {
            let found = with(title);
            ensure!(found.len() == 1, "{} tables have the titles {title:#018x}", found.len());
            Ok(found[0])
        };
        let (mut white, mut black, mut ends) = (Vec::new(), Vec::new(), Vec::new());
        for table in with(titles.runs) {
            for row in table.by_lines(1) {
                let [run, of_white, same, of_black] = &row[..] else { bail!("a row of {} cells", row.len()) };
                ensure!(run == same, "the runs {run} and {same} stand in one row");
                let words = [Word::read(of_white)?, Word::read(of_black)?];
                if run == "EOL" {
                    ensure!(words[0] == words[1], "two ends of a line");
                    ends.push(words[0]);
                } else {
                    white.push((run.parse()?, words[0]));
                    black.push((run.parse()?, words[1]));
                }
            }
        }
        for own in [&white, &black] {
            are_all(own, (0..64).chain((64..=1728).step_by(64)))?;
        }
        let mut long = Vec::new();
        for row in one(titles.long)?.by_lines(1) {
            let [run, word] = &row[..] else { bail!("a row of {} cells", row.len()) };
            long.push((run.parse()?, Word::read(word)?));
        }
        are_all(&long, (1792..=2560).step_by(64))?;
        let (modes, extension, of_a_line) = modes(one(titles.modes)?, titles.extensions)?;
        let raw =
            tables.iter().find(|table| head(table).get(..1).is_some_and(|first| number(first) == titles.raw));
        let raw = raw.context("no table of the uncompressed mode")?;
        let (entrances, patterns, exits) = uncompressed(raw)?;
        let three = Word::read("111")?;
        let expected: Vec<Word> =
            of_a_line.iter().chain([&extension]).map(|extension| extension.then(&three)).collect();
        ensure!(entrances == expected, "the ways into the uncompressed mode are {entrances:?}");
        let of_t4 = match (&ends[..], of_a_line) {
            ([end], Some(of_a_line)) => Some((*end, of_a_line)),
            ([], None) => None,
            _ => bail!("{} words end a line", ends.len()),
        };
        Ok(Fax { runs: [white, black], long, modes, extension, raw: three, patterns, exits, of_t4 })
    }
}

/// The modes with their words, and what extends a line that is coded by the one above it, and one that is coded by itself.
type Modes = (Vec<(Mode, Word)>, Word, Option<Word>);

fn modes(table: &Table, extensions: u64) -> Result<Modes> {
    let mut found = Vec::new();
    let mut extension = None;
    for row in 1..table.rows {
        let notation = table.row(row).find(|cell| cell.column == 3).map(|cell| cell.text().replace('_', ""));
        let first = |column: usize| -> Result<String> {
            Ok(lines(table, row, column)?.first().context("an empty cell")?.replace('_', ""))
        };
        // The distance stands in the table as a number, too.
        let vertical = |name: &str, sign: i32| -> Result<Mode> {
            let number = name.trim_end_matches(')').split('(').nth(1).context("no distance")?;
            ensure!(first(2)? == format!("a1b1 = {number}"), "`{name}` beside `{}`", first(2)?);
            Ok(Mode::Vertical(sign * number.parse::<i32>()?))
        };
        let mode = match notation.as_deref() {
            Some("P") => Mode::Pass,
            Some("H") => Mode::Horizontal,
            Some(name) if name.starts_with("VL(") => vertical(name, -1)?,
            Some(name) if name.starts_with("V(") || name.starts_with("VR(") => vertical(name, 1)?,
            // The extensions, and in T.4 a row of notes.
            _ => {
                if table.row(row).any(|cell| cell.column == 4) {
                    let words: Vec<Word> = lines(table, row, 4)?
                        .iter()
                        .filter_map(|line| line.strip_suffix("xxx"))
                        .map(Word::read)
                        .collect::<Result<_>>()?;
                    ensure!(extension.replace(words).is_none(), "two rows of extensions");
                }
                continue;
            }
        };
        let word = first(4)?;
        let word = match mode {
            Mode::Horizontal => {
                word.strip_suffix(" + M(a0a1) + M(a1a2)").context("the horizontal mode has other parts")?
            }
            _ => &word,
        };
        found.push((mode, Word::read(word)?));
    }
    let expected =
        [Mode::Pass, Mode::Horizontal].into_iter().chain([0, 1, 2, 3, -1, -2, -3].map(Mode::Vertical));
    ensure!(found.iter().map(|(mode, _)| *mode).eq(expected), "the modes are {found:?}");
    match extension.as_deref() {
        // T.4 has the one for two dimensions first.
        Some([two, one]) => {
            let kinds = number(&lines(table, 10, 1)?);
            ensure!(kinds == extensions, "the extensions are of {kinds:#018x}");
            Ok((found, *two, Some(*one)))
        }
        Some([two]) => Ok((found, *two, None)),
        other => bail!("the extensions are {other:?}"),
    }
}

/// The words into the uncompressed mode, those for its patterns, and those out of it with the white elements before them.
type Uncompressed = (Vec<Word>, Vec<(Word, Word)>, Vec<(usize, Word)>);

fn uncompressed(table: &Table) -> Result<Uncompressed> {
    let last = |line: &String| Word::read(line.rsplit(' ').next().unwrap_or_default());
    let entrances = lines(table, 0, 1)?.iter().map(last).collect::<Result<_>>()?;
    let (shown, words) = (lines(table, 1, 1)?, lines(table, 1, 2)?);
    ensure!(
        shown.len() == words.len() && shown.len() == 7,
        "{} patterns with {} words",
        shown.len(),
        words.len()
    );
    let patterns: Vec<(Word, Word)> = shown[1..]
        .iter()
        .zip(&words[1..])
        .map(|(shown, word)| Ok((Word::read(shown)?, Word::read(word)?)))
        .collect::<Result<_>>()?;
    // The first way out has nothing before it, and nothing stands beside it.
    let (zeros, words) = (lines(table, 2, 1)?, lines(table, 2, 2)?);
    ensure!(words.len() == zeros.len() + 1, "{} ways out with {} patterns", words.len(), zeros.len());
    let mut exits = Vec::new();
    for (i, word) in words.iter().enumerate() {
        ensure!(i == 0 || zeros[i - 1] == "0".repeat(i), "`{}` stands before a way out", zeros[i - 1]);
        exits.push((i, Word::read(word.strip_suffix('T').context("a way out without its tag")?)?));
    }
    Ok((entrances, patterns, exits))
}

/// The module, from T.4 and T.6: `block` is the word with which T.6 ends a page, and `times` how many ends of lines do that in T.4.
pub fn module(t4: &Fax, t6: &Fax, end_of_t4: &str, block: &str, times: usize) -> Result<String> {
    let (end, of_a_line) = t4.of_t4.context("T.4 without an end of a line")?;
    ensure!(Fax { of_t4: None, ..t4.clone() } == *t6, "T.4 and T.6 have other words");
    ensure!(Word::read(end_of_t4)? == end, "4.1.2 of T.4 has another end of a line than its table 3a");
    ensure!(Word::read(block)? == end.then(&end), "the end of a block of T.6 is not two ends of a line");
    let mut out = String::from("namespace Pdf.Fax.Gen\n");
    let runs = |out: &mut String, name: &str, about: &str, runs: &[(usize, Word)]| {
        let _ = write!(out, "\n/-- {about}. -/\ndef {name} : List (Nat × Nat × Nat) := [");
        for (i, (run, word)) in runs.iter().enumerate() {
            let _ = write!(out, "{}({run}, {})", separator(i, 3), word.lean());
        }
        out.push_str("]\n");
    };
    let about = "each with how many bits its word has, and these (T.4, tables 2 and 3a; T.6, tables 2 and 3)";
    runs(&mut out, "white", &format!("The runs of white elements, {about}"), &t4.runs[0]);
    runs(&mut out, "black", &format!("The runs of black elements, {about}"), &t4.runs[1]);
    runs(
        &mut out,
        "long",
        "The longer runs, which have one word for both colors (T.4, table 3b; T.6, table 3)",
        &t4.long,
    );
    out.push_str(
        "\n/-- How a line goes on (T.4, table 4; T.6, table 1): the next change is as far to the right of one in the line above, or to the left where\n\
         that is negative. -/\ninductive Mode where\n  | pass\n  | horizontal\n  | vertical (right : Int)\nderiving Repr, DecidableEq, Inhabited\n\n\
         /-- The modes with their words. The horizontal one has two runs behind it. -/\ndef modes : List (Mode × Nat × Nat) := [",
    );
    for (i, (mode, word)) in t4.modes.iter().enumerate() {
        let mode = match mode {
            Mode::Pass => ".pass".to_string(),
            Mode::Horizontal => ".horizontal".to_string(),
            Mode::Vertical(right) if *right < 0 => format!(".vertical ({right})"),
            Mode::Vertical(right) => format!(".vertical {right}"),
        };
        let _ = write!(out, "{}({mode}, {})", separator(i, 3), word.lean());
    }
    out.push_str("]\n");
    let mut one = |name: &str, about: &str, word: &Word| {
        let _ = write!(out, "\n/-- {about}. -/\ndef {name} : Nat × Nat := ({})\n", word.lean());
    };
    one("endOfLine", "What ends a line (T.4, table 3a and 4.1.2)", &end);
    let three = "and three bits that say for which other way";
    one(
        "extensionOfOne",
        &format!("What leaves the coding of a line by itself, {three} (T.4, table 4)"),
        &of_a_line,
    );
    one(
        "extensionOfTwo",
        &format!("What leaves that by the line above, {three} (T.4, table 4; T.6, table 1)"),
        &t4.extension,
    );
    one("uncompressed", "The three bits for the uncompressed mode (T.4, table 5; T.6, table 4)", &t4.raw);
    out.push_str(
        "\n/-- The patterns of that mode, each as how many elements it has and these, 1 for black, with its word (T.4, table 5; T.6, table 4). -/\n\
         def patterns : List ((Nat × Nat) × Nat × Nat) := [",
    );
    for (i, (shown, word)) in t4.patterns.iter().enumerate() {
        let _ = write!(out, "{}(({}), {})", separator(i, 3), shown.lean(), word.lean());
    }
    out.push_str("]\n");
    runs(
        &mut out,
        "exits",
        "The ways out of it: how many white elements come before, and the word, behind which a bit says the color of the next run",
        &t4.exits,
    );
    let _ = write!(
        out,
        "\n/-- How many ends of lines in a row end a page (T.4, 4.1.4 and 4.2.4), and in T.6 (2.4). -/\ndef returnToControl : Nat := {times}\n\
         def endOfBlock : Nat := 2\n\nend Pdf.Fax.Gen\n"
    );
    Ok(out)
}

fn separator(i: usize, in_a_line: usize) -> &'static str {
    match i {
        0 => "\n  ",
        _ if i.is_multiple_of(in_a_line) => ",\n  ",
        _ => ", ",
    }
}

#[cfg(test)]
pub mod tests {
    use pdf_text::content::Rule;
    use pdf_text::lines::{Cell as Part, Line};

    use super::*;

    /// A table with these cells: row, column, how many columns, and the lines.
    pub fn table(rows: usize, columns: usize, cells: &[(usize, usize, usize, &[&str])]) -> Table {
        let line = |(i, text): (usize, &&str)| Line {
            cells: vec![Part { text: text.to_string(), left: 0.0, right: 1.0, is_bold: false }],
            base: 10.0 * i as f64,
            size: 8.0,
            is_bold: false,
            is_italic: false,
            is_fixed: false,
            is_turned: false,
            bold: 0,
            italic: 0,
            plain: 0,
            is_artifact: false,
        };
        let cell = |(row, column, columns, texts): &(usize, usize, usize, &[&str])| Cell {
            row: *row,
            column: *column,
            rows: 1,
            columns: *columns,
            lines: texts.iter().enumerate().map(line).collect(),
        };
        let place = Rule { left: 0.0, right: 1.0, top: 0.0, bottom: 1.0 };
        Table { place, rows, columns, cells: cells.iter().map(cell).collect() }
    }

    /// The titles of the tables here, which are our own.
    fn titles() -> Titles {
        let of = |titles: &[&str]| number_of(&titles.join("\n"));
        Titles {
            runs: of(&["Of white", "Bits", "Of black", "Bits"]),
            long: of(&["Runs of both", "Bits"]),
            modes: of(&["How", "Where", "Name", "Bits"]),
            raw: of(&["Ways in"]),
            extensions: of(&["by two", "by one"]),
        }
    }

    /// The tables of a text: words of our own, where any two bits pair do.
    fn tables(is_t4: bool) -> Vec<Table> {
        let runs: Vec<String> =
            (0..64).chain((64..=1728).step_by(64)).map(|run: usize| run.to_string()).collect();
        let words: Vec<String> = (0..runs.len()).map(|i| format!("{i:08b}")).collect();
        let (mut runs, mut words) = (runs, words);
        if is_t4 {
            runs.push("EOL".into());
            words.push("0001".into());
        }
        let long: Vec<String> = (1792..=2560).step_by(64).map(|run: usize| run.to_string()).collect();
        let of = |all: &[String]| -> Vec<&'static str> {
            all.iter().map(|text| &*Box::leak(text.clone().into_boxed_str())).collect()
        };
        let (runs, words, long) = (of(&runs), of(&words), of(&long));
        let titles: [&[&str]; 4] = [&["Of white"], &["Bits"], &["Of black"], &["Bits"]];
        let of_runs = table(
            2,
            4,
            &[
                (0, 0, 1, titles[0]),
                (0, 1, 1, titles[1]),
                (0, 2, 1, titles[2]),
                (0, 3, 1, titles[3]),
                (1, 0, 1, &runs),
                (1, 1, 1, &words),
                (1, 2, 1, &runs),
                (1, 3, 1, &words),
            ],
        );
        let of_long = table(
            2,
            2,
            &[
                (0, 0, 1, &["Runs", "of both"]),
                (0, 1, 1, &["Bits"]),
                (1, 0, 1, &long),
                (1, 1, 1, &words[..13]),
            ],
        );
        let mut modes: Vec<(usize, usize, usize, &[&str])> = vec![
            (0, 0, 1, &["How"]),
            (0, 1, 2, &["Where"]),
            (0, 3, 1, &["Name"]),
            (0, 4, 1, &["Bits"]),
            (1, 3, 1, &["P"]),
            (1, 4, 1, &["01"]),
            (2, 3, 1, &["H"]),
            (2, 4, 1, &["001 + M(a_0a_1) + M(a_1a_2)", "(see a note)"]),
        ];
        const VERTICAL: [(&[&str], &[&str], &[&str]); 7] = [
            (&["a_1b_1 = 0"], &["V(0)"], &["1"]),
            (&["a_1b_1 = 1"], &["V_R(1)"], &["011"]),
            (&["a_1b_1 = 2"], &["V_R(2)"], &["0011"]),
            (&["a_1b_1 = 3"], &["V_R(3)"], &["00011"]),
            (&["a_1b_1 = 1"], &["V_L(1)"], &["010"]),
            (&["a_1b_1 = 2"], &["V_L(2)"], &["0010"]),
            (&["a_1b_1 = 3"], &["V_L(3)"], &["00010"]),
        ];
        for (i, (distance, name, word)) in VERTICAL.iter().enumerate() {
            modes.extend([(3 + i, 2, 1, *distance), (3 + i, 3, 1, *name), (3 + i, 4, 1, *word)]);
        }
        modes.push((10, 1, 3, if is_t4 { &["by two", "by one"] } else { &[] }));
        modes.push((10, 4, 1, if is_t4 { &["00001xxx", "000001xxx", "(a note)"] } else { &["00001xxx"] }));
        let raw = table(
            3,
            3,
            &[
                (0, 0, 1, &["Ways", "in"]),
                (0, 1, 2, if is_t4 { &["One: 000001111", "Two: 00001111"] } else { &["Two: 00001111"] }),
                (1, 1, 1, &["(patterns)", "1", "01", "001", "0001", "00001", "00000"]),
                (1, 2, 1, &["(words)", "1", "01", "001", "0001", "00001", "000001"]),
                (2, 1, 1, &["0", "00", "000", "0000"]),
                (2, 2, 1, &["01T", "001T", "0001T", "00001T", "000001T"]),
            ],
        );
        vec![of_runs, of_long, table(11, 5, &modes), raw]
    }

    /// spec 070 FR5: the tables of both texts become one module, and each word stands there as it does in the table.
    #[test]
    fn fax_tables_become_lean() {
        let read = |is_t4: bool| Fax::read(&tables(is_t4), &titles()).unwrap();
        let (t4, t6) = (read(true), read(false));
        let lean = module(&t4, &t6, "0001", "00010001", 6).unwrap();
        for part in [
            "(63, 8, 0b00111111)",
            "(1728, 8, 0b01011010)",
            "(2560, 8, 0b00001100)",
            "(.horizontal, 3, 0b001)",
            "(.vertical (-3), 5, 0b00010)",
            "def endOfLine : Nat × Nat := (4, 0b0001)",
            "def extensionOfOne : Nat × Nat := (6, 0b000001)",
            "((5, 0b00000), 6, 0b000001)",
            "(4, 6, 0b000001)",
            "def returnToControl : Nat := 6",
        ] {
            assert!(lean.contains(part), "{part} is not in\n{lean}");
        }
        assert!(module(&t4, &t6, "001", "00010001", 6).is_err());
        assert!(module(&t4, &t6, "0001", "0001000", 6).is_err());
        assert!(module(&t6, &t6, "0001", "00010001", 6).is_err());
        assert!(module(&t4, &t4, "0001", "00010001", 6).is_err());
    }

    /// spec 070 FR5, spec 003 FR8: a table with a line less, another run, another word or another title is refused, or gives other words.
    #[test]
    fn changes_of_fax_tables_are_noticed() {
        for is_t4 in [true, false] {
            let read = |tables: &[Table]| Fax::read(tables, &titles());
            let before = read(&tables(is_t4)).unwrap();
            for (i, own) in tables(is_t4).iter().enumerate() {
                for (j, cell) in own.cells.iter().enumerate() {
                    for k in 0..cell.lines.len() {
                        let mut all = tables(is_t4);
                        let text = &mut all[i].cells[j].lines[k].cells[0].text;
                        // Notes, and what the lines beside the words into a mode say, are for who reads the table.
                        if text.starts_with('(') || text.starts_with("One: ") || text.starts_with("Two: ") {
                            continue;
                        }
                        *text = if text.ends_with('1') { format!("{text}0") } else { format!("{text}1") };
                        assert!(read(&all).map_or(true, |after| after != before), "{i} {j} {k}");
                        let mut all = tables(is_t4);
                        all[i].cells[j].lines.remove(k);
                        assert!(read(&all).map_or(true, |after| after != before), "{i} {j} {k} is gone");
                    }
                }
            }
        }
    }
}
