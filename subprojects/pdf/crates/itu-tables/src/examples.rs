//! The examples of ITU-T T.88 as Lean, for the tests: the bytes that the text shows and what it says of them. They stand in no source, for they are the text's own
//! (spec 003 FR14): two headers of segments (7.2.8), the words of symbols (7.4.3.1.7), remarks (7.4.15.1), two numbers with the contexts of their bits (A.2,
//! A.3), a table of words (B.4), a stream of twenty-one segments (H.1), and a sequence for the arithmetic coder with its registers before each decision (H.2,
//! table H.1).
//!
//! The text shows most bytes of the stream twice, once in the whole and once where it explains them, and both have to be the same.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::tables::Table;

/// The bytes of a line, `0x50 0x03` or `50 03`, if it has nothing else.
fn bytes(line: &str) -> Option<Vec<u8>> {
    let own = line.split_whitespace().map(|word| {
        let word = word.strip_prefix("0x").unwrap_or(word);
        (word.len() == 2 && word.bytes().all(|b| b.is_ascii_digit() || (b'A'..=b'F').contains(&b)))
            .then(|| u8::from_str_radix(word, 16).ok())?
    });
    own.collect::<Option<Vec<u8>>>().filter(|own| !own.is_empty())
}

/// The bytes of lines that show their characters beside them, sixteen in a line, and these characters, a point for each that nobody can print.
fn printed(lines: &[String]) -> Result<Vec<u8>> {
    let mut whole = Vec::new();
    for line in lines {
        let is_byte = |word: &&str| word.len() == 2 && u8::from_str_radix(word, 16).is_ok();
        let own: Vec<u8> = line
            .split_whitespace()
            .take_while(is_byte)
            .take(16)
            .map(|word| u8::from_str_radix(word, 16).map_err(Into::into))
            .collect::<Result<_>>()?;
        if own.len() < 4 {
            continue;
        }
        let shown: String =
            own.iter().map(|b| if b.is_ascii_graphic() || *b == b' ' { *b as char } else { '.' }).collect();
        ensure!(line.trim_end().ends_with(shown.trim()), "`{line}` shows other characters than `{shown}`");
        whole.extend(own);
    }
    Ok(whole)
}

/// The runs of lines that have only bytes, each as one.
fn runs(lines: &[String]) -> Vec<Vec<u8>> {
    let mut found: Vec<Vec<u8>> = Vec::new();
    let mut is_open = false;
    for line in lines {
        match bytes(line) {
            Some(own) if is_open => found.last_mut().expect("a run is open").extend(own),
            Some(own) => {
                found.push(own);
                is_open = true;
            }
            None => is_open = false,
        }
    }
    found
}

/// What the text says of a header: the number, the type, the segments that it names, the page, and how many bytes of data there are.
type Said = (usize, usize, Vec<usize>, usize, usize);

/// The number in front of which some words stand.
fn behind(text: &str, words: &str) -> Option<usize> {
    let rest = text.split_once(words)?.1;
    let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
    if rest.starts_with("zero ") { Some(0) } else { digits.parse().ok() }
}

/// The headers of the stream, as each is described in a few sentences.
fn headers(lines: &[String]) -> Result<Vec<Said>> {
    let text = lines.join(" ");
    let mut found = Vec::new();
    // The first one is explained field by field, and each of the others with the same words.
    let first = text.split_once("The second segment header").context("no second header")?.0;
    let number = behind(first, "is segment number ").context("no first number")?;
    let kind = behind(first, "(type ").context("no first type")?;
    let length = behind(first, "data part is ").context("no first length")?;
    ensure!(
        first.contains("refers to no other segment") && first.contains("not associated with any page"),
        "the first header is another one"
    );
    found.push((number, kind, vec![], 0, length));
    for part in text.split("This segment has a segment number of ").skip(1) {
        let whole = |what: Option<usize>, name: &str| {
            what.with_context(|| format!("no {name} of the segment {}", found.len()))
        };
        let digits: String = part.chars().take_while(char::is_ascii_digit).collect();
        let others = part.split_once("It refers to ").context("nothing about other segments")?.1;
        let others = others.split(['.', ';']).next().unwrap_or_default();
        let named = match others.split_once(", segment ").or_else(|| others.split_once(", segments ")) {
            None if others.starts_with("no other segments") => vec![],
            None => bail!("`{others}`"),
            Some((_, named)) => {
                let named = named.strip_prefix("number ").unwrap_or(named);
                named.split(" and ").map(|own| own.trim().parse()).collect::<Result<_, _>>()?
            }
        };
        let page = part.split_once("It is associated with ").context("nothing about a page")?.1;
        let page = if page.starts_with("no page") { 0 } else { whole(behind(page, "page "), "page")? };
        let kind = whole(behind(part, "(type "), "type")?;
        let length = whole(behind(part, "has a data length of "), "length")?;
        found.push((digits.parse()?, kind, named, page, length));
    }
    ensure!(found.iter().enumerate().all(|(i, (number, ..))| i == *number), "a header is missing: {found:?}");
    Ok(found)
}

/// So many other places show some of the stream at least.
const PLACES: usize = 150;

/// The whole stream, which other places show in parts.
fn stream(lines: &[String]) -> Result<Vec<u8>> {
    let shown: Vec<(usize, Vec<u8>)> = lines
        .iter()
        .filter_map(|line| {
            let (at, rest) = line.split_once(": ")?;
            Some((usize::from_str_radix(at, 16).ok().filter(|_| at.len() == 4)?, bytes(rest)?))
        })
        .collect();
    let mut whole: Vec<u8> = Vec::new();
    // The first one shows how such a line is written.
    let mut rest = shown.iter().skip(1).peekable();
    while let Some((at, own)) = rest.next_if(|(at, _)| *at == whole.len()) {
        ensure!(at % 16 == 0, "the whole stream has a line at {at:#06x}");
        whole.extend(own);
    }
    let mut places = 0;
    for (at, own) in rest {
        ensure!(whole.get(*at..at + own.len()) == Some(own), "other bytes at {at:#06x}: {own:02X?}");
        places += 1;
    }
    ensure!(places > PLACES, "only {places} places show parts of the stream");
    Ok(whole)
}

/// The registers before each decision (table H.1): the decision, the index and the more probable value, whether the two values change their places, what
/// belongs to the less probable one, and the interval; the code, the bits and the byte of the encoder; the code and the bits of the decoder; and the code of
/// the one of annex G.
struct Row {
    decision: u32,
    index: u32,
    mps: u32,
    is_exchanged: bool,
    qe: u32,
    a: u32,
    encoder: [u32; 3],
    decoder: [u32; 2],
    soft: u32,
}

fn trace(tables: &[Table]) -> Result<Vec<Row>> {
    let of = |table: &Table, column: usize| -> Vec<Vec<String>> {
        let cell = table.cells.iter().find(|cell| cell.row == 2 && cell.column == column);
        let words = |text: String| text.split_whitespace().map(str::to_string).collect::<Vec<_>>();
        cell.map(|cell| cell.lines.iter().map(|line| words(line.text())).collect()).unwrap_or_default()
    };
    let own: Vec<&Table> = tables
        .iter()
        .filter(|table| {
            table.rows == 3
                && table.columns == 4
                && of(table, 0)
                    .first()
                    .is_some_and(|row| ["0", "65", "129", "193"].contains(&row[0].as_str()))
        })
        .collect();
    ensure!(own.len() == 4, "table H.1 has {} parts", own.len());
    let mut found = Vec::new();
    for (part, table) in own.into_iter().enumerate() {
        let columns: Vec<Vec<Vec<String>>> = (0..4).map(|column| of(table, column)).collect();
        // The first row is about the beginning, and the last one about the end: no decision is in either.
        let from = usize::from(part == 0);
        let count = if part == 3 { 64 } else { columns[0].len() - from };
        for i in 0..count {
            let [common, encoder, decoder, soft] =
                [0, 1, 2, 3].map(|column| columns[column].get(i + from).cloned().unwrap_or_default());
            let hex = |text: &str| {
                u32::from_str_radix(text, 16)
                    .with_context(|| format!("`{text}` in the row {i} of the part {part}"))
            };
            let (is_exchanged, common) = match &common[..] {
                [count, decision, index, mps, x, qe, a] if x == "X" => {
                    (true, [count, decision, index, mps, qe, a])
                }
                [count, decision, index, mps, qe, a] => (false, [count, decision, index, mps, qe, a]),
                other => bail!("the row {other:?}"),
            };
            ensure!(
                common[0].parse::<usize>()? == found.len() + 1,
                "the row {} is not the {}th",
                common[0],
                found.len() + 1
            );
            ensure!(
                encoder.len() >= 3 && decoder.len() >= 2 && soft.len() == 1,
                "a register is missing in the row {}",
                common[0]
            );
            found.push(Row {
                decision: common[1].parse()?,
                index: common[2].parse()?,
                mps: common[3].parse()?,
                is_exchanged,
                qe: hex(common[4])?,
                a: hex(common[5])?,
                encoder: [hex(&encoder[0])?, encoder[1].parse()?, hex(&encoder[2])?],
                decoder: [hex(&decoder[0])?, decoder[1].parse()?],
                soft: hex(&soft[0])?,
            });
        }
    }
    ensure!(found.len() == 256, "table H.1 has {} decisions", found.len());
    Ok(found)
}

/// An example of a number that is decoded bit by bit (A.2, A.3): the contexts, each with the decision there, and the number.
struct Number {
    decisions: Vec<(String, bool)>,
    value: usize,
}

/// The example at the end of a section, whose contexts have names that begin like this, and whose number stands behind some words.
fn number(lines: &[String], name: &str, before: &str) -> Result<Number> {
    let text = lines.join(" ");
    let example = text.split_once("EXAMPLE").context("no example")?.1;
    let mut decisions = Vec::new();
    for part in example.split(name).skip(1) {
        let context: String = part.chars().take_while(|c| "01".contains(*c)).collect();
        // The name stands without a context where the whole procedure is meant.
        if !context.is_empty() {
            let places = [("is 0.", false), ("is 1.", true)].map(|(words, own)| (part.find(words), own));
            let found = places.into_iter().filter_map(|(at, own)| Some((at?, own))).min();
            decisions.push((context, found.context("a context without a decision")?.1));
        }
    }
    // Each context has the decisions before it behind a 1, and as many digits as the first one.
    let mut own = String::from("1");
    for (context, decision) in &decisions {
        let digits = decisions[0].0.len();
        ensure!(format!("{own:0>digits$}") == *context, "`{context}` stands behind `{own}`");
        own.push(if *decision { '1' } else { '0' });
    }
    let value = example.split(before).skip(1).find_map(|rest| behind(rest, ""));
    Ok(Number { decisions, value: value.context("no number")? })
}

/// The module. `lines` gives those of a section.
pub fn module(tables: &[Table], lines: impl Fn(&str) -> Result<Vec<String>>) -> Result<String> {
    let mut out = String::from("namespace Pdf.Jbig2.Gen.Examples\n");
    let mut show = |name: &str, about: &str, own: &[u8]| {
        let _ = write!(out, "\n/-- {about}. -/\ndef {name} : List UInt8 := [");
        for (i, byte) in own.iter().enumerate() {
            let before = if i == 0 {
                "\n  "
            } else if i % 24 == 0 {
                ",\n  "
            } else {
                ", "
            };
            let _ = write!(out, "{before}0x{byte:02X}");
        }
        out.push_str("]\n");
    };
    let of = |section: &str, count: usize| -> Result<Vec<Vec<u8>>> {
        let found = runs(&lines(section)?);
        ensure!(found.len() >= count, "{section} shows {} runs of bytes", found.len());
        Ok(found)
    };
    let own = of("7.2.8", 2)?;
    show("shortHeader", "The first header of 7.2.8", &own[0]);
    show("longHeader", "The second one, whose segment names more than four others", &own[1]);
    let own = of("7.4.3.1.7", 2)?;
    let again = own.iter().filter(|other| **other == own[0]).count();
    ensure!(again == 2, "the two examples of 7.4.3.1.7 end with other bytes");
    show("symbolWords", "The words of 32 symbols (7.4.3.1.7)", &own[0]);
    let own = printed(&lines("7.4.15.1")?)?;
    ensure!(own.len() > 64 && own.ends_with(&[0, 0]), "7.4.15.1 shows {} bytes", own.len());
    show("remarks", "The data of a segment with two remarks (7.4.15.1)", &own);
    show("firstTable", "Table B.1 as a segment would have it (B.4)", &of("B.4", 1)?[0]);
    let own = of("H.2", 2)?;
    ensure!(own[0].len() == 32 && own[1].len() == 30, "H.2 has {} and {} bytes", own[0].len(), own[1].len());
    show("decisions", "The decisions of H.2, one for each bit", &own[0]);
    show("coded", "What the encoder makes of them, all in one context", &own[1]);
    let example = lines("H.1")?;
    show("stream", "The stream of H.1", &stream(&example)?);
    let numbers = [
        ("ofWidth", "The width of A.2", number(&lines("A.2")?, "IADW", "the value ")?),
        ("ofSymbol", "The number of a symbol of A.3", number(&lines("A.3")?, "IAID", "(in decimal) ")?),
    ];
    for (name, about, Number { decisions, value }) in numbers {
        ensure!(decisions.len() > 2, "{name} has {} decisions", decisions.len());
        let own: Vec<String> =
            decisions.iter().map(|(context, own)| format!("(0b{context}, {own})")).collect();
        let _ = write!(
            out,
            "\n/-- {about}, with the context of each of its decisions. -/\ndef {name} : List (Nat × Bool) × Nat :=\n  ([{}], {value})\n",
            own.join(", ")
        );
    }
    out.push_str(
        "\n/-- What H.1 says of the headers in it: the number, the type, the segments that it names, the page, and the number of bytes. -/\n\
         def headers : List (Nat × Nat × List Nat × Nat × Nat) := [",
    );
    for (i, (number, kind, others, page, length)) in headers(&example)?.iter().enumerate() {
        let before = if i == 0 {
            "\n  "
        } else if i % 6 == 0 {
            ",\n  "
        } else {
            ", "
        };
        let _ = write!(out, "{before}({number}, {kind}, {others:?}, {page}, {length})");
    }
    out.push_str(
        "]\n\n/-- The registers before a decision (table H.1). -/\nstructure Row where\n  decision : Nat\n  index : Nat\n  mps : Nat\n  \
         /-- Whether the less probable value has the larger interval, so that the two change their places. -/\n  isExchanged : Bool\n  qe : Nat\n  a : Nat\n  \
         /-- The code of the encoder, how many bits are missing, and its byte. -/\n  encoder : Nat × Nat × Nat\n  \
         /-- The code of the decoder, and how many bits it has left. -/\n  decoder : Nat × Nat\n  /-- The code of the decoder of annex G. -/\n  soft : Nat\n\
         deriving Repr, DecidableEq, Inhabited\n\ndef trace : List Row := [",
    );
    for (i, row) in trace(tables)?.iter().enumerate() {
        let Row {
            decision,
            index,
            mps,
            is_exchanged,
            qe,
            a,
            encoder: [c, ct, b],
            decoder: [code, left],
            soft,
        } = row;
        let _ = write!(
            out,
            "{}⟨{decision}, {index}, {mps}, {is_exchanged}, 0x{qe:04X}, 0x{a:04X}, (0x{c:08X}, {ct}, 0x{b:02X}), (0x{code:08X}, {left}), 0x{soft:08X}⟩",
            if i == 0 { "\n  " } else { ",\n  " }
        );
    }
    out.push_str("]\n\nend Pdf.Jbig2.Gen.Examples\n");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(text: &str) -> Vec<String> {
        text.lines().map(str::to_string).collect()
    }

    /// spec 070 FR6, spec 003 FR8: bytes stand in lines of their own, and lines that follow each other are one run.
    #[test]
    fn runs_of_bytes_are_read() {
        let own = runs(&lines("it is\n0x01 0xAB\n0x02\n0x03 is the third\n04 05\n4 05\nab cd"));
        assert_eq!(own, [vec![1, 0xAB, 2], vec![4, 5]]);
    }

    /// spec 070 FR6, spec 003 FR8: bytes with their characters beside them are read, and each has to be the one that is shown.
    #[test]
    fn bytes_with_their_characters_are_read() {
        let own = "Some pairs\n41 20 42 00 43   A B.C\n44 45 46 0A DEF.\n41 42 is no line";
        assert_eq!(printed(&lines(own)).unwrap(), b"A B\0CDEF\n");
        assert!(printed(&lines("41 42 43 44 ABCE")).is_err());
    }

    /// spec 070 FR6, spec 003 FR8: a stream is read from the lines that show all of it, and one of its parts with another byte is refused.
    #[test]
    fn a_stream_is_the_same_everywhere() {
        let whole =
            "0023: 01\n0000: 00 01 02 03 04 05 06 07 08 09 0A 0B 0C 0D 0E 0F\n0010: 10 11\nand so on\n";
        let parts = "0002: 02 03\n".repeat(PLACES + 1);
        assert_eq!(stream(&lines(&format!("{whole}{parts}"))).unwrap(), (0..0x12).collect::<Vec<u8>>());
        assert!(stream(&lines(&format!("{whole}{parts}0002: 02 04"))).is_err());
        assert!(stream(&lines(&format!("{whole}{parts}0011: 11 12"))).is_err());
        assert!(stream(&lines(whole)).is_err());
    }

    /// spec 070 FR6, spec 003 FR8: a number is read with its contexts, each of which has to have the decisions before it.
    #[test]
    fn numbers_are_read_with_their_contexts() {
        let of = |third: &str| {
            lines(&format!(
                "EXAMPLE of KEY\nat KEY0001 it is 0.\nat KEY0010 one\nis 1. at KEY{third} is 0.\nthat is no. 5, by KEY"
            ))
        };
        let own = number(&of("0101"), "KEY", "no. ").unwrap();
        let expected = [("0001", false), ("0010", true), ("0101", false)];
        assert_eq!(own.decisions, expected.map(|(context, own)| (context.to_string(), own)));
        assert_eq!(own.value, 5);
        assert!(number(&of("0100"), "KEY", "no. ").is_err());
        assert!(number(&of("0101"), "KEY", "number ").is_err());
    }
}
