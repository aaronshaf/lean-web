//! Values that stand in sentences (spec 003 FR8): a sentence of the text with holes for them. A section has to have it once and word
//! for word, so a value is never taken from another place, and one that is somewhere else in a later version is not found.

use std::ops::Range;

use anyhow::{Context as _, Result, bail, ensure};

use crate::pages::Paragraph;

/// What a hole takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Hole {
    /// `{n}`: a number, `257`, `65,535` or `0x1f`.
    Number,
    /// `{ns}`: numbers with commas between them.
    Numbers,
    /// `{w}`: something without spaces.
    Word,
}

const HOLES: [(&str, Hole); 3] = [("{n}", Hole::Number), ("{ns}", Hole::Numbers), ("{w}", Hole::Word)];

/// The words of some paragraphs in one line, and where each paragraph ends in it. A word that was divided at the end of a line is
/// whole again: `4-` and `bit` are `4-bit`.
pub fn in_one_line(paragraphs: &[Paragraph]) -> (String, Vec<usize>) {
    let (mut out, mut ends) = (String::new(), Vec::new());
    for paragraph in paragraphs {
        for line in &paragraph.lines {
            for word in line.split_whitespace() {
                out += word;
                out.push(' ');
            }
            let is_divided = out.ends_with("- ") && !out.ends_with("-- ") && !out.ends_with(" - ");
            if is_divided {
                out.pop();
            }
        }
        // No word goes on after a paragraph.
        if !out.ends_with(' ') {
            out.push(' ');
        }
        ends.push(out.len());
    }
    (out, ends)
}

/// A number as RFCs write them. A comma stands before each three digits, or nowhere: `5,6` is no number.
pub fn number(text: &str) -> Result<u64> {
    let digits = text.trim();
    let mut groups = digits.split(',').map(str::len);
    let is_grouped =
        groups.next().is_some_and(|first| (1..=3).contains(&first)) && groups.all(|own| own == 3);
    ensure!(is_grouped || !digits.contains(','), "`{text}` is no number");
    let found = match digits.strip_prefix("0x").or(digits.strip_prefix("0X")) {
        Some(digits) => u64::from_str_radix(digits, 16),
        None => digits.replace(',', "").parse(),
    };
    found.with_context(|| format!("`{text}` is no number"))
}

/// The numbers of a list: `16, 17, 18`.
pub fn numbers(text: &str) -> Result<Vec<u64>> {
    text.split(',').map(number).collect()
}

/// What stands in the holes of a sentence, and where the sentence is in the text.
pub type Said = (Vec<String>, Range<usize>);

/// Where a text says a sentence, which it has to do once and word for word.
pub fn says(text: &str, sentence: &str) -> Result<Said> {
    let (pieces, holes) = pieces(sentence);
    let first = pieces[0];
    ensure!(pieces.iter().any(|piece| !piece.trim().is_empty()), "`{sentence}` has nothing but holes");
    // It begins at a word, not inside of one: `0: ` is not in `10: `.
    let is_of_word = |c: char| c.is_alphanumeric();
    let begins_inside = first.starts_with(is_of_word) || first.is_empty();
    let is_start = |at: usize| match (first.is_empty(), holes.first()) {
        // A number that begins here has nothing before it that is a part of it: `784` is no number of `122,784`, nor `1` of `-1`.
        (true, Some(Hole::Number | Hole::Numbers)) => {
            !text[..at].ends_with(|c| is_of_word(c) || ",.^-".contains(c))
        }
        _ => !begins_inside || !text[..at].ends_with(is_of_word),
    };
    let mut found = text.match_indices(first).filter(|(at, _)| is_start(*at)).filter_map(|(at, _)| {
        let (values, length) = fill(&text[at..], &pieces, &holes)?;
        Some((values, at..at + length))
    });
    let Some(said) = found.next() else { bail!("the text does not say `{sentence}`") };
    ensure!(found.next().is_none(), "the text says `{sentence}` more than once");
    Ok(said)
}

/// What is around the holes of a sentence, and the holes.
fn pieces(sentence: &str) -> (Vec<&str>, Vec<Hole>) {
    let (mut pieces, mut holes, mut rest) = (Vec::new(), Vec::new(), sentence);
    while let Some((at, name, hole)) = HOLES
        .iter()
        .filter_map(|(name, hole)| Some((rest.find(name)?, *name, *hole)))
        .min_by_key(|(at, ..)| *at)
    {
        pieces.push(&rest[..at]);
        holes.push(hole);
        rest = &rest[at + name.len()..];
    }
    pieces.push(rest);
    (pieces, holes)
}

/// What stands in the holes when the text begins with the sentence, and how long that is.
fn fill(text: &str, pieces: &[&str], holes: &[Hole]) -> Option<(Vec<String>, usize)> {
    let mut rest = text.strip_prefix(pieces[0])?;
    let mut values = Vec::new();
    for (hole, piece) in holes.iter().zip(&pieces[1..]) {
        let is_part = |c: char| match hole {
            Hole::Number => c.is_ascii_hexdigit() || c == 'x' || c == 'X' || c == ',',
            Hole::Numbers => c.is_ascii_digit() || c == ',' || c == ' ',
            Hole::Word => c != ' ',
        };
        let most = rest.find(|c| !is_part(c)).unwrap_or(rest.len());
        // The longest one that the sentence goes on after.
        let end = (1..=most).rev().filter(|end| rest.is_char_boundary(*end)).find(|end| {
            let after = &rest[*end..];
            let is_whole = *hole != Hole::Number || number(&rest[..*end]).is_ok();
            let is_list = *hole != Hole::Numbers || numbers(&rest[..*end]).is_ok();
            is_whole
                && is_list
                && after.starts_with(piece)
                && (!piece.is_empty() || after.is_empty() || !is_part_of_number(after))
        })?;
        values.push(rest[..end].trim().to_string());
        rest = &rest[end + piece.len()..];
    }
    Some((values, text.len() - rest.len()))
}

/// Whether a number that ends here would go on: `122` in `122,784`, `2` in `2.5`, `2^16` and `2..4`, `4` in `4-bit`.
fn is_part_of_number(after: &str) -> bool {
    let mut next = after.chars();
    match next.next() {
        Some(',' | '.') => next.next().is_some_and(|c| c.is_ascii_digit() || c == '.'),
        Some(c) => c.is_ascii_alphanumeric() || c == '^' || c == '-',
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn paragraph(text: &str) -> Paragraph {
        Paragraph { lines: text.lines().map(str::to_string).collect() }
    }

    /// spec 003 FR8: values are found in a sentence that is there once, whatever its lines are.
    #[test]
    fn sentences_have_values() {
        let (text, ends) = in_one_line(&[
            paragraph(
                "ID1 = 31 (0x1f, \\037) is of a 4-\n   bit field; the bytes -- all of them --\n   are 122,784.",
            ),
            paragraph("In the order: 16, 17, 18,\n  0, 8.  If HSKIP is 2, more."),
        ]);
        assert_eq!((ends.len(), ends[1], &text[ends[0]..ends[0] + 6]), (2, text.len(), "In the"));
        let says = |sentence: &str| says(&text, sentence).ok().map(|(values, _)| values);
        assert_eq!(
            says("ID1 = {n} ({n}, \\037) is of a {n}-bit"),
            Some(vec!["31".into(), "0x1f".into(), "4".into()])
        );
        assert_eq!(says("order: {ns}. If"), Some(vec!["16, 17, 18, 0, 8".into()]));
        assert_eq!(says("If {w} is"), Some(vec!["HSKIP".into()]));
        assert_eq!(says("bytes -- all of them -- are 122,784"), Some(vec![]));
        assert_eq!(numbers("16, 17, 18, 0, 8").unwrap(), [16, 17, 18, 0, 8]);
        assert_eq!((number("0x1f").unwrap(), number("122,784").unwrap()), (31, 122_784));
        // Not there, there more than once, and with something else in the hole.
        assert!(says("ID2 = {n}").is_none() && says("ID1 = {n}, 3").is_none());
        assert!(says("is").is_none() && says("If {n} is").is_none());
        assert!(number("4-bit").is_err() && numbers("1, , 2").is_err());
        assert!(number("5,6").is_err() && number("1234,567").is_err() && number(",123").is_err());
        assert_eq!(says("are {n}."), Some(vec!["122,784".into()]));
        assert_eq!(says("{n}-bit field"), Some(vec!["4".into()]));
        assert!(says("{n}{w}").is_none());
        // Not a part of a number: the whole one, or none.
        for (whole, sentence, value) in [
            ("are 122,784 bytes", "are {n}", Some("122,784")),
            ("are 122,784 bytes", "{n} bytes", Some("122,784")),
            ("is 5,6 more", "is {n}", None),
            ("is 5,6 more", "{n} more", None),
            ("is 2.5 more", "is {n}", None),
            ("is 2.5 more", "{n} more", None),
            ("is 2^16 more", "is {n}", None),
            ("is 2^16 more", "{n} more", None),
            ("is 4-bit", "is {n}", None),
            ("1..11 bits", "{n} bits", None),
            ("of -1 and", "{n} and", None),
        ] {
            let found = super::says(whole, sentence).ok().map(|(values, _)| values.concat());
            assert_eq!(found.as_deref(), value, "`{sentence}` in `{whole}`");
        }
        assert_eq!(super::says("1..11 bits", "{n}..{n} bits").unwrap().0, ["1", "11"]);
        // Not inside of a word: `D1 = ` is there, but only in `ID1 = `.
        assert!(says("D1 = {n}").is_none() && says("(0x1f").is_some());
        // Where it is: here all of the second paragraph but for its last sentence.
        let (_, place) = super::says(&text, "In the order: {ns}.").unwrap();
        assert_eq!(&text[place], "In the order: 16, 17, 18, 0, 8.");
    }
}
