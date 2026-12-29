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

/// Where a word of some paragraphs is: in the one line of all of them, and in its own: the number of its paragraph, that of its line,
/// and the byte with which it begins there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    pub at: usize,
    pub paragraph: usize,
    pub line: usize,
    pub column: usize,
}

/// The words of some paragraphs in one line, and where each paragraph ends in it. A word that was divided at the end of a line is
/// whole again: `4-` and `bit` are `4-bit`.
pub fn in_one_line(paragraphs: &[Paragraph]) -> (String, Vec<usize>) {
    let (out, ends, _) = with_places(paragraphs);
    (out, ends)
}

/// The same, and where each word is.
pub fn with_places(paragraphs: &[Paragraph]) -> (String, Vec<usize>, Vec<Place>) {
    let (mut out, mut ends, mut places) = (String::new(), Vec::new(), Vec::new());
    for (i, paragraph) in paragraphs.iter().enumerate() {
        for (n, line) in paragraph.lines.iter().enumerate() {
            let mut from = 0;
            for word in line.split_whitespace() {
                let column = from + line[from..].find(word).unwrap_or(0);
                places.push(Place { at: out.len(), paragraph: i, line: n, column });
                from = column + word.len();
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
    (out, ends, places)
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

/// A sentence that a text says.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Said {
    /// What stands in its holes, and where.
    pub values: Vec<String>,
    pub holes: Vec<Range<usize>>,
    /// Where all of it is.
    pub place: Range<usize>,
}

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
        let holes: Vec<Range<usize>> = values.iter().map(|own| at + own.start..at + own.end).collect();
        let values = holes.iter().map(|own| text[own.clone()].trim().to_string()).collect();
        Some(Said { values, holes, place: at..at + length })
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

/// Where what stands in the holes is when the text begins with the sentence, and how long that is.
fn fill(text: &str, pieces: &[&str], holes: &[Hole]) -> Option<(Vec<Range<usize>>, usize)> {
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
        let at = text.len() - rest.len();
        values.push(at..at + end);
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
        let says = |sentence: &str| says(&text, sentence).ok().map(|said| said.values);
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
            let found = super::says(whole, sentence).ok().map(|said| said.values.concat());
            assert_eq!(found.as_deref(), value, "`{sentence}` in `{whole}`");
        }
        assert_eq!(super::says("1..11 bits", "{n}..{n} bits").unwrap().values, ["1", "11"]);
        // Not inside of a word: `D1 = ` is there, but only in `ID1 = `.
        assert!(says("D1 = {n}").is_none() && says("(0x1f").is_some());
        // Where it is: here all of the second paragraph but for its last sentence.
        let said = super::says(&text, "In the order: {ns}.").unwrap();
        assert_eq!(
            (&text[said.place], &text[said.holes[0].clone()]),
            ("In the order: 16, 17, 18, 0, 8.", "16, 17, 18, 0, 8")
        );
    }

    /// spec 003 FR8: every word of the one line is where it says in the lines of its paragraph.
    #[test]
    fn words_have_places() {
        let all = [paragraph("a  4-\n   bit bit"), paragraph("  field")];
        let (text, _, places) = with_places(&all);
        assert_eq!(text, "a 4-bit bit field ");
        assert_eq!(places.len(), 5);
        for word in &places {
            let line = &all[word.paragraph].lines[word.line];
            let own = line[word.column..].split(' ').next().unwrap();
            assert!(text[word.at..].starts_with(own), "{own}");
        }
        assert_eq!(places[3], Place { at: 8, paragraph: 0, line: 1, column: 7 });
    }
}
