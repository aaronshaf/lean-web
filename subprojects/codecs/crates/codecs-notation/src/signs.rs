//! A piece of a text that is written in its notation, a syntax table or a block of pseudo-code, cut into signs: names, numbers and
//! marks. A piece keeps how the text writes each sign and what stands between them, so that signs that come from what was read give the
//! piece back, byte for byte.

use anyhow::{Context as _, Result, bail, ensure};

/// A sign, and how the text has it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sign {
    /// `<=`, `MiRow`, `0x7f`. A syntax element that is read here, which the text sets in bold, begins with `@`.
    pub text: String,
    /// The same with the escapes of the source: `<\=`.
    written: String,
    /// What the source has before it, since the last sign: spaces, ends of lines, bars, comments.
    before: String,
    /// The line of the source, from 1.
    pub line: usize,
    /// Whether it stands in the column of descriptors.
    pub aside: bool,
    /// Whether an empty line is before it, or nothing at all.
    pub apart: bool,
    /// Whether nothing at all is between the last sign and this one.
    pub joined: bool,
}

impl Sign {
    /// Another sign in the place of this one.
    pub fn instead(&self, text: &str) -> Sign {
        Sign { text: text.into(), ..self.clone() }
    }
}

/// A piece of a text, all of it.
#[derive(Clone, Debug)]
pub struct Piece {
    pub signs: Vec<Sign>,
    /// What stands behind the last sign.
    after: String,
}

/// How a source writes a piece.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// A table of Markdown: a bar before each line, and one before what stands in the second column. Some marks have a backslash.
    Table,
    /// A block of code.
    Code,
    /// Sentences, with expressions in them. Every character that is no space is a part of a sign, and a link to a section is one sign.
    Words,
}

/// The marks of more than one character, the longest first.
const MARKS: &[&str] = &[
    "<<=", ">>=", "&&", "||", "==", "!=", "<=", ">=", "<<", ">>", "++", "--", "+=", "-=", "*=", "|=", "&=",
    "^=",
];

const SINGLE: &str = "+-*/%<>=!~&|^?:;,()[]{}÷";

/// The heading of the second column.
const HEADING: &str = "**Type**";

/// A character without its backslash, and how many bytes of the source it takes.
#[derive(Clone, Copy)]
struct Unit {
    character: char,
    at: usize,
    length: usize,
    /// A bar without a backslash in a table.
    is_bar: bool,
}

impl Piece {
    /// Cut a piece. `line` is that of its first line in the source.
    pub fn cut(source: &str, form: Form, line: usize) -> Result<Piece> {
        let mut signs: Vec<Sign> = Vec::new();
        let mut end = 0;
        let mut start = 0;
        for (index, own) in source.split_inclusive('\n').enumerate() {
            let number = line + index;
            let units = units(own, form);
            // The rule under the head of a table, and the empty head of one.
            let is_rule =
                form == Form::Table && own.trim_end().chars().all(|c| matches!(c, '|' | '-' | ' ' | ':'));
            let mut at = if is_rule { units.len() } else { 0 };
            let mut bars = 0;
            while at < units.len() {
                let unit = units[at];
                if unit.is_bar {
                    bars += 1;
                    at += 1;
                } else if unit.character.is_whitespace() {
                    at += 1;
                } else if form == Form::Code && is_there(&units, at, "//") {
                    at = units.len();
                } else if form == Form::Code && is_there(&units, at, "/*") {
                    let end = (at + 2..units.len()).find(|&end| is_there(&units, end, "*/"));
                    at = end.with_context(|| format!("line {number}: a comment without an end"))? + 2;
                } else if is_there(&units, at, HEADING) {
                    ensure!(form == Form::Table && bars == 2, "line {number}: a heading in the wrong place");
                    at += HEADING.len();
                } else {
                    let count = if form == Form::Words { word(&units[at..]) } else { length(&units[at..]) };
                    ensure!(
                        count > 0,
                        "line {number}: no sign of the notation begins with `{}`",
                        unit.character
                    );
                    let last = units[at + count - 1];
                    let (from, to) = (start + unit.at, start + last.at + last.length);
                    ensure!(
                        is_layout(&source[end..from], form, end == 0),
                        "line {number}: a sign is passed over"
                    );
                    let text: String = units[at..at + count].iter().map(|unit| unit.character).collect();
                    let text = match form {
                        // A minus in a sentence can have another shape.
                        Form::Words => text.replace(['–', '−'], "-"),
                        _ => text.replace("@@", "@").replace(' ', ""),
                    };
                    signs.push(Sign {
                        text,
                        written: source[from..to].to_string(),
                        before: source[end..from].to_string(),
                        line: number,
                        aside: bars >= 2,
                        apart: end == 0 || has_empty_line(&source[end..from]),
                        joined: end == from && from > 0,
                    });
                    end = to;
                    at += count;
                }
            }
            start += own.len();
        }
        ensure!(is_layout(&source[end..], form, false), "line {line}: a sign at the end is passed over");
        Ok(Piece { signs, after: source[end..].to_string() })
    }

    /// The piece again, with these signs in the places of its own. It is an error when one of them is another one than the text has.
    pub fn with(&self, signs: &[String]) -> Result<String> {
        let mut out = String::new();
        for (at, sign) in self.signs.iter().enumerate() {
            match signs.get(at) {
                Some(own) if *own == sign.text => out.extend([&*sign.before, &sign.written]),
                Some(own) => {
                    bail!("line {}: the text has `{}`, and what was read `{own}`", sign.line, sign.text)
                }
                None => bail!("line {}: what was read ends before `{}`", sign.line, sign.text),
            }
        }
        if let Some(own) = signs.get(self.signs.len()) {
            bail!("what was read goes on with `{own}`, and the text ends");
        }
        out.push_str(&self.after);
        Ok(out)
    }
}

/// Whether what stands between two signs is only how a piece looks: spaces, comments, and in a table its bars, the heading of its second column, and
/// the rule that is its first line. A sign that `cut` passes over is none of these.
fn is_layout(between: &str, form: Form, is_first: bool) -> bool {
    match form {
        Form::Table => {
            let is_rule =
                |line: &str| line.contains("--") && line.chars().all(|c| matches!(c, '|' | '-' | ' ' | ':'));
            let is_bar = |c: char| c == '|' || c.is_whitespace();
            between.lines().enumerate().all(|(at, line)| {
                is_first && at == 0 && is_rule(line.trim_end())
                    || line.replace(HEADING, "").chars().all(is_bar)
            })
        }
        Form::Words => between.trim().is_empty(),
        Form::Code => {
            let mut rest = between.trim_start();
            while !rest.is_empty() {
                let end = if rest.starts_with("//") {
                    rest.find('\n').unwrap_or(rest.len())
                } else if rest.starts_with("/*") {
                    let Some(end) = rest.find("*/") else { return false };
                    end + 2
                } else {
                    return false;
                };
                rest = rest[end..].trim_start();
            }
            true
        }
    }
}

/// Whether a line is empty in what stands between two signs: neither the end of the first one's line nor the beginning of the second one's.
fn has_empty_line(between: &str) -> bool {
    let lines: Vec<&str> = between.split('\n').collect();
    lines.len() > 2 && lines[1..lines.len() - 1].iter().any(|line| line.trim().is_empty())
}

/// The characters of a line, those behind a backslash without it.
fn units(line: &str, form: Form) -> Vec<Unit> {
    let mut units = Vec::new();
    let mut all = line.char_indices().peekable();
    while let Some((at, character)) = all.next() {
        if form != Form::Code
            && character == '\\'
            && let Some((_, next)) = all.next_if(|(_, next)| next.is_ascii_punctuation())
        {
            units.push(Unit { character: next, at, length: 2, is_bar: false });
            continue;
        }
        let is_bar = form == Form::Table && character == '|';
        units.push(Unit { character, at, length: character.len_utf8(), is_bar });
    }
    units
}

fn is_there(units: &[Unit], at: usize, text: &str) -> bool {
    text.chars()
        .enumerate()
        .all(|(i, c)| units.get(at + i).is_some_and(|unit| unit.character == c && !unit.is_bar))
}

/// The same in a sentence: `0..n` has no number with a point, and what is no sign of the notation is one by itself.
fn word(units: &[Unit]) -> usize {
    let is_there = |text: &str| is_there(units, 0, text);
    let link = units.iter().position(|unit| unit.character == ']');
    if let Some(end) = link.filter(|_| is_there("[section ") || is_there("[Section ")) {
        return end + 1;
    }
    let digits = units.iter().take_while(|unit| unit.character.is_ascii_digit()).count();
    if digits > 0 && units.get(digits).is_some_and(|unit| unit.character == '.') {
        return digits;
    }
    if is_there("..") || is_there("**") {
        return 2;
    }
    if units[0].character == '[' && units.get(1).is_some_and(|unit| unit.character == ']') {
        return 2;
    }
    length(units).max(1)
}

/// How many characters the sign has that begins here; none when none does.
fn length(units: &[Unit]) -> usize {
    let count = |from: usize, is_in: &dyn Fn(char) -> bool| {
        from + units
            .get(from..)
            .into_iter()
            .flatten()
            .take_while(|unit| !unit.is_bar && is_in(unit.character))
            .count()
    };
    let is_digit = |c: char| c.is_ascii_digit();
    let is_letter = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let first = units[0].character;
    if first.is_ascii_alphabetic() || first == '_' {
        return count(0, &is_letter);
    }
    if is_digit(first) {
        // `0x7f`, `0b1101_0010`, `12`; `0.5` and `90 000`, which only the model of decoders has.
        let mut end = count(0, &is_letter);
        let is = |at: usize, own: char| units.get(at).is_some_and(|unit| unit.character == own);
        if is(end, '.') && count(end + 1, &is_digit) > end + 1 {
            return count(end + 1, &is_digit);
        }
        while is(end, ' ') && count(end + 1, &is_digit) == end + 4 && count(end + 1, &is_letter) == end + 4 {
            end += 4;
        }
        return end;
    }
    if is_there(units, 0, "@@") && units.get(2).is_some_and(|unit| is_letter(unit.character)) {
        return count(2, &is_letter);
    }
    if let Some(mark) = MARKS.iter().find(|mark| is_there(units, 0, mark)) {
        return mark.len();
    }
    usize::from(SINGLE.contains(first))
}

#[cfg(test)]
mod tests {
    use super::*;

    const TABLE: &str = "| ------ | ---- |\n| aa( n ) {      | **Type**\n|     if ( n >\\= 2 \\|\\| !b ) {  |\n|         @@cc_d[ 0 ] | f(n-1)\n\
        |         n\\-\\-   |\n| }\n";

    fn texts(piece: &Piece) -> Vec<String> {
        piece.signs.iter().map(|sign| sign.text.clone()).collect()
    }

    /// spec 068 FR21: a table is cut into signs, and these give the source back, byte for byte.
    #[test]
    fn signs_give_the_piece_back() {
        let piece = Piece::cut(TABLE, Form::Table, 7).unwrap();
        let own = texts(&piece);
        assert_eq!(own.join(" "), "aa ( n ) { if ( n >= 2 || ! b ) { @cc_d [ 0 ] f ( n - 1 ) n -- }");
        assert_eq!(piece.with(&own).unwrap(), TABLE);
        let at = |text: &str| piece.signs.iter().find(|sign| sign.text == text).unwrap();
        assert_eq!((at("aa").line, at("@cc_d").line, at("--").line), (8, 10, 11));
        assert!(at("f").aside && !at("@cc_d").aside && !at("[").aside);
        assert!(at("aa").apart && !at("if").apart);
        // Another sign, one too many and one too few.
        let mut other = own.clone();
        other[8] = ">".into();
        assert_eq!(
            piece.with(&other).unwrap_err().to_string(),
            "line 9: the text has `>=`, and what was read `>`"
        );
        assert!(piece.with(&own[1..]).is_err() && piece.with(&own[..5]).is_err());
        other.clone_from(&own);
        other.push("}".into());
        assert_eq!(
            piece.with(&other).unwrap_err().to_string(),
            "what was read goes on with `}`, and the text ends"
        );
    }

    /// spec 068 FR21: code has no bars, and its comments stay.
    #[test]
    fn code_keeps_its_comments() {
        let source = "a = b | 0x7f   // a|b\nc[ 1 ]++ /* d */ e\n";
        let piece = Piece::cut(source, Form::Code, 1).unwrap();
        let own = texts(&piece);
        assert_eq!(own, ["a", "=", "b", "|", "0x7f", "c", "[", "1", "]", "++", "e"]);
        assert_eq!(piece.with(&own).unwrap(), source);
        let apart = Piece::cut("a\n  b // c\n\n  d", Form::Code, 1).unwrap();
        assert_eq!(apart.signs.iter().map(|sign| sign.apart).collect::<Vec<_>>(), [true, false, true]);
        assert!(
            Piece::cut("a = `b`", Form::Code, 1).is_err() && Piece::cut("a /* b\n", Form::Code, 1).is_err()
        );
    }

    /// spec 068 FR21: only spaces, comments and how a table looks stand between signs, so that a sign that is passed over stops the reader.
    #[test]
    fn only_layout_is_between_signs() {
        for (between, form, is_first) in [
            ("| ---- |:--:|\n|  | **Type**\n", Form::Table, true),
            ("  | \n|  | **Type**\n", Form::Table, false),
            (" // a ~ b\n\n /* ~\n */ ", Form::Code, false),
            ("", Form::Table, false),
        ] {
            assert!(is_layout(between, form, is_first), "{between}");
        }
        for (between, form, is_first) in [
            (" ~ ", Form::Table, true),
            ("| -", Form::Table, true),
            ("|\n| ~ |\n", Form::Table, true),
            // The rule is the first line, and anywhere else these are signs.
            (" -- |\n", Form::Table, false),
            ("|\n| -- | \n", Form::Table, true),
            ("// a\n ~", Form::Code, false),
        ] {
            assert!(!is_layout(between, form, is_first), "{between}");
        }
    }

    /// spec 068 FR21: numbers with a point, and with their digits in groups.
    #[test]
    fn numbers_are_one_sign() {
        let source = "1.5 ÷ 90 000, 1 000 000 - 12 3456 7 a00";
        let piece = Piece::cut(source, Form::Code, 1).unwrap();
        let own = texts(&piece);
        assert_eq!(own, ["1.5", "÷", "90000", ",", "1000000", "-", "12", "3456", "7", "a00"]);
        assert_eq!(piece.with(&own).unwrap(), source);
    }
}
