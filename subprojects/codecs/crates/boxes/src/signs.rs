//! The signs that a piece of a text is made of.

use anyhow::{Result, bail};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sign {
    Name(String),
    Number(u64),
    /// What stands between apostrophes: `iloc`.
    Code(String),
    /// What stands between quotation marks.
    Text(String),
    Mark(&'static str),
    /// What stands behind `//`, or between `/*` and `*/`, without these.
    Comment(String),
}

/// A sign and the line in which it stands, from 1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Placed {
    pub sign: Sign,
    pub line: usize,
}

/// The longest first.
const MARKS: [&str; 39] = [
    "<<=", ">>=", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "++", "--", "+=", "-=", "*=", "/=", "->",
    "{", "}", "(", ")", "[", "]", ";", ",", ":", "?", "=", "<", ">", "+", "-", "*", "/", "%", "&", "|", "!",
    "^",
];

fn is_name_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn is_name(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// A line that goes on with the comment of the line before: words without any sign of the language. The page is narrower than some comments are long.
fn goes_on(line: &str) -> bool {
    let line = line.trim();
    !line.is_empty()
        && line.chars().all(|c| c.is_ascii_alphanumeric() || " ,.'\u{2019}-".contains(c))
        && !line.contains(';')
        && line.chars().next().is_some_and(|c| c.is_ascii_lowercase())
}

/// The signs of a piece.
pub fn signs(source: &str) -> Result<Vec<Placed>> {
    let mut out: Vec<Placed> = Vec::new();
    let lines: Vec<&str> = source.lines().collect();
    let mut chars: Vec<(char, usize)> = Vec::new();
    let mut is_comment = false;
    for (at, line) in lines.iter().enumerate() {
        // What goes on behind a comment is given back to it.
        if is_comment
            && goes_on(line)
            && let Some(Placed { sign: Sign::Comment(text), .. }) = pending(&mut chars, &mut out)?
        {
            text.push(' ');
            text.push_str(line.trim());
            continue;
        }
        is_comment = line.contains("//");
        chars.extend(line.chars().chain(['\n']).map(|c| (c, at + 1)));
    }
    pending(&mut chars, &mut out)?;
    Ok(out)
}

/// Turn the characters so far into signs, and give the last one.
fn pending<'a>(chars: &mut Vec<(char, usize)>, out: &'a mut Vec<Placed>) -> Result<Option<&'a mut Placed>> {
    let own = std::mem::take(chars);
    let mut at = 0;
    let get = |at: usize| own.get(at).map(|(c, _)| *c);
    while let Some(&(c, line)) = own.get(at) {
        if c.is_whitespace() || c == '\u{a0}' {
            at += 1;
            continue;
        }
        let place = |sign| Placed { sign, line };
        if is_name_start(c) {
            let end = (at..own.len()).find(|&i| !is_name(own[i].0)).unwrap_or(own.len());
            out.push(place(Sign::Name(own[at..end].iter().map(|(c, _)| *c).collect())));
            at = end;
        } else if c.is_ascii_digit() {
            let end = (at..own.len()).find(|&i| !own[i].0.is_ascii_alphanumeric()).unwrap_or(own.len());
            let text: String = own[at..end].iter().map(|(c, _)| *c).collect();
            let number = match text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
                Some(digits) => u64::from_str_radix(digits, 16),
                None => match text.strip_prefix("0b") {
                    Some(digits) => u64::from_str_radix(digits, 2),
                    None => text.parse(),
                },
            };
            let Ok(number) = number else { bail!("line {line}: `{text}` is no number") };
            out.push(place(Sign::Number(number)));
            at = end;
        } else if matches!(c, '\'' | '\u{2018}' | '\u{2019}' | '`' | '\u{b4}') {
            let close = |c: char| matches!(c, '\'' | '\u{2018}' | '\u{2019}' | '`' | '\u{b4}');
            let Some(end) = (at + 1..own.len()).find(|&i| close(own[i].0)) else {
                bail!("line {line}: an apostrophe without another one")
            };
            let inside: String = own[at + 1..end].iter().map(|(c, _)| *c).collect();
            // A code that the page breaks: the ends of the lines are none of it, and a space only where it makes four characters.
            let whole = if inside.contains('\n') {
                inside.split_whitespace().collect::<Vec<_>>().join(" ")
            } else {
                inside
            };
            out.push(place(Sign::Code(whole)));
            at = end + 1;
        } else if matches!(c, '"' | '\u{201c}' | '\u{201d}') {
            let close = |c: char| matches!(c, '"' | '\u{201c}' | '\u{201d}');
            let Some(end) = (at + 1..own.len()).find(|&i| close(own[i].0)) else {
                bail!("line {line}: a quotation mark without another one")
            };
            out.push(place(Sign::Text(own[at + 1..end].iter().map(|(c, _)| *c).collect())));
            at = end + 1;
        } else if c == '/' && get(at + 1) == Some('/') {
            let end = (at..own.len()).find(|&i| own[i].0 == '\n').unwrap_or(own.len());
            let text: String = own[at + 2..end].iter().map(|(c, _)| *c).collect();
            out.push(place(Sign::Comment(text.trim().to_string())));
            at = end;
        } else if c == '/' && get(at + 1) == Some('*') {
            let Some(end) = (at + 2..own.len()).find(|&i| own[i].0 == '*' && get(i + 1) == Some('/')) else {
                bail!("line {line}: a comment without its end")
            };
            let text: String = own[at + 2..end].iter().map(|(c, _)| *c).collect();
            out.push(place(Sign::Comment(text.split_whitespace().collect::<Vec<_>>().join(" "))));
            at = end + 2;
        } else if c == '\u{2013}' {
            out.push(place(Sign::Mark("-")));
            at += 1;
        } else if c == '.' {
            out.push(place(Sign::Mark(".")));
            at += 1;
        } else {
            let mark =
                MARKS.iter().find(|mark| mark.chars().enumerate().all(|(i, c)| get(at + i) == Some(c)));
            let Some(mark) = mark else { bail!("line {line}: `{c}` is no sign of the language") };
            out.push(place(Sign::Mark(mark)));
            at += mark.len();
        }
    }
    Ok(out.last_mut())
}
