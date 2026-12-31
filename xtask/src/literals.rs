//! What a Lean module says: the strings, the numbers and the lists in its code, and the same in any other text, however it
//! writes them. `cargo xtask test-knowledge` compares the two.

use std::collections::BTreeSet;
use std::ops::Range;

use units::lean as parts;

use crate::lean;

/// How many bytes in a row, or digits of a number, say something. Fewer are everywhere.
pub const LEAST: usize = 8;

/// So many numbers in a row are a list when one of them is no byte.
pub const LEAST_NUMBERS: usize = 4;

/// Something that a module says, as it stands there.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Literal {
    Text(String),
    /// A whole number, in lowercase and without separators.
    Number(String),
    /// One with a fraction or an exponent, the same.
    Decimal(String),
    /// A list of numbers below 256.
    Bytes(Vec<u8>),
    /// A list with greater ones.
    Numbers(Vec<u64>),
    /// The numbers below 256 of a whole module, whatever is between them, each with its line.
    Row(Vec<(u8, usize)>),
}

impl std::fmt::Display for Literal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Literal::Text(text) => write!(f, "{text:?}"),
            Literal::Number(number) | Literal::Decimal(number) => write!(f, "{number}"),
            Literal::Bytes(bytes) => write!(f, "the bytes {}", hex(bytes)),
            Literal::Numbers(numbers) => write!(f, "the list {numbers:?}"),
            Literal::Row(_) => write!(f, "the numbers of this module, one after the other"),
        }
    }
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// Every string, number and list in the code of a module, with its line. What only shows or checks something, as `#guard`
/// does, is no part of what a library does.
pub fn literals(source: &str) -> Vec<(usize, Literal)> {
    let split = lean::split(source);
    let is_guarded = |declaration: &lean::Declaration| {
        matches!(declaration.kind, lean::Kind::Definition { run_by: Some(lean::Runs::Guard) })
    };
    let checks = lean::declarations(source).into_iter().filter(is_guarded).map(|check| check.start).collect();
    let (code, left_out) = without_examples(&split.code, &checks);
    of_code(&code, &split.literals, &left_out)
}

/// The same of a program in Rust, without its tests.
pub fn literals_of_rust(source: &str) -> Vec<(usize, Literal)> {
    let split = split_rust(source);
    let left_out = tests_of_rust(&split.code);
    of_code(&blank(&split.code, &left_out), &split.literals, &left_out)
}

/// The same of a file of data, all of which it says: the strings are what is between its double quotes.
pub fn literals_of_data(text: &str) -> Vec<(usize, Literal)> {
    let split = split_quotes(text);
    of_code(&split.code, &split.literals, &[])
}

/// What code says in which the comments and the insides of literals are blank, and these literals beside it, but for those in the places
/// that are left out.
fn of_code(code: &str, written: &[parts::Literal], left_out: &[Range<usize>]) -> Vec<(usize, Literal)> {
    let ends: Vec<usize> = code.match_indices('\n').map(|(at, _)| at).collect();
    let line_at = |at: usize| 1 + ends.partition_point(|end| *end < at);
    let mut found = Vec::new();
    // Characters one after another are a string too.
    let mut chars: Option<(usize, usize, String)> = None;
    let is_there = |place: &Range<usize>| !left_out.iter().any(|out| out.contains(&place.start));
    for literal in written.iter().filter(|literal| is_there(&literal.place)) {
        let text = if literal.is_raw { literal.text.clone() } else { unescaped(&literal.text) };
        if !literal.is_char {
            // A string of `\x28\x85\xab` has a character for each byte.
            let bytes: Option<Vec<u8>> = text.chars().map(|c| u8::try_from(c).ok()).collect();
            let is_binary = |bytes: &Vec<u8>| {
                // More than a letter with an accent here and there.
                4 * bytes.iter().filter(|byte| !(b' '..=b'~').contains(byte)).count() >= bytes.len()
            };
            if let Some(bytes) = bytes.filter(is_binary) {
                found.push((literal.line, Literal::Bytes(bytes)));
            }
            found.push((literal.line, Literal::Text(text)));
            continue;
        }
        match &mut chars {
            Some((_, end, all)) if code.as_bytes()[*end..literal.place.start].iter().all(is_separator) => {
                all.push_str(&text);
                *end = literal.place.end;
            }
            _ => {
                found.extend(chars.take().map(|(line, _, all)| (line, Literal::Text(all))));
                chars = Some((literal.line, literal.place.end, text));
            }
        }
    }
    found.extend(chars.map(|(line, _, all)| (line, Literal::Text(all))));
    let mut lists = Lists { base: Base::Decimal, ..Lists::default() };
    let mut all = Vec::new();
    let mut decimals = Vec::new();
    self::decimals(code.as_bytes(), |place, _| decimals.push(place));
    let is_in_a_decimal = |at: usize| {
        let next = decimals.partition_point(|place: &Range<usize>| place.end <= at);
        decimals.get(next).is_some_and(|place| place.contains(&at))
    };
    for place in &decimals {
        let written = code[place.clone()].replace('_', "").to_lowercase();
        found.push((line_at(place.start), Literal::Decimal(written)));
    }
    words(code.as_bytes(), |at, word| {
        if is_in_a_decimal(at) {
            return;
        }
        if let Some(number) = number(word, Base::Decimal).filter(Number::says_something) {
            let written = String::from_utf8_lossy(&number.written).into_owned();
            found.push((line_at(at), Literal::Number(written)));
        }
        lists.next(code.as_bytes(), at, word, &mut |at, list| all.push((at, list)));
    });
    lists.end(&mut |at, list| all.push((at, list)));
    found.extend(all.into_iter().map(|(at, list)| (line_at(at), list)));
    for row in rows(code.as_bytes()) {
        let row: Vec<(u8, usize)> = row.into_iter().map(|(at, value)| (value, line_at(at))).collect();
        found.extend(row.first().map(|(_, line)| *line).map(|line| (line, Literal::Row(row))));
    }
    found
}

/// The numbers below 256 of a text in their order, whatever is between them, each with where it is: all of them, every second
/// and every third, from each beginning. In `| 0 => 0xf8 | 1 => 0x8a` and in `(0, 0x5f), (1, 0x1b)` the answers of a table are
/// every second one, whatever they are.
pub fn rows(text: &[u8]) -> Vec<Vec<(usize, u8)>> {
    let mut all = Vec::new();
    words(text, |at, word| {
        let value = (word.len() <= 6).then(|| number(word, Base::Decimal)).flatten().and_then(|n| n.value());
        all.extend(value.and_then(|value| u8::try_from(value).ok()).map(|value| (at, value)));
    });
    let every = |step: usize, start: usize| all.iter().skip(start).step_by(step).copied().collect();
    (1..=3)
        .flat_map(|step| (0..step).map(move |start| (step, start)))
        .map(|(step, start)| every(step, start))
        .collect()
}

/// The code without the commands that only show or check something, and where those are: those of Lean, and the definitions
/// that a `#guard` runs by their names, which are true or false and start at `checks`. Such a command ends at the next line
/// that starts at the margin, or where something is declared.
fn without_examples(code: &str, checks: &BTreeSet<usize>) -> (String, Vec<Range<usize>>) {
    const DECLARES: [&str; 21] = [
        "abbrev",
        "class",
        "def",
        "elab",
        "elab_rules",
        "inductive",
        "infix",
        "infixl",
        "infixr",
        "initialize",
        "instance",
        "lemma",
        "macro",
        "macro_rules",
        "namespace",
        "notation",
        "opaque",
        "postfix",
        "structure",
        "syntax",
        "theorem",
    ];
    let shows = |word: &str| {
        word == "example"
            || ["#guard", "#eval", "#check", "#print", "#reduce"].iter().any(|c| word.starts_with(c))
    };
    let mut left_out = Vec::new();
    let mut start = None;
    let mut at = 0;
    for line in code.split_inclusive('\n') {
        let is_at_the_margin = line.chars().next().is_some_and(|c| !c.is_whitespace());
        let mut from = at;
        for word in line.split(char::is_whitespace) {
            if from == at && is_at_the_margin || DECLARES.contains(&word) {
                left_out.extend(start.take().map(|start| start..from));
            }
            if start.is_none() && (shows(word) || checks.contains(&from)) {
                start = Some(from);
            }
            // Every whitespace of the code but a newline is one byte.
            from += word.len() + 1;
        }
        at += line.len();
    }
    left_out.extend(start.map(|start| start..code.len()));
    (blank(code, &left_out), left_out)
}

/// The code with nothing in these places but its lines.
fn blank(code: &str, places: &[Range<usize>]) -> String {
    let mut out = code.as_bytes().to_vec();
    for place in places {
        out[place.clone()].iter_mut().filter(|byte| **byte != b'\n').for_each(|byte| *byte = b' ');
    }
    String::from_utf8(out).expect("a place ends between two characters")
}

/// A Rust program split into code, comments and literals, as a module of Lean is. Its numbers have no types in the code: `0xd1u8` is `0xd1`.
pub fn split_rust(program: &str) -> parts::Split {
    let text = program.as_bytes();
    let from = |at: usize, end: &[u8]| {
        text[at.min(text.len())..]
            .windows(end.len())
            .position(|here| here == end)
            .map_or(text.len(), |n| at + n)
    };
    let is_word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_' || byte >= 0x80;
    let mut code = text.to_vec();
    let mut split = parts::Split { code: String::new(), comments: Vec::new(), literals: Vec::new() };
    let mut at = 0;
    let mut line = 1;
    while at < text.len() {
        let rest = &text[at..];
        let begins = at == 0 || !is_word(text[at - 1]);
        // Where a comment ends, or a literal with what is in it.
        let mut comment = None;
        let mut literal: Option<(Range<usize>, usize, bool)> = None;
        let prefix = [&b"b"[..], b"c"].iter().find(|p| begins && rest.starts_with(p)).map_or(0, |p| p.len());
        if rest.starts_with(b"//") {
            comment = Some(from(at, b"\n"));
        } else if rest.starts_with(b"/*") {
            // One can be in another.
            let (mut end, mut open) = (at + 2, 1);
            while end < text.len() && open > 0 {
                match &text[end..] {
                    more if more.starts_with(b"/*") => (end, open) = (end + 2, open + 1),
                    more if more.starts_with(b"*/") => (end, open) = (end + 2, open - 1),
                    _ => end += 1,
                }
            }
            comment = Some(end.min(text.len()));
        } else if let Some(marks) = raw_string(&rest[prefix..]).filter(|_| begins) {
            let end = [b"\"".as_slice(), &b"#".repeat(marks)].concat();
            let start = at + prefix + 2 + marks;
            let close = from(start, &end);
            literal = Some((start..close, (close + end.len()).min(text.len()), true));
        } else if rest[prefix..].starts_with(b"\"") {
            let mut end = at + prefix + 1;
            while end < text.len() && text[end] != b'"' {
                end += if text[end] == b'\\' { 2 } else { 1 };
            }
            let end = end.min(text.len());
            literal = Some((at + prefix + 1..end, (end + 1).min(text.len()), false));
        } else if let Some(end) = character(program, at + prefix) {
            literal = Some((at + prefix + 1..end - 1, end, false));
        } else if begins && text[at].is_ascii_digit() {
            let end = (at..text.len()).find(|end| !is_word(text[*end])).unwrap_or(text.len());
            let types = type_of_a_number(&program[at..end]);
            code[end - types..end].fill(b' ');
            at = end;
            continue;
        }
        let end = match (&comment, &literal) {
            (Some(end), _) => *end,
            (_, Some((_, end, _))) => *end,
            _ => {
                line += usize::from(text[at] == b'\n');
                at += 1;
                continue;
            }
        };
        let hidden = literal.as_ref().map_or(at..end, |(inside, ..)| inside.clone());
        code[hidden].iter_mut().filter(|byte| **byte != b'\n').for_each(|byte| *byte = b' ');
        match literal {
            Some((inside, end, is_raw)) => split.literals.push(parts::Literal {
                text: program[inside].to_string(),
                is_char: text[at + prefix] == b'\'',
                is_raw,
                line,
                place: at..end,
            }),
            None => {
                split.comments.push(parts::Comment { text: program[at..end].to_string(), line, end });
            }
        }
        line += text[at..end].iter().filter(|byte| **byte == b'\n').count();
        at = end;
    }
    split.code = String::from_utf8(code).expect("a literal ends between two characters");
    split
}

/// Where a character of Rust ends that starts here, `'"'`, `'\''` or `'\u{1F600}'`: `'a` can also be a lifetime.
fn character(program: &str, at: usize) -> Option<usize> {
    let mut chars = program.get(at..)?.strip_prefix('\'')?.chars();
    let first = chars.next()?;
    let mut end = at + 1 + first.len_utf8();
    if first == '\\' {
        // What the backslash is before can be a quotation mark.
        end += chars.next()?.len_utf8();
        end += program[end..].find('\'')?;
    }
    program[end..].starts_with('\'').then_some(end + 1)
}

/// How much of a number of Rust is its type: `0xd1u8`, `1_000_u64`, `1f64`. In a hexadecimal one `f` is a digit.
fn type_of_a_number(number: &str) -> usize {
    const WHOLE: [&str; 12] =
        ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];
    let of_fractions: &[&str] = if number.starts_with("0x") { &[] } else { &["f32", "f64"] };
    let all = WHOLE.iter().chain(of_fractions);
    all.filter(|name| number.ends_with(**name)).map(|name| name.len()).max().unwrap_or(0)
}

/// Where the tests of a program are: each item with `#[cfg(test)]`, up to the end of its braces, or up to `;`.
fn tests_of_rust(code: &str) -> Vec<Range<usize>> {
    const MARK: &str = "#[cfg(test)]";
    let mut found: Vec<Range<usize>> = Vec::new();
    for (start, _) in code.match_indices(MARK) {
        if found.last().is_some_and(|last| last.contains(&start)) {
            continue;
        }
        let mut open = 0;
        let mut end = code.len();
        for (at, byte) in code.bytes().enumerate().skip(start + MARK.len()) {
            match byte {
                b'{' | b'(' | b'[' => open += 1,
                b'}' | b')' | b']' => open -= 1,
                _ => {}
            }
            if open <= 0 && (byte == b';' || byte == b'}') {
                end = at + 1;
                break;
            }
        }
        found.push(start..end);
    }
    found
}

/// The files that a program in Rust has in it once it is built, by the names that it gives them, each with its line: `include_str!("a.txt")`,
/// `#[path = "a.rs"]`. There is no name where that is put together by something else. What only its tests have in them is not here.
pub fn files_of_rust(program: &str) -> Vec<(usize, Option<String>)> {
    let split = split_rust(program);
    let code = blank(&split.code, &tests_of_rust(&split.code));
    let includes = ["include!", "include_str!", "include_bytes!"].into_iter();
    let includes = includes.flat_map(|word| code.match_indices(word).map(|(at, word)| at + word.len()));
    let of_an_attribute = |(start, _): (usize, &str)| {
        let attribute = code[start..].split(']').next().unwrap_or_default();
        let sets = |(at, word): (usize, &str)| {
            let after = at + word.len();
            attribute[after..].trim_start().starts_with('=').then_some(start + after)
        };
        attribute.match_indices("path").filter_map(sets).collect::<Vec<_>>()
    };
    let mut places: Vec<usize> = includes.chain(code.match_indices("#[").flat_map(of_an_attribute)).collect();
    places.sort_unstable();
    let named = |from: usize| {
        let at = code.len() - code[from..].trim_start_matches([' ', '\n', '(', '[', '{', '=']).len();
        let name = split.literals.iter().find(|literal| literal.place.start == at && !literal.is_char);
        let line = 1 + code[..from].matches('\n').count();
        (line, name.map(|name| if name.is_raw { name.text.clone() } else { unescaped(&name.text) }))
    };
    places.into_iter().map(named).collect()
}

/// The code of a program in Rust, without its tests, its comments and what is in its strings.
pub fn code_of_rust(program: &str) -> String {
    let code = split_rust(program).code;
    blank(&code, &tests_of_rust(&code))
}

/// A text of which nobody knows the language, with what is between double quotes in one line as its literals.
fn split_quotes(text: &str) -> parts::Split {
    let mut split = parts::Split { code: String::new(), comments: Vec::new(), literals: Vec::new() };
    let mut start = 0;
    let mut code = text.as_bytes().to_vec();
    for (i, line) in text.split_inclusive('\n').enumerate() {
        let quotes: Vec<usize> = line.match_indices('"').map(|(at, _)| start + at).collect();
        for two in quotes.as_chunks::<2>().0 {
            code[two[0] + 1..two[1]].fill(b' ');
            split.literals.push(parts::Literal {
                text: text[two[0] + 1..two[1]].to_string(),
                is_char: false,
                is_raw: true,
                line: i + 1,
                place: two[0]..two[1] + 1,
            });
        }
        start += line.len();
    }
    split.code = String::from_utf8(code).expect("a quotation mark is one byte");
    split
}

/// The strings of a Rust program, with what their escapes stand for: what its comments quote is none.
pub fn strings_of_rust(program: &str) -> BTreeSet<String> {
    let strings = split_rust(program).literals.into_iter().filter(|literal| !literal.is_char);
    strings.map(|literal| if literal.is_raw { literal.text } else { unescaped(&literal.text) }).collect()
}

/// How many `#` a raw string that starts here has: `r"…"`, `r#"…"#`.
fn raw_string(text: &[u8]) -> Option<usize> {
    let marks = text.strip_prefix(b"r")?.iter().take_while(|byte| **byte == b'#').count();
    (text.get(1 + marks) == Some(&b'"')).then_some(marks)
}

/// What a string of Lean stands for.
fn unescaped(text: &str) -> String {
    String::from_utf8_lossy(&without_escapes(text.as_bytes(), false)).into_owned()
}

/// A text with what its escapes stand for, as Lean, JavaScript, C and JSON write them. `\x` is a character in the first two,
/// and a byte in C.
pub fn without_escapes(text: &[u8], is_x_a_byte: bool) -> Vec<u8> {
    let mut out = Vec::with_capacity(text.len());
    let mut at = 0;
    let digits = |from: usize, count: usize| -> Option<u32> {
        let digits = text.get(from..from + count).filter(|digits| !digits.is_empty())?;
        digits.iter().try_fold(0, |value, digit| Some(value * 16 + char::from(*digit).to_digit(16)?))
    };
    let character = |out: &mut Vec<u8>, code: u32| {
        // Half of a surrogate pair has no place in UTF-8.
        let c = char::from_u32(code).unwrap_or(char::REPLACEMENT_CHARACTER);
        out.extend(c.encode_utf8(&mut [0; 4]).bytes());
    };
    while at < text.len() {
        let next = text[at..].iter().position(|byte| *byte == b'\\').map_or(text.len(), |n| at + n);
        out.extend(&text[at..next]);
        let Some(kind) = text.get(next + 1) else {
            out.extend(&text[next..]);
            break;
        };
        at = next + 2;
        match kind {
            b'n' => out.push(b'\n'),
            b't' => out.push(b'\t'),
            b'r' => out.push(b'\r'),
            b'0' => out.push(0),
            b'x' if digits(at, 2).is_some() => {
                let code = digits(at, 2).unwrap_or_default();
                if is_x_a_byte {
                    out.push(code as u8)
                } else {
                    character(&mut out, code)
                }
                at += 2;
            }
            b'u' if text.get(at) == Some(&b'{') => {
                let end = text[at..].iter().position(|byte| *byte == b'}').map_or(text.len(), |n| at + n);
                character(&mut out, digits(at + 1, end.saturating_sub(at + 1).min(6)).unwrap_or(u32::MAX));
                at = (end + 1).min(text.len());
            }
            b'u' if digits(at, 4).is_some() => {
                let first = digits(at, 4).unwrap_or_default();
                at += 4;
                let second = text[at..].starts_with(b"\\u").then(|| digits(at + 2, 4)).flatten();
                match second.filter(|second| first >> 10 == 0x36 && second >> 10 == 0x37) {
                    Some(second) => {
                        character(&mut out, 0x10000 + ((first & 0x3ff) << 10 | second & 0x3ff));
                        at += 6;
                    }
                    None => character(&mut out, first),
                }
            }
            // A line that goes on below: Lean leaves out how far it is indented.
            b'\n' => at += text[at..].iter().take_while(|byte| byte.is_ascii_whitespace()).count(),
            other => out.push(*other),
        }
    }
    out
}

/// A text without the tags of HTML, if it has any: `<code><a href="#x">x</a></code>` is `x`. A `<` that begins no tag stays.
pub fn without_tags(text: &[u8]) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(text.len());
    let mut at = 0;
    let mut any = false;
    while at < text.len() {
        let starts_a_tag = text[at] == b'<'
            && text.get(at + 1).is_some_and(|next| next.is_ascii_alphabetic() || *next == b'/');
        let end = starts_a_tag.then(|| text[at..].iter().position(|byte| *byte == b'>')).flatten();
        match end {
            Some(length) => {
                at += length + 1;
                any = true;
            }
            None => {
                out.push(text[at]);
                at += 1;
            }
        }
    }
    any.then_some(out)
}

/// A text with the characters that HTML and XML write as references, if it has any: `a &lt; b`.
pub fn without_references(text: &[u8]) -> Option<Vec<u8>> {
    const REFERENCES: [(&[u8], &[u8]); 6] = [
        (b"&lt;", b"<"),
        (b"&gt;", b">"),
        (b"&amp;", b"&"),
        (b"&quot;", b"\""),
        (b"&apos;", b"'"),
        (b"&nbsp;", b"\xc2\xa0"),
    ];
    let mut out = Vec::new();
    let mut last = 0;
    for (at, _) in text.iter().enumerate().filter(|(_, byte)| **byte == b'&') {
        if let Some((name, stands_for)) = REFERENCES.iter().find(|(name, _)| text[at..].starts_with(name)) {
            out.extend(&text[last..at]);
            out.extend(*stands_for);
            last = at + name.len();
        }
    }
    out.extend(&text[last..]);
    (last > 0).then_some(out)
}

/// The words of a text, each with where it starts: letters, digits and `_`.
pub fn words<'a>(text: &'a [u8], mut each: impl FnMut(usize, &'a [u8])) {
    let is_word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_' || byte >= 0x80;
    let mut at = 0;
    while at < text.len() {
        if !is_word(text[at]) {
            at += 1;
            continue;
        }
        let start = at;
        while at < text.len() && is_word(text[at]) {
            at += 1;
        }
        each(start, &text[start..at]);
    }
}

/// The decimal numbers of a text that have a fraction or an exponent and as many significant digits as it takes, each with
/// the bits of the binary64 that is nearest: `0.30000000000000004`, `1.7976931348623157e+308`, `.30000000000000004`.
pub fn decimals(text: &[u8], mut each: impl FnMut(Range<usize>, u64)) {
    let is_digit = |at: usize| text.get(at).is_some_and(|byte| byte.is_ascii_digit() || *byte == b'_');
    let is_word =
        |at: usize| text.get(at).is_some_and(|byte| byte.is_ascii_alphanumeric() || b"_.".contains(byte));
    let after_digits = |at: usize| (at..).find(|at| !is_digit(*at)).unwrap_or(at);
    let mut at = 0;
    while at < text.len() {
        let is_start = text[at].is_ascii_digit() || text[at] == b'.' && is_digit(at + 1);
        if !is_start || at > 0 && is_word(at - 1) {
            at += 1;
            continue;
        }
        let start = at;
        let whole = after_digits(start);
        let mantissa = if text.get(whole) == Some(&b'.') { after_digits(whole + 1) } else { whole };
        let sign = usize::from(matches!(text.get(mantissa + 1), Some(b'+' | b'-')));
        let has_exponent = matches!(text.get(mantissa), Some(b'e' | b'E')) && is_digit(mantissa + 1 + sign);
        let end = if has_exponent { after_digits(mantissa + 1 + sign) } else { mantissa };
        at = end.max(start + 1);
        // A full stop can follow, and in `1.2.3` another part.
        if end == whole || is_word(end) && !(text[end] == b'.' && !is_word(end + 1)) {
            continue;
        }
        let digits: Vec<u8> = text[start..mantissa].iter().copied().filter(u8::is_ascii_digit).collect();
        let written: String =
            text[start..end].iter().filter(|byte| **byte != b'_').map(|byte| char::from(*byte)).collect();
        if let Ok(value) = written.parse::<f64>()
            && significant(&digits) >= LEAST
            && value.is_normal()
        {
            each(start..end, value.to_bits());
        }
    }
}

/// How many digits are between the zeros at the start and at the end.
fn significant(digits: &[u8]) -> usize {
    let first = digits.iter().position(|digit| *digit != b'0').unwrap_or(digits.len());
    let last = digits.iter().rposition(|digit| *digit != b'0').map_or(first, |last| last + 1);
    last - first
}

/// Whether these are the bits of a binary64 that takes that many digits to write down.
pub fn is_binary64(bits: u64) -> bool {
    let value = f64::from_bits(bits);
    let written = format!("{value:e}");
    let mantissa = written.split('e').next().unwrap_or_default();
    let digits: Vec<u8> = mantissa.bytes().filter(u8::is_ascii_digit).collect();
    value.is_normal() && significant(&digits) >= LEAST
}

/// How a number is read that does not say its base.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Base {
    /// As decimal: it is in a program.
    Decimal,
    /// As hexadecimal when it has a letter: it may be in a list of test vectors.
    Either,
}

/// A number, by its digits.
pub struct Number {
    /// In lowercase, without separators.
    written: Vec<u8>,
    pub is_hexadecimal: bool,
    /// Without zeros at the start.
    pub digits: Vec<u8>,
}

pub fn number(word: &[u8], base: Base) -> Option<Number> {
    let first = *word.first()?;
    if !first.is_ascii_hexdigit() || base == Base::Decimal && !first.is_ascii_digit() {
        return None;
    }
    let mut written: Vec<u8> =
        word.iter().filter(|byte| **byte != b'_').map(u8::to_ascii_lowercase).collect();
    // `10n` is a BigInt of JavaScript, and `10UL` a number of C.
    while written.len() > 1 && written.last().is_some_and(|byte| b"nul".contains(byte)) {
        written.pop();
    }
    // The digits of a base that is a power of two, each by its bits.
    let bits_of = |prefix: &[u8], width: u8| -> Option<Vec<u8>> {
        let digits = written.strip_prefix(prefix).filter(|digits| !digits.is_empty())?;
        let is_digit = |digit: &u8| (b'0'..b'0' + (1 << width)).contains(digit);
        let bit_of = |digit: u8, bit: u8| b'0' + ((digit - b'0') >> bit & 1);
        let bits = digits.iter().flat_map(|digit| (0..width).rev().map(move |bit| (*digit, bit)));
        digits.iter().all(is_digit).then(|| bits.map(|(digit, bit)| bit_of(digit, bit)).collect())
    };
    if let Some(bits) = bits_of(b"0b", 1).or_else(|| bits_of(b"0o", 3)) {
        // Four of them are one digit in hexadecimal.
        let digits: Vec<u8> = bits
            .rchunks(4)
            .rev()
            .map(|four| four.iter().fold(0, |value, digit| 2 * value + u32::from(digit - b'0')))
            .map(|value| char::from_digit(value, 16).unwrap_or('0') as u8)
            .skip_while(|digit| *digit == b'0')
            .collect();
        return Some(Number { written, is_hexadecimal: true, digits });
    }
    let (is_hexadecimal, digits) = match written.strip_prefix(b"0x") {
        Some(digits) => (true, digits),
        None => (base == Base::Either && !written.iter().all(u8::is_ascii_digit), &written[..]),
    };
    let is_digit = |byte: &u8| if is_hexadecimal { byte.is_ascii_hexdigit() } else { byte.is_ascii_digit() };
    if digits.is_empty() || !digits.iter().all(is_digit) {
        return None;
    }
    let zeros = digits.iter().take_while(|byte| **byte == b'0').count();
    let digits = digits[zeros..].to_vec();
    Some(Number { written, is_hexadecimal, digits })
}

impl Number {
    /// The digits in the other base.
    fn converted(&self) -> Vec<u8> {
        let (from, to) = if self.is_hexadecimal { (16, 10) } else { (10, 16) };
        // The value, by its digits in the other base, the last first.
        let mut value: Vec<u32> = Vec::new();
        for digit in &self.digits {
            let mut carry = char::from(*digit).to_digit(from).unwrap_or(0);
            for place in &mut value {
                carry += *place * from;
                *place = carry % to;
                carry /= to;
            }
            while carry > 0 {
                value.push(carry % to);
                carry /= to;
            }
        }
        value.iter().rev().map(|digit| char::from_digit(*digit, to).unwrap_or('0') as u8).collect()
    }

    /// Its digits in hexadecimal and in decimal.
    pub fn both(&self) -> (Vec<u8>, Vec<u8>) {
        match self.is_hexadecimal {
            true => (self.digits.clone(), self.converted()),
            false => (self.converted(), self.digits.clone()),
        }
    }

    pub fn value(&self) -> Option<u64> {
        if self.digits.is_empty() {
            return Some(0);
        }
        let base = if self.is_hexadecimal { 16 } else { 10 };
        u64::from_str_radix(std::str::from_utf8(&self.digits).ok()?, base).ok()
    }

    /// Whether it has as many decimal digits as it takes, and is no round number: at most three of its digits are something
    /// else than 0, or 0 and `f` in hexadecimal, as in 2^53 - 1.
    pub fn says_something(&self) -> bool {
        // Fewer digits in either base are not that many decimal ones, which saves the conversion.
        if self.digits.len() + 2 < LEAST {
            return false;
        }
        let (hexadecimal, decimal) = self.both();
        let others = |digits: &[u8], round: &[u8]| digits.iter().filter(|d| !round.contains(d)).count();
        decimal.len() >= LEAST && others(&hexadecimal, b"0f") > 3 && others(&decimal, b"0") > 3
    }
}

/// The bytes of hexadecimal digits.
pub fn decoded(digits: &[u8]) -> Vec<u8> {
    let value = |digit: &u8| char::from(*digit).to_digit(16).unwrap_or(0) as u8;
    let padded = if digits.len() % 2 == 1 { [b"0", digits].concat() } else { digits.to_vec() };
    padded.chunks(2).map(|two| value(&two[0]) << 4 | value(&two[1])).collect()
}

/// What can be between two elements of a list: `1, 2`, `1 :: 2`, `(1 : UInt8), (2 : UInt8)`, `00:d1`, `| 1 | 2 |`. A sign is
/// left out on both sides.
fn is_separator(byte: &u8) -> bool {
    byte.is_ascii_whitespace() || b",;:()[]{}#|-".contains(byte)
}

/// The list that a text is in: numbers, or bytes as hexadecimal digits, with only separators and the names of types between.
struct Lists {
    /// Of numbers that do not say it.
    base: Base,
    /// Each with where it is.
    numbers: Vec<(usize, u64)>,
    /// Digits that may be hexadecimal, as in `00d1 a5b2`, and where they start.
    digits: Vec<u8>,
    start: usize,
    end: usize,
}

impl Default for Lists {
    fn default() -> Lists {
        Lists { base: Base::Either, numbers: Vec::new(), digits: Vec::new(), start: 0, end: 0 }
    }
}

impl Lists {
    fn next(&mut self, text: &[u8], at: usize, word: &[u8], each: &mut impl FnMut(usize, Literal)) {
        if !text[self.end..at].iter().all(is_separator) {
            self.end(each);
        }
        let is_type = [&b"UInt8"[..], b"UInt16", b"UInt32", b"UInt64", b"Nat", b"BitVec"].contains(&word);
        // The size of a `BitVec`: `6#8`, `(6 : BitVec 8)`.
        let is_size = text[..at].ends_with(b"BitVec ")
            || text[..at].ends_with(b"#") && at >= 2 && text[at - 2].is_ascii_hexdigit();
        if is_type || is_size {
            self.end = at + word.len();
            return;
        }
        match number(word, Base::Decimal).and_then(|number| number.value()) {
            Some(value) => self.numbers.push((at, value)),
            None => self.end_numbers(each),
        }
        let digits = word.strip_prefix(b"0x").unwrap_or(word);
        if self.base == Base::Either && digits.len() % 2 == 0 && digits.iter().all(u8::is_ascii_hexdigit) {
            if self.digits.is_empty() {
                self.start = at;
            }
            self.digits.extend(digits);
        } else {
            self.end_digits(each);
        }
        self.end = at + word.len();
    }

    /// The list is over: `each` gets what it says.
    fn end(&mut self, each: &mut impl FnMut(usize, Literal)) {
        self.end_numbers(each);
        self.end_digits(each);
    }

    fn end_numbers(&mut self, each: &mut impl FnMut(usize, Literal)) {
        for bytes in self.numbers.split(|(_, value)| *value > 0xff).filter(|bytes| bytes.len() >= LEAST) {
            each(bytes[0].0, Literal::Bytes(bytes.iter().map(|(_, value)| *value as u8).collect()));
        }
        if self.numbers.len() >= LEAST_NUMBERS && self.numbers.iter().any(|(_, value)| *value > 0xff) {
            each(self.numbers[0].0, Literal::Numbers(self.numbers.iter().map(|(_, value)| *value).collect()));
        }
        self.numbers.clear();
    }

    fn end_digits(&mut self, each: &mut impl FnMut(usize, Literal)) {
        if self.digits.len() >= 2 * LEAST {
            each(self.start, Literal::Bytes(decoded(&self.digits)));
        }
        self.digits.clear();
    }
}

/// The bytes that a literal is looked for as. A string can also have a list in it, and a long number is one.
pub fn sequences(literal: &Literal) -> Vec<Vec<u8>> {
    let written = match literal {
        Literal::Text(written) | Literal::Number(written) => written.as_bytes(),
        Literal::Decimal(written) => return vec![written.as_bytes().to_vec()],
        Literal::Bytes(bytes) => return vec![bytes.clone()],
        Literal::Numbers(numbers) => return of_a_list(numbers),
        Literal::Row(row) => return vec![row.iter().map(|(value, _)| *value).collect()],
    };
    let mut all = vec![written.to_vec()];
    in_lists(written, &mut |bytes| all.push(bytes.to_vec()));
    all
}

/// The bytes that a list with greater numbers is compared as: its numbers in decimal; and those of each number, as wide as the
/// widest asks for, the first byte first or last, for a digest can be written as words of 32 bits.
fn of_a_list(numbers: &[u64]) -> Vec<Vec<u8>> {
    let largest = numbers.iter().copied().max().unwrap_or(0);
    let width = [2, 4].into_iter().find(|width| largest >> (8 * width) == 0).unwrap_or(8);
    let first = numbers.iter().flat_map(|number| number.to_be_bytes().into_iter().skip(8 - width)).collect();
    let last = numbers.iter().flat_map(|number| number.to_le_bytes().into_iter().take(width)).collect();
    vec![joined(numbers), first, last]
}

/// Numbers in decimal, each between commas.
pub fn joined(numbers: &[u64]) -> Vec<u8> {
    let all: Vec<String> = numbers.iter().map(u64::to_string).collect();
    format!(",{},", all.join(",")).into_bytes()
}

/// The bytes of every list in a text.
pub fn in_lists(text: &[u8], each: &mut impl FnMut(&[u8])) {
    let mut lists = Lists::default();
    let mut give = |_: usize, list: Literal| match list {
        Literal::Bytes(bytes) => each(&bytes),
        Literal::Numbers(numbers) => of_a_list(&numbers).iter().for_each(|bytes| each(bytes)),
        _ => {}
    };
    words(text, |at, word| lists.next(text, at, word, &mut give));
    lists.end(&mut give);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR17: numbers are compared by their digits in both bases, and a round one says nothing.
    #[test]
    fn numbers_are_the_same_in_both_bases() {
        let read = |word: &str| number(word.as_bytes(), Base::Decimal).unwrap();
        for (one, other) in
            [("0x3fd62e42", "1071001154"), ("0xFFFF_FFFF_FFFF_FFFF_1", "295147905179352825841")]
        {
            let (one, other) = (read(one), read(other));
            assert_eq!(one.both(), other.both());
        }
        for round in
            ["9007199254740991", "0x7ff00000", "8640000000000000", "4294967296", "0x3ffffffe", "1234567"]
        {
            assert!(!read(round).says_something(), "{round}");
        }
        assert!(read("0xedb88320").says_something() && number(b"deadbeef", Base::Decimal).is_none());
        assert_eq!(read("0o7555561440").both(), read("0x3db6e320").both());
        assert_eq!(read("0o363").value(), Some(0xf3));
        assert!(number(b"0o8", Base::Decimal).is_none() && number(b"0b", Base::Decimal).is_none());
        // As many decimal digits have one less in hexadecimal.
        for eight in ["19761118", "0x12D87DE", "0b1_0010_1101_1000_0111_1101_1110"] {
            assert!(read(eight).says_something(), "{eight}");
        }
        assert_eq!(decoded(b"abc"), [0x0a, 0xbc]);
        assert_eq!(read("0xedb88320n").digits, read("0xEDB8_8320UL").digits);
        assert!(number(b"n", Base::Either).is_none() && number(b"null", Base::Either).is_none());
    }

    /// spec 002 FR17: the numbers of a table are one after the other, whatever is between them, with its places and without.
    #[test]
    fn a_text_is_read_as_rows() {
        let read = |text: &str| -> Vec<Vec<u8>> {
            rows(text.as_bytes())
                .into_iter()
                .map(|row| row.into_iter().map(|(_, value)| value).collect())
                .collect()
        };
        for table in [
            "| 0 => 0xf8\n| 1 => 1\n| 2 => 0",
            "[(0, 248), (1, 1), (2, 0)]",
            "if n = 0 then 0o370 else if n = 1 then 0b1 else if n = 2 then 0",
        ] {
            let found = read(table);
            assert_eq!((&found[0], &found[2]), (&vec![0, 0xf8, 1, 1, 2, 0], &vec![0xf8, 1, 0]), "{table}");
        }
        assert_eq!(read("| 0, 0 => 9 | 0, 1 => 8 | 1, 0 => 7")[5], [9, 8, 7]);
        assert_eq!(read("UInt8.ofNat 184, 300, 5 + x1 + 0x1ff")[0], [184, 5]);
    }

    /// spec 002 FR17: a program in Rust says what a module would: its strings, bytes, characters and numbers, whatever their types, and its
    /// lists. What its comments and its tests say it does not.
    #[test]
    fn a_program_is_read_as_a_module() {
        let read = |program: &str| -> Vec<String> {
            let of_a_row = |literal: &Literal| matches!(literal, Literal::Row(_));
            let all = literals_of_rust(program).into_iter().filter(|(_, literal)| !of_a_row(literal));
            all.map(|(line, literal)| format!("{line}: {literal}")).collect()
        };
        for (program, said) in [
            ("let a = 0x3fd6_2e42_u32;", vec!["1: 0x3fd62e42"]),
            ("let a = 1071001154usize + x0x3fd62e42;", vec!["1: 1071001154"]),
            ("let a = 0.30000000000000004_f64;", vec!["1: 0.30000000000000004"]),
            (
                "f(&[0xd1u8, 0xa5, 0xb2, 0xc3u8, 0xe4, 0xf6, 0x07, 0x18])",
                vec!["1: the bytes d1a5b2c3e4f60718"],
            ),
            (
                "f(b\"\\xd1\\xa5\\xb2\\xc3\")",
                vec!["1: the bytes d1a5b2c3", "1: \"\u{d1}\u{a5}\u{b2}\u{c3}\""],
            ),
            ("['a', '\\'', '\"', '\\u{41}']", vec!["1: \"a'\\\"A\""]),
            ("/* 0x3fd62e42 /* \"a\" */ \"b\" */\n// \"c\"\nf(\"d\")", vec!["3: \"d\""]),
            (
                "fn f<'a>(a: &'a str) {}\n#[cfg(test)]\nmod tests { const A: &str = \"}\"; }\nconst B: &str = \"b\";",
                vec!["4: \"b\""],
            ),
            ("#[cfg(test)]\nmod tests;\nconst B: &str = r#\"a \"b\"\"#;", vec!["3: \"a \\\"b\\\"\""]),
            ("let a = \"never closed", vec!["1: \"never closed\""]),
        ] {
            assert_eq!(read(program), said, "{program}");
        }
        // A type is no part of a number, and in a hexadecimal one `f64` are digits.
        assert_eq!(
            [type_of_a_number("0x1f64"), type_of_a_number("1f64"), type_of_a_number("0x1u8")],
            [0, 3, 2]
        );
        // Data says all that it has, and in quotes a string.
        let data: Vec<Literal> =
            literals_of_data("-- 0x3fd62e42 \"a b\" c\"").into_iter().map(|(_, one)| one).collect();
        assert_eq!(data, [Literal::Text("a b".into()), Literal::Number("0x3fd62e42".into())]);
    }

    /// spec 002 FR17: a program has the files in it that it names, and nobody knows which where the name is put together. Those of its tests
    /// are not in the program.
    #[test]
    fn files_that_a_program_has_in_it_are_found() {
        let program = "const A: &str = include_str!(\"a.txt\"); // include_str!(\"b\")\n\
            const B: &[u8] = include_bytes!( r\"c.bin\");\nstd::include!{\"d.rs\"}\n#[path = \"../e.rs\"]\nmod e;\n\
            const F: &str = include_str!(concat!(\"f\", \".txt\"));\nlet path = \"g\";\n#[cfg_attr(unix, path = \"h.rs\")]\nmod h;\n\
            #[cfg(test)]\nmod tests { const I: &str = include_str!(\"../tests/i.txt\"); }\n#[doc = \"a path\"]\nstruct A;\n";
        let found = files_of_rust(program);
        let found: Vec<(usize, &str)> =
            found.iter().map(|(line, name)| (*line, name.as_deref().unwrap_or("?"))).collect();
        assert_eq!(found, [(1, "a.txt"), (2, "c.bin"), (3, "d.rs"), (4, "../e.rs"), (6, "?"), (8, "h.rs")]);
    }

    /// spec 002 FR17: a program says its strings, and not what its comments quote.
    #[test]
    fn strings_of_a_program_are_read() {
        let program = "/// The \"key\" of it.\nfn a<'a>(b: &'a str) -> char { /* \"x\" */ if b == \"a \\\"b\\\"\\n\" { '\"' } else { '\\'' } } \
                       // \"no\"\nconst C: [&str; 3] = [r\"d\\\", r#\"e \"f\" \"#, \"https://g\"];";
        let expected = ["a \"b\"\n", "d\\", "e \"f\" ", "https://g"].map(str::to_string);
        assert_eq!(strings_of_rust(program), BTreeSet::from(expected));
        assert_eq!(strings_of_rust("let a = \"never closed"), BTreeSet::from(["never closed".to_string()]));
    }

    /// spec 002 FR17: a decimal number is read whole, and is the binary64 that it stands for.
    #[test]
    fn decimals_are_read() {
        let read = |text: &str| {
            let mut found = Vec::new();
            decimals(text.as_bytes(), |place, bits| found.push((text[place].to_string(), bits)));
            found
        };
        for (text, value) in [
            ("0.30000000000000004", 0.1 + 0.2),
            (".30000000000000004", 0.1 + 0.2),
            ("300.00000000000004e-3", 0.1 + 0.2),
            ("1.7976931348623157e+308", f64::MAX),
            ("17976931348623157E292", f64::MAX),
            ("1.000_000_0000000002", 1.0 + f64::EPSILON),
        ] {
            assert_eq!(read(text), [(text.to_string(), value.to_bits())], "{text}");
            assert_eq!(read(&format!("(-{text}, x{text}).")).len(), 1, "{text}");
            assert!(is_binary64(value.to_bits()));
        }
        assert_eq!(read("3.141592653589793.").len(), 1);
        for nothing in [
            "1.5",
            "12345678",
            "1.2.3456789012",
            "0.12500000000",
            "1e400",
            "0x1.23456789",
            "v1.23456789",
            "5.0e-324",
        ] {
            assert_eq!(read(nothing), [], "{nothing}");
        }
        assert!(!is_binary64(1.5_f64.to_bits()) && !is_binary64(12345678) && !is_binary64(u64::MAX));
    }

    /// spec 002 FR17: escapes stand for the same in every language that writes them.
    #[test]
    fn escapes_are_read() {
        let read = |text: &str| String::from_utf8(without_escapes(text.as_bytes(), false)).unwrap();
        for (written, meant) in [
            ("a\\n\\t\\\\\\\"", "a\n\t\\\""),
            ("\\x41\\u0042\\u{43}\\u{1F600}\\uD83D\\uDE00", "ABC\u{1F600}\u{1F600}"),
            ("\\uD83D!", "\u{FFFD}!"),
            ("one\\\n   line", "oneline"),
            ("\\xZ\\u{", "xZ\u{FFFD}"),
            ("ends\\", "ends\\"),
        ] {
            assert_eq!(read(written), meant, "{written}");
        }
        assert_eq!(without_escapes(b"\\xe9\\x00", true), [0xe9, 0]);
    }

    /// spec 002 FR17: what a page of HTML says is what stands between its tags; a `<` that begins none stays.
    #[test]
    fn tags_are_left_out() {
        let read = |text: &str| without_tags(text.as_bytes()).map(|bytes| String::from_utf8(bytes).unwrap());
        assert_eq!(
            read("<c- b>attribute</c-> <a href='#x' id='y'><c- g>selectedIndex</c-></a>;").as_deref(),
            Some("attribute selectedIndex;")
        );
        assert_eq!(read("a < b, 1 <2 and <b>3</b>").as_deref(), Some("a < b, 1 <2 and 3"));
        assert_eq!(read("a < b"), None);
        assert_eq!(read("<p>a &lt; b</p>").as_deref(), Some("a &lt; b"));
    }
}
