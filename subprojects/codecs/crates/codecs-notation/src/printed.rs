//! Texts that are PDFs and say nothing of their structure: VP9, G.711 and the older texts of ISO, as sections with blocks like those of `markdown`. What a
//! line belongs to is seen from its place on the page (`pdf_text::document`), and what is a table of syntax from its braces.

use anyhow::{Context as _, Result, ensure};
use pdf_text::document::{Document, Placed};

use crate::markdown::{Block, Kind, Section};

/// Lines, each with whether a new block begins there by its place.
type Lines<'a> = Vec<(&'a Placed, bool)>;

/// The lines that stand below a heading.
struct Run<'a> {
    number: String,
    title: String,
    page: usize,
    lines: Lines<'a>,
}

fn lines(blocks: &[pdf_text::document::Block]) -> Lines<'_> {
    blocks.iter().flat_map(|block| block.lines.iter().enumerate().map(|(at, line)| (line, at == 0))).collect()
}

/// How the headings of a document are told from its text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Headings {
    /// By their letters.
    Letters,
    /// By their numbers, which follow each other.
    Numbers,
    /// The same in a text that a program has read from pictures, and in which it has taken some digits for letters.
    Misread,
}

/// The sections of a document.
pub fn sections(document: &Document, file: &'static str, headings: Headings) -> Result<Vec<Section>> {
    let is_numbered = headings != Headings::Letters;
    let mut runs: Vec<Run> = Vec::new();
    let mut now = Number(vec!["0".into()]);
    if document.sections.is_empty() {
        // Where no heading is known, all of it is one section, and what is counted there is only how much it is.
        let title = if is_numbered { "what stands in front" } else { "all of it" };
        runs.push(Run { number: String::new(), title: title.into(), page: 1, lines: lines(&document.front) });
    } else {
        ensure!(document.missing.is_empty() || is_numbered, "sections are not found: {:?}", document.missing);
    }
    for own in &document.sections {
        let below = lines(&own.blocks);
        let number = own.number.as_ref().map(ToString::to_string).unwrap_or_default();
        // A row of a table of numbers can begin as a section does, and one of a table of names as a section that comes much later.
        let has_words =
            own.title.contains(char::is_alphabetic) || number.starts_with(|c: char| c.is_ascii_uppercase());
        let parsed = Number::parse(&number);
        let is_next = parsed.as_ref().is_none_or(|one| one.follows(&now) || one.begins_a_part(&own.title))
            && (has_words || number.contains('.'));
        if let Some(last) = runs.last_mut().filter(|_| is_numbered && !is_next) {
            last.lines.extend(own.heading.iter().map(|line| (line, true)).chain(below));
            continue;
        }
        now = parsed.unwrap_or(now);
        let title = if own.number.is_none() { own.name.clone() } else { own.title.clone() };
        runs.push(Run { number, title, page: own.page, lines: below });
    }
    if is_numbered {
        runs = by_numbers(runs, headings == Headings::Misread);
    }
    let section = |run: Run| {
        let source = format!("{} {}", run.number, run.title);
        let heading = Block { kind: Kind::Heading, line: run.page, depth: 0, source, units: None };
        let blocks = std::iter::once(heading).chain(cut(&run.lines)).collect();
        Section { number: run.number, title: run.title, file, blocks }
    };
    let all: Vec<Section> = runs.into_iter().map(section).collect();
    all.iter().find(|own| !own.blocks.is_empty()).context("no sections")?;
    Ok(all)
}

/// The number of a section of ISO's texts: `2.4.3.4.10.2`, `C.1`, and `4.A.1` in a text whose parts have annexes of their own.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Number(Vec<String>);

impl Number {
    /// The number that a line begins with and what stands behind it; `Annex 4.A` has one of its own.
    fn of(line: &str) -> Option<(Number, String)> {
        let line = line.trim();
        let (first, rest) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
        if matches!(first, "Annex" | "ANNEX") {
            let (number, rest) = rest.trim().split_once(char::is_whitespace).unwrap_or((rest.trim(), ""));
            return Some((Number::parse(number)?, rest.trim().to_string()));
        }
        // The end of a sentence that names a section can be a line of its own: `4.A.`
        if rest.is_empty() && first.ends_with('.') {
            return None;
        }
        let number = Number::parse(first.trim_end_matches('.')).filter(|own| own.0.len() > 1)?;
        Some((number, rest.trim().to_string()))
    }

    fn parse(text: &str) -> Option<Number> {
        let is_part = |own: &str| {
            let is_letter = own.len() == 1 && own.starts_with(|c: char| c.is_ascii_uppercase());
            is_letter || (1..4).contains(&own.len()) && own.bytes().all(|b| b.is_ascii_digit())
        };
        let parts: Vec<String> = text.split('.').map(str::to_string).collect();
        parts.iter().all(|own| is_part(own)).then_some(Number(parts))
    }

    /// Whether a part is a letter, and its place among the letters or the numbers.
    fn place(part: &str) -> (bool, u32) {
        match part.parse() {
            Ok(number) => (false, number),
            Err(_) => (true, part.bytes().next().map_or(0, |b| u32::from(b - b'A') + 1)),
        }
    }

    /// Whether this one can stand behind another: as the first below it, or as one of the next beside it or beside one that it is in. Some headings are not seen, so it can be the
    /// third one from there.
    fn follows(&self, before: &Number) -> bool {
        let Some((last, shared)) = self.0.split_last() else { return true };
        let (is_letter, at) = Number::place(last);
        // `3.1` behind `2.4`, where nothing of `3` was seen.
        let is_first = at == 1 && !shared.is_empty() && Number(shared.to_vec()).follows(before);
        let is_next = before.0.get(..shared.len()) == Some(shared)
            && match before.0.get(shared.len()).map(|own| Number::place(own)) {
                None => at <= 2,
                // None of the first level is missing in any text.
                Some((was_letter, was)) if was_letter == is_letter => {
                    was < at && at <= was + if shared.is_empty() { 1 } else { 3 }
                }
                Some((was_letter, _)) => is_letter && !was_letter && at == 1,
            };
        is_first || is_next
    }

    /// Whether this one begins a part of a text with sections of its own: `1.1 Scope`, behind the clauses 1 to 5 that say what the parts are.
    fn begins_a_part(&self, title: &str) -> bool {
        self.0.len() == 2 && self.0[1] == "1" && matches!(title, "Scope" | "General")
    }

    /// The numbers that can come behind this one, as `follows` says.
    fn next(&self) -> Vec<Number> {
        let below =
            |own: &Number, last: &str| Number(own.0.iter().cloned().chain([last.to_string()]).collect());
        let mut all = vec![below(self, "1"), below(self, "2")];
        for end in (1..=self.0.len()).rev() {
            let (is_letter, at) = Number::place(&self.0[end - 1]);
            for next in at + 1..at + 4 {
                let own = match is_letter {
                    true => char::from_u32(u32::from('A') + next - 1).map(String::from).unwrap_or_default(),
                    false => next.to_string(),
                };
                all.push(below(&Number(self.0[..end - 1].to_vec()), &own));
            }
        }
        // Nothing of the section itself is seen, or of the first one in it.
        let first: Vec<Number> = all.iter().map(|own| below(own, "1")).collect();
        let second: Vec<Number> = first.iter().map(|own| below(own, "1")).collect();
        all.into_iter().chain(first).chain(second).collect()
    }
}

/// The number of a line that a program has misread, `C.l S.1.1 O   Formatting`, and what stands behind it. Points are lost there and digits are letters, so it is the one of those that can
/// come next whose digits are the same: behind `C.1.5.1.9` it is `C.1.5.1.10`.
fn misread(line: &str, now: &Number) -> Option<(Number, String)> {
    let line = line.trim();
    if line.starts_with("Annex") {
        return Number::of(line).filter(|(number, _)| number.follows(now));
    }
    // The number ends where the title begins, behind a wide gap or before the first word that has other letters.
    let is_of_a_number =
        |c: char| c.is_ascii_digit() || matches!(c, '.' | ',' | ' ' | 'l' | 'I' | 'O' | 'S' | 'e');
    let first = line.chars().next().filter(char::is_ascii_uppercase).map_or(0, char::len_utf8);
    let gap = line.find("   ").unwrap_or(line.len());
    let other = line[first..gap].find(|c| !is_of_a_number(c));
    let end = other.map_or(gap, |at| line[..first + at].rfind(' ').unwrap_or(first));
    let title = line[end..].trim();
    if !line[..end].contains(['.', ',']) || title.chars().filter(|c| c.is_alphabetic()).count() < 3 {
        return None;
    }
    let digit = |c: char| match c {
        'l' | 'I' => Some('1'),
        'O' => Some('0'),
        'S' => Some('5'),
        ',' | '.' | ' ' | 'e' => None,
        own => Some(own),
    };
    let read: Vec<char> = line[..end].chars().filter_map(digit).collect();
    let is_read = |own: &Number| {
        let own: Vec<char> = own.0.concat().chars().collect();
        // A `1` in italics looks like a `7`.
        let is_same = |(own, read): (&char, &char)| own == read || (*own, *read) == ('1', '7');
        own.len() == read.len() && own.iter().zip(&read).all(is_same)
    };
    let is_one = |own: &Number| own.0.len() > 1 && is_read(own);
    Some((now.next().into_iter().find(is_one)?, title.to_string()))
}

/// The same lines by the numbers in them that follow each other.
fn by_numbers(runs: Vec<Run>, is_misread: bool) -> Vec<Run> {
    let mut all: Vec<Run> = Vec::new();
    let mut now = Number(vec!["0".into()]);
    for run in runs {
        now = Number::parse(&run.number).unwrap_or(now);
        let Run { number, title, page, lines } = run;
        all.push(Run { number, title, page, lines: Vec::new() });
        for (line, begins) in lines {
            let text = line.line.text();

            let read = if is_misread { misread(&text, &now) } else { Number::of(&text) };
            let own = read.filter(|(number, title)| {
                let is_title =
                    title.is_empty() || title.starts_with(|c: char| c.is_uppercase() || c.is_ascii_digit());
                let is_of_contents = ["...", ". . ."].iter().any(|dots| text.contains(dots));
                (is_title || is_misread) && !is_of_contents && number.follows(&now)
            });
            let Some((number, title)) = own else {
                if let Some(last) = all.last_mut() {
                    last.lines.push((line, begins));
                }
                continue;
            };
            // A term stands in front of what it means, `2.1.17 lid: What a box is closed with, so that`, and that goes on in the next line.
            let is_text =
                title.contains(": ") || title.ends_with(['.', ':']) || title.split(' ').count() > 14;
            let (title, lines) = if is_text { (String::new(), vec![(line, true)]) } else { (title, vec![]) };
            all.push(Run { number: number.0.join("."), title, page: line.page, lines });
            now = number;
        }
    }
    all
}

/// Whether a line begins a table of syntax: `name( a, b ) {`, and beside it what the second column is.
fn begins_syntax(line: &Placed) -> bool {
    let cells = &line.line.cells;
    let is_head = |own: &str| matches!(own.trim(), "Type" | "Descriptor" | "Mnemonic" | "No. of bits");
    let first = cells.first().map_or("", |cell| cell.text.trim());
    // ISO's older texts have the head in a line of its own, and the name of the function below it.
    let is_function =
        first.ends_with('{') && first.contains('(') || first.ends_with(')') || matches!(first, "" | "Syntax");
    cells.len() > 1 && is_function && cells[1..].iter().any(|cell| is_head(&cell.text))
}

/// Whether a line begins a function in one column: `merge_probs( tree, i, probs ) {`.
fn begins_function(line: &Placed) -> bool {
    let text = line.line.text();
    let text = text.trim();
    let is_step = text.starts_with("if") || text.starts_with('}');
    line.line.cells.len() == 1 && text.ends_with('{') && text.contains('(') && !is_step
}

/// How many braces a line opens more than it closes.
fn braces(line: &str) -> i32 {
    line.chars().map(|c| i32::from(c == '{') - i32::from(c == '}')).sum()
}

/// The blocks of some lines.
fn cut(lines: &[(&Placed, bool)]) -> Vec<Block> {
    let mut all: Vec<Block> = Vec::new();
    let mut at = 0;
    while at < lines.len() {
        let (first, _) = lines[at];
        let block = |kind: Kind, own: &[(&Placed, bool)]| {
            let source: String = own.iter().map(|(line, _)| format!("{}\n", line.line.text())).collect();
            let depth = first.line.left().round() as usize;
            Block { kind, line: first.page, depth, source, units: None }
        };
        if begins_syntax(first) || begins_function(first) {
            // Up to where its braces are closed.
            let (mut depth, mut end, mut has_opened) = (0, at, false);
            while end < lines.len() {
                depth += braces(&lines[end].0.line.text());
                has_opened |= depth > 0;
                end += 1;
                if has_opened && depth <= 0 {
                    break;
                }
            }
            // One whose braces the page does not close ends where the next block begins.
            if depth > 0 {
                end = (at + 1..lines.len()).find(|&end| lines[end].1).unwrap_or(lines.len());
            }
            let mut own = block(Kind::Syntax, &lines[at..end]);
            let rows = lines[at..end].iter().map(|(line, _)| {
                let cells: Vec<&str> = line.line.cells.iter().map(|cell| &*cell.text).collect();
                format!("| {} |\n", cells.join(" | "))
            });
            own.source = rows.collect();
            all.push(own);
            at = end;
            continue;
        }
        let end = (at + 1..lines.len()).find(|&end| lines[end].1 || begins_syntax(lines[end].0));
        let end = end.unwrap_or(lines.len());
        let own = &lines[at..end];
        let mut made = block(Kind::Prose, own);
        made.kind = kind_of(&made.source, own);
        match all.last_mut() {
            // What follows a formula and is one is the same piece, and so are the rows of a table.
            Some(last) if last.kind == made.kind && matches!(made.kind, Kind::Code | Kind::Table) => {
                last.source.push_str(&made.source);
            }
            _ => all.push(made),
        }
        at = end;
    }
    all
}

fn kind_of(source: &str, lines: &[(&Placed, bool)]) -> Kind {
    let text = source.trim();
    let words = text.split(|c: char| !c.is_alphanumeric() && c != '_');
    let plain = words.filter(|own| own.len() > 1 && own.chars().all(|c| c.is_ascii_lowercase())).count();
    let is_caption = matches!(text.split_whitespace().next(), Some("Table" | "Figure"))
        && text.split_whitespace().nth(1).is_some_and(|own| own.contains(|c: char| c.is_ascii_digit()));
    let has_cells = lines.iter().all(|(line, _)| line.line.cells.len() > 1);
    if text.is_empty() {
        Kind::Space
    } else if is_caption && lines.len() < 3 {
        Kind::Caption
    } else if text.starts_with("NOTE") || text.starts_with("Note") {
        Kind::Note
    } else if has_cells && !text.starts_with(['•', '–', '−', '-']) {
        Kind::Table
    } else if (text.contains(" = ") || text.contains('{') || text.contains("+=") || text == "}") && plain < 2
    {
        Kind::Code
    } else {
        Kind::Prose
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 068 FR21: numbers of sections that a program has read from a picture have digits again.
    #[test]
    fn misread_numbers_have_digits() {
        let read = |line: &str, now: &str| {
            let own = misread(line, &Number::parse(now).unwrap());
            own.map(|(number, title)| format!("{} {title}", number.0.join(".")))
        };
        for (line, now, is) in [
            ("C.l S.1.1 O   Formatting", "C.1.5.1.9", "C.1.5.1.10 Formatting"),
            ("2.4 e 2 . 5   Lids, second part", "2.4.2.4", "2.4.2.5 Lids, second part"),
            ("2.4,3.4.7   Requantizer", "2.4.3.4.6", "2.4.3.4.7 Requantizer"),
            ("C.1 .I.1   Introduction", "C.1", "C.1.1.1 Introduction"),
            ("2.4.3.4.70.3   Windowing", "2.4.3.4.10.2", "2.4.3.4.10.3 Windowing"),
            ("2.4.1 Specification of the syntax", "2.4", "2.4.1 Specification of the syntax"),
        ] {
            assert_eq!(read(line, now).as_deref(), Some(is));
        }
        for line in ["In a stream", "7,879   3,74", "1. Again, if", "2.7 dB"] {
            assert_eq!(read(line, "2.4"), None, "{line}");
        }
    }

    /// spec 068 FR21: the sections of a text whose headings look like its other lines are known by their numbers, which follow each other, also where one was not seen.
    #[test]
    fn numbers_follow_each_other() {
        let of = |line: &str| Number::of(line).map(|(number, title)| (number.0.join("."), title));
        let some = |number: &str, title: &str| Some((number.to_string(), title.to_string()));
        assert_eq!(of("2.4.3.4.10.2   IMDCT"), some("2.4.3.4.10.2", "IMDCT"));
        assert_eq!(of("Annex 4.A"), some("4.A", ""));
        assert_eq!(of("4.A.1 Huffman codes"), some("4.A.1", "Huffman codes"));
        assert_eq!([of("7 rows"), of("0.5dB steps"), of("7.32597e-002 165")], [None, None, None]);
        let number = |text: &str| Number::parse(text).unwrap();
        for (before, next) in [
            ("2.4", "2.4.1"),
            ("2.4.3.4", "2.4.3.5"),
            ("2.4.3.4.10.5", "2.5"),
            ("2.5", "3.1"),
            ("2.2.4", "2.2.7"),
            ("4.6.20.5.3.4", "4.A"),
            ("4.A", "4.A.1"),
            ("2.6", "A"),
            ("A.2", "B"),
        ] {
            assert!(number(next).follows(&number(before)), "{next} behind {before}");
        }
        for (before, next) in
            [("2.4", "2.4"), ("2.4", "2.8"), ("2.4.3", "2.3"), ("A.2", "2.1"), ("2.4", "7.1")]
        {
            assert!(!number(next).follows(&number(before)), "{next} behind {before}");
        }
    }
}
