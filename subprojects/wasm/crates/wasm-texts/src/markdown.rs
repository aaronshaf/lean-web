//! Pages in Markdown: the descriptions of the proposals.

use crate::{Is, Paragraph, Section};

/// The sections of a page. The title of the page is around none of them, and that of a section around those below it is in their names.
pub fn sections(text: &str) -> Vec<Section> {
    let lines: Vec<&str> = text.lines().collect();
    let mut found = vec![Section::default()];
    // The titles around what comes next, each with its level.
    let mut titles: Vec<(usize, String)> = Vec::new();
    // The lines of the paragraph that is open.
    let mut open: Vec<&str> = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        let trimmed = line.trim();
        if trimmed.starts_with("```") {
            close(&mut open, &mut found);
            let end = lines[i + 1..].iter().position(|line| line.trim().starts_with("```"));
            let end = end.map_or(lines.len(), |n| i + 1 + n);
            add(of_language(trimmed.trim_start_matches('`')), &lines[i + 1..end].join("\n"), &mut found);
            i = end + 1;
        } else if trimmed.starts_with("<!--") {
            close(&mut open, &mut found);
            let end = lines[i..].iter().position(|line| line.contains("-->"));
            i = end.map_or(lines.len(), |n| i + n + 1);
        } else if let Some((level, title, count)) = heading(&lines, i, open.is_empty()) {
            close(&mut open, &mut found);
            titles.retain(|(around, _)| *around < level);
            titles.push((level, plain(&title)));
            let around = titles.iter().filter(|(around, _)| *around > 1 || titles.len() == 1);
            let name = around.map(|(_, title)| title.as_str()).collect::<Vec<_>>().join(", ");
            found.push(Section { name, paragraphs: Vec::new() });
            i += count;
        } else if is_table(&lines, i) {
            close(&mut open, &mut found);
            let end = lines[i..].iter().position(|line| line.trim().is_empty());
            let end = end.map_or(lines.len(), |n| i + n);
            let rows = lines[i..end].iter().filter(|row| !is_rule(row)).map(|row| plain(row));
            add(Is::Table, &rows.collect::<Vec<_>>().join("\n"), &mut found);
            i = end;
        } else {
            // `[threads]: https://…` is where a link leads, which is one word. A footnote begins like that too, `[^threads]: They are …`, and says something.
            let leads = trimmed.strip_prefix('[').and_then(|rest| rest.split_once("]: "));
            let is_one = |(name, to): (&str, &str)| !name.starts_with('^') && !to.trim().contains(' ');
            let is_target = open.is_empty() && leads.is_some_and(is_one);
            if trimmed.is_empty() || is_target || is_item(trimmed) {
                close(&mut open, &mut found);
            }
            if !trimmed.is_empty() && !is_target {
                open.push(trimmed.strip_prefix("> ").unwrap_or(trimmed));
            }
            i += 1;
        }
    }
    close(&mut open, &mut found);
    found
}

fn add(is: Is, words: &str, found: &mut [Section]) {
    if let Some(last) = found.last_mut().filter(|_| !words.trim().is_empty()) {
        last.paragraphs.push(Paragraph::new(is, words));
    }
}

fn close(open: &mut Vec<&str>, found: &mut [Section]) {
    let own = std::mem::take(open);
    add(Is::Prose, &plain(&own.join(" ")), found);
}

/// What a block of code is, by the language that it names. One that names none has rules or a grammar: programs are said to be some.
pub fn of_language(name: &str) -> Is {
    match name.trim().to_lowercase().as_str() {
        "" | "text" => Is::Rules,
        "ebnf" => Is::Grammar,
        "idl" | "webidl" => Is::Interface,
        _ => Is::Example,
    }
}

/// A heading with its level, and how many lines it has: `## Title`, or a title with a line below it.
fn heading(lines: &[&str], at: usize, is_alone: bool) -> Option<(usize, String, usize)> {
    let line = lines[at].trim_end();
    let level = line.bytes().take_while(|b| *b == b'#').count();
    if (1..=6).contains(&level) && line[level..].starts_with(' ') {
        return Some((level, line[level..].trim().trim_end_matches('#').trim().to_string(), 1));
    }
    let below = lines.get(at + 1).map_or("", |line| line.trim_end());
    let is_line = |sign: u8| below.len() >= 3 && below.bytes().all(|b| b == sign);
    let is_title = is_alone && line.starts_with(char::is_alphanumeric) && !line.contains('|');
    let level = [(1, b'='), (2, b'-')].into_iter().find(|(_, sign)| is_line(*sign))?.0;
    is_title.then(|| (level, line.trim().to_string(), 2))
}

/// The line between the head of a table and its rows, `| --- | :---: |`.
fn is_rule(line: &str) -> bool {
    line.contains("--") && line.trim().chars().all(|c| matches!(c, '|' | '-' | ':' | ' '))
}

fn is_table(lines: &[&str], at: usize) -> bool {
    lines[at].contains('|') && lines.get(at + 1).is_some_and(|below| below.contains('|') && is_rule(below))
}

/// Whether a line begins an item of a list: `- a`, `* a`, `1. a`.
fn is_item(line: &str) -> bool {
    let Some((mark, _)) = line.split_once(' ') else { return false };
    let digits = mark.strip_suffix(['.', ')']).unwrap_or_default();
    matches!(mark, "-" | "*" | "+") || !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

/// The words without the marks of emphasis, code, links and tags.
pub fn plain(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        let after = &rest[c.len_utf8()..];
        let before = out.chars().next_back();
        let next = after.chars().next();
        let is_in_word = before.is_some_and(char::is_alphanumeric) && next.is_some_and(char::is_alphanumeric);
        let taken = match c {
            '`' => {
                let marks = rest.bytes().take_while(|b| *b == b'`').count();
                rest[marks..].find(&rest[..marks]).map(|end| {
                    out += &rest[marks..marks + end];
                    2 * marks + end
                })
            }
            '\\' => next.filter(char::is_ascii_punctuation).map(|next| {
                out.push(next);
                2
            }),
            '[' => link(rest).map(|(shown, len)| {
                out += &plain(shown);
                len
            }),
            // A star between spaces is a sign.
            '*' if !(before.is_none_or(char::is_whitespace) && next.is_none_or(char::is_whitespace)) => {
                Some(1)
            }
            '_' if !is_in_word => Some(1),
            // A tag, and no sign between two words.
            '<' if is_tag(after) => rest.find('>').map(|end| end + 1),
            _ => None,
        };
        match taken {
            Some(len) => rest = &rest[len..],
            None => {
                out.push(c);
                rest = after;
            }
        }
    }
    out
}

/// Whether what stands behind `<` is one of the elements of HTML that these pages have.
fn is_tag(behind: &str) -> bool {
    const NAMES: [&str; 19] = [
        "a",
        "b",
        "br",
        "code",
        "dfn",
        "details",
        "em",
        "emu-const",
        "i",
        "img",
        "li",
        "ol",
        "p",
        "span",
        "sub",
        "summary",
        "sup",
        "ul",
        "var",
    ];
    let behind = behind.strip_prefix('/').unwrap_or(behind);
    let end = behind.find(|c: char| !c.is_ascii_lowercase() && c != '-').unwrap_or(behind.len());
    NAMES.contains(&&behind[..end]) && behind[end..].starts_with(['>', ' ', '/'])
}

/// What a link shows, and how long it is: `[a](address)`, `[a][name]`, `[a][]`.
fn link(text: &str) -> Option<(&str, usize)> {
    let mut depth = 0;
    let end = text.char_indices().find_map(|(at, c)| {
        depth += i32::from(c == '[') - i32::from(c == ']');
        (depth == 0).then_some(at)
    })?;
    let behind = &text[end + 1..];
    let close = match behind.chars().next()? {
        '(' => behind.find(')')?,
        '[' => behind.find(']')?,
        _ => return None,
    };
    Some((&text[1..end], end + 1 + close + 1))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR4, spec 004 FR25: each paragraph, item, table, footnote and block of a page stands in its section, without the marks of Markdown. Where a link leads is
    /// none of them.
    #[test]
    fn descriptions_have_sections() {
        let page = "# Threads\n\nThis *adds* [memory][m]\nof `a_b * c`.\n\n[m]: https://x\n[\\[\\[S\\]\\]]: https://y\n\n[^n]: A note\nsays so.\n\n## Loads\n\n  * `i32.load`: 1 byte\n  * two\n\n| A | B |\n| - | --- |\n| `x` | y |\n\n\
                    ### Text\n\n```ebnf\na ::= b\n```\n```wasm\n(module)\n```\n<!-- not\nhere -->\n```\nC |- x\n```\n\nOther\n-----\n1. See \\[\\[Slot\\]\\], 2 * 3.\n### Text\nIt is.\n";
        let shown: Vec<String> = sections(page)
            .iter()
            .flat_map(|own| own.paragraphs.iter().map(|p| format!("{} | {:?} | {}", own.name, p.is, p.words)))
            .collect();
        assert_eq!(
            shown,
            [
                "Threads | Prose | This adds memory of a_b * c.",
                "Threads | Prose | [^n]: A note says so.",
                "Loads | Prose | * i32.load: 1 byte",
                "Loads | Prose | * two",
                "Loads | Table | | A | B | | x | y |",
                "Loads, Text | Grammar | a ::= b",
                "Loads, Text | Example | (module)",
                "Loads, Text | Rules | C |- x",
                "Other | Prose | 1. See [[Slot]], 2 * 3.",
                "Other, Text | Prose | It is.",
            ]
        );
    }
}
