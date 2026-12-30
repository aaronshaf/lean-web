//! A text in Markdown by its sections: the description of the xxHash digest algorithms.

use rfc_text::pages::Paragraph;
use rfc_text::sections::{Number, Rfc, Section};
use units::sentences::Form;

/// The level of a heading and its title, with how many lines it has.
fn heading(line: &str, next: Option<&&str>) -> Option<(usize, String, usize)> {
    let is_line_of = |sign: u8| next.is_some_and(|next| next.len() > 2 && next.bytes().all(|b| b == sign));
    for (sign, level) in [(b'=', 1), (b'-', 2)] {
        if !line.is_empty() && is_line_of(sign) {
            return Some((level, line.trim().to_string(), 2));
        }
    }
    let level = line.bytes().take_while(|b| *b == b'#').count();
    line[level..].strip_prefix(' ').filter(|_| level > 0).map(|title| (level, title.trim().to_string(), 1))
}

/// The words of a line without the marks of Markdown: those of emphasis, of code, and of links.
fn words(line: &str) -> String {
    let mut out = String::new();
    for (i, part) in line.split('`').enumerate() {
        if i % 2 == 1 {
            out += part;
            continue;
        }
        let signs: Vec<char> = part.chars().collect();
        let is_of_word =
            |at: Option<usize>| at.and_then(|at| signs.get(at)).is_some_and(|c| c.is_alphanumeric());
        let mut is_address = false;
        for (at, sign) in signs.iter().enumerate() {
            match sign {
                '*' | '[' => {}
                '_' if !(is_of_word(at.checked_sub(1)) && is_of_word(Some(at + 1))) => {}
                ']' if signs.get(at + 1) == Some(&'(') => is_address = true,
                ')' if is_address => is_address = false,
                _ if is_address => {}
                _ => out.push(*sign),
            }
        }
    }
    out
}

/// The paragraphs of some lines: a block of code is one, and an item of a list, and so are lines with none that is empty between them.
fn paragraphs(lines: &[&str]) -> Vec<Paragraph> {
    let mut found: Vec<Paragraph> = Vec::new();
    let (mut is_open, mut is_code) = (false, false);
    for line in lines {
        if line.starts_with("```") {
            is_code = !is_code;
            is_open = false;
            if is_code {
                found.push(Paragraph { lines: Vec::new(), form: Some(Form::Code) });
            }
        } else if is_code {
            found.last_mut().expect("a block is open").lines.push(line.trim_end().to_string());
        } else if line.trim().is_empty() {
            is_open = false;
        } else {
            let item = line.trim_start().strip_prefix("- ");
            if item.is_some() || !is_open {
                found.push(Paragraph { lines: Vec::new(), form: Some(Form::Prose) });
                is_open = true;
            }
            let own = words(item.unwrap_or(line)).trim().to_string();
            found.last_mut().expect("one is open").lines.push(own);
        }
    }
    found
}

/// The text by its sections. It gives them no numbers, so they have those of their order: the headings of the second level are 1, 2 and so on
/// from the first one behind the table of contents, and those below them 2.1 and 2.1.1. What comes before has its title for a name.
pub fn sections(text: &str) -> Rfc {
    let lines: Vec<&str> = text.lines().collect();
    let mut headings: Vec<(usize, usize, usize, String)> = Vec::new();
    let mut is_code = false;
    for (i, line) in lines.iter().enumerate() {
        is_code ^= line.starts_with("```");
        if !is_code && let Some((level, title, count)) = heading(line, lines.get(i + 1)) {
            headings.push((i, i + count, level, title));
        }
    }
    let ends = headings.iter().skip(1).map(|own| own.0).chain([lines.len()]);
    let mut counts: Vec<u32> = Vec::new();
    let mut sections = Vec::new();
    for ((line, first, level, title), end) in headings.iter().zip(ends) {
        let is_counted = !counts.is_empty() || *level == 2 && title != "Table of Contents";
        let mut name = title.clone();
        if is_counted {
            counts.resize(level - 1, 0);
            *counts.last_mut().expect("a level below the title") += 1;
            name = counts.iter().map(u32::to_string).collect::<Vec<_>>().join(".");
        }
        sections.push(Section {
            number: Number::parse(&name),
            name,
            title: title.clone(),
            line: *line,
            paragraphs: paragraphs(&lines[*first..end]),
            has_sections: false,
        });
    }
    let front = paragraphs(&lines[..headings.first().map_or(lines.len(), |own| own.0)]);
    Rfc { sections, missing: Vec::new(), renamed: Vec::new(), front }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR8, spec 062 FR18: the sections of a text have the numbers of their order, and their words come without the marks of Markdown.
    #[test]
    fn sections_have_the_numbers_of_their_order() {
        let text = "Title\n=====\n\n### Notices\n\nMay be _copied_.\n\nTable of Contents\n---\n- [A](#a)\n\nA\n---\n\nThe `a_b` of **all** [these](http://c) \
                    is *N*.\n- one\n- two\n\n### B\n#### C\n```c\nx = 1;\n\n### no heading\n```\n### D\nE\n---\n";
        let rfc = sections(text);
        let found: Vec<(&str, Vec<String>)> = rfc
            .sections
            .iter()
            .map(|section| (section.name.as_str(), section.paragraphs.iter().map(Paragraph::text).collect()))
            .collect();
        let own = |words: &[&str]| words.iter().map(|word| word.to_string()).collect::<Vec<_>>();
        assert_eq!(
            found,
            [
                ("Title", own(&[])),
                ("Notices", own(&["May be copied."])),
                ("Table of Contents", own(&["A"])),
                ("1", own(&["The a_b of all these is N.", "one", "two"])),
                ("1.1", own(&[])),
                ("1.1.1", own(&["x = 1;\n\n### no heading"])),
                ("1.2", own(&[])),
                ("2", own(&[])),
            ]
        );
    }
}
