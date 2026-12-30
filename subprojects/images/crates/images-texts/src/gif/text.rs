//! GIF89a as sections with paragraphs, as `rfc_text::reading` reads them. The text has pages of 66 lines, each with its number in the first one, so a paragraph,
//! a table or a drawing can go on behind a page.
//!
//! - A drawing is the title of its columns, a box of bytes, and what stands beside it; one that goes on in the next box after an empty line is one.
//! - `iv) Color Resolution - …` begins an item, and `b. Required Version.` a part of a section. Both begin a paragraph where they stand.
//!
//! Its words may not be in the repository (spec 003 FR14), so nothing here has more of them than names.

use anyhow::{Context as _, Result, ensure};
use rfc_text::pages::{Paragraph, indentation};
use rfc_text::{Number, Rfc, Section};
use units::sentences::Form;

/// How many lines a page has, and in which column its number ends.
const PAGE: usize = 66;
const MARGIN: usize = 74;

/// Whether a line is the number of a page: digits that end where all of them do.
fn number_of_a_page(line: &str) -> Option<usize> {
    let number = line.trim_start();
    (line.len() == MARGIN && !number.is_empty()).then(|| number.parse().ok()).flatten()
}

/// Whether a line is a part of a drawing: of its box, or beside it.
fn is_drawn(line: &str) -> bool {
    let line = line.trim_start();
    let is_side = |text: &str| {
        text.starts_with("+-") || text.starts_with("+=") || text.starts_with('|') || text.starts_with("/  ")
    };
    is_side(line) || line.split_once(char::is_whitespace).is_some_and(|(_, rest)| is_side(rest.trim_start()))
}

/// What a line begins with that is the mark of an item: `iv) `, `b. `, `2. `, `- `, or that of a rule of the grammar.
fn begins_an_item(line: &str) -> bool {
    let text = line.trim_start();
    let Some((first, rest)) = text.split_once(' ') else { return false };
    let is_roman = |mark: &str| !mark.is_empty() && mark.chars().all(|c| "ivx".contains(c));
    let is_mark = first == "-"
        || first.strip_suffix(')').is_some_and(is_roman)
        || first.strip_suffix('.').is_some_and(|mark| {
            mark.len() == 1 && mark.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
        });
    is_mark && !rest.trim().is_empty()
}

/// The lines of the text without its pages: whether each stands right behind a break, too.
fn lines(text: &str) -> Result<Vec<(String, bool)>> {
    let all: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    let mut expected = 1;
    for (i, line) in all.iter().enumerate() {
        match number_of_a_page(line) {
            Some(number) if (i + 1) % PAGE == 1 => {
                ensure!(number == expected, "page {number} stands where page {expected} should");
                expected += 1;
                out.push((String::new(), true));
            }
            _ => out.push((line.trim_end().to_string(), false)),
        }
    }
    ensure!(expected > 30, "only {expected} pages");
    Ok(out)
}

/// Whether a paragraph that ends with a line before a page goes on with the first line behind it. One that begins with `NOTE :` is a new one, and so is one that stands
/// further to the left.
fn goes_on(before: &str, after: &str) -> bool {
    let is_open = !before.ends_with(['.', ':', ')', '>']) || is_drawn(before) && is_drawn(after);
    let is_note = after.trim_start().starts_with("NOTE :");
    let is_left = indentation(after) < indentation(before) && !is_drawn(before);
    is_open && !is_note && !is_left && !begins_an_item(after) && title(after).is_none()
}

/// A title of a section: `22. Table Based Image Data.`, or of an appendix, `F. Variable-Length-Code LZW Compression.`, in the first column.
fn title(line: &str) -> Option<(Number, String)> {
    let (number, title) = line.split_once(". ")?;
    let is_title =
        title.starts_with(|c: char| c.is_ascii_uppercase()) && title.ends_with('.') && !title.contains("...");
    let is_number = number.len() < 3 && number.chars().all(|c| c.is_ascii_digit() || c.is_ascii_uppercase());
    (is_title && is_number)
        .then(|| Some((Number::parse(number)?, title.trim_end_matches('.').to_string())))
        .flatten()
}

/// The text by its sections.
pub fn read(text: &str) -> Result<Rfc> {
    let mut lines = lines(text)?;
    // The paragraphs, as lines, with no empty one for a page that one of them goes over.
    let mut i = 0;
    while i < lines.len() {
        if lines[i].1 {
            let first = (0..i).rev().find(|own| !lines[*own].0.is_empty());
            let next = (i..lines.len()).find(|own| !lines[*own].0.is_empty());
            if let (Some(first), Some(next)) = (first, next)
                && goes_on(&lines[first].0, &lines[next].0)
            {
                lines.drain(first + 1..next);
                i = first;
            } else {
                lines[i].1 = false;
            }
        }
        i += 1;
    }
    // The first page has rules of its own. The title and the table of contents on the next ones have none.
    let mut sections: Vec<Section> = vec![Section {
        name: "cover".to_string(),
        number: None,
        title: "Cover Sheet".to_string(),
        line: 0,
        paragraphs: Vec::new(),
        has_sections: false,
    }];
    let mut is_front = false;
    let mut front: Vec<Paragraph> = Vec::new();
    let mut open: Vec<String> = Vec::new();
    let mut close = |open: &mut Vec<String>, sections: &mut Vec<Section>, is_front: bool| {
        let lines = std::mem::take(open);
        if lines.is_empty() {
            return;
        }
        // The names of the parts of a byte stand below its drawing.
        let is_drawing =
            lines.iter().any(|line| is_drawn(line)) || lines[0].trim_start().starts_with("<Packed Fields>");
        let form = if is_drawing { Form::Notation } else { Form::Prose };
        let last = sections.last_mut().filter(|_| !is_front);
        let paragraphs = last.map_or(&mut front, |section| &mut section.paragraphs);
        // A drawing of several boxes with empty lines between them is one, with the names below it.
        let goes_on = paragraphs.last_mut().filter(|last| last.form == Some(Form::Notation) && is_drawing);
        match goes_on {
            Some(last) => {
                last.lines.push(String::new());
                last.lines.extend(lines);
            }
            None => paragraphs.push(Paragraph { lines, form: Some(form) }),
        }
    };
    for (i, (line, _)) in lines.iter().enumerate() {
        if i == PAGE {
            close(&mut open, &mut sections, is_front);
            is_front = true;
        }
        // The table of contents has the names of all sections, with dots behind them, and no numbers.
        let is_alone = lines.get(i + 1).is_none_or(|(next, _)| next.is_empty());
        if is_alone
            && let Some((number, name)) = title(line)
            && sections
                .last()
                .is_none_or(|last| last.number.as_ref().is_none_or(|own| own.is_followed_by(&number)))
        {
            close(&mut open, &mut sections, is_front);
            is_front = false;
            let line = sections.len();
            sections.push(Section {
                name: number.to_string(),
                number: Some(number),
                title: name,
                line,
                paragraphs: Vec::new(),
                has_sections: false,
            });
            continue;
        }
        if line.is_empty() || line == "Appendix" || line.trim_start().starts_with("Cover Sheet for") {
            close(&mut open, &mut sections, is_front);
            continue;
        }
        if begins_an_item(line) && open.iter().all(|line| !is_drawn(line)) {
            close(&mut open, &mut sections, is_front);
        }
        open.push(line.clone());
    }
    close(&mut open, &mut sections, is_front);
    let numbered = || sections.iter().filter(|section| section.number.is_some());
    let names: Vec<&str> = numbered().map(|section| section.name.as_str()).collect();
    ensure!(names.len() == 34, "the text has 27 sections and 7 appendices, and these are read: {names:?}");
    ensure!(sections[0].paragraphs.len() == 8, "the cover sheet has {} parts", sections[0].paragraphs.len());
    let contents = contents(&front)?;
    let titles: Vec<&str> = numbered().map(|section| section.title.as_str()).collect();
    ensure!(contents == titles, "the table of contents has {contents:?}, and the sections are {titles:?}");
    Ok(Rfc { sections, missing: Vec::new(), renamed: Vec::new(), front })
}

/// The titles in the table of contents: `Data Sub-blocks........  5`.
fn contents(front: &[Paragraph]) -> Result<Vec<String>> {
    let lines = front.iter().flat_map(|paragraph| &paragraph.lines);
    let lines = lines.filter(|line| line.contains("....."));
    lines
        .map(|line| {
            let (title, rest) = line.split_once("...").context("it has dots")?;
            let page = rest.trim_start_matches('.').trim();
            ensure!(page.parse::<usize>().is_ok(), "`{page}` is no number of a page");
            Ok(title.trim().to_string())
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR18: a paragraph, a drawing and a list go on behind a page, and items, notes and titles do not.
    #[test]
    fn paragraphs_go_on_behind_a_page() {
        for (before, after, is_one) in [
            ("a color that", "is there", true),
            ("so it is.", "So it goes", false),
            ("      a color that", "      b. Required", false),
            ("      a color that", "      ii) Other - it", false),
            ("  5  |               |", "     +---------------+", true),
            ("                          Of a color", "NOTE : This", false),
            ("    a color that", "  is there", false),
            ("a color that", "27. Trailer.", false),
        ] {
            assert_eq!(goes_on(before, after), is_one, "{before} {after}");
        }
        assert_eq!(number_of_a_page(&format!("{:>74}", 12)), Some(12));
        assert_eq!(number_of_a_page(&format!("{:>73}", 12)), None);
    }

    /// spec 066 FR18: titles have a number and end with a full stop, and lines of drawings have a box or stand beside one.
    #[test]
    fn titles_and_drawings_are_told_from_lines() {
        let title = |line: &str| title(line).map(|(number, title)| format!("{number} {title}"));
        assert_eq!(title("22. Table Based Image Data.").as_deref(), Some("22 Table Based Image Data"));
        assert_eq!(title("F. Variable-Length LZW.").as_deref(), Some("F Variable-Length LZW"));
        for line in ["1. The Code Size - Define", "Trailer.....  23", "22. table.", "122. Table."] {
            assert_eq!(title(line), None, "{line}");
        }
        for (line, own) in [
            ("     +---------------+", true),
            ("  0  |               |       Block Size", true),
            ("255  |               |", true),
            ("     /               /       Image Data", true),
            ("  the size | and more", false),
            ("Color / Width", false),
        ] {
            assert_eq!(is_drawn(line), own, "{line}");
        }
        assert!(["iv) Width - so", "b. Required", "- Include", "2. The end"].into_iter().all(begins_an_item));
        assert!(["so) it is", "(a) b", "10. Four"].into_iter().all(|line| !begins_an_item(line)));
    }
}
