//! The corrections that a publisher lists for a standard and has not made in it yet. NIST has a sheet for each standard, in the format of
//! Office Open XML, with a row for each, and the ITU a PDF for each.

use std::io::{Cursor, Read as _};
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use rfc_text::sections::Number;

use crate::document::{Document, Section};

/// The input with the sheets, each with the name of its text: `fips204.xlsx`.
pub const INPUT: &str = "nist-corrections";

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Correction {
    /// The day that it was found, as the sheet counts days; 0 where nothing says it.
    pub day: u32,
    /// The sections that it is about.
    pub sections: Vec<String>,
    pub issue: String,
    pub correction: String,
}

/// The corrections to a text, the oldest first; none where the publisher lists none.
pub fn read(directory: &Path, text: &str) -> Result<Vec<Correction>> {
    let path = directory.join(format!("{text}.xlsx"));
    if !path.is_file() {
        return Ok(vec![]);
    }
    let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
    of_a_sheet(bytes).with_context(|| format!("in {}", path.display()))
}

/// The erratum of the ITU to a text, by what it says and the figure that it replaces.
pub fn of_an_erratum(erratum: &Document, text: &Document) -> Result<Correction> {
    let lines = |document: &Document| -> Vec<(String, String)> {
        let of = |section: &Section| {
            let lines = section.blocks.iter().flat_map(|block| &block.lines);
            lines.map(|placed| (section.name.clone(), placed.line.text())).collect::<Vec<_>>()
        };
        document.sections.iter().flat_map(of).collect()
    };
    let is_caption = |line: &&(String, String)| line.1.starts_with("Figure ") && line.1.contains(" – ");
    let (issue, caption) = lines(erratum)
        .iter()
        .find(is_caption)
        .map(|(issue, caption)| (issue.clone(), caption.clone()))
        .context("an erratum without a figure, which nothing reads yet")?;
    let sections: Vec<String> =
        lines(text).into_iter().filter(|(_, line)| *line == caption).map(|(section, _)| section).collect();
    ensure!(sections.len() == 1, "the text has `{caption}` in {sections:?}");
    Ok(Correction { sections, issue, correction: caption, ..Correction::default() })
}

fn of_a_sheet(bytes: Vec<u8>) -> Result<Vec<Correction>> {
    let mut archive = zip::ZipArchive::new(Cursor::new(bytes)).context("it is no archive")?;
    let mut part = |name: &str| -> Result<String> {
        let mut text = String::new();
        archive.by_name(name).with_context(|| format!("it has no {name}"))?.read_to_string(&mut text)?;
        Ok(text)
    };
    let strings: Vec<String> =
        elements(&part("xl/sharedStrings.xml")?, "si").into_iter().map(text_of).collect();
    let sheet = part("xl/worksheets/sheet1.xml")?;
    let rows: Vec<Vec<String>> =
        elements(&sheet, "row").into_iter().map(|row| cells(row, &strings)).collect();
    let is_head = |row: &Vec<String>| row.first().is_some_and(|cell| cell.trim() == "Date Identified");
    let head = rows.iter().position(is_head).context("no row with the names of the columns")?;
    let mut found = Vec::new();
    for row in rows[head + 1..].iter().filter(|row| row.iter().any(|cell| !cell.trim().is_empty())) {
        let cell = |i: usize| {
            row.get(i).map(|cell| cell.split_whitespace().collect::<Vec<_>>().join(" ")).unwrap_or_default()
        };
        let day = cell(0).parse().with_context(|| format!("a row without a day: {row:?}"))?;
        found.push(Correction { day, sections: sections(&cell(1)), issue: cell(2), correction: cell(3) });
    }
    ensure!(!found.is_empty(), "it lists no correction");
    // Some sheets have the newest first. What comes later then keeps the numbers of what is there.
    found.sort_by_key(|correction| correction.day);
    Ok(found)
}

/// The sections that a place names: `Appendix A.3.3, which calls Appendix B.2.3`, `Sec. 2.5 and Sec. 7.5`.
fn sections(place: &str) -> Vec<String> {
    let mut found = Vec::new();
    let words: Vec<&str> = place.split_whitespace().collect();
    for (i, word) in words.iter().enumerate() {
        let word = word.trim_matches(|c: char| !c.is_ascii_alphanumeric());
        let is_after_sign = i > 0 && ["Sec.", "Section", "Appendix", "App."].contains(&words[i - 1]);
        if (word.contains('.') || is_after_sign)
            && Number::parse(word).is_some()
            && !found.contains(&word.to_string())
        {
            found.push(word.to_string());
        }
    }
    found
}

/// What stands in each element with this name, in their order.
fn elements<'a>(xml: &'a str, name: &str) -> Vec<&'a str> {
    let (open, close) = (format!("<{name}"), format!("</{name}>"));
    let mut found = Vec::new();
    let mut rest = xml;
    while let Some(at) = rest.find(&open) {
        rest = &rest[at + open.len()..];
        // `<row …>`, and not `<rows>`.
        if !rest.starts_with([' ', '>', '/']) {
            continue;
        }
        let Some(end) = rest.find('>') else { break };
        if rest[..end].ends_with('/') {
            continue;
        }
        let Some(length) = rest.find(&close) else { break };
        found.push(&rest[end + 1..length]);
        rest = &rest[length..];
    }
    found
}

/// The text of a string, which can be in several runs.
fn text_of(string: &str) -> String {
    const ENTITIES: [(&str, &str); 5] =
        [("&lt;", "<"), ("&gt;", ">"), ("&quot;", "\""), ("&apos;", "'"), ("&amp;", "&")];
    let whole = elements(string, "t").concat();
    ENTITIES.iter().fold(whole, |text, (entity, own)| text.replace(entity, own))
}

/// The cells of a row by their columns, `<c r="B14" t="s"><v>12</v></c>`, where `s` says that it is the number of a string.
fn cells(row: &str, strings: &[String]) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    for cell in row.split("<c ").skip(1) {
        let Some((head, body)) = cell.split_once('>') else { continue };
        let attribute = |name: &str| {
            let (_, rest) = head.split_once(&format!("{name}=\""))?;
            rest.split_once('"').map(|(value, _)| value)
        };
        let Some(column) =
            attribute("r").and_then(|place| place.bytes().next()).map(|b| usize::from(b - b'A'))
        else {
            continue;
        };
        let value = if head.ends_with('/') { None } else { elements(body, "v").first().copied() };
        let text = match (attribute("t"), value) {
            (Some("s"), Some(value)) => value.parse().ok().and_then(|i: usize| strings.get(i)).cloned(),
            (_, value) => value.map(str::to_string),
        };
        found.resize(found.len().max(column + 1), String::new());
        found[column] = text.unwrap_or_default();
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: the cells of a row by their columns, with the strings that they number, and which sections a place names.
    #[test]
    fn rows_are_read() {
        let strings = [
            "Sec. 2.5".to_string(),
            text_of("<r><t>a &lt; b</t></r><r><t xml:space=\"preserve\"> &amp;c</t></r>"),
        ];
        let row = r#"<c r="A14" s="3"><v>45555</v></c><c r="B14" t="s"><v>0</v></c><c r="C14"/><c r="D14" s="4" t="s"><v>1</v></c>"#;
        assert_eq!(cells(row, &strings), ["45555", "Sec. 2.5", "", "a < b &c"]);
        assert_eq!(elements("<rows><row a='1'>x</row><row/><row>y</row></rows>", "row"), ["x", "y"]);
        let named = |place: &str| sections(place).join(" ");
        assert_eq!(named("Appendix C.3.3 and what it needs of Appendix D.2.3"), "C.3.3 D.2.3");
        assert_eq!(named("Sec. 4 and App. C"), "4 C");
        assert_eq!((named("Various"), named("Sec. 3.2.2.1")), (String::new(), "3.2.2.1".to_string()));
    }
}
