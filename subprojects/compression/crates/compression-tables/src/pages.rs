//! What `docs/` and `DIFFERENCES.md` have about the texts of compressed formats: a page for each correction, a line in the list of the pages, and
//! an entry (spec 002 FR1, spec 010 FR7); and the lists of departures and of open points (spec 004 FR26). What they quote has to be in the text.

use std::path::Path;

use anyhow::{Context as _, Result};

use crate::DATA;

const PAGES: &str = "docs/spec-issues";
const DIFFERENCES: &str = "DIFFERENCES.md";
const DISAGREEMENTS: &str = "docs/disagreements.md";
const OPEN_POINTS: &str = "docs/open-points.md";

/// The section of `DIFFERENCES.md` that is about these texts.
const SECTION: &str = "Compression formats";

/// A piece of such a document that is about one text.
pub struct Quoted {
    /// The document, and what the piece begins with.
    pub at: String,
    /// The name of the text, `rfc1951`.
    pub text: String,
    pub quotations: Vec<String>,
}

/// The corrections that have a page, each with the name of its text.
fn corrections(root: &Path) -> Result<Vec<(String, String)>> {
    let mut found = Vec::new();
    let data = root.join(DATA);
    for text in std::fs::read_dir(&data).with_context(|| format!("reading {}", data.display()))? {
        let text = text?;
        let name = text.file_name().into_string().ok().context("the name of a text is no text")?;
        for version in std::fs::read_dir(text.path())? {
            let path = version?.path().join("corrections.txt");
            if path.is_file() {
                let own = rfc_text::corrections::names(&std::fs::read_to_string(&path)?);
                let own = own.with_context(|| path.display().to_string())?;
                found.extend(own.into_iter().filter_map(|one| one.page).map(|page| (page, name.clone())));
            }
        }
    }
    found.sort();
    Ok(found)
}

/// What the documents quote of a text, by the pieces that are about one.
pub fn quoted(root: &Path) -> Result<Vec<Quoted>> {
    let read =
        |path: &str| std::fs::read_to_string(root.join(path)).with_context(|| format!("reading {path}"));
    let mut found = Vec::new();
    for (page, text) in corrections(root)? {
        let at = format!("{PAGES}/{page}.md");
        let quotations = quotations(&read(&at)?);
        found.push(Quoted { at, text, quotations });
    }
    // An entry has its text in the title, a section of the departures too, and an open point in the first cell of its line.
    let differences = read(DIFFERENCES)?;
    let entries = section(&differences, SECTION).unwrap_or_default().split("\n### ").skip(1);
    let disagreements = read(DISAGREEMENTS)?;
    let departures = disagreements.split("\n## ").skip(1);
    let open_points = read(OPEN_POINTS)?;
    let points = open_points.lines().filter_map(|line| line.strip_prefix("| "));
    let all = entries.map(|piece| (DIFFERENCES, piece)).chain(departures.map(|piece| (DISAGREEMENTS, piece)));
    for (path, piece) in all.chain(points.map(|piece| (OPEN_POINTS, piece))) {
        let title = piece.lines().next().unwrap_or_default().split(" | ").next().unwrap_or_default();
        if let Some(text) = named(title) {
            found.push(Quoted { at: format!("{path}, {title}"), text, quotations: quotations(piece) });
        }
    }
    Ok(found)
}

/// The section of a document with this title.
fn section<'a>(document: &'a str, title: &str) -> Option<&'a str> {
    document.split("\n## ").find(|section| section.lines().next() == Some(title))
}

/// `rfc1951` of a title with `RFC 1951`, the first one that it names.
fn named(title: &str) -> Option<String> {
    let (_, rest) = title.split_once("RFC ")?;
    let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
    (!digits.is_empty()).then(|| format!("rfc{digits}"))
}

/// What a document quotes: between `“` and `”`, and in paragraphs whose lines begin with `>`.
fn quotations(document: &str) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    let mut block = String::new();
    for line in document.lines().chain([""]) {
        match line.strip_prefix('>') {
            Some(own) if !own.trim().is_empty() => block += &format!("{} ", own.trim()),
            _ if !block.is_empty() => found.push(std::mem::take(&mut block).trim().to_string()),
            _ => {}
        }
        if !line.starts_with('>') {
            let inside = line.split('“').skip(1).filter_map(|rest| rest.split_once('”'));
            found.extend(inside.map(|(own, _)| own.to_string()));
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    fn root() -> std::path::PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..")
    }

    /// spec 062 FR1, spec 002 FR1, spec 010 FR7: every correction has its page, its line in the list of the pages and its entry in
    /// `DIFFERENCES.md`, and no entry there is about another page.
    #[test]
    fn corrections_of_compression_have_a_page_and_an_entry() {
        let read = |path: &str| std::fs::read_to_string(root().join(path)).unwrap();
        let (list, differences) = (read(&format!("{PAGES}/README.md")), read(DIFFERENCES));
        let own = section(&differences, SECTION).unwrap();
        let mut entries: Vec<&str> = own
            .split(&format!("({PAGES}/"))
            .skip(1)
            .filter_map(|rest| rest.split_once(".md)"))
            .map(|(name, _)| name)
            .collect();
        entries.sort_unstable();
        let corrections = corrections(&root()).unwrap();
        for (page, _) in &corrections {
            assert!(root().join(format!("{PAGES}/{page}.md")).is_file(), "no page {page}");
            assert!(list.contains(&format!("\n| [{page}]({page}.md) | ")), "no line for {page}");
        }
        assert!(corrections.len() > 10, "{}", corrections.len());
        assert_eq!(entries, corrections.iter().map(|(page, _)| page.as_str()).collect::<Vec<_>>());
    }

    /// spec 062 FR1, spec 003 FR14, spec 004 FR26: the quotations of a document are found, with those in paragraphs of their own, and the text that each
    /// piece is about.
    #[test]
    fn documents_quote_their_texts() {
        let page = "It has “one thing” and “another”:\n\n> A paragraph\n> of two lines.\n>\n> And one.\n\nNo \"quotation\", and “an end";
        assert_eq!(quotations(page), ["one thing", "another", "A paragraph of two lines.", "And one."]);
        assert_eq!(named("More than 30 codes (RFC 1951 §3.2.7)").as_deref(), Some("rfc1951"));
        assert_eq!((named("GIF89a, appendix F"), named("RFC x")), (None, None));
        let found = quoted(&root()).unwrap();
        for (start, text) in [
            (PAGES, "rfc8878"),
            (DIFFERENCES, "rfc1951"),
            (DISAGREEMENTS, "rfc7932"),
            (OPEN_POINTS, "rfc1952"),
        ] {
            let is_one = |one: &&Quoted| one.at.starts_with(start) && one.text == text;
            assert!(found.iter().filter(is_one).any(|one| !one.quotations.is_empty()), "{start} {text}");
        }
    }
}
