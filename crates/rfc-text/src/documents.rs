//! What `docs/` and `DIFFERENCES.md` have about the texts of a sub-project: a page for each correction, a line in the list of the pages, and
//! an entry (spec 002 FR1, spec 010 FR7); the pages about other places of these texts; and the lists of departures and of open points (spec 004
//! FR26). What they quote has to be in the text.

use std::path::Path;

use anyhow::{Context as _, Result};

use crate::corrections;

const PAGES: &str = "docs/spec-issues";
const DIFFERENCES: &str = "DIFFERENCES.md";
/// The section there with what the pinned Node does otherwise than a standard: its entries are about texts of every sub-project (spec 021 DEC-12).
const NODE: &str = "Node";
const DISAGREEMENTS: &str = "docs/disagreements.md";
const OPEN_POINTS: &str = "docs/open-points.md";

/// Which texts they are about.
pub struct Documents {
    /// Where the corrections of the texts are, `<text>/<version>/corrections.txt`, from the root of the repository.
    pub data: &'static str,
    /// The section of `DIFFERENCES.md` that is about these texts.
    pub section: &'static str,
    /// The first text that a title names, by its name in `external.toml`.
    pub named: fn(&str) -> Option<String>,
}

/// A piece of such a document that is about one text.
pub struct Quoted {
    /// The document, and what the piece begins with.
    pub at: String,
    /// The name of the text, `rfc1951`.
    pub text: String,
    pub quotations: Vec<String>,
}

impl Documents {
    /// The corrections that have a page, each with the name of its text.
    pub fn corrections(&self, root: &Path) -> Result<Vec<(String, String)>> {
        let mut found = Vec::new();
        let data = root.join(self.data);
        for text in std::fs::read_dir(&data).with_context(|| format!("reading {}", data.display()))? {
            let text = text?;
            // Beside the texts stands which of their sections do not count (`units::scope`).
            if !text.file_type()?.is_dir() {
                continue;
            }
            let name = text.file_name().into_string().ok().context("the name of a text is no text")?;
            for version in std::fs::read_dir(text.path())? {
                let path = version?.path().join("corrections.txt");
                if path.is_file() {
                    let own = corrections::names(&std::fs::read_to_string(&path)?);
                    let own = own.with_context(|| path.display().to_string())?;
                    found.extend(own.into_iter().filter_map(|one| one.page).map(|page| (page, name.clone())));
                }
            }
        }
        found.sort();
        Ok(found)
    }

    /// The text that a page is about, by the line at its beginning that says it.
    fn about(&self, page: &str) -> Option<String> {
        page.lines().find_map(|line| line.strip_prefix("**Clause**: ")).and_then(self.named)
    }

    /// What is not there of the page, the line in the list of the pages and the entry in `DIFFERENCES.md` that every correction has, and the
    /// entries that are about no correction. A page has to say which text it is about: by that its quotations are compared.
    pub fn missing(&self, root: &Path) -> Result<Vec<String>> {
        let (list, differences) = (read(root, &format!("{PAGES}/README.md"))?, read(root, DIFFERENCES)?);
        let own = section(&differences, self.section).unwrap_or_default();
        let entries: Vec<&str> = own
            .split(&format!("({PAGES}/"))
            .skip(1)
            .filter_map(|rest| rest.split_once(".md)"))
            .map(|(name, _)| name)
            .collect();
        let corrections = self.corrections(root)?;
        let mut found = Vec::new();
        for (page, text) in &corrections {
            let path = format!("{PAGES}/{page}.md");
            if !root.join(&path).is_file() {
                found.push(format!("the correction `{page}` has no page in {PAGES}"));
            } else if self.about(&read(root, &path)?).as_ref() != Some(text) {
                found.push(format!("the page `{page}` has no line `**Clause**: …` that names {text}"));
            }
            if !list.contains(&format!("\n| [{page}]({page}.md) | ")) {
                found.push(format!("the page `{page}` has no line in {PAGES}/README.md"));
            }
            if entries.iter().filter(|entry| *entry == page).count() != 1 {
                found.push(format!(
                    "the correction `{page}` has not one entry in {DIFFERENCES}, {}",
                    self.section
                ));
            }
        }
        let is_one = |entry: &str| corrections.iter().any(|(page, _)| page == entry);
        let others = entries.iter().filter(|entry| !is_one(entry));
        found
            .extend(others.map(|entry| {
                format!("an entry in {DIFFERENCES} is about `{entry}`, which is no correction")
            }));
        Ok(found)
    }

    /// What the documents quote of a text, by the pieces that are about one: all pages, entries, departures and open points.
    pub fn quoted(&self, root: &Path) -> Result<Vec<Quoted>> {
        let mut found = Vec::new();
        // A page says at its beginning what it is about, whether the text is corrected for it or not.
        let mut pages: Vec<_> =
            std::fs::read_dir(root.join(PAGES))?.map(|file| Ok(file?.file_name())).collect::<Result<_>>()?;
        pages.sort();
        for name in pages {
            let at = format!("{PAGES}/{}", name.to_str().context("the name of a page is no text")?);
            let page = read(root, &at)?;
            if let Some(text) = self.about(&page) {
                found.push(Quoted { at, text, quotations: quotations(&page) });
            }
        }
        // An entry has its text in the title, a section of the departures too, and an open point in the first cell of its line.
        let differences = read(root, DIFFERENCES)?;
        let entries = [self.section, NODE].into_iter();
        let entries = entries
            .flat_map(|title| section(&differences, title).unwrap_or_default().split("\n### ").skip(1));
        let disagreements = read(root, DISAGREEMENTS)?;
        let departures = disagreements.split("\n## ").skip(1);
        let open_points = read(root, OPEN_POINTS)?;
        let points = open_points.lines().filter_map(|line| line.strip_prefix("| "));
        let all =
            entries.map(|piece| (DIFFERENCES, piece)).chain(departures.map(|piece| (DISAGREEMENTS, piece)));
        for (path, piece) in all.chain(points.map(|piece| (OPEN_POINTS, piece))) {
            let title = piece.lines().next().unwrap_or_default().split(" | ").next().unwrap_or_default();
            if let Some(text) = (self.named)(title) {
                let at = format!("{path}, {title}");
                found.push(Quoted { at, text, quotations: quotations(piece) });
            }
        }
        Ok(found)
    }
}

fn read(root: &Path, path: &str) -> Result<String> {
    std::fs::read_to_string(root.join(path)).with_context(|| format!("reading {path}"))
}

/// The section of a document with this title.
fn section<'a>(document: &'a str, title: &str) -> Option<&'a str> {
    document.split("\n## ").find(|section| section.lines().next() == Some(title))
}

/// `rfc1951` of a title with `RFC 1951`, the first one that it names.
pub fn rfc(title: &str) -> Option<String> {
    let (_, rest) = title.split_once("RFC ")?;
    let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
    (!digits.is_empty()).then(|| format!("rfc{digits}"))
}

/// What a document quotes: between `“` and `”`, in paragraphs whose lines begin with `>`, and what stands between two lines of three
/// backquotes that name no language, which is how a drawing or a definition is quoted.
fn quotations(document: &str) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    let mut block = String::new();
    // Whether a fence is open, and whether it is a quotation.
    let mut fence: Option<bool> = None;
    for line in document.lines().chain([""]) {
        if let Some(language) = line.strip_prefix("```") {
            fence = match fence {
                None => Some(language.is_empty()),
                Some(_) => None,
            };
        } else if let Some(is_quoted) = fence {
            if is_quoted {
                block += &format!("{} ", line.trim());
            }
            continue;
        }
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

    /// spec 069 FR1, spec 003 FR14, spec 004 FR26: the quotations of a document are found, with those in paragraphs of their own and in fences without
    /// a language.
    #[test]
    fn quotations_of_documents_are_found() {
        let page = "It has “one thing” and “another”:\n\n> A paragraph\n> of two lines.\n>\n> And one.\n\nNo \"quotation\", and “an end";
        assert_eq!(quotations(page), ["one thing", "another", "A paragraph of two lines.", "And one."]);
        let fences = "```\nstruct {\n  uint8 a;\n} “S”;\n```\n\n```js\nf(“x”);\n```\n“end”";
        assert_eq!(quotations(fences), ["struct { uint8 a; } “S”;", "end"]);
        assert_eq!(rfc("More than 30 codes (RFC 1951 §3.2.7)").as_deref(), Some("rfc1951"));
        assert_eq!((rfc("GIF89a, appendix F"), rfc("RFC x")), (None, None));
    }

    /// spec 069 FR1, spec 002 FR1, spec 010 FR7, spec 004 FR25: a correction without its page, its line or its entry is found, and so is an entry about another page.
    /// The list of what does not count stands beside the texts, and is none of them.
    /// What a page about no correction quotes is found too.
    #[test]
    fn what_a_correction_needs_is_there() {
        let root = std::env::temp_dir().join(format!("rfc-text-documents-{}", std::process::id()));
        let write = |path: &str, text: &str| {
            std::fs::create_dir_all(root.join(path).parent().unwrap()).unwrap();
            std::fs::write(root.join(path), text).unwrap();
        };
        write(
            "data/rfc1/2001/corrections.txt",
            "correction one-page (§1)\n    a\n  becomes\n    b\n\ncorrection two-page (§1)\n    c\n  becomes\n    d\n",
        );
        write("data/scope.txt", "rfc1 without 2: people do it\n");
        write("docs/spec-issues/one-page.md", "**Clause**: RFC 1, 2001, §1.\n\nIt has “a”.");
        write("docs/spec-issues/README.md", "\n| [one-page](one-page.md) | x |\n");
        write(
            "DIFFERENCES.md",
            "\n## Texts\n\n### A (RFC 1 §1)\n\n- “a” ([one-page](docs/spec-issues/one-page.md))\n\n### B (RFC 1 §2)\n\n([other](docs/spec-issues/other.md))\n\n## Others\n\n### C (RFC 1)\n\n“z”\n\n## Node\n\n### D (RFC 1 §3)\n\n- “f”\n",
        );
        write("docs/disagreements.md", "\n## RFC 1, a departure\n\n“b”\n");
        write("docs/open-points.md", "| RFC 1 §1 | “c” |\n| ES2026 | “y” |\n");
        let own = Documents { data: "data", section: "Texts", named: rfc };
        let missing = own.missing(&root).unwrap();
        let without = ["no page", "no line", "not one entry", "is about `other`"];
        assert!(
            missing.len() == 4 && missing.iter().zip(without).all(|(own, part)| own.contains(part)),
            "{missing:?}"
        );
        // One that does not say which text it is about, or names another one, would be compared with none.
        for clause in ["**Clauses**: RFC 1, 2001, §2.", "**Clause**: RFC 2, 2002, §2."] {
            write(
                "docs/spec-issues/two-page.md",
                &format!("{clause}\n\nIt has “what the text does not say”."),
            );
            assert!(own.missing(&root).unwrap()[0].contains("no line `**Clause**: …` that names rfc1"));
        }
        write("docs/spec-issues/two-page.md", "**Clause**: RFC 1, 2001, §2.\n\nIt has “d”.");
        write("docs/spec-issues/three-page.md", "**Clause**: §1 of another text.\n\nIt has “x”.");
        // One that corrects nothing.
        write("docs/spec-issues/zero-page.md", "**Clause**: RFC 1, 2001, §3.\n\nIt has “e”.");
        let quoted: Vec<String> =
            own.quoted(&root).unwrap().into_iter().flat_map(|one| one.quotations).collect();
        std::fs::remove_dir_all(&root).unwrap();
        assert_eq!(quoted, ["a", "d", "e", "a", "f", "b", "c"]);
    }
}
