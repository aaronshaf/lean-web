//! Pages in Bikeshed, which is HTML with Markdown in it: the JavaScript API as a proposal has it.

use crate::{Is, Paragraph, Section, markdown};

/// What is open while the lines of a page are read.
#[derive(Default)]
struct Page {
    found: Vec<Section>,
    /// The titles around what comes next, each with its level.
    titles: Vec<(usize, String)>,
    /// The lines of the paragraph that is open, and whether it is an algorithm.
    open: Vec<String>,
    is_steps: bool,
    /// How many `div`s are open. The page has them around its algorithms.
    depth: usize,
    /// Whether the line before was empty.
    is_apart: bool,
}

impl Page {
    fn close(&mut self) {
        let own = std::mem::take(&mut self.open).join(" ");
        self.add(if self.is_steps { Is::Algorithm } else { Is::Prose }, &plain(&own));
        self.is_steps = self.depth > 0;
    }

    fn add(&mut self, is: Is, words: &str) {
        let own = Paragraph::new(is, words);
        if let Some(last) = self.found.last_mut().filter(|_| !own.words.is_empty()) {
            last.paragraphs.push(own);
        }
    }

    fn heading(&mut self, level: usize, title: &str) {
        self.close();
        self.titles.retain(|(around, _)| *around < level);
        self.titles.push((level, Paragraph::new(Is::Prose, &plain(title)).words));
        let name = self.titles.iter().map(|(_, title)| title.as_str()).collect::<Vec<_>>().join(", ");
        self.found.push(Section { name, paragraphs: Vec::new() });
    }

    /// A line of prose or of steps. All that a `div` has is one algorithm, but for the notes that stand at its left, and so is a list with numbers.
    fn line(&mut self, line: &str) {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            // The steps of a list can have empty lines between them.
            if !self.is_steps {
                self.close();
            }
            self.is_apart = true;
            return;
        }
        let is_at_left = !line.starts_with(' ');
        let is_new = std::mem::take(&mut self.is_apart) || self.open.is_empty();
        if self.depth > 0 {
            let is_note = ["Note:", "NOTE:", "Issue:"].iter().any(|word| trimmed.starts_with(word));
            if is_at_left && is_new && (is_note || !self.is_steps) {
                self.close();
                self.is_steps = !is_note;
            }
        } else {
            let is_steps = is_number(trimmed) || self.is_steps && !is_at_left;
            if is_steps != self.is_steps || !is_steps && is_item(trimmed) {
                self.close();
                self.is_steps = is_steps;
            }
        }
        self.open.push(trimmed.to_string());
    }
}

/// Whether a line begins a step: `1. Let …`.
fn is_number(line: &str) -> bool {
    line.split_once(". ").is_some_and(|(n, _)| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

fn is_item(line: &str) -> bool {
    ["* ", "- ", "<li"].iter().any(|mark| line.starts_with(mark))
}

/// The sections of a page: its headings are those of HTML.
pub fn sections(text: &str) -> Vec<Section> {
    let mut page = Page { found: vec![Section::default()], ..Page::default() };
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        let trimmed = line.trim();
        let mut until = |end: &str| -> String {
            lines.by_ref().take_while(|line| !line.contains(end)).map(|line| format!("{line}\n")).collect()
        };
        if trimmed.starts_with("<pre") {
            page.close();
            let own = if trimmed.contains("</pre>") { String::new() } else { until("</pre>") };
            // The others say how the page is made: its links, its references.
            if trimmed.contains("idl") {
                page.add(Is::Interface, &own);
            }
        } else if trimmed.starts_with("<style") {
            until("</style>");
        } else if trimmed.starts_with("<!--") {
            if !trimmed.contains("-->") {
                until("-->");
            }
        } else if trimmed.starts_with("```") {
            page.close();
            let own = until("```");
            page.add(markdown::of_language(trimmed.trim_start_matches('`')), &own);
        } else if let Some((level, title)) = heading(trimmed) {
            page.heading(level, title);
        } else if trimmed.starts_with("<div") {
            page.close();
            page.depth += 1;
            page.is_steps = true;
        } else if trimmed == "</div>" {
            page.close();
            page.depth = page.depth.saturating_sub(1);
            page.is_steps = page.depth > 0;
        } else {
            page.line(line);
        }
    }
    page.close();
    page.found
}

/// `<h2 id="modules">Modules</h2>`, with its level.
fn heading(line: &str) -> Option<(usize, &str)> {
    let rest = line.strip_prefix("<h")?;
    let level = rest.chars().next()?.to_digit(10)?;
    let (_, inside) = rest.split_once('>')?;
    Some((usize::try_from(level).ok()?, inside.split("</h").next()?))
}

/// The words without Bikeshed's marks and those of Markdown: `[=list/append|Append=]` is what a reader sees, `Append`.
pub fn plain(text: &str) -> String {
    const MARKS: [(&str, &str); 3] = [("[=", "=]"), ("[$", "$]"), ("{{", "}}")];
    let mut out = String::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        let link = MARKS.iter().find_map(|(open, close)| {
            let inside = rest.strip_prefix(open)?;
            let end = inside.find(close).filter(|end| *end > 0)?;
            Some((shown(&inside[..end]), open.len() + end + close.len()))
        });
        let variable = || {
            let inside = rest.strip_prefix('|').filter(|rest| rest.starts_with(char::is_alphabetic))?;
            let end = inside.find('|').filter(|end| !inside[..*end].contains('('))?;
            Some((&inside[..end], end + 2))
        };
        match link.or_else(variable) {
            Some((shown, len)) => {
                out += shown;
                rest = &rest[len..];
            }
            None => {
                out.push(c);
                rest = &rest[c.len_utf8()..];
            }
        }
    }
    markdown::plain(&out)
}

/// What a link shows: what stands behind `|`, or the term without what it is for, `external-type/func`.
fn shown(inside: &str) -> &str {
    match inside.split_once('|') {
        Some((_, shown)) => shown.trim(),
        None => inside.rsplit_once('/').map_or(inside, |(_, term)| term).trim(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR4, spec 004 FR25: an algorithm of the JavaScript API is one paragraph with its introduction, a note is prose, and what the page is made with is
    /// nothing of it.
    #[test]
    fn drafts_of_the_api_have_sections() {
        let text = "<pre class='metadata'>\nTitle: X\n</pre>\n<style>\na { }\n</style>\n<h2 id=\"api\">The API</h2>\n\nSee [[WASM]].\n\nEach [=agent=] has:\n    * One.\n    * \\[[Two]] : 2\n\n\
                    <pre class=\"idl\">\ninterface M { };\n</pre>\n<!-- not\nhere -->\n<div algorithm=\"x\">\n  To <dfn method for=\"M\">read it</dfn> from |m|:\n\n    1. If <var ignore>v</var> [=is not an Object=], throw a {{TypeError}}.\n        \
                    1. [=list/Append=] |v|.\\[[A]] to [=external value|mem=].\n\nNote: It is\nso.\n</div>\n\n<h3 id=y>Get ( |n| )</h3>\n1. Perform [$Get$](|n|).\n    1. Stop.\n\n1. Return.\n\nThen.\n```js\nx\n```\n";
        let shown: Vec<String> = sections(text)
            .iter()
            .flat_map(|own| own.paragraphs.iter().map(|p| format!("{} | {:?} | {}", own.name, p.is, p.words)))
            .collect();
        assert_eq!(
            shown,
            [
                "The API | Prose | See [[WASM]].",
                "The API | Prose | Each agent has:",
                "The API | Prose | * One.",
                "The API | Prose | * [[Two]] : 2",
                "The API | Interface | interface M { };",
                "The API | Algorithm | To read it from m: 1. If v is not an Object, throw a TypeError. 1. Append v.[[A]] to mem.",
                "The API | Prose | Note: It is so.",
                "The API, Get ( n ) | Algorithm | 1. Perform Get(n). 1. Stop. 1. Return.",
                "The API, Get ( n ) | Prose | Then.",
                "The API, Get ( n ) | Example | x",
            ]
        );
    }
}
