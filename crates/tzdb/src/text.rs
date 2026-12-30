//! What a release of the database says, as units (spec 004 FR25). The lines of a source file are one table, which `zones` takes whole. The remarks in front of
//! them say what the file is and what its columns are, so they count by their sentences; those between the lines say where the data is from, and are one unit.
//! The page `theory.html`, which says what the database is and is not, counts by its sentences under each heading.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use notation::whatwg::{self, Element, Node};
use units::sentences::{Form, Passage};
use units::{Counted, Kind, Said, Unit};

use crate::zones;

/// The name of the input, and the directory in it with the files of the release.
const INPUT: &str = "tzdb";
const FILES: &str = "tzdata";

/// The page about the database.
const PAGE: &str = "theory.html";

/// The files with lines, besides those that `zones` reads.
const OTHER_TABLES: [&str; 5] =
    ["zone1970.tab", "zonenow.tab", "iso3166.tab", "leapseconds", "leap-seconds.list"];

/// The files with nothing but words.
const WORDS: [&str; 3] = ["NEWS", "README", "calendars"];

/// The units of the database, if it is one of the inputs.
pub fn read(inputs: &[(String, PathBuf)]) -> Result<Vec<Counted>> {
    let mut found = Vec::new();
    for (name, directory) in inputs {
        ensure!(name == INPUT, "{name} is no text that this program reads");
        let of = |file: &str, units| Counted {
            text: INPUT.to_string(),
            cited: INPUT.to_string(),
            file: format!("{FILES}/{file}"),
            units,
        };
        for file in zones::FILES {
            found.push(of(file, table(file, &text(directory, file)?, None)));
        }
        for file in OTHER_TABLES {
            found.push(of(file, table(file, &text(directory, file)?, Some("a table"))));
        }
        for file in WORDS {
            found.push(of(
                file,
                vec![said(file, Kind::Prose, Some("somebody to look at it"), Passage::default())],
            ));
        }
        // The generator holds the version to the one that is pinned.
        found.push(of(zones::VERSION, vec![said(zones::VERSION, Kind::Table, None, Passage::default())]));
        let sections = sections(&text(directory, PAGE)?)?.into_iter();
        let sections = sections.map(|(name, passage)| said(&name, Kind::Prose, None, passage));
        found.push(of(PAGE, sections.collect()));
    }
    Ok(found)
}

fn text(directory: &Path, file: &str) -> Result<String> {
    let path = directory.join(FILES).join(file);
    std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
}

fn said(name: &str, kind: Kind, waits: Option<&str>, passage: Passage) -> Said {
    let waits = waits.into_iter().map(str::to_string).collect();
    let unit = Unit { text: INPUT.to_string(), unit: name.to_string(), kind, waits, ..Unit::default() };
    Said { unit, section: name.to_string(), passage, ..Said::default() }
}

/// The units of a file with lines: these, the remarks in front of them, and those between them.
fn table(name: &str, text: &str, waits: Option<&str>) -> Vec<Said> {
    let is_remark = |line: &&str| line.trim().is_empty() || line.starts_with('#');
    let first = text.lines().take_while(is_remark).count();
    let mut found = vec![said(&format!("{name}.lines"), Kind::Table, waits, Passage::default())];
    found.push(said(&format!("{name}.head"), Kind::Prose, None, head(text.lines().take(first))));
    let between = text.lines().skip(first).filter(|line| line.starts_with('#') && !zones::is_a_line(line));
    let between: Vec<&str> = between.map(|line| line.trim_start_matches('#').trim()).collect();
    if between.iter().any(|line| !line.is_empty()) {
        let mut passage = Passage::without_convention();
        passage.push(&between.join(" "), Form::Code);
        found.push(said(&format!("{name}.remarks"), Kind::Prose, None, passage));
    }
    found
}

/// The remarks in front of the lines. An empty one ends a paragraph, a number begins one, and the names of columns are apart by tabs.
fn head<'a>(lines: impl Iterator<Item = &'a str>) -> Passage {
    let mut passage = Passage::without_convention();
    let mut open: Vec<&str> = Vec::new();
    let mut close = |open: &mut Vec<&str>| {
        if !open.is_empty() {
            passage.push(&open.join(" "), Form::Prose);
            open.clear();
        }
    };
    let mut columns: Vec<&str> = Vec::new();
    for line in lines {
        let own = line.trim_start_matches('#').trim();
        let number = own.split_once(". ").map_or("", |(number, _)| number);
        let is_item =
            own.starts_with("- ") || !number.is_empty() && number.bytes().all(|b| b.is_ascii_digit());
        if own.is_empty() || is_item {
            close(&mut open);
        }
        if own.contains('\t') || own.ends_with('-') && !own.contains(' ') {
            close(&mut open);
            columns.push(own);
        } else if !own.is_empty() {
            open.push(own);
        }
    }
    close(&mut open);
    if !columns.is_empty() {
        passage.push(&columns.join(" "), Form::Notation);
    }
    passage
}

/// The elements of the page that end a paragraph, and begin one.
const BLOCKS: [&str; 16] = [
    "p", "ul", "ol", "li", "dl", "dt", "dd", "pre", "table", "tr", "td", "th", "hr", "footer", "main", "div",
];

/// The sections of the page by the ids of their headings, each with its paragraphs; what is in front of the first is `theory.html`. The list of the sections at
/// the beginning (`nav`) has only their headings again.
fn sections(page: &str) -> Result<Vec<(String, Passage)>> {
    let root = whatwg::page(page)?;
    let body = element(&root, "body").context("a page without a body")?;
    let mut found = vec![(PAGE.to_string(), Passage::without_convention())];
    let mut open = String::new();
    walk(body, Form::Prose, &mut open, &mut found);
    close(&mut open, Form::Prose, &mut found);
    found.retain(|(_, passage)| !passage.is_empty());
    Ok(found)
}

fn element<'a>(of: &'a Element, name: &str) -> Option<&'a Element> {
    of.children.iter().find_map(|child| match child {
        Node::Element(own) if own.name == name => Some(own),
        Node::Element(own) => element(own, name),
        Node::Text(_) => None,
    })
}

fn close(open: &mut String, form: Form, found: &mut [(String, Passage)]) {
    if let Some((_, passage)) = found.last_mut().filter(|_| !open.trim().is_empty()) {
        passage.push(open, form);
    }
    open.clear();
}

fn walk(of: &Element, form: Form, open: &mut String, found: &mut Vec<(String, Passage)>) {
    for child in &of.children {
        let own = match child {
            Node::Text(words) => {
                open.push_str(words);
                continue;
            }
            Node::Element(own) => own,
        };
        match own.name.as_str() {
            "nav" => {}
            "h1" | "h2" | "h3" => {
                close(open, form, found);
                let id = own.attribute("id");
                if !id.is_empty() {
                    found.push((id.to_string(), Passage::without_convention()));
                }
            }
            name if BLOCKS.contains(&name) => {
                close(open, form, found);
                let form = if name == "pre" { Form::Notation } else { Form::Prose };
                walk(own, form, open, found);
                close(open, form, found);
            }
            _ => walk(own, form, open, found),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parts(passage: &Passage) -> Vec<(Form, &str)> {
        passage.parts()
    }

    /// spec 004 FR25: the lines of a file are a table, the remarks in front of them say how they are read, and those between them are one unit. A line for those who
    /// take from `backzone` what `zone.tab` names is no remark.
    #[test]
    fn a_file_has_lines_and_remarks() {
        let file = "# Hats\n#\n# Lines are hats.  Columns\n# are these:\n# 1. The hat.\n# 2. Its age, if it\n#    has one.\n#\n#hat-\n#code\tage\n\nH1\t1\n# From Ann: it is\n\
                    # old.\n#PACKRATLIST zone.tab Link A B\nH2\t2\n#\n# She must know.\n";
        let all = table("hats", file, None);
        let names: Vec<&str> = all.iter().map(|own| own.unit.unit.as_str()).collect();
        assert_eq!(names, ["hats.lines", "hats.head", "hats.remarks"]);
        assert!(all[0].unit.kind == Kind::Table && all[0].unit.waits.is_empty() && all[0].passage.is_empty());
        let head = [
            (Form::Prose, "Hats"),
            (Form::Prose, "Lines are hats."),
            (Form::Prose, "Columns are these:"),
            (Form::Prose, "1."),
            (Form::Prose, "The hat."),
            (Form::Prose, "2."),
            (Form::Prose, "Its age, if it has one."),
            (Form::Notation, "hat- code age"),
        ];
        assert_eq!(parts(&all[1].passage), head);
        assert_eq!(parts(&all[2].passage), [(Form::Code, "From Ann: it is old. She must know.")]);
        assert_eq!(table("hats", "# Hats\nH1\t1\n", Some("a table")).len(), 2);
    }

    /// spec 004 FR25: the page has sections by the ids of its headings, and in them the sentences of its paragraphs, also of those in lists.
    #[test]
    fn a_page_has_sections() {
        let page = "<!DOCTYPE html><html><head><title>Hats</title></head><body><main><h1>Hats</h1><nav><ul><li>A</li></ul></nav>\n<p>One. Two\n<code>x</code>.</p>\
                    <h2 id=\"a\">A</h2><ul><li>First: <ul><li>Inside.</li></ul> Behind.</li></ul><pre>TZ='A'</pre><h3 id=\"b\">B</h3><h2 id=\"c\">C</h2><dl><dt>D</dt><dd>E</dd></dl></main></body></html>";
        let found = sections(page).unwrap();
        let names: Vec<&str> = found.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, ["theory.html", "a", "c"]);
        assert_eq!(parts(&found[0].1), [(Form::Prose, "One."), (Form::Prose, "Two x.")]);
        let own = [
            (Form::Prose, "First:"),
            (Form::Prose, "Inside."),
            (Form::Prose, "Behind."),
            (Form::Notation, "TZ='A'"),
        ];
        assert_eq!(parts(&found[1].1), own);
        assert_eq!(parts(&found[2].1), [(Form::Prose, "D"), (Form::Prose, "E")]);
    }
}
