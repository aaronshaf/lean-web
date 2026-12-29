#![forbid(unsafe_code)]
//! The pages of the OpenType specification, `external/opentype/<version>/`, read for their sections and their tables. The pages are not in
//! the repository: `fonts-tables take` has written into `spec-data/` what the library is made from, and the suites read them each time.

mod rows;

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};

pub use rows::{descriptions, digits, structures, values};

/// A page, by the name of its file.
pub struct Page {
    pub name: String,
    /// Its first heading.
    pub title: String,
    pub sections: Vec<Section>,
    pub tables: Vec<Table>,
}

/// What stands between two headings of a page.
pub struct Section {
    /// Its address in the page, as links have it: nothing for what stands before the first heading.
    pub address: String,
    pub title: String,
    pub blocks: Vec<Block>,
    /// Where its links lead, `gvar`, `chapter2#lookup-table` or `#overview`, each with its words.
    pub links: Vec<(String, String)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Block {
    /// A paragraph, or an item of a list.
    Text(String),
    /// An item of a list with numbers.
    Step(String),
    Code(String),
    Figure,
    /// A table, by its number on the page.
    Table(usize),
}

/// A table of a page.
pub struct Table {
    /// The line in italics before the table, or without one the heading it stands under: nothing for the title of the
    /// page.
    pub caption: String,
    pub columns: Vec<String>,
    pub rows: Vec<Vec<String>>,
}

/// The first column of an example that says where its numbers are, `4/2`, and not what bytes they have.
pub const PLACES: &str = "Offset/length";

impl Table {
    /// Where a column is, by one of its names.
    pub fn column(&self, names: &[&str]) -> Option<usize> {
        names.iter().find_map(|name| self.columns.iter().position(|column| column == name))
    }
}

/// All pages of a version, by their names.
pub fn pages(directory: &Path) -> Result<Vec<Page>> {
    let mut pages = Vec::new();
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    for entry in entries {
        let path = entry?.path();
        let Some(name) = path.file_stem().filter(|_| path.extension().is_some_and(|e| e == "md")) else {
            continue;
        };
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        pages.push(page(&name.to_string_lossy(), &text));
    }
    pages.sort_by(|a, b| a.name.cmp(&b.name));
    ensure!(!pages.is_empty(), "no pages in {}", directory.display());
    Ok(pages)
}

/// The version of the pages in a directory: its name.
pub fn version(directory: &Path) -> Result<String> {
    Ok(directory.file_name().context("a version has a name")?.to_string_lossy().into_owned())
}

/// A page from its Markdown.
pub fn page(name: &str, text: &str) -> Page {
    let mut lines: Vec<String> = Vec::new();
    let mut is_code = false;
    for line in without_header(text).lines() {
        is_code ^= line.trim_start().starts_with("```");
        match is_code {
            true => lines.push(line.to_string()),
            false => lines.extend(unfold(line)),
        }
    }
    let section = |address: String, title: String| Section { address, title, blocks: vec![], links: vec![] };
    let mut page = Page {
        name: name.to_string(),
        title: String::new(),
        sections: vec![section(String::new(), String::new())],
        tables: Vec::new(),
    };
    let mut addresses: BTreeMap<String, usize> = BTreeMap::new();
    let mut caption = String::new();
    let mut i = 0;
    while i < lines.len() {
        let line = &lines[i];
        i += 1;
        let own = page.sections.last_mut().expect("there is one from the start");
        let marks = line.bytes().take_while(|byte| *byte == b'#').count();
        // A caption that no table follows is a paragraph.
        let is_table = line.starts_with('|') && lines.get(i).is_some_and(|next| is_rule(next));
        if !is_table && !line.is_empty() && !caption.is_empty() {
            own.blocks.push(Block::Text(std::mem::take(&mut caption)));
        }
        if marks > 0 && line[marks..].starts_with(' ') {
            let title = plain(line[marks..].trim());
            let address = address(line[marks..].trim());
            let times = addresses.entry(address.clone()).or_default();
            let address = if *times == 0 { address } else { format!("{address}-{times}") };
            *times += 1;
            match page.title.is_empty() && marks == 1 {
                true => page.title = title,
                false => page.sections.push(section(address, title)),
            }
        } else if line.trim_start().starts_with("```") {
            let start = i;
            i += lines[start..].iter().take_while(|line| !line.trim_start().starts_with("```")).count();
            own.blocks.push(Block::Code(lines[start..i].join("\n")));
            i += 1;
        } else if is_table {
            let start = i + 1;
            i = start + lines[start..].iter().take_while(|line| line.starts_with('|')).count();
            own.blocks.push(Block::Table(page.tables.len()));
            own.links.extend(lines[start..i].iter().flat_map(|line| links(line)));
            page.tables.push(Table {
                caption: if caption.is_empty() { own.title.clone() } else { std::mem::take(&mut caption) },
                columns: cells(line),
                rows: lines[start..i].iter().map(|line| cells(line)).collect(),
            });
        } else if line.starts_with("![") {
            own.blocks.push(Block::Figure);
        } else {
            own.links.extend(links(line));
            let line = line.trim_start_matches('>').trim_start();
            // `*Header*` or `*Header:*`
            let italic =
                line.strip_prefix('*').and_then(|l| l.strip_suffix('*')).filter(|l| !l.contains('*'));
            match (italic, step(line)) {
                (Some(words), _) => caption = plain(words.trim_end_matches(':')),
                (None, Some(words)) => own.blocks.push(Block::Step(plain(words))),
                (None, None) if line.is_empty() => {}
                (None, None) => own.blocks.push(Block::Text(plain(line.trim_start_matches("- ")))),
            }
        }
    }
    if !caption.is_empty() {
        page.sections.last_mut().expect("there is one from the start").blocks.push(Block::Text(caption));
    }
    page
}

/// The text without the lines about the page that stand between `---`.
fn without_header(text: &str) -> &str {
    text.strip_prefix("---\n").and_then(|rest| rest.split_once("\n---\n")).map_or(text, |(_, page)| page)
}

/// What an item of a list with numbers says: `3. Apply …`
fn step(line: &str) -> Option<&str> {
    let digits = line.bytes().take_while(u8::is_ascii_digit).count();
    line[digits..].strip_prefix(". ").filter(|_| digits > 0)
}

/// The address that a heading has.
pub fn address(heading: &str) -> String {
    let kept = plain(heading).to_lowercase();
    kept.chars()
        .filter_map(|c| match c {
            ' ' => Some('-'),
            '-' | '_' => Some(c),
            c => c.is_alphanumeric().then_some(c),
        })
        .collect()
}

/// Where the links of a line lead that stay in the specification, each with its words.
fn links(line: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    for (at, _) in line.match_indices("](") {
        let Some((target, _)) = line[at + 2..].split_once(')') else { continue };
        let is_picture = line[..at].rfind('[').is_some_and(|open| line[..open].ends_with('!'));
        if is_picture || target.contains(['/', ':']) || target.is_empty() {
            continue;
        }
        let words = line[..at].rsplit('[').next().unwrap_or_default();
        found.push((target.to_string(), plain(words)));
    }
    found
}

/// A line as it is, or the lines of a row that has a table inside of a cell: that table comes first, and then the row.
fn unfold(line: &str) -> Vec<String> {
    let line = line.trim();
    if !line.contains("<br>|") {
        return vec![line.to_string()];
    }
    let mut lines = vec![String::new()];
    let mut outside = String::new();
    for part in line.split("<br>").map(str::trim) {
        match part.starts_with('|') && !outside.is_empty() {
            // The last row of the table inside has the end of the row outside.
            true => lines.push(part.strip_suffix(" | |").map_or(part.to_string(), |row| format!("{row} |"))),
            false => outside.push_str(part),
        }
    }
    lines.extend([String::new(), format!("{outside} |")]);
    lines
}

/// `|---|---|`
fn is_rule(line: &str) -> bool {
    line.starts_with('|')
        && line.contains('-')
        && line.bytes().all(|b| matches!(b, b'|' | b'-' | b':' | b' '))
}

/// The cells of a row of a table.
fn cells(line: &str) -> Vec<String> {
    let line = line.trim_matches('|').replace("\\|", "\u{1}");
    line.split('|').map(|cell| plain(&cell.replace('\u{1}', "|"))).collect()
}

/// The text without emphasis, links, escapes and the letters of notes.
fn plain(text: &str) -> String {
    // The words between types are in italics, with or without space around them.
    let text = text.replace("*or*", " or ").replace("*and*", " and ").replace("<br>", " ");
    let mut out = String::new();
    let mut rest = text.as_str();
    while let Some(c) = rest.chars().next() {
        rest = &rest[c.len_utf8()..];
        match c {
            // `\u{200b}` allows a break and is not seen.
            '*' | '\u{200b}' => {}
            // `^a^`
            '^' => rest = rest.split_once('^').map_or("", |(_, after)| after),
            '\\' => {
                if let Some(next) = rest.chars().next() {
                    out.push(next);
                    rest = &rest[next.len_utf8()..];
                }
            }
            // `[text](address)`; brackets without an address are the number of elements of an array
            '[' => match rest.find("](").zip(rest.find(')')) {
                Some((end, close)) if end < close && !rest[..end].contains(']') => {
                    out.push_str(&plain(&rest[..end]));
                    rest = &rest[close + 1..];
                }
                _ => out.push('['),
            },
            _ => out.push(c),
        }
    }
    let out = out.replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&").replace('\u{a0}', " ");
    out.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// A caption as a part of a case's name.
pub fn words(caption: &str) -> String {
    let word = |c: char| if c.is_whitespace() || c == '/' { '-' } else { c };
    if caption.is_empty() { "table".to_string() } else { caption.chars().map(word).collect() }
}

/// Tables of one kind with their captions, all of which are different: a second one with the same caption has ` (2)`
/// after it, unless its rows are the same.
pub struct Named<R>(pub Vec<Entry<R>>);

pub struct Entry<R> {
    pub name: String,
    pub rows: Vec<R>,
    /// The tables of the page that have it.
    pub tables: Vec<usize>,
}

impl<R> Default for Named<R> {
    fn default() -> Named<R> {
        Named(Vec::new())
    }
}

impl<R: PartialEq> Named<R> {
    /// Add the table number `at` of a page.
    pub fn add(&mut self, name: &str, rows: Vec<R>, at: usize) {
        let mut same = self.0.iter_mut().filter(|known| base(&known.name) == name);
        if let Some(known) = same.by_ref().find(|known| known.rows == rows) {
            known.tables.push(at);
            return;
        }
        let name = match self.0.iter().filter(|known| base(&known.name) == name).count() {
            0 => name.to_string(),
            n => format!("{name} ({})", n + 1).trim_start().to_string(),
        };
        self.0.push(Entry { name, rows, tables: vec![at] });
    }
}

/// A caption without the number of a repetition.
fn base(caption: &str) -> &str {
    let number = caption.rsplit_once(" (").filter(|(_, n)| {
        n.strip_suffix(')').is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
    });
    match number {
        Some((base, _)) => base,
        None if caption.starts_with('(') => "",
        None => caption,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR23: the tables of a page with their captions, and the one that is inside of a cell.
    #[test]
    fn a_page_gives_its_tables() {
        let text = "---\ntitle: x\n---\n# head - Font header table\n\n| Type | Name |\n| --- | --- |\n| uint16 | a |\n\n\
            ## Records\n\n*TableRecord:*\n\n| Type | Name |\n|---|---|\n| Tag | a \\| b |\n\n\
            Another one:\n\n| Mask | Name |\n| :--- | --- |\n| 0x01 | BOLD\u{200b}\\_1 ^a^ |\n\n\
            ### fsType\n\n| Format: | uint16 |\n| --- | --- |\n\
            | Description: | Flags: <br><br>| Bits | Mask |<br>| --- | --- |<br>| 8 | 0x0100 |<br>| 9 | 0x0200 | |\n\
            | Comments: | none |\n";
        let all: Vec<(String, Vec<String>, usize)> =
            page("head", text).tables.into_iter().map(|t| (t.caption, t.columns, t.rows.len())).collect();
        let table = |caption: &str, columns: [&str; 2], rows: usize| {
            (caption.to_string(), columns.map(str::to_string).to_vec(), rows)
        };
        assert_eq!(
            all,
            [
                table("", ["Type", "Name"], 1),
                table("TableRecord", ["Type", "Name"], 1),
                table("Records", ["Mask", "Name"], 1),
                table("fsType", ["Format:", "uint16"], 0),
                table("fsType", ["Bits", "Mask"], 2),
            ]
        );
        assert_eq!(page("head", text).tables[1].rows, [["Tag", "a | b"]]);
        assert_eq!(page("head", text).tables[2].rows, [["0x01", "BOLD_1"]]);
        assert_eq!(page("head", text).tables[4].rows, [["8", "0x0100"], ["9", "0x0200"]]);
    }

    /// spec 064 FR23: two tables under one caption are two, unless they are the same.
    #[test]
    fn captions_are_all_different() {
        let mut named = Named::default();
        for (at, (name, row)) in
            [("A", 1), ("A", 2), ("A", 1), ("", 3), ("", 4), ("A (b)", 5)].into_iter().enumerate()
        {
            named.add(name, vec![row], at);
        }
        let names: Vec<(&str, &[usize])> =
            named.0.iter().map(|entry| (entry.name.as_str(), &entry.tables[..])).collect();
        assert_eq!(names, [("A", &[0, 2][..]), ("A (2)", &[1]), ("", &[3]), ("(2)", &[4]), ("A (b)", &[5])]);
        assert_eq!((words("Bits/s of a"), words("")), ("Bits-s-of-a".to_string(), "table".to_string()));
    }
}
