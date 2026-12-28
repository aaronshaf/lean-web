//! `fonts/structures`: the structures of `subprojects/fonts/lean/` against the tables of the OpenType specification,
//! row by row (spec 064 FR23). A case is a structure of the standard, and one more asks for structures that the
//! standard does not have.
//!
//! What the standard says is read from its pages, `external/opentype/<version>/`, each time: for each table with types
//! and names the page, the caption and the rows. None of it is kept in the repository. The pages can be missing, for
//! their server has only the newest ones, and then a landing and the cycle say that they go without this suite.

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Inputs, Suite, Verdict};
use serde_json::{Value, json};

pub struct Structures;

impl Suite for Structures {
    fn name(&self) -> &str {
        "structures"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let directory = inputs.directory("opentype")?;
        let version = directory.file_name().context("a version has a name")?.to_string_lossy().into_owned();
        let mut cases = Vec::new();
        let mut names = Vec::new();
        let entries =
            std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
        for entry in entries {
            let path = entry?.path();
            let Some(page) = path.file_stem().filter(|_| path.extension().is_some_and(|e| e == "md")) else {
                continue;
            };
            let page = page.to_string_lossy();
            let text =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            for (caption, rows) in tables(&text) {
                names.push(json!([page, caption]));
                cases.push(Case {
                    id: format!("{version}/{page}/{}", words(&caption)),
                    request: json!({ "structure": [page, caption] }),
                    expected: json!(rows),
                });
            }
        }
        ensure!(!cases.is_empty(), "no structure on the pages of {}", directory.display());
        cases.push(Case {
            id: format!("{version}/all/none-is-made-up"),
            request: json!({ "structures": names }),
            expected: json!([]),
        });
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        if let Some(unknown) = answer.get("unknown") {
            return match *unknown == case.expected {
                true => Verdict::pass(),
                false => Verdict::fail(format!("the standard has no {unknown}")),
            };
        }
        let rows = |value: &Value| value.as_array().cloned().unwrap_or_default();
        let (here, standard) = (rows(&answer["rows"]), rows(&case.expected));
        match here.iter().zip(&standard).find(|(a, b)| a != b) {
            Some((a, b)) => Verdict::fail(format!("the row {a} is {b} in the standard")),
            None if here.len() != standard.len() => {
                Verdict::fail("it has not as many rows as in the standard")
            }
            None => Verdict::pass(),
        }
    }
}

/// A caption as a part of a case's name.
fn words(caption: &str) -> String {
    let word = |c: char| if c.is_whitespace() || c == '/' { '-' } else { c };
    if caption.is_empty() { "table".to_string() } else { caption.chars().map(word).collect() }
}

/// The tables of a page that describe a structure, each with its caption and its rows of a type and a name.
///
/// The caption is the line in italics before the table, or without one the heading it stands under: nothing for the
/// title of the page. A second table with the same caption has ` (2)` after it, unless its rows are the same.
fn tables(text: &str) -> Vec<(String, Vec<(String, String)>)> {
    let lines: Vec<&str> = text.lines().map(str::trim).collect();
    let mut found: Vec<(String, Vec<(String, String)>)> = Vec::new();
    let (mut heading, mut caption) = (String::new(), String::new());
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        i += 1;
        if let Some(title) = line.strip_prefix('#') {
            // The title of a page is its first heading.
            heading = if title.starts_with('#') {
                plain(title.trim_start_matches('#').trim())
            } else {
                String::new()
            };
            caption.clear();
        } else if line.starts_with('|') && lines.get(i).is_some_and(|next| is_rule(next)) {
            let columns = cells(line);
            let columns: Vec<&str> = columns.iter().map(String::as_str).collect();
            let start = i + 1;
            i = start + lines[start..].iter().take_while(|line| line.starts_with('|')).count();
            let has_names = match columns.as_slice() {
                ["Type", "Name" | "Field", ..] => true,
                ["Type", "Description"] => false,
                _ => {
                    caption.clear();
                    continue;
                }
            };
            let row = |line: &&str| -> (String, String) {
                let mut cells = cells(line).into_iter();
                let mut next = || cells.next().unwrap_or_default();
                (next(), if has_names { next() } else { String::new() })
            };
            let rows: Vec<(String, String)> = lines[start..i].iter().map(row).collect();
            let name = if caption.is_empty() { heading.clone() } else { std::mem::take(&mut caption) };
            let same: Vec<&(String, Vec<(String, String)>)> =
                found.iter().filter(|(known, _)| base(known) == name).collect();
            if same.iter().any(|(_, known)| *known == rows) {
                continue;
            }
            let name = match same.len() {
                0 => name,
                n => format!("{name} ({})", n + 1).trim_start().to_string(),
            };
            found.push((name, rows));
        } else if !line.is_empty() {
            // `*Header*` or `*Header:*`
            let italic = line.strip_prefix('*').and_then(|l| l.strip_suffix('*'));
            caption =
                italic.filter(|l| !l.contains('*')).map_or(String::new(), |l| plain(l.trim_end_matches(':')));
        }
    }
    found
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
    let text = text.replace("*or*", " or ").replace("*and*", " and ");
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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR23: the tables of a page with their captions, and nothing that is not a structure.
    #[test]
    fn a_page_gives_its_structures() {
        let page = "---\ntitle: x\n---\n# head - Font header table\n\nAll of the font.\n\n\
            | Type | Name | Description |\n| --- | --- | --- |\n| uint16 | majorVersion | Set to 1. |\n\
            | Offset16*or*Offset32 | offsets\u{200b}[*count*\\+1] ^a^ | see [loca](loca) |\n\n\
            ## Records\n\n*TableRecord:*\n\n| Type | Name | Description |\n|---|---|---|\n| Tag | tag | a \\| b |\n\n\
            Another one:\n\n| Type | Field | Description |\n| :--- | --- | --- |\n| uint8 | flags | |\n\n\
            *TableRecord:*\n\n| Type | Name | Description |\n|---|---|---|\n| Tag | tag | again |\n\n\
            *TableRecord*\n\n| Type | Name |\n|---|---|\n| Tag | other |\n\n\
            | Mask | Name | Description |\n|---|---|---|\n| 0x01 | BOLD | |\n";
        let row = |a: &str, b: &str| (a.to_string(), b.to_string());
        assert_eq!(
            tables(page),
            [
                (
                    String::new(),
                    vec![row("uint16", "majorVersion"), row("Offset16 or Offset32", "offsets[count+1]")]
                ),
                ("TableRecord".into(), vec![row("Tag", "tag")]),
                ("Records".into(), vec![row("uint8", "flags")]),
                ("TableRecord (2)".into(), vec![row("Tag", "other")]),
            ]
        );
        assert_eq!((base("A (2)"), base("(3)"), base("A (b)")), ("A", "", "A (b)"));
    }

    /// spec 064 FR23: a row that is missing, wrong or made up is a failure.
    #[test]
    fn a_wrong_row_fails() {
        let case =
            Case { id: "a".into(), request: json!({}), expected: json!([["uint16", "a"], ["Tag", "b"]]) };
        let is_right = |rows: Value| Structures.judge(&case, &json!({ "rows": rows })) == Verdict::pass();
        assert!(is_right(json!([["uint16", "a"], ["Tag", "b"]])));
        assert!(!is_right(json!([["uint16", "a"]])));
        assert!(!is_right(json!([["uint16", "a"], ["Tag", "c"]])));
        assert!(!is_right(json!([["uint16", "a"], ["Tag", "b"], ["Tag", "c"]])));
        assert!(!is_right(Value::Null));
    }
}
