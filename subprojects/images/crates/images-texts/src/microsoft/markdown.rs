//! Microsoft's pages in Markdown, with the HTML in it, as sections with paragraphs, as `rfc_text::reading` reads them.
//!
//! - A page is called by its title, `BITMAPINFOHEADER` or `Bitmap_Storage`, and what stands under a heading in it by that behind a dot: `BITMAPINFOHEADER.biSize`, `BITMAPINFOHEADER.remarks`.
//! - A table is drawn in a box (`crate::table`), whichever way it is written. One that says what each value means has the values alone, and a paragraph behind it for each meaning, `BI_RGB: An uncompressed
//!   format.`: a program reads the values, and the meanings are sentences like all others. Code stays as it is.
//! - An item of a list is a paragraph. The marks of emphasis and links are gone, and their words are there.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::pages::Paragraph;
use rfc_text::{Rfc, Section};
use units::sentences::Form;

use crate::table::{Row, Table};

/// How characters are written that HTML has a use for.
const NAMED: [(&str, &str); 5] =
    [("&lt;", "<"), ("&gt;", ">"), ("&nbsp;", " "), ("&quot;", "\""), ("&amp;", "&")];

/// The words of a piece of text without its marks: elements that are a part of a line, emphasis, links, and `\` before a sign.
fn words(text: &str) -> Result<String> {
    let mut out = String::new();
    let signs: Vec<char> = text.chars().collect();
    let mut i = 0;
    while i < signs.len() {
        match signs[i] {
            '\\' if signs.get(i + 1).is_some_and(char::is_ascii_punctuation) => {
                out.push(signs[i + 1]);
                i += 1;
            }
            '`' | '*' => {}
            '<' if signs.get(i + 1).is_some_and(|c| c.is_ascii_alphabetic() || *c == '/') => {
                let end = signs[i..].iter().position(|c| *c == '>').context("an element without an end")?;
                let name: String = signs[i + 1..i + end].iter().take_while(|c| !c.is_whitespace()).collect();
                let name = name.trim_matches('/').to_string();
                ensure!(
                    [
                        "a", "b", "i", "sup", "span", "br", "dl", "dt", "div", "p", "ul", "li", "td", "th",
                        "tr"
                    ]
                    .contains(&name.as_str()),
                    "nobody knows the element `{name}` in `{text}`"
                );
                // What stands in several lines of a cell is several words.
                if !["a", "b", "i", "sup"].contains(&name.as_str()) {
                    out.push(' ');
                }
                i += end;
            }
            // A picture has the words that say what it shows.
            '!' if signs.get(i + 1) == Some(&'[') => {}
            '[' => {}
            ']' if signs.get(i + 1) == Some(&'(') => {
                // An address can have parentheses.
                let mut depth = 0;
                let end = signs[i + 1..].iter().position(|c| {
                    depth += i32::from(*c == '(') - i32::from(*c == ')');
                    depth == 0
                });
                i += 1 + end.with_context(|| format!("a link without an end in `{text}`"))?;
            }
            ']' => {}
            sign => out.push(sign),
        }
        i += 1;
    }
    let out = NAMED.iter().fold(out, |out, (name, sign)| out.replace(name, sign));
    Ok(out.split_whitespace().collect::<Vec<_>>().join(" "))
}

/// A table of HTML, `<table>` to `</table>`.
fn table_of_elements(text: &str) -> Result<Vec<Paragraph>> {
    let mut rows = Vec::new();
    for row in text.split("<tr>").skip(1) {
        let (row, _) = row.split_once("</tr>").context("a row without an end")?;
        let mut cells = Vec::new();
        let mut is_title = false;
        for (sign, end) in [("<th>", "</th>"), ("<td>", "</td>")] {
            for cell in row.split(sign).skip(1) {
                let (cell, _) = cell.split_once(end).context("a cell without an end")?;
                cells.push(words(cell)?);
                is_title = sign == "<th>";
            }
        }
        rows.push(Row::of(is_title, &cells.iter().map(String::as_str).collect::<Vec<_>>()));
    }
    drawn(rows)
}

/// A table of Markdown: `| Value | Meaning |` with a line of `|---|---|` below its titles.
fn table_of_lines(lines: &[&str]) -> Result<Vec<Paragraph>> {
    let [titles, line, rest @ ..] = lines else { bail!("a table has two lines at least") };
    ensure!(line.chars().all(|c| "|-: ".contains(c)), "`{line}` is no line below titles");
    let row = |line: &str, is_title: bool| -> Result<Row> {
        let inside = line
            .trim()
            .strip_prefix('|')
            .and_then(|own| own.strip_suffix('|'))
            .context("a row without sides")?;
        let cells = inside.split('|').map(words).collect::<Result<Vec<_>>>()?;
        Ok(Row::of(is_title, &cells.iter().map(String::as_str).collect::<Vec<_>>()))
    };
    let rest = rest.iter().map(|line| row(line, false)).collect::<Result<Vec<_>>>()?;
    drawn([vec![row(titles, true)?], rest].concat())
}

/// A table as paragraphs.
fn drawn(rows: Vec<Row>) -> Result<Vec<Paragraph>> {
    let mut table = Table { rows };
    let width = table.rows.first().context("a table without rows")?.width();
    ensure!(table.rows.iter().all(|row| row.width() == width), "the rows have different widths");
    let mut meanings = Vec::new();
    if table.rows[0].is_title && matches!(table.rows[0].texts().last(), Some(&("Meaning" | "Description"))) {
        for row in &mut table.rows {
            let meaning = row.cells.pop().context("a row has cells")?.text;
            let value = row.texts().first().copied().context("a row has a value")?;
            meanings.push(Paragraph { lines: vec![format!("{value}: {meaning}")], form: Some(Form::Prose) });
        }
        // The titles say nothing.
        meanings.remove(0);
    }
    meanings.insert(0, Paragraph { lines: table.print(), form: Some(Form::Notation) });
    Ok(meanings)
}

/// The paragraphs of what stands under a heading.
fn paragraphs(lines: &[&str]) -> Result<Vec<Paragraph>> {
    let mut found = Vec::new();
    let mut open: Vec<String> = Vec::new();
    let close = |open: &mut Vec<String>, found: &mut Vec<Paragraph>| -> Result<()> {
        let own = words(&std::mem::take(open).join(" "))?;
        // A dot alone, or a space that keeps the page apart, is no paragraph.
        if own.chars().any(char::is_alphanumeric) {
            found.push(Paragraph { lines: vec![own], form: Some(Form::Prose) });
        }
        Ok(())
    };
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i].trim_end();
        let text = line.trim_start();
        let text = text.strip_prefix('>').map_or(text, str::trim_start);
        let end = |sign: &str| {
            let own = lines[i..].iter().skip(1).position(|line| line.trim_start().starts_with(sign));
            own.map(|own| i + 1 + own).with_context(|| format!("`{line}` has no end"))
        };
        if text.starts_with("```") {
            close(&mut open, &mut found)?;
            let end = end("```")?;
            // Without the empty lines around it.
            let code = lines[i + 1..end].join("\n");
            let code =
                code.trim_end().trim_start_matches('\n').lines().map(|line| line.trim_end().to_string());
            found.push(Paragraph { lines: code.collect(), form: Some(Form::Code) });
            i = end;
        } else if text.starts_with("<table>") {
            close(&mut open, &mut found)?;
            let end = end("</table>")?;
            found.extend(table_of_elements(&lines[i..=end].join("\n"))?);
            i = end;
        } else if text.starts_with('|') {
            close(&mut open, &mut found)?;
            let count = lines[i..].iter().take_while(|line| line.trim_start().starts_with('|')).count();
            found.extend(table_of_lines(&lines[i..i + count])?);
            i += count - 1;
        } else if text.is_empty()
            || [
                "<ul>",
                "</ul>",
                "<dl> <dt>",
                "</dt> <dd>",
                "</dd> <dt>",
                "</dd> <dd>",
                "</dd> </dl>",
                "</dt> </dl>",
                "<div> </div>",
                "</div>",
                "</p>",
            ]
            .contains(&text)
        {
            close(&mut open, &mut found)?;
        } else {
            // An item, a note, and what a note says are paragraphs of their own.
            let begins = ["-   ", "- ", "* ", "1.  ", "2.  ", "3.  ", "<li>", "<div ", "<p ", "[!NOTE]"]
                .iter()
                .find(|own| text.starts_with(**own));
            if begins.is_some() {
                close(&mut open, &mut found)?;
            }
            let own =
                begins.filter(|own| !own.starts_with(['<', '['])).map_or(text, |own| &text[own.len()..]);
            open.push(own.replace("[!NOTE]", "").to_string());
        }
        i += 1;
    }
    close(&mut open, &mut found)?;
    Ok(found)
}

/// The level of a heading, and its title: `### -field biSize`, or `<h3>…</h3>`.
fn heading(line: &str) -> Result<Option<(usize, String)>> {
    let level = line.bytes().take_while(|b| *b == b'#').count();
    if let Some(title) = line[level..].strip_prefix(' ').filter(|_| level > 0) {
        return Ok(Some((level, words(title)?)));
    }
    for (sign, level) in [("<h3>", 3), ("<h4>", 4)] {
        if line.starts_with(sign) {
            // The places that a link leads to have no words.
            return Ok(Some((
                level,
                words(
                    &line.replace("<h3>", "").replace("</h3>", "").replace("<h4>", "").replace("</h4>", ""),
                )?,
            )));
        }
    }
    Ok(None)
}

/// The sections of a page, each with its name.
fn sections(page: &str) -> Result<Vec<Section>> {
    let mut lines: Vec<&str> = page.lines().collect();
    ensure!(lines.first() == Some(&"---"), "a page begins with what is said of it");
    let end = lines
        .iter()
        .skip(1)
        .position(|line| *line == "---")
        .context("what is said of the page has no end")?;
    lines.drain(..end + 2);
    let mut found: Vec<(String, String, Vec<&str>)> = Vec::new();
    let mut name = String::new();
    let mut is_code = false;
    for line in lines {
        is_code ^= line.starts_with("```");
        match heading(line)?.filter(|_| !is_code) {
            Some((1, title)) => {
                ensure!(found.is_empty(), "a second title: `{title}`");
                name = title.strip_suffix(" structure").unwrap_or(&title).replace(' ', "_");
                found.push((name.clone(), title, Vec::new()));
            }
            Some((_, title)) => {
                let own = title.strip_prefix("-field ").or_else(|| title.strip_prefix('-')).unwrap_or(&title);
                // What it describes at its beginning is what the page is about.
                let own = if own == "description" {
                    name.clone()
                } else {
                    format!("{name}.{}", own.replace(' ', "_"))
                };
                found.push((own, title, Vec::new()));
            }
            None => match found.last_mut() {
                Some((_, _, lines)) => lines.push(line),
                None => ensure!(line.trim().is_empty(), "`{line}` stands in front of the title"),
            },
        }
    }
    let mut out: Vec<Section> = Vec::new();
    for (name, title, lines) in found {
        let paragraphs = paragraphs(&lines).with_context(|| name.clone())?;
        if !paragraphs.is_empty() {
            ensure!(out.iter().all(|own| own.name != name), "two parts of the page are called {name}");
            out.push(Section { name, number: None, title, line: 0, paragraphs, has_sections: false });
        }
    }
    Ok(out)
}

/// Every page of a directory, and which file each one is from: the name of the page by that of the file.
pub fn read(directory: &Path) -> Result<(Rfc, BTreeMap<String, String>)> {
    let mut places = vec![directory.to_path_buf()];
    let mut files = Vec::new();
    while let Some(place) = places.pop() {
        for entry in std::fs::read_dir(&place).with_context(|| format!("reading {}", place.display()))? {
            let path = entry?.path();
            if path.is_dir() {
                places.push(path);
            } else if path.extension().is_some_and(|own| own == "md") {
                files.push(path);
            }
        }
    }
    files.sort();
    let (mut all, mut names) = (Vec::new(), BTreeMap::new());
    for path in files {
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let own = sections(&text).with_context(|| path.display().to_string())?;
        let file = path.strip_prefix(directory)?.display().to_string();
        let first = own.first().context("a page without words")?;
        names.insert(file, first.name.split('.').next().unwrap_or_default().to_string());
        all.extend(own);
    }
    Ok((Rfc { sections: all, missing: Vec::new(), renamed: Vec::new(), front: Vec::new() }, names))
}

/// How many units each file has.
pub fn counts(directory: &Path, units: &[units::Unit]) -> Result<BTreeMap<String, usize>> {
    let names = read(directory)?.1;
    let of = |page: &str| units.iter().filter(|unit| unit.unit.split('.').next() == Some(page)).count();
    Ok(names.into_iter().map(|(file, page)| (file, of(&page))).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    const PAGE: &str = "---\ntitle: X\n---\n\n# RGBQUAD structure\n\n## -description\n\nThe <b>RGBQUAD</b> is a [**color**](/a(b)/c).\n\n## -struct-fields\n\n### -field rgbBlue\n\n-   One *item*\n-   8 \\* 8\n\n\
                        | Value | Meaning |\n|---|---|\n| <dl> <dt>**A\\_B**</dt> <dt>2</dt> </dl> | It is.<br/> |\n\n```c\n\nx = 1;\n\n# no title\n\n```\n\n<table>\n<tr>\n<th>V</th>\n</tr>\n<tr>\n<td>1 &lt; 2</td>\n</tr>\n</table>\n";

    /// spec 066 FR18: a page has its sections by their names, and its paragraphs, items, tables and code without the marks of Markdown and HTML. What a value means is a paragraph of its own.
    #[test]
    fn markdown_has_sections() {
        let found = sections(PAGE).unwrap();
        let of = |i: usize| found[i].paragraphs.iter().map(Paragraph::text).collect::<Vec<_>>();
        assert_eq!(
            found.iter().map(|own| own.name.as_str()).collect::<Vec<_>>(),
            ["RGBQUAD", "RGBQUAD.rgbBlue"]
        );
        assert_eq!(of(0), ["The RGBQUAD is a color."]);
        let boxed = |rows: &[&str]| format!("+{}+\n{}", rows[0], rows[1..].join("\n"));
        assert_eq!(of(1)[..2], ["One item", "8 * 8"]);
        assert_eq!(of(1)[2], boxed(&["---", "| Value |", "+===+", "| A_B 2 |", "+---+"]));
        assert_eq!(of(1)[3..5], ["A_B 2: It is.", "x = 1;\n\n# no title"]);
        assert_eq!(of(1)[5], boxed(&["---", "| V |", "+===+", "| 1 < 2 |", "+---+"]));
    }

    /// spec 066 FR18: what nobody knows is refused: a page without its head, an element of another name, a table without its line, and an open end.
    #[test]
    fn other_markdown_is_refused() {
        for (from, to) in [
            ("---\ntitle", "title"),
            ("<b>", "<q>"),
            ("|---|---|\n", ""),
            ("</table>", ""),
            ("(/a(b)/c)", "(/a(b/c)"),
            ("<td>1 &lt; 2</td>", "<td>1</td><td>2</td>"),
        ] {
            assert!(PAGE.contains(from), "{from}");
            assert!(sections(&PAGE.replacen(from, to, 1)).is_err(), "{to}");
        }
    }
}
