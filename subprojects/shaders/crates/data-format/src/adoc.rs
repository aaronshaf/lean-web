//! A text in AsciiDoc: its sections with the numbers that they are printed with, and in each its paragraphs, tables, formulas and pieces of code.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

use crate::table::Table;

/// What a block of a section is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Is {
    Prose,
    /// The title of a section that has no number, which stands in the one around it.
    Title,
    Table(Table),
    /// A formula in LaTeX.
    Formula,
    Code,
    Drawing,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub is: Is,
    /// The names by which the text refers to it.
    pub ids: Vec<String>,
    /// Its words, without the marks of the form that the text is written in.
    pub words: String,
    /// Whether it stands in a note.
    pub is_note: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Section {
    /// `18.1`, and `0` for what stands before the first section.
    pub number: String,
    pub title: String,
    pub ids: Vec<String>,
    pub blocks: Vec<Block>,
}

/// How many signs the title of a section begins with at most that is printed with a number: `====`.
const NUMBERED: usize = 4;

/// The lines of a text with those of the files that it includes, for the reader of a web page: without comments, and with the parts that are for that form.
struct Lines<'a> {
    root: &'a Path,
    attributes: BTreeMap<String, String>,
    out: Vec<String>,
    /// For each open condition whether it holds.
    conditions: Vec<bool>,
}

impl Lines<'_> {
    fn read(&mut self, path: &str) -> Result<()> {
        let full = self.root.join(path);
        let text = std::fs::read_to_string(&full).with_context(|| format!("reading {}", full.display()))?;
        for line in text.lines() {
            let mut line = line.trim_end();
            if let Some((word, rest)) = line.split_once("::")
                && let Some((of, inside)) = rest.strip_suffix(']').and_then(|own| own.split_once('['))
            {
                match word {
                    "ifdef" | "ifndef" => {
                        let holds = self.attributes.contains_key(of) == (word == "ifdef");
                        if inside.is_empty() {
                            self.conditions.push(holds);
                            continue;
                        }
                        // What depends on it can stand in the same line.
                        line = if holds { inside } else { "//" };
                    }
                    // `"{test}"=="1"`
                    "ifeval" => {
                        let own = self.replaced(inside);
                        let holds = match (own.split_once("=="), own.split_once("!=")) {
                            (Some((one, two)), _) => one == two,
                            (_, Some((one, two))) => one != two,
                            _ => bail!("the condition {inside}"),
                        };
                        self.conditions.push(holds);
                        continue;
                    }
                    "endif" => {
                        self.conditions.pop().context("an `endif` without its condition")?;
                        continue;
                    }
                    "include" if self.conditions.iter().all(|holds| *holds) => {
                        self.read(&self.replaced(of))?;
                        continue;
                    }
                    _ => {}
                }
            }
            if self.conditions.iter().any(|holds| !holds) || line.starts_with("//") {
                continue;
            }
            match line.strip_prefix(':').and_then(|rest| rest.split_once(':')) {
                Some((name, value)) if !name.contains(' ') => {
                    let value = value.trim().trim_start_matches("pass:q[").trim_start_matches("pass:[");
                    let value = value.trim_end_matches(']').trim();
                    self.attributes.insert(name.to_string(), value.to_string());
                }
                _ => self.out.push(self.replaced(line)),
            }
        }
        Ok(())
    }

    /// A line with the values of the attributes in it.
    fn replaced(&self, line: &str) -> String {
        let mut out = String::new();
        let mut rest = line;
        while let Some((before, behind)) = rest.split_once('{') {
            out += before;
            // `\mathit{alpha}` in a formula has no attribute.
            let is_formula = before
                .rsplit_once('\\')
                .is_some_and(|(_, own)| own.chars().all(char::is_alphabetic) && !own.is_empty());
            let own = behind.split_once('}').filter(|_| !is_formula);
            let own = own.and_then(|(name, after)| Some((self.attributes.get(name)?, after)));
            if let Some((value, after)) = own {
                out += value;
                rest = after;
            } else {
                out.push('{');
                rest = behind;
            }
        }
        out + rest
    }
}

/// Where a mark of the form was.
const MARK: char = '\u{200b}';

/// The words of a line without the marks of the form: what is slanted, bold, raised or lowered, and references with the words that they show. Between a letter
/// and what is lowered or raised behind it stands `_`, so that `color_0` is one word.
pub fn words(text: &str) -> String {
    let mut marked = String::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if let Some(behind) = rest.strip_prefix("<<")
            && let Some((inside, after)) = behind.split_once(">>")
        {
            marked += inside.split_once(',').map_or(inside, |(_, shown)| shown);
            rest = after;
        } else if let Some(behind) = rest.strip_prefix("[[")
            && let Some((_, after)) = behind.split_once("]]")
        {
            rest = after;
        } else if let Some(behind) = rest.strip_prefix("latexmath:[") {
            let mut depth = 1;
            let end = behind.char_indices().find(|(_, c)| {
                depth += match c {
                    '[' => 1,
                    ']' => -1,
                    _ => 0,
                };
                depth == 0
            });
            let end = end.map_or(behind.len(), |(i, _)| i);
            marked += &behind[..end];
            rest = behind.get(end + 1..).unwrap_or_default();
        } else if let Some(behind) = rest.strip_prefix("++") {
            rest = behind;
        } else {
            marked.push(if matches!(c, '_' | '~' | '^' | '*' | '`') { MARK } else { c });
            rest = &rest[c.len_utf8()..];
        }
    }
    let mut out = String::new();
    let mut letters = marked.chars().peekable();
    while let Some(c) = letters.next() {
        if c != MARK {
            out.push(c);
            continue;
        }
        while letters.next_if_eq(&MARK).is_some() {}
        if out.ends_with(char::is_alphanumeric) && letters.peek().is_some_and(|c| c.is_alphanumeric()) {
            out.push('_');
        }
    }
    out.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// What stands in the item of a list that a line begins.
fn item(line: &str) -> Option<&str> {
    let line = line.trim_start();
    ["* ", "** ", "- ", ". ", ".. "].iter().find_map(|mark| line.strip_prefix(mark))
}

/// The level of a section and its title, if the line is one. A formula or a sentence can go on with `=` in a new line, and then no line that is empty stands before it.
fn title(line: &str, is_first: bool) -> Option<(usize, &str)> {
    let title = line.trim_start_matches('=');
    let level = line.len() - title.len();
    (is_first && level > 0 && title.starts_with(' '))
        .then(|| (level, title.trim().trim_end_matches('=').trim()))
}

/// Where the blocks of a text go.
struct Reader {
    sections: Vec<Section>,
    /// The number of the section on each level.
    numbers: Vec<usize>,
    /// What stands before a block and is about it: its names, its attributes and its title.
    ids: Vec<String>,
    attributes: String,
    caption: String,
    is_note: bool,
    /// The lines of the paragraph that is open.
    open: Vec<String>,
}

impl Reader {
    fn put(&mut self, is: Is, words: String, is_note: bool) {
        let ids = std::mem::take(&mut self.ids);
        self.attributes.clear();
        self.caption.clear();
        if let Some(section) = self.sections.last_mut()
            && (!words.is_empty() || is != Is::Prose)
        {
            section.blocks.push(Block { is, ids, words, is_note });
        }
    }

    /// The end of a paragraph.
    fn close(&mut self) {
        let text = std::mem::take(&mut self.open).join("\n");
        if !text.trim().is_empty() {
            let note = ["NOTE: ", "TIP: ", "IMPORTANT: "].iter().find_map(|mark| text.strip_prefix(mark));
            self.put(Is::Prose, words(note.unwrap_or(&text)), self.is_note || note.is_some());
        }
    }

    fn title(&mut self, level: usize, title: &str) {
        self.close();
        let inside = title.split("[[").skip(1).filter_map(|own| Some(own.split_once("]]")?.0.to_string()));
        self.ids.extend(inside);
        let title = words(title);
        // The parts of the text have no numbers, and its chapters are counted through them.
        if level == 1 || level > NUMBERED {
            self.put(Is::Title, title, false);
            return;
        }
        self.numbers.resize(level - 1, 0);
        if let Some(last) = self.numbers.last_mut() {
            *last += 1;
        }
        let number = self.numbers.iter().map(usize::to_string).collect::<Vec<_>>().join(".");
        self.sections.push(Section { number, title, ids: std::mem::take(&mut self.ids), blocks: vec![] });
    }
}

/// The sections of the text that begins in a file of a directory.
pub fn read(root: &Path, file: &str) -> Result<Vec<Section>> {
    // What the program that makes the page is given, and what it knows by itself.
    let own = [
        ("backend-html5", ""),
        ("chapters", "chapters"),
        ("config", "config"),
        ("images", "images"),
        ("nbsp", " "),
        ("sp", " "),
    ];
    let attributes = own.iter().map(|(name, value)| (name.to_string(), value.to_string())).collect();
    let mut lines = Lines { root, attributes, out: vec![], conditions: vec![] };
    lines.read(file)?;
    ensure!(lines.conditions.is_empty(), "a condition is open at the end");
    sections(&lines.out)
}

/// The same for the lines of a text.
pub fn sections(lines: &[String]) -> Result<Vec<Section>> {
    let mut reader = Reader {
        sections: vec![Section { number: "0".to_string(), ..Section::default() }],
        numbers: vec![],
        ids: vec![],
        attributes: String::new(),
        caption: String::new(),
        is_note: false,
        open: vec![],
    };
    let mut i = 0;
    while let Some(line) = lines.get(i) {
        i += 1;
        let is_first = reader.open.is_empty();
        let until = |end: &str| lines[i..].iter().position(|own| own == end).map(|count| i + count);
        let is_fence = |sign: char| line.len() >= 4 && line.chars().all(|c| c == sign);
        if line.is_empty() || matches!(line.as_str(), "<<<" | "<<<<" | "'''" | "--" | "toc::[]" | "+") {
            reader.close();
        } else if let Some((level, title)) = title(line, is_first) {
            reader.title(level, title);
        } else if let Some(id) = line.strip_prefix("[[").and_then(|rest| rest.strip_suffix("]]")) {
            reader.close();
            reader.ids.push(id.to_string());
        } else if is_first && line.starts_with('[') && line.ends_with(']') {
            reader.attributes += line;
        } else if line == "====" {
            reader.close();
            reader.is_note = !reader.is_note;
            reader.attributes.clear();
        } else if line == "|====" {
            reader.close();
            let end =
                until("|====").with_context(|| format!("no end of the table behind {:?}", reader.ids))?;
            let table = Table::read(&reader.attributes, &words(&reader.caption), &lines[i..end])?;
            let own = table.words();
            reader.put(Is::Table(table), own, reader.is_note);
            i = end + 1;
        } else if is_fence('+') || is_fence('-') {
            reader.close();
            let end = until(line).with_context(|| format!("no end of the block behind {:?}", reader.ids))?;
            let is = if is_fence('+') { Is::Formula } else { Is::Code };
            reader.put(is, lines[i..end].join("\n").trim().to_string(), reader.is_note);
            i = end + 1;
        } else if line.starts_with("image::") {
            reader.close();
            let caption = words(&reader.caption);
            reader.put(Is::Drawing, caption, reader.is_note);
        } else if is_first && line.starts_with('.') && !line[1..].starts_with([' ', '.']) {
            reader.caption = line[1..].to_string();
        } else if let Some(own) = item(line) {
            reader.close();
            reader.open.push(own.to_string());
        } else {
            reader.open.push(line.trim_end_matches(" +").to_string());
        }
    }
    reader.close();
    Ok(reader.sections)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR8, spec 004 FR25: chapters are counted through the parts of the text, titles below the numbered ones stand in the section around them, and what
    /// is no prose is known by the lines around it.
    #[test]
    fn a_text_has_its_sections_with_their_numbers() -> Result<()> {
        let text = "\
= Part

== One
Words of
one paragraph, x
= 1.

[NOTE]
====
A note.
====

=== Below

===== Without a number
* an item
  of a list
* another

= Next

== Two
[[code]]
[source,c]
----
a = b;
----
[latexmath]
++++
1 \\over 2
++++
NOTE: Short.
";
        let all = sections(&text.lines().map(str::to_string).collect::<Vec<_>>())?;
        let shown: Vec<String> = all
            .iter()
            .map(|own| {
                let of = |own: &Block| format!("{}{}", if own.is_note { "note: " } else { "" }, own.words);
                let blocks: Vec<String> = own.blocks.iter().map(of).collect();
                format!("{} {}: {}", own.number, own.title, blocks.join(" | "))
            })
            .collect();
        assert_eq!(
            shown,
            [
                "0 : Part",
                "1 One: Words of one paragraph, x = 1. | note: A note.",
                "1.1 Below: Without a number | an item of a list | another | Next",
                "2 Two: a = b; | 1 \\over 2 | note: Short.",
            ]
        );
        assert_eq!(all[3].blocks[0].ids, ["code"]);
        Ok(())
    }

    /// spec 067 FR8, spec 004 FR25: words are what a reader sees, with a sign where something is lowered or raised.
    #[test]
    fn words_have_no_marks() {
        let of = "_color_~0~ > _color_~1~ and _code_(_x_, _y_) = 2";
        assert_eq!(words(of), "color_0 > color_1 and code(x, y) = 2");
        let of = "is given in <<BC1blocks>>, <<RGTC,RGTC>> and \"`endpoints`\"";
        assert_eq!(words(of), "is given in BC1blocks, RGTC and \"endpoints\"");
        assert_eq!(words("by latexmath:[1\\over 255] of ++wide++"), "by 1\\over 255 of wide");
    }
}
