//! A PDF as a document: its lines without the headers and footers of the pages, in blocks, by the sections that they are in.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result};
use rfc_text::sections::{Number, numbered, words};

use crate::content::Reading;
use crate::file::File;
use crate::lines::{Line, with_what_is_left};
use crate::names::Names;
use crate::object::{Dictionary, Object};

/// A line with its page, from 1.
#[derive(Clone, Debug, PartialEq)]
pub struct Placed {
    pub line: Line,
    pub page: usize,
}

/// Lines that belong together: a paragraph, an item of a list, a formula, a production, a row of a table.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Block {
    pub lines: Vec<Placed>,
}

impl Block {
    pub fn text(&self) -> String {
        self.lines.iter().map(|placed| placed.line.text()).collect::<Vec<_>>().join("\n")
    }

    pub fn left(&self) -> f64 {
        self.lines.iter().map(|placed| placed.line.left()).fold(f64::MAX, f64::min)
    }
}

/// A section, or a clause of one paragraph as the ITU has them, up to the next one.
#[derive(Clone, Debug, Default)]
pub struct Section {
    /// Its number, or for one that has none, its title.
    pub name: String,
    pub number: Option<Number>,
    /// Nothing where the number stands before the text itself: `8.2.1   Every key shall be a number.`
    pub title: String,
    pub page: usize,
    pub blocks: Vec<Block>,
}

#[derive(Clone, Debug, Default)]
pub struct Document {
    pub sections: Vec<Section>,
    /// What stands before the first heading.
    pub front: Vec<Block>,
    /// The entries of the file's outline and of its own table of contents that have a number, and that no heading was found for.
    pub missing: Vec<String>,
    /// The headers and footers that the file does not mark.
    pub edges: Vec<Placed>,
    /// Glyphs of which nobody knows the character, by their font and code.
    pub unknown: BTreeMap<(String, u32), usize>,
    /// What a page draws among its letters and no line has, by the page and where it is: a stroke of a sign that nothing reads.
    pub unread: Vec<(usize, f64, f64)>,
    /// Every word of the text that stands in one line, each with its hyphens too: `well`, `known`, `well-known`.
    pub(crate) words: BTreeSet<String>,
}

impl Document {
    pub fn read(bytes: Vec<u8>, names: &Names) -> Result<Document> {
        let file = File::read(bytes)?;
        let mut reading = Reading::new(&file, names);
        let mut document = Document::default();
        let mut pages: Vec<Vec<Line>> = Vec::new();
        let mut has_marks = false;
        let all = file.pages()?;
        for (i, page) in all.iter().enumerate() {
            let shown = reading.page(page).with_context(|| format!("page {}", i + 1))?;
            for (code, i) in &shown.strangers {
                let glyph = (shown.glyphs[*i].font.name.clone(), *code);
                *document.unknown.entry(glyph).or_default() += 1;
            }
            has_marks |= shown.has_marks;
            let (lines, left) = with_what_is_left(&shown);
            document.unread.extend(left.iter().map(|place| (i + 1, place.left, place.bottom)));
            pages.push(lines);
        }
        let numbers: BTreeMap<u32, usize> =
            all.iter().enumerate().map(|(i, page)| (page.number, i + 1)).collect();
        let outline = outline(&file, &numbers)?;
        let (pages, edges) = without_edges(pages, has_marks);
        document.edges = edges;
        let lines: Vec<Placed> = pages
            .into_iter()
            .enumerate()
            .flat_map(|(i, lines)| lines.into_iter().map(move |line| Placed { line, page: i + 1 }))
            .collect();
        for placed in &lines {
            let text = placed.line.text();
            let is_inside = |c: char| c.is_alphanumeric() || c == '-';
            // The first one can be the end of a word that is cut.
            for word in text.split(|c| !is_inside(c)).skip(1).filter(|word| !word.ends_with('-')) {
                document.words.insert(word.to_string());
                document.words.extend(word.split('-').map(str::to_string));
            }
        }
        let headings = headings(&lines, &outline);
        document.missing = headings.missing;
        for (number, title) in contents(&lines) {
            if !headings.found.iter().any(|heading| heading.number.as_ref() == Some(&number)) {
                document.missing.push(format!("{number} {title}"));
            }
        }
        let front = headings.found.first().map_or(lines.len(), |heading| heading.at);
        let leading = leading(&lines);
        document.front = blocks(&lines[..front], &leading);
        let ends = headings.found.iter().skip(1).map(|heading| heading.at).chain([lines.len()]);
        for (heading, end) in headings.found.iter().zip(ends) {
            document.sections.push(Section {
                name: heading.number.as_ref().map_or_else(|| heading.title.clone(), Number::to_string),
                number: heading.number.clone(),
                title: heading.title.clone(),
                page: lines[heading.at].page,
                blocks: blocks(&lines[heading.at + heading.lines..end], &leading),
            });
        }
        Ok(document)
    }

    /// Lines as one, where a word that a line cuts in two is whole again: `cryp-` and `tographic`. A hyphen that belongs to the word stays,
    /// as in `implementation-` and `dependent`; the other words of the text say which it is.
    pub fn joined(&self, lines: &str) -> String {
        let mut out = String::new();
        for line in lines.lines().map(str::trim) {
            match self.at_a_cut(&out, line) {
                Cut::Word => drop(out.pop()),
                Cut::Hyphen => {}
                Cut::Space => out.push(' '),
            }
            out += line;
        }
        out.trim_start().to_string()
    }

    /// What is between two lines, where the first may end in the middle of a word.
    fn at_a_cut(&self, before: &str, after: &str) -> Cut {
        let is_letter = |c: char| c.is_alphanumeric();
        let Some(before) = before.strip_suffix('-').filter(|before| before.ends_with(is_letter)) else {
            return Cut::Space;
        };
        // The parts of the word on both sides of the hyphen.
        let first = before.rsplit(|c| !is_letter(c)).next().unwrap_or_default();
        let second = after.split(|c| !is_letter(c)).next().unwrap_or_default();
        let is_address = before.rsplit(' ').next().is_some_and(|word| word.contains("//"));
        // `16- or 32-byte words`
        if second.is_empty() || matches!(second, "or" | "and") && !is_address {
            return Cut::Space;
        }
        let ends_in = |is: fn(char) -> bool| first.ends_with(is);
        let is_number = ends_in(|c| c.is_ascii_digit()) || second.starts_with(|c: char| c.is_ascii_digit());
        let is_name = second.starts_with(char::is_uppercase) && !ends_in(char::is_uppercase);
        let is_word = |word: &str| self.words.contains(word) || self.words.contains(&word.to_lowercase());
        if is_number || is_name {
            return Cut::Hyphen;
        }
        let is_whole = is_word(&format!("{first}{second}"));
        let is_double = is_word(&format!("{first}-{second}"))
            || is_word(first) && (is_word(second) || first.len() > 3)
            || second.starts_with(char::is_uppercase);
        if is_double && !is_whole { Cut::Hyphen } else { Cut::Word }
    }

    pub fn section(&self, name: &str) -> Option<&Section> {
        self.sections.iter().find(|section| section.name == name)
    }
}

/// What belongs between two lines.
enum Cut {
    /// Nothing, and no hyphen: the word is whole.
    Word,
    /// Nothing, and the hyphen stays.
    Hyphen,
    Space,
}

/// An entry of the outline (12.3.3).
#[derive(Clone, Debug)]
struct Entry {
    title: String,
    /// Its page, and how far down there, where the entry says it.
    page: Option<usize>,
}

/// The outline of a file, which programs show beside the text.
fn outline(file: &File, pages: &BTreeMap<u32, usize>) -> Result<Vec<Entry>> {
    let root = file.dictionary(&file.trailer, "Root")?;
    let outlines = file.dictionary(&root, "Outlines")?;
    let names = destinations(file, &root)?;
    let mut found = Vec::new();
    // What is next to an entry waits until what is below it is there.
    let mut waiting = vec![file.get(&outlines, "First")?];
    while let Some(entry) = waiting.pop() {
        let Some(entry) = entry.as_ref().and_then(Object::dictionary) else { continue };
        if found.len() > 100_000 {
            break;
        }
        let title = file.get(entry, "Title")?;
        let title = title.as_ref().and_then(Object::string).map(text_string).unwrap_or_default();
        let action = file.dictionary(entry, "A")?;
        let place = file.get(entry, "Dest")?.or(file.get(&action, "D")?);
        let place = match &place {
            Some(Object::String(name)) => names.get(name).cloned(),
            Some(Object::Name(name)) => names.get(name.as_bytes()).cloned(),
            other => other.clone(),
        };
        let place = match &place {
            // `<< /D [ … ] >>`
            Some(Object::Dictionary(entries)) => file.get(entries, "D")?,
            other => other.clone(),
        };
        let page = match place.as_ref().and_then(Object::array).and_then(<[Object]>::first) {
            Some(Object::Reference(number)) => pages.get(number).copied(),
            _ => None,
        };
        found.push(Entry { title: title.split_whitespace().collect::<Vec<_>>().join(" "), page });
        waiting.push(file.get(entry, "Next")?);
        waiting.push(file.get(entry, "First")?);
    }
    Ok(found)
}

/// The places that have names (12.3.2.3).
fn destinations(file: &File, root: &Dictionary) -> Result<BTreeMap<Vec<u8>, Object>> {
    let mut found = BTreeMap::new();
    for (name, place) in file.dictionary(root, "Dests")? {
        found.insert(name.into_bytes(), file.resolve(&place)?);
    }
    let names = file.dictionary(root, "Names")?;
    let mut waiting = vec![file.get(&names, "Dests")?];
    while let Some(node) = waiting.pop() {
        let Some(node) = node.as_ref().and_then(Object::dictionary) else { continue };
        for kid in file.get(node, "Kids")?.as_ref().and_then(Object::array).unwrap_or_default() {
            waiting.push(Some(file.resolve(kid)?));
        }
        for two in file.get(node, "Names")?.as_ref().and_then(Object::array).unwrap_or_default().chunks(2) {
            if let [Object::String(name), place] = two {
                found.insert(name.clone(), file.resolve(place)?);
            }
        }
    }
    Ok(found)
}

/// A string for people: in UTF-16 behind a mark, or in an encoding that has ASCII (7.9.2.2).
fn text_string(bytes: &[u8]) -> String {
    match bytes {
        [0xFE, 0xFF, rest @ ..] => {
            let units: Vec<u16> =
                rest.chunks(2).map(|two| two.iter().fold(0, |unit, b| unit << 8 | u16::from(*b))).collect();
            String::from_utf16_lossy(&units)
        }
        [0xEF, 0xBB, 0xBF, rest @ ..] => String::from_utf8_lossy(rest).into_owned(),
        _ => bytes.iter().map(|b| char::from(*b)).collect(),
    }
}

/// So many lines at the top and at the bottom of a page can be a header or a footer.
const EDGE: usize = 3;

/// The pages without headers and footers, and the lines that were taken out. In a file that marks them, only what is an artifact of
/// another kind can be one, and stands on more than one page. In others they are lines at an edge of the page that stand at the same
/// height on a good part of the pages, but for the number of the page and for the name of the section.
fn without_edges(mut pages: Vec<Vec<Line>>, has_marks: bool) -> (Vec<Vec<Line>>, Vec<Placed>) {
    let height = |line: &Line| (line.base / 3.0).round() as i64;
    let is_number = |word: &str| {
        let is_roman = word.len() < 7 && word.bytes().all(|b| b"ivxl".contains(&b));
        !word.is_empty() && word.len() < 5 && word.bytes().all(|b| b.is_ascii_digit()) || is_roman
    };
    let plain = |cell: &str| {
        let words = cell.split_whitespace().map(|word| if is_number(word) { "#" } else { word });
        words.collect::<Vec<_>>().join(" ")
    };
    let mut seen: BTreeMap<(String, i64), usize> = BTreeMap::new();
    for lines in &pages {
        for (i, line) in lines.iter().enumerate() {
            if i < EDGE || i + EDGE >= lines.len() {
                for cell in &line.cells {
                    *seen.entry((plain(&cell.text), height(line))).or_default() += 1;
                }
            }
        }
    }
    let least = if has_marks { 2 } else { (pages.len() / 4).max(3) };
    let is_edge = |line: &Line| {
        let is_often = |cell: &str| {
            let near = [height(line) - 1, height(line), height(line) + 1];
            near.iter().filter_map(|h| seen.get(&(plain(cell), *h))).sum::<usize>() >= least
        };
        let cells: Vec<&str> = line.cells.iter().map(|cell| cell.text.as_str()).collect();
        // The name of the text, whatever stands beside it, or the number of the page alone.
        let has_name = cells.iter().any(|cell| cell.split_whitespace().count() > 1 && is_often(cell));
        let is_page = |cell: &str| cell.split_whitespace().all(is_number);
        (line.is_artifact || !has_marks)
            && (has_name || cells.iter().all(|cell| is_page(cell) && (line.is_artifact || is_often(cell))))
    };
    let mut taken = Vec::new();
    for (i, lines) in pages.iter_mut().enumerate() {
        for _ in 0..EDGE {
            if lines.first().is_some_and(is_edge) {
                taken.push(Placed { line: lines.remove(0), page: i + 1 });
            }
            if lines.last().is_some_and(is_edge) {
                taken.extend(lines.pop().map(|line| Placed { line, page: i + 1 }));
            }
        }
    }
    (pages, taken)
}

/// A heading: where it is, and how many lines it has. None for a number that stands before the text itself.
struct Heading {
    at: usize,
    lines: usize,
    number: Option<Number>,
    title: String,
}

struct Headings {
    found: Vec<Heading>,
    missing: Vec<String>,
}

/// A line that begins with the number of a section, at the margin, in bold or large letters, or the line of an annex.
struct Candidate {
    at: usize,
    lines: usize,
    number: Number,
    title: String,
}

/// Whether a line is one of a table of contents: with dots, or with the number of a page at its end.
fn is_of_contents(line: &Line) -> bool {
    let is_number = |text: &str| {
        !text.is_empty()
            && (text.bytes().all(|b| b.is_ascii_digit())
                || text.len() < 6 && text.bytes().all(|b| b"ivxl".contains(&b)))
    };
    let text = line.text();
    text.contains("....")
        || text.contains(". . . .")
        || line.cells.len() > 1 && line.cells.last().is_some_and(|cell| is_number(&cell.text))
}

/// The table of contents that a text has of itself: its entries with a number, whose title is up to the dots, or to the number of the
/// page. Lists of tables and of figures, which come behind it, have numbers that begin again.
fn contents(lines: &[Placed]) -> Vec<(Number, String)> {
    let mut found: Vec<(Number, String)> = Vec::new();
    let front = lines.iter().take_while(|placed| placed.page < 30);
    for placed in front.filter(|placed| is_of_contents(&placed.line)) {
        let text = heading(&placed.line, f64::MAX);
        let end = ["....", ". . . ."].iter().filter_map(|dots| text.find(dots)).min();
        let is_page = |c: char| c.is_ascii_digit() || matches!(c, ' ' | '.');
        let own = text[..end.unwrap_or(text.len())].trim_end_matches(is_page);
        let words: Vec<&str> = own.split_whitespace().collect();
        let is_letter =
            words.first().is_some_and(|word| word.len() == 1 && word.bytes().all(|b| b.is_ascii_uppercase()));
        let is_title = words.get(1).is_some_and(|word| word.starts_with(char::is_uppercase));
        // The end of an entry that goes over two lines can look like one with a letter.
        let own = if is_letter && is_title { format!("Appendix {own}") } else { own.to_string() };
        let Some((number, title)) = numbered(&own) else { continue };
        if found.iter().any(|(other, _)| *other >= number) {
            // The clauses are numbered on, and what is numbered from 1 again is something else.
            continue;
        }
        found.push((number, title));
    }
    found
}

/// The headings of a document: what its outline has, and each number at the margin that can follow the one before it.
fn headings(lines: &[Placed], outline: &[Entry]) -> Headings {
    let margin = margin(lines);
    let body = body(lines);
    let candidates: Vec<Candidate> = lines
        .iter()
        .enumerate()
        .filter(|(_, placed)| !is_of_contents(&placed.line))
        .filter_map(|(at, placed)| {
            let line = &placed.line;
            if let Some(annex) = annex(lines, at, body) {
                return Some(annex);
            }
            let (number, title) = numbered(&heading(line, body)).filter(|_| line.left() < margin + 3.0)?;
            let own = number.to_string();
            // All of its number in other letters than the text.
            let is_marked = line.bold.max(line.italic) >= own.len() || line.size > body + 1.0;
            // `A` is a word as well, and `11:` the step of an algorithm.
            let is_word = own.chars().all(|c| c.is_ascii_uppercase()) && !line.is_bold;
            let is_step = line.text().trim_start().starts_with(&format!("{own}:"));
            let is_heading = line.is_bold || line.is_italic || line.size > body + 1.0;
            let title = if is_heading { title } else { String::new() };
            let lines = usize::from(is_heading);
            (is_marked && !is_word && !is_step).then_some(Candidate { at, lines, number, title })
        })
        .collect();
    let mut found: Vec<Heading> = Vec::new();
    let mut missing = Vec::new();
    let mut from = 0;
    for entry in outline {
        let wanted = words(&entry.title);
        // An example is a part of the clause that it is for.
        if wanted.is_empty()
            || matches!(wanted[0].as_str(), "example" | "examples" | "note") && wanted.len() == 1
        {
            continue;
        }
        match place(entry, lines, &candidates, from, body) {
            Some(heading) => {
                from = heading.at + 1;
                found.push(heading);
            }
            None if numbered(&entry.title).is_some() => missing.push(entry.title.clone()),
            None => {}
        }
    }
    let fixed: Vec<(usize, Option<Number>)> =
        found.iter().map(|heading| (heading.at, heading.number.clone())).collect();
    let is_taken =
        |i: usize| found.iter().any(|heading| (heading.at..heading.at + heading.lines).contains(&i));
    let free: Vec<Candidate> = candidates.into_iter().filter(|candidate| !is_taken(candidate.at)).collect();
    let chosen = if fixed.iter().any(|(_, number)| number.is_some()) {
        between(&free, &fixed)
    } else {
        longest(&free)
    };
    let more = free.into_iter().enumerate().filter(|(i, _)| chosen.contains(i)).map(|(_, candidate)| {
        let Candidate { at, lines, number, title, .. } = candidate;
        Heading { at, lines, number: Some(number), title }
    });
    found.extend(more);
    found.sort_by_key(|heading| heading.at);
    Headings { found, missing }
}

/// The text of a line that can be a heading. TeX writes `A   Glossary` for an appendix, and NIST `A Security` in large letters. In a
/// number there can be a space, `A. 2 Binary extension field`.
fn heading(line: &Line, body: f64) -> String {
    let mut text = line.text();
    if let [letter, b'.', b' ', digit, ..] = text.as_bytes()
        && letter.is_ascii_uppercase()
        && digit.is_ascii_digit()
    {
        text.remove(2);
    }
    let mut words = text.split_whitespace();
    let is_letter =
        words.next().is_some_and(|word| word.len() == 1 && word.bytes().all(|b| b.is_ascii_uppercase()));
    let is_title = words.next().is_some_and(|word| word.starts_with(char::is_uppercase));
    let is_appendix =
        is_letter && is_title && line.is_bold && (line.cells.len() > 1 || line.size > body + 1.0);
    if is_appendix { format!("Appendix {text}") } else { text.replace("— ", "—") }
}

/// The annex that a line begins: `Annex B` in the middle of the page, with its title on the next lines, and what it is for the text in
/// parentheses, `(informative)`, before or behind the title.
fn annex(lines: &[Placed], at: usize, body: f64) -> Option<Candidate> {
    let line = &lines[at].line;
    let text = line.text();
    let first = text.split_whitespace().next()?;
    let is_named = matches!(first, "Annex" | "ANNEX" | "Appendix" | "APPENDIX");
    let (number, title) = numbered(&text).filter(|_| is_named && (line.is_bold || line.size > body + 1.0))?;
    if number.to_string().len() != 1 {
        return None;
    }
    let mut titles: Vec<String> = Vec::from_iter((!title.is_empty()).then_some(title));
    let mut count = 1;
    let mut is_open = false;
    for next in lines[at + 1..].iter().take_while(|next| next.page == lines[at].page) {
        let text = next.line.text();
        let is_large = next.line.is_bold && (next.line.size - line.size).abs() < 0.6;
        // What the annex is for the text can go over two lines.
        if is_open || text.starts_with('(') {
            is_open = !text.contains(')');
        } else if is_large && numbered(&heading(&next.line, body)).is_none() {
            titles.push(text);
        } else {
            break;
        }
        count += 1;
    }
    Some(Candidate { at, lines: count, number, title: titles.join(" ") })
}

/// The letters and digits of a title, whether they are scripts or not, and drawn double or not: `𝔽_{2^m}` is `F2m` in an outline.
fn letters(title: &str) -> String {
    const DOUBLE: [(char, char); 4] = [('𝔽', 'f'), ('ℤ', 'z'), ('ℕ', 'n'), ('ℝ', 'r')];
    let own = |c: char| DOUBLE.iter().find(|(of, _)| *of == c).map_or(c, |(_, own)| *own);
    title.chars().map(own).filter(|c| c.is_alphanumeric()).flat_map(char::to_lowercase).collect()
}

/// The heading that an entry of the outline is about: the lines on its page, or near it, that say the same, with the number or without.
/// In some files the number is only in the outline, and drawn as a picture on the page; in others only on the page.
fn place(
    entry: &Entry,
    lines: &[Placed],
    candidates: &[Candidate],
    from: usize,
    body: f64,
) -> Option<Heading> {
    let is_near =
        |at: usize| entry.page.is_none_or(|page| lines[at].page + 1 >= page && lines[at].page <= page + 1);
    let whole = |at: usize, count: usize| {
        let first = lines.get(at).map(|placed| heading(&placed.line, body));
        let rest = lines[at + 1..].iter().take(count - 1).map(|placed| placed.line.text());
        first.into_iter().chain(rest).collect::<Vec<_>>().join(" ")
    };
    let of_entry = numbered(&entry.title.replace("— ", "—"));
    let wanted = letters(&entry.title);
    let title = of_entry.as_ref().map_or(wanted.clone(), |(_, title)| letters(title));
    let fits = |at: usize| {
        let first = letters(&lines[at].line.text());
        let is_start = !first.is_empty()
            && (wanted.starts_with(&first) || first.contains(&title) || title.starts_with(&first));
        let is_marked = lines[at].line.is_bold;
        let same = |count: &usize| {
            let text = whole(at, *count);
            let own = numbered(&text).map(|(_, title)| letters(&title));
            letters(&text) == wanted
                || of_entry.is_none() && own.is_some_and(|own| own == title)
                || of_entry.is_some() && is_marked && letters(&text) == title
        };
        (1..=4).filter(|_| is_start).find(same)
    };
    let mut near = (from..lines.len()).filter(|at| is_near(*at) && !is_of_contents(&lines[*at].line));
    let of_entry = of_entry.as_ref().map(|(number, _)| number);
    if let Some((at, count)) = near.find_map(|at| Some((at, fits(at)?))) {
        let (number, title) = split(&whole(at, count));
        return Some(Heading { at, lines: count, number: number.or(of_entry.cloned()), title });
    }
    // The one with its number, where a formula is written in another way.
    let mut candidates = candidates.iter().filter(|candidate| candidate.at >= from && is_near(candidate.at));
    let candidate = candidates.find(|candidate| Some(&candidate.number) == of_entry)?;
    let title = candidate.title.clone();
    Some(Heading {
        at: candidate.at,
        lines: candidate.lines.max(1),
        number: Some(candidate.number.clone()),
        title,
    })
}

/// The candidates that can follow the heading, or the candidate, before them.
fn between(candidates: &[Candidate], fixed: &[(usize, Option<Number>)]) -> Vec<usize> {
    let mut chosen = Vec::new();
    let mut current: Option<&Number> = None;
    let mut next = fixed.iter().peekable();
    for (i, candidate) in candidates.iter().enumerate() {
        while let Some((_, number)) = next.next_if(|(at, _)| *at < candidate.at) {
            current = number.as_ref().or(current);
        }
        if current.is_some_and(|current| current.is_followed_by(&candidate.number)) {
            chosen.push(i);
            current = Some(&candidate.number);
        }
    }
    chosen
}

/// The longest run of candidates from the first section on, where each can follow the one before. A standard of NIST has another one in
/// front, about itself.
fn longest(candidates: &[Candidate]) -> Vec<usize> {
    let mut best: Vec<(usize, Option<usize>)> = Vec::new();
    for (i, candidate) in candidates.iter().enumerate() {
        let before =
            (0..i).filter(|j| best[*j].0 > 0 && candidates[*j].number.is_followed_by(&candidate.number));
        let own = match before.max_by_key(|j| (best[*j].0, *j)) {
            Some(j) => (best[j].0 + 1, Some(j)),
            None => (usize::from(candidate.number.to_string() == "1"), None),
        };
        best.push(own);
    }
    let mut chosen = Vec::new();
    let mut last = (0..best.len()).max_by_key(|i| (best[*i].0, *i)).filter(|i| best[*i].0 > 0);
    while let Some(i) = last {
        chosen.push(i);
        last = best[i].1;
    }
    chosen
}

/// The number and the title of a heading.
fn split(heading: &str) -> (Option<Number>, String) {
    match numbered(heading) {
        Some((number, title)) => (Some(number), title.split_whitespace().collect::<Vec<_>>().join(" ")),
        None => (None, heading.split_whitespace().collect::<Vec<_>>().join(" ")),
    }
}

/// Where most lines begin.
fn margin(lines: &[Placed]) -> f64 {
    most(lines.iter().map(|placed| placed.line.left().round() as i64)) as f64
}

/// The size of the letters of most lines.
fn body(lines: &[Placed]) -> f64 {
    most(lines.iter().map(|placed| half(placed.line.size))) as f64 / 2.0
}

fn most(values: impl Iterator<Item = i64>) -> i64 {
    let mut counts: BTreeMap<i64, usize> = BTreeMap::new();
    for value in values {
        *counts.entry(value).or_default() += 1;
    }
    counts.into_iter().max_by_key(|(_, count)| *count).map_or(0, |(value, _)| value)
}

/// How far apart the lines of a paragraph are, by the size of their letters in halves of a point.
fn leading(lines: &[Placed]) -> BTreeMap<i64, f64> {
    let mut counts: BTreeMap<i64, BTreeMap<i64, usize>> = BTreeMap::new();
    for two in lines.windows(2).filter(|two| two[0].page == two[1].page) {
        let size = two[1].line.size;
        let gap = two[1].line.base - two[0].line.base;
        if (two[0].line.size - size).abs() < 0.3 && gap > 0.95 * size && gap < 1.7 * size {
            *counts.entry(half(size)).or_default().entry((gap * 4.0).round() as i64).or_default() += 1;
        }
    }
    let most = |counts: BTreeMap<i64, usize>| {
        counts.into_iter().max_by_key(|(gap, count)| (*count, -gap)).map(|(gap, _)| gap as f64 / 4.0)
    };
    counts.into_iter().filter_map(|(size, counts)| Some((size, most(counts)?))).collect()
}

fn half(size: f64) -> i64 {
    (size * 2.0).round() as i64
}

/// The blocks of some lines that follow each other.
fn blocks(lines: &[Placed], leading: &BTreeMap<i64, f64>) -> Vec<Block> {
    let mut found: Vec<Block> = Vec::new();
    for (i, placed) in lines.iter().enumerate() {
        let next = lines.get(i + 1);
        let joins = found.last().is_some_and(|block| joins(block, placed, next, leading));
        match found.last_mut().filter(|_| joins) {
            Some(block) => block.lines.push(placed.clone()),
            None => found.push(Block { lines: vec![placed.clone()] }),
        }
    }
    found
}

/// Whether a line goes on with the block before it.
fn joins(block: &Block, placed: &Placed, next: Option<&Placed>, leading: &BTreeMap<i64, f64>) -> bool {
    let Some(last) = block.lines.last() else { return false };
    let (line, before) = (&placed.line, &last.line);
    let size = line.size;
    let text = line.text();
    let is_new = is_item(&text) || part(&text).is_some();
    if (before.size - size).abs() > 0.6 || line.is_turned != before.is_turned || is_new {
        return false;
    }
    // The line with the name of an algorithm stands alone.
    if part(&block.lines[0].line.text()).is_some() && block.lines.len() == 1 {
        return line.left() > before.left() + 3.0 && line.base - before.base < 1.3 * size;
    }
    // A notation in bold letters, and what is no notation.
    if line.is_bold != before.is_bold || line.is_fixed != before.is_fixed {
        return false;
    }
    if last.page != placed.page {
        let end = before.text();
        let is_open = !end.trim_end_matches(['"', '”', ')', '\'', '’']).ends_with(['.', ':', '!', '?', ';']);
        let starts_low = line.text().starts_with(char::is_lowercase);
        let is_below = (line.left() - before.left()).abs() < 3.0 || block.lines.len() == 1 && is_item(&end);
        return is_open && is_below || starts_low && is_below;
    }
    let gap = line.base - before.base;
    let usual = leading.get(&half(size)).copied().unwrap_or(1.2 * size);
    if gap > usual + 0.25 * size || gap < 0.0 {
        return false;
    }
    // Papers begin a paragraph with an indentation and no gap.
    let is_indented = line.left() > before.left() + 0.8 * size
        && next.is_some_and(|next| next.page == placed.page && next.line.left() < line.left() - 0.8 * size)
        && !is_item(&block.lines[0].line.text())
        && !line.is_bold
        && !line.is_fixed;
    !is_indented
}

/// The number of the algorithm that a line names: `Algorithm 9 NTT(f)` (FIPS 203, 4.3), `Algorithm 1: X •Y` and
/// `Algorithm 3: GCTR_K (ICB, X)` (SP 800-38D, 6.3 and 6.5). In a sentence the number has another word behind it: "Algorithm 12 begins in
/// lines 1 through 3 by signing M" (FIPS 205, 7.1).
pub fn part(line: &str) -> Option<&str> {
    let rest = line.strip_prefix("Algorithm ")?;
    let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
    let (number, after) = rest.split_at(digits);
    let is_marked = after.starts_with(':') && !after.contains(". ") && !after.ends_with('.');
    let name = after.trim_start_matches(':').trim_start().split(' ').next().unwrap_or_default();
    let is_call =
        after.starts_with(' ') && name.contains('(') && !name.starts_with('(') && !after.contains(". . .");
    (digits > 0 && (is_marked || is_call)).then_some(number)
}

/// Whether a line begins with a mark, a number or a letter as an item of a list does.
pub fn is_item(text: &str) -> bool {
    const MARKS: [char; 8] = ['•', '–', '—', '▪', '◦', '∙', '·', '○'];
    let word = text.split(' ').next().unwrap_or_default();
    if word.chars().count() == 1 && word.starts_with(MARKS) {
        return true;
    }
    let Some(inside) = word.strip_suffix(['.', ')', ':']) else { return false };
    let inside = inside.trim_start_matches('(');
    let is_number = !inside.is_empty() && inside.len() < 4 && inside.bytes().all(|b| b.is_ascii_digit());
    let is_letter = inside.len() == 1 && inside.bytes().all(|b| b.is_ascii_alphabetic());
    let is_roman = !inside.is_empty() && inside.len() < 5 && inside.bytes().all(|b| b"ivx".contains(&b));
    is_number || is_letter || is_roman
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A PDF with these pages, each a list of texts with their places and the font: `F1` is Times, `F2` its bold one, and `F3` a font of
    /// two bytes with a map. The last page and its font are in a stream of objects, and the cross references too.
    fn pdf(pages: &[&[(&str, f64, f64, &str)]], outline: &[(&str, usize)]) -> Vec<u8> {
        let mut objects: Vec<String> = Vec::new();
        let kids: Vec<String> = (0..pages.len()).map(|i| format!("{} 0 R", 10 + 2 * i)).collect();
        let entry = |(i, (title, page)): (usize, &(&str, usize))| {
            let next = if i + 1 < outline.len() { format!("/Next {} 0 R", 101 + i) } else { String::new() };
            format!(
                "{} 0 obj << /Title ({title}) /Dest [{} 0 R /XYZ 0 700 0] {next} >> endobj\n",
                100 + i,
                8 + 2 * page
            )
        };
        let outlines: String = outline.iter().enumerate().map(entry).collect();
        let first = if outline.is_empty() { "" } else { "/First 100 0 R" };
        objects.push("1 0 obj << /Type /Catalog /Pages 2 0 R /Outlines 3 0 R >> endobj\n".into());
        let fonts = "<< /F1 4 0 R /F2 5 0 R /F3 6 0 R >>";
        objects.push(format!(
            "2 0 obj << /Kids [{}] /MediaBox [0 0 600 800] /Resources << /Font {fonts} >> >> endobj\n",
            kids.join(" ")
        ));
        objects.push(format!("3 0 obj << {first} >> endobj\n{outlines}"));
        let widths = "500 ".repeat(224);
        for (number, name) in [(4, "Times-Roman"), (5, "Times-Bold")] {
            let font = "/Type /Font /Subtype /Type1 /Encoding /WinAnsiEncoding /FirstChar 32";
            objects
                .push(format!("{number} 0 obj << {font} /BaseFont /{name} /Widths [{widths}] >> endobj\n"));
        }
        objects.push("6 0 obj << /Subtype /Type0 /BaseFont /ABCDEF+Math /Encoding /Identity-H /DescendantFonts [7 0 R] /ToUnicode 8 0 R >> endobj\n".into());
        objects
            .push("7 0 obj << /Subtype /CIDFontType2 /DW 1000 /W [1 [500 600] 5 6 700] >> endobj\n".into());
        let map = "1 beginbfchar <0001> <2208> endbfchar";
        objects.push(format!("8 0 obj << /Length {} >> stream\n{map}\nendstream endobj\n", map.len()));
        for (i, texts) in pages.iter().enumerate() {
            let show = |(text, x, y, font): &(&str, f64, f64, &str)| {
                format!("BT /{font} 10 Tf 1 0 0 1 {x} {y} Tm {text} Tj ET\n")
            };
            let contents: String = texts.iter().map(show).collect();
            objects.push(format!(
                "{} 0 obj << /Type /Page /Contents {} 0 R >> endobj\n",
                10 + 2 * i,
                11 + 2 * i
            ));
            // A length that is wrong, as some writers have it.
            objects
                .push(format!("{} 0 obj << /Length 1 >> stream\n{contents}endstream endobj\n", 11 + 2 * i));
        }
        let mut file = b"%PDF-1.4\n".to_vec();
        let mut table = String::new();
        for object in objects.iter().flat_map(|part| part.split_inclusive("endobj\n")) {
            let number = object.split(' ').next().unwrap();
            table += &format!("{number} 1\n{:010} 00000 n \n", file.len());
            file.extend(object.as_bytes());
        }
        let at = file.len();
        file.extend(
            format!(
                "xref\n0 1\n0000000000 65535 f \n{table}trailer << /Root 1 0 R >>\nstartxref\n{at}\n%%EOF"
            )
            .bytes(),
        );
        file
    }

    fn read(pages: &[&[(&str, f64, f64, &str)]], outline: &[(&str, usize)]) -> Document {
        Document::read(pdf(pages, outline), &Names::small()).unwrap()
    }

    fn shown(document: &Document) -> Vec<String> {
        let of = |section: &Section| {
            let blocks: Vec<String> =
                section.blocks.iter().map(|block| block.text().replace('\n', "/")).collect();
            format!("{} {}: {}", section.name, section.title, blocks.join(" | "))
        };
        document.sections.iter().map(of).collect()
    }

    /// spec 004 FR25: a small file is read into its sections and paragraphs, without the headers and footers of its pages, and a
    /// paragraph that a page cuts in two is whole.
    #[test]
    fn a_document_is_read() {
        let pages: [&[(&str, f64, f64, &str)]; 4] = [
            &[
                ("(A Standard 2.0)", 60.0, 780.0, "F1"),
                ("(1   Scope)", 60.0, 700.0, "F2"),
                ("(This text is about keys, and what they)", 60.0, 680.0, "F1"),
                ("(are for: x )", 60.0, 668.0, "F1"),
                ("<0001>", 115.0, 668.0, "F3"),
                ("(S.)", 125.0, 668.0, "F1"),
                ("(1\\) first)", 80.0, 650.0, "F1"),
                ("(2\\) second, which goes on in)", 80.0, 638.0, "F1"),
                ("(1)", 300.0, 20.0, "F1"),
            ],
            &[
                ("(A Standard 2.0)", 60.0, 780.0, "F1"),
                ("(another line)", 80.0, 700.0, "F1"),
                ("(2   Keys)", 60.0, 660.0, "F2"),
                ("(2.1)", 60.0, 640.0, "F2"),
                ("(A key shall have 32 bytes.)", 100.0, 640.0, "F1"),
                ("(2)", 300.0, 20.0, "F1"),
            ],
            &[
                ("(A Standard 2.0)", 60.0, 780.0, "F1"),
                ("(2.2)", 60.0, 700.0, "F2"),
                ("(More.)", 100.0, 700.0, "F1"),
                ("(3)", 300.0, 20.0, "F1"),
            ],
            &[
                ("(A Standard 2.0)", 60.0, 780.0, "F1"),
                ("(References)", 60.0, 700.0, "F2"),
                ("(None.)", 60.0, 680.0, "F1"),
                ("(4)", 300.0, 20.0, "F1"),
            ],
        ];
        let expected = [
            "1 Scope: This text is about keys, and what they/are for: x ∈ S. | 1) first | 2) second, which goes on in/another line",
            "2 Keys: ",
            "2.1 : 2.1   A key shall have 32 bytes.",
            "2.2 : 2.2   More.",
        ];
        let with_outline = read(&pages, &[("1 Scope", 1), ("2 Keys", 2), ("References", 4)]);
        assert_eq!(shown(&with_outline)[..4], expected);
        assert_eq!(shown(&with_outline)[4], "References References: None.");
        assert!(with_outline.missing.is_empty() && with_outline.unknown.is_empty());
        assert_eq!(with_outline.edges.len(), 8);
        // Without an outline the numbers say which sections there are.
        assert_eq!(shown(&read(&pages, &[]))[..3], expected[..3]);
        // An entry that is nowhere is told.
        assert_eq!(read(&pages, &[("1 Scope", 1), ("7 Nothing", 2)]).missing, ["7 Nothing"]);
    }

    /// spec 004 FR25: the line that names an algorithm, and sentences that are about one.
    #[test]
    fn algorithms_have_names() {
        for (line, number) in [
            // FIPS 203, 4.3; SP 800-38D, 6.3 and 6.5; FIPS 203, 4.1; FIPS 205, 7.1. The last two are made up.
            ("Algorithm 9 NTT(f)", Some("9")),
            ("Algorithm 1: X •Y", Some("1")),
            ("Algorithm 3: GCTR_K (ICB, X)", Some("3")),
            ("Algorithm 2 SHAKE128example(str_1, …, str_m, b_1, …, b_ℓ)", Some("2")),
            (
                "Algorithm 12 begins in lines 1 through 3 by signing M with the specified XMSS key using the",
                None,
            ),
            ("Algorithm 9 (see Section 4.3).", None),
            ("Algorithm 1 below computes a product.", None),
        ] {
            assert_eq!(part(line), number, "{line}");
        }
    }

    /// spec 004 FR25: which lines begin an item of a list.
    #[test]
    fn items_have_marks() {
        for line in ["a) x", "1. x", "(iv) x", "• x", "– x", "12: end for"] {
            assert!(is_item(line), "{line}");
        }
        for line in ["see 3. x", "x", "1234. x", "abc) x", "3 x"] {
            assert!(!is_item(line), "{line}");
        }
    }
}
