//! The corrections that stand as marks on the pages of a text (ISO 32000-2, 12.5.6): what is struck out, and what is put in its place or
//! between two letters. So the PDF Association gives out the errata of its standards, each with the number of its issue.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};

use crate::content::{Glyph, Shown};
use crate::document::text_string;
use crate::file::{File, Page};
use crate::object::{Dictionary, Object};
use crate::structure::Script;

/// A correction: some glyphs are struck out, or a text is put in, or both.
#[derive(Clone, Debug, PartialEq)]
pub struct Edit {
    /// The number of its object, by which one names it.
    pub object: u32,
    /// What it says that it is about, such as `Issue #149`.
    pub subject: String,
    /// The page, which counts from 0.
    pub page: usize,
    /// The glyphs of the page that are struck out.
    pub struck: Vec<usize>,
    /// What is put in; nothing when it only strikes out.
    pub text: Vec<Run>,
    /// The glyph that the text stands behind, or before.
    pub at: Option<usize>,
    pub is_before: bool,
    /// Whether it is letters that a word lacks, and stands inside of it without spaces. The file doesn't say so: whoever reads the text does.
    pub is_part: bool,
    /// What its makers say of it: `Completed` or `Accepted`.
    pub state: String,
}

/// Some letters of one style.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Run {
    pub text: String,
    pub style: Style,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Style {
    pub is_bold: bool,
    pub is_italic: bool,
    pub script: Script,
}

impl Edit {
    pub fn words(&self) -> String {
        self.text.iter().map(|run| run.text.as_str()).collect()
    }
}

/// Words beside the text that change no letter of it by themselves.
#[derive(Clone, Debug, PartialEq)]
pub struct Remark {
    pub object: u32,
    pub subject: String,
    pub page: usize,
    pub text: String,
    /// The glyph that is nearest to it.
    pub at: Option<usize>,
    pub state: String,
    /// The file that it brings along.
    pub file: Option<Vec<u8>>,
}

/// An annotation, as far as a correction is one.
struct Note {
    object: u32,
    kind: String,
    subject: String,
    text: Vec<Run>,
    /// Left, top, right and bottom, on the page as it is shown.
    place: [f64; 4],
    /// Such places, for the lines of text that it is about.
    lines: Vec<[f64; 4]>,
    /// The note that it belongs to, and whether as a part of the same correction.
    of: Option<u32>,
    is_part: bool,
    state: Option<String>,
    file: Option<Vec<u8>>,
}

/// The corrections of a page and the remarks on it, in the order in which they are there.
pub fn of_a_page(file: &File, page: &Page, number: usize, shown: &Shown) -> Result<(Vec<Edit>, Vec<Remark>)> {
    let all = file.get(&page.entries, "Annots")?;
    let all = all.as_ref().and_then(Object::array).unwrap_or_default();
    let mut notes = Vec::new();
    for one in all {
        let Object::Reference(object) = one else { continue };
        if let Some(entries) = file.object(*object)?.dictionary()
            && let Some(note) =
                note(file, page, *object, entries).with_context(|| format!("the annotation {object}"))?
        {
            notes.push(note);
        }
    }
    let states: BTreeMap<u32, &String> =
        notes.iter().filter_map(|note| Some((note.of?, note.state.as_ref()?))).collect();
    let state = |note: &Note| states.get(&note.object).map_or(String::new(), |state| (*state).clone());
    let (mut edits, mut remarks) = (Vec::new(), Vec::new());
    for note in &notes {
        let own = notes
            .iter()
            .filter(|other| other.is_part && other.of == Some(note.object) && other.kind == "StrikeOut");
        match note.kind.as_str() {
            "Caret" => {
                let mut struck: Vec<usize> = own.flat_map(|other| under(&other.lines, shown)).collect();
                struck.sort_unstable();
                struck.dedup();
                let (at, is_before) = match struck.last() {
                    Some(last) => (Some(*last), false),
                    None => {
                        let text = note.text.first().map_or("", |run| run.text.as_str());
                        let found = beside(note.place, shown)
                            .map(|(at, is_before)| behind_the_word(at, is_before, text, shown));
                        found.map_or((None, false), |(at, is_before)| (Some(at), is_before))
                    }
                };
                ensure!(at.is_some(), "the correction {} stands beside no letter", note.object);
                edits.push(Edit {
                    object: note.object,
                    subject: note.subject.clone(),
                    page: number,
                    struck,
                    text: note.text.clone(),
                    at,
                    is_before,
                    is_part: false,
                    state: state(note),
                });
            }
            "StrikeOut" if !note.is_part => {
                let struck = under(&note.lines, shown);
                ensure!(!struck.is_empty(), "the correction {} strikes out nothing", note.object);
                edits.push(Edit {
                    object: note.object,
                    subject: note.subject.clone(),
                    page: number,
                    struck,
                    text: Vec::new(),
                    at: None,
                    is_before: false,
                    is_part: false,
                    state: state(note),
                });
            }
            "Text" | "Highlight" | "FileAttachment" if note.state.is_none() => remarks.push(Remark {
                object: note.object,
                subject: note.subject.clone(),
                page: number,
                text: note.text.iter().map(|run| run.text.as_str()).collect(),
                at: beside(note.place, shown).map(|(at, _)| at),
                state: state(note),
                file: note.file.clone(),
            }),
            _ => {}
        }
    }
    Ok((edits, remarks))
}

fn note(file: &File, page: &Page, object: u32, entries: &Dictionary) -> Result<Option<Note>> {
    let kind = file.get(entries, "Subtype")?;
    let kind = kind.as_ref().and_then(Object::name).unwrap_or_default().to_string();
    if !matches!(kind.as_str(), "Caret" | "StrikeOut" | "Text" | "Highlight" | "FileAttachment") {
        return Ok(None);
    }
    ensure!(page.quarters == 0, "it is on a page that is turned");
    let words = |key: &str| {
        Ok::<_, anyhow::Error>(file.get(entries, key)?.as_ref().and_then(Object::string).map(text_string))
    };
    let numbers = |key: &str| -> Result<Vec<f64>> {
        let all = file.get(entries, key)?;
        Ok(all
            .as_ref()
            .and_then(Object::array)
            .unwrap_or_default()
            .iter()
            .filter_map(Object::number)
            .collect())
    };
    let [left, .., top] = page.bounds;
    let around = |numbers: &[f64]| -> [f64; 4] {
        let least = |from: usize| numbers.iter().skip(from).step_by(2).copied().fold(f64::MAX, f64::min);
        let most = |from: usize| numbers.iter().skip(from).step_by(2).copied().fold(f64::MIN, f64::max);
        [least(0) - left, top - most(1), most(0) - left, top - least(1)]
    };
    let of = match entries.get("IRT") {
        Some(Object::Reference(number)) => Some(*number),
        _ => None,
    };
    let relation = file.get(entries, "RT")?;
    Ok(Some(Note {
        object,
        subject: words("Subj")?.unwrap_or_default(),
        text: runs(&words("Contents")?.unwrap_or_default(), &styles(&words("RC")?.unwrap_or_default())),
        place: around(&numbers("Rect")?),
        lines: numbers("QuadPoints")?.as_chunks::<8>().0.iter().map(|quad| around(quad)).collect(),
        of,
        is_part: relation.as_ref().and_then(Object::name) == Some("Group"),
        state: words("State")?,
        file: attached(file, entries)?,
        kind,
    }))
}

/// The file that an annotation has inside (7.11.4).
fn attached(file: &File, entries: &Dictionary) -> Result<Option<Vec<u8>>> {
    let specification = file.dictionary(entries, "FS")?;
    match file.get(&file.dictionary(&specification, "EF")?, "F")? {
        Some(Object::Stream(stream)) => Ok(Some(file.contents(&stream)?)),
        _ => Ok(None),
    }
}

/// A text with the styles that its letters have in the same text as rich text. Where the two have other letters it has none.
fn runs(text: &str, styles: &[(char, Style)]) -> Vec<Run> {
    let mut runs: Vec<Run> = Vec::new();
    let mut of = styles.iter();
    let is_same = text.chars().filter(|c| !c.is_whitespace()).eq(styles.iter().map(|(letter, _)| *letter));
    for letter in text.chars() {
        let last = runs.last().map_or(Style::default(), |run| run.style);
        let style = if letter.is_whitespace() || !is_same {
            last
        } else {
            of.next().map_or(last, |(_, style)| *style)
        };
        // A space belongs to neither side.
        match runs.last_mut().filter(|run| run.style == style) {
            Some(run) => run.text.push(letter),
            None => runs.push(Run { text: letter.to_string(), style }),
        }
    }
    runs
}

/// The letters of rich text, which is XHTML with a few styles (ISO 32000-2, 12.7.4.4), without the spaces between them.
fn styles(rich: &str) -> Vec<(char, Style)> {
    let mut found = Vec::new();
    let mut open = vec![Style::default()];
    let mut rest = rich;
    while !rest.is_empty() {
        let last = open.last().copied().unwrap_or_default();
        if let Some((tag, after)) = rest.strip_prefix('<').and_then(|rest| rest.split_once('>')) {
            rest = after;
            if tag.starts_with('/') {
                open.pop();
            } else if !tag.starts_with(['?', '!']) && !tag.ends_with('/') {
                open.push(style(tag, last));
            }
            continue;
        }
        let end = rest.find('<').unwrap_or(rest.len()).max(1).min(rest.len());
        let end = (end..=rest.len()).find(|end| rest.is_char_boundary(*end)).unwrap_or(rest.len());
        found.extend(unescaped(&rest[..end]).chars().filter(|c| !c.is_whitespace()).map(|c| (c, last)));
        rest = &rest[end..];
    }
    found
}

/// The style of what a tag begins, with that of what is around it.
fn style(tag: &str, around: Style) -> Style {
    let mut own = around;
    match tag.split_whitespace().next() {
        Some("b") => own.is_bold = true,
        Some("i") => own.is_italic = true,
        Some("sup") => own.script = Script::Above,
        Some("sub") => own.script = Script::Below,
        _ => {}
    }
    let style =
        tag.split_once("style=\"").and_then(|(_, rest)| rest.split_once('"')).map_or("", |(style, _)| style);
    for (key, value) in style.split(';').filter_map(|one| one.split_once(':')) {
        match (key.trim(), value.trim()) {
            ("font-weight", value) => {
                own.is_bold = value == "bold" || value.parse::<u32>().is_ok_and(|weight| weight > 500)
            }
            ("font-style", value) => own.is_italic = value == "italic",
            _ => {}
        }
    }
    own
}

/// The characters that XML writes in another way.
fn unescaped(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some((before, after)) = rest.split_once('&') {
        out.push_str(before);
        let Some((name, behind)) = after.split_once(';') else {
            out.push('&');
            rest = after;
            continue;
        };
        let number = name.strip_prefix('#').and_then(|number| match number.strip_prefix(['x', 'X']) {
            Some(number) => u32::from_str_radix(number, 16).ok(),
            None => number.parse().ok(),
        });
        let letter = match name {
            "amp" => Some('&'),
            "lt" => Some('<'),
            "gt" => Some('>'),
            "quot" => Some('"'),
            "apos" => Some('\''),
            _ => number.and_then(char::from_u32),
        };
        match letter {
            Some(letter) => out.push(letter),
            None => out.push_str(&format!("&{name};")),
        }
        rest = behind;
    }
    out + rest
}

/// The glyphs that have their middle in one of these places.
fn under(lines: &[[f64; 4]], shown: &Shown) -> Vec<usize> {
    let is_under = |glyph: &Glyph| {
        let (across, down) = ((glyph.left + glyph.right) / 2.0, glyph.base - 0.2 * glyph.size);
        lines.iter().any(|[left, top, right, bottom]| {
            (left - 0.1..right + 0.1).contains(&across) && (*top..*bottom).contains(&down)
        })
    };
    let all = shown.glyphs.iter().enumerate();
    all.filter(|(_, glyph)| glyph.mark.is_some() && is_under(glyph)).map(|(at, _)| at).collect()
}

/// The place at the end of a word, for a text that begins with a sign or a space and was put into the middle of it: no hand is as sure as
/// that.
fn behind_the_word(at: usize, is_before: bool, text: &str, shown: &Shown) -> (usize, bool) {
    let is_letter =
        |glyph: Option<&Glyph>| glyph.is_some_and(|glyph| glyph.text.chars().all(char::is_alphanumeric));
    let first = if is_before { at } else { at + 1 };
    let is_inside = is_letter(shown.glyphs.get(first)) && first > 0 && is_letter(shown.glyphs.get(first - 1));
    if !is_inside || text.starts_with(char::is_alphanumeric) {
        return (at, is_before);
    }
    let end = (first..).find(|at| !is_letter(shown.glyphs.get(at + 1))).unwrap_or(first);
    (end, false)
}

/// The glyph beside which a sign stands, whose middle is at the base of a line, and whether the sign is before it.
fn beside([left, top, right, bottom]: [f64; 4], shown: &Shown) -> Option<(usize, bool)> {
    let (across, down) = ((left + right) / 2.0, (top + bottom) / 2.0);
    let own = || shown.glyphs.iter().enumerate().filter(|(_, glyph)| glyph.mark.is_some());
    let base =
        own().map(|(_, glyph)| glyph.base).min_by(|a, b| (a - down).abs().total_cmp(&(b - down).abs()))?;
    let far = |(_, glyph): &(usize, &Glyph)| -> (f64, bool) {
        let (from, to) = ((glyph.left - across).abs(), (glyph.right - across).abs());
        if to <= from { (to, false) } else { (from, true) }
    };
    let line = own().filter(|(_, glyph)| (glyph.base - base).abs() < 0.5);
    // Of two that are as near, the one that the sign stands behind.
    let nearest = line.min_by(|a, b| far(a).0.total_cmp(&(far(b).0)).then(far(a).1.cmp(&far(b).1)))?;
    Some((nearest.0, far(&nearest).1))
}
