//! `pdf/pages`: what pages say, letter by letter, and where (spec 070 FR10, FR12, FR21).
//!
//! `pdf-text`, which reads standards for this project, has every glyph of a page with its character and its place. It has no code in common with the
//! library, and none of either was made by looking at the other. A glyph that nobody can see has no place there, so only what it has is asked of the
//! library, and how many the library has beside these is said where there are any.

use std::path::Path;

use anyhow::{Context as _, Result};
use conformance::{Case, Inputs, Suite, Verdict};
use pdf_text::content::Reading;
use pdf_text::font::{UNKNOWN, plain};
use pdf_text::{File, Names, names};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::files::{listed, pdfs};

pub struct Pages;

const MANIFEST: &str = include_str!("../Cargo.toml");

/// So many pages of a file are looked at, spread over all of it.
const MOST: usize = 12;

/// How far two places can be from each other, in points: the library has fractions, and the other reader binary floating point.
const NEAR: f64 = 0.02;

/// A glyph with its text, or nothing where nobody knows it, its left and right end and its base, from the left and the top of the page as it is seen.
type Placed = (Option<String>, [f64; 3]);

/// What the Lean program says of a file, or of one of its pages.
#[derive(Debug, Default, Deserialize)]
#[serde(default)]
struct Answer {
    wrong: String,
    unsupported: String,
    limit: String,
    pages: Vec<Answer>,
    /// Left, bottom, right and top, with spaces between them.
    r#box: String,
    quarters: u8,
    /// Where a glyph begins and where the next one does.
    texts: Vec<(Option<String>, String)>,
}

impl Suite for Pages {
    fn name(&self) -> &str {
        "pages"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for input in inputs_of(MANIFEST) {
            let root = inputs.directory(input)?;
            let mut files = Vec::new();
            pdfs(root, &mut files)?;
            for path in files {
                let inside = path.strip_prefix(root)?.to_string_lossy().replace(char::is_whitespace, "_");
                let lists: Vec<_> = [names::GLYPHS, names::METRICS, names::ENCODINGS]
                    .into_iter()
                    .map(|list| inputs.directory(list))
                    .collect::<Result<_>>()?;
                cases.push(Case {
                    id: format!("{input}/{inside}"),
                    request: json!({ "page": { "file": path, "textOnly": true, "bare": true } }),
                    expected: json!(lists),
                });
            }
        }
        Ok(cases)
    }

    /// Both have the same pages, and the other reader reads them when it is their turn.
    fn ready<'a>(&self, case: &'a Case) -> Result<std::borrow::Cow<'a, Case>> {
        let path = case.request["page"]["file"].as_str().context("a request without a file")?;
        let lists: Vec<String> = Deserialize::deserialize(&case.expected)?;
        let [glyphs, metrics, encodings] = &lists[..] else { anyhow::bail!("not three lists") };
        // What a person has read of a file for this project isn't what the file says.
        let names =
            Names::read(Path::new(glyphs), Path::new(metrics), Path::new(encodings))?.of_files_alone();
        // What the other reader can't read has nothing to compare with, and the verdict says so.
        let (indexes, expected) = match of_the_other(path, &names) {
            Ok((indexes, pages)) => (json!(indexes), json!(pages)),
            Err(why) => (json!([0]), json!(format!("{why:#}"))),
        };
        let mut request = case.request.clone();
        request["page"]["indexes"] = indexes;
        Ok(std::borrow::Cow::Owned(Case { request, expected, ..case.clone() }))
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let Ok(answer) = Answer::deserialize(answer) else { return Verdict::fail("no answer about a file") };
        let Ok(expected) = Vec::<Vec<Placed>>::deserialize(&case.expected) else {
            let why = case.expected.as_str().unwrap_or_default();
            return Verdict::fail(format!("`pdf-text` doesn't read it: {why}"));
        };
        let indexes: Vec<usize> =
            Deserialize::deserialize(&case.request["page"]["indexes"]).unwrap_or_default();
        judged(&answer, &indexes, &expected)
    }
}

/// The pages that are looked at, and what the other reader has on each.
fn of_the_other(path: &str, names: &Names) -> Result<(Vec<usize>, Vec<Vec<Placed>>)> {
    let file = File::read(std::fs::read(path)?)?;
    let pages = file.pages()?;
    let indexes = spread(pages.len());
    let mut reading = Reading::new(&file, names);
    reading.has_hidden = true;
    let shown = indexes.iter().map(|index| -> Result<Vec<Placed>> {
        let own = reading.page(&pages[*index]).with_context(|| format!("page {}", index + 1))?;
        let all = own.glyphs.into_iter().chain(own.of_page);
        let of = |text: String| (text != UNKNOWN.to_string()).then_some(text);
        Ok(all.map(|one| (of(one.text), [one.left, one.right, one.base])).collect())
    });
    let shown = shown.collect::<Result<Vec<_>>>()?;
    Ok((indexes, shown))
}

/// The inputs of the suite that are files, without the lists that the other reader needs.
fn inputs_of(manifest: &str) -> Vec<&str> {
    let own = manifest.split_once("[package.metadata.suites.pages]").map_or("", |(_, own)| own);
    let lists = [names::GLYPHS, names::METRICS, names::ENCODINGS];
    listed(own).into_iter().filter(|input| !lists.contains(input)).collect()
}

/// The first and the last of some pages, and others between them at the same distance.
fn spread(pages: usize) -> Vec<usize> {
    if pages <= MOST {
        (0..pages).collect()
    } else {
        (0..MOST).map(|i| i * (pages - 1) / (MOST - 1)).collect()
    }
}

fn judged(answer: &Answer, indexes: &[usize], expected: &[Vec<Placed>]) -> Verdict {
    let stopped = |one: &Answer| {
        [&one.wrong, &one.unsupported, &one.limit].into_iter().find(|why| !why.is_empty()).cloned()
    };
    if let Some(why) = stopped(answer) {
        return Verdict::fail(why);
    }
    if answer.pages.len() != expected.len() {
        return Verdict::fail(format!("{} pages, and not {}", answer.pages.len(), expected.len()));
    }
    let mut wrong = Vec::new();
    for ((page, expected), index) in answer.pages.iter().zip(expected).zip(indexes) {
        let why = stopped(page).or_else(|| match placed(page) {
            Some(own) => unlike(&own, expected),
            None => Some("no places".to_string()),
        });
        wrong.extend(why.map(|why| format!("page {}: {why}", index + 1)));
    }
    match &wrong[..] {
        [] => Verdict::pass(),
        [one] => Verdict::fail(one.clone()),
        [first, rest @ ..] => Verdict::fail(format!("{first}; and {} pages more", rest.len())),
    }
}

/// The glyphs of a page as it is seen: its space begins at its lower left corner, and what is seen at the upper left one (7.7.3.3, `Rotate`).
fn placed(page: &Answer) -> Option<Vec<Placed>> {
    let numbers =
        |text: &str| -> Option<Vec<f64>> { text.split(' ').map(|word| word.parse().ok()).collect() };
    let [left, bottom, right, top] = numbers(&page.r#box)?[..] else { return None };
    let seen = |x: f64, y: f64| match page.quarters {
        1 => (y - bottom, x - left),
        2 => (right - x, y - bottom),
        3 => (top - y, right - x),
        _ => (x - left, top - y),
    };
    let one = |(text, place): &(Option<String>, String)| {
        let [x, y, next_x, next_y] = numbers(place)?[..] else { return None };
        let (from, to) = (seen(x, y), seen(next_x, next_y));
        Some((text.clone(), [from.0.min(to.0), from.0.max(to.0), from.1]))
    };
    page.texts.iter().map(one).collect()
}

/// Whether the library's text of a glyph is that of the other reader, who writes some characters in a simpler way: letters of mathematics as letters, every space as one, and ligatures
/// as what they join. A character for private use, or one that says that nobody knows it, tells no reader anything (9.10.3), so the other one takes the name of the glyph, or a table of its own.
fn says_the_same(own: Option<&str>, other: Option<&str>) -> bool {
    // What the other reader doesn't know it can't hold against anybody.
    let Some(other) = other else { return true };
    let Some(own) = own else { return false };
    let says_nothing = |c: char| c == UNKNOWN || c.is_control() || ('\u{E000}'..='\u{F8FF}').contains(&c);
    if own.chars().any(says_nothing) {
        return true;
    }
    let mut simple = String::new();
    for c in own.chars() {
        match u32::from(c) {
            0xFB00 => simple += "ff",
            0xFB01 => simple += "fi",
            0xFB02 => simple += "fl",
            0xFB03 => simple += "ffi",
            0xFB04 => simple += "ffl",
            0xA0 | 0x2000..=0x200A | 0x202F | 0x205F | 0x2061 => simple.push(' '),
            0xAD => simple.push('-'),
            0x200B..=0x200F | 0x2060 | 0x2062..=0x2064 | 0xFEFF => {}
            code => simple.push(plain(code).unwrap_or(c)),
        }
    }
    // Acrobat's maps have such a letter twice.
    let is_twice = own.chars().count() == 2 && own.chars().all(|c| plain(u32::from(c)).is_some());
    own == other || simple == other || is_twice && simple.chars().next() == other.chars().next()
}

/// What of the other reader's glyphs is not there, or says something else.
fn unlike(own: &[Placed], expected: &[Placed]) -> Option<String> {
    let mut own: Vec<(&Placed, bool)> = own.iter().map(|one| (one, false)).collect();
    own.sort_by(|a, b| a.0.1[0].total_cmp(&b.0.1[0]));
    let (mut missing, mut others) = (Vec::new(), Vec::new());
    for one in expected {
        let start = own.partition_point(|(other, _)| other.1[0] < one.1[0] - NEAR);
        let near = own[start..].iter_mut().take_while(|(other, _)| other.1[0] <= one.1[0] + NEAR);
        let mut near: Vec<_> = near
            .filter(|(other, is_taken)| {
                !is_taken && one.1.iter().zip(other.1).all(|(a, b)| (a - b).abs() <= NEAR)
            })
            .collect();
        let same = near.iter().position(|(other, _)| says_the_same(other.0.as_deref(), one.0.as_deref()));
        match (same, near.first_mut()) {
            (Some(same), _) => near[same].1 = true,
            (None, Some(first)) => {
                first.1 = true;
                others.push((one, first.0.0.clone()));
            }
            (None, None) => missing.push(one),
        }
    }
    let place =
        |one: &Placed| format!("{:?} at {:.2} {:.2}", one.0.as_deref().unwrap_or("?"), one.1[0], one.1[2]);
    match (missing.first(), others.first()) {
        (None, None) => None,
        (Some(first), _) => Some(format!(
            "{} of {} glyphs are not there, the first is {}",
            missing.len(),
            expected.len(),
            place(first)
        )),
        (None, Some((first, own))) => Some(format!(
            "{} of {} glyphs say something else, the first is {} and here {own:?}",
            others.len(),
            expected.len(),
            place(first)
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 070 FR21: two readers agree on a page when each glyph of the other one is there with its text and its place.
    #[test]
    fn a_page_is_what_both_readers_see() {
        let page =
            |texts: Value| json!({ "pages": [{ "box": "0 0 200 100", "quarters": 0, "texts": texts }] });
        let why = |answer: Value, expected: &[Placed]| {
            judged(&Answer::deserialize(&answer).unwrap(), &[4], &[expected.to_vec()]).why
        };
        let a: Placed = (Some("a".into()), [10.0, 15.0, 80.0]);
        assert_eq!(why(page(json!([["a", "10 20 15 20"]])), std::slice::from_ref(&a)), "");
        assert_eq!(
            why(page(json!([["a", "10 20 15 20"], ["b", "15 20 20 20"]])), std::slice::from_ref(&a)),
            ""
        );
        assert!(
            why(page(json!([["b", "10 20 15 20"]])), std::slice::from_ref(&a))
                .starts_with("page 5: 1 of 1 glyphs say")
        );
        assert!(
            why(page(json!([["a", "10 30 15 30"]])), std::slice::from_ref(&a))
                .starts_with("page 5: 1 of 1 glyphs are not")
        );
        assert_eq!(why(json!({ "pages": [{ "unsupported": "x" }] }), std::slice::from_ref(&a)), "page 5: x");
        assert_eq!(why(json!({ "wrong": "header" }), &[a]), "header");
    }

    /// spec 070 FR21: the other reader writes some characters in a simpler way, and what says nothing is held to nothing.
    #[test]
    fn characters_in_another_way_are_the_same() {
        let same = |own: &str, other: &str| says_the_same(Some(own), Some(other));
        assert!(
            same("𝑥", "x")
                && same("\u{FB01}", "fi")
                && same("\u{A0}", " ")
                && same("𝑛𝑛", "n")
                && same("\u{F0B9}", "≠")
        );
        assert!(
            !same("x", "y")
                && !same("f", "fi")
                && !says_the_same(None, Some("x"))
                && says_the_same(None, None)
        );
    }

    /// spec 070 FR21: a page that is turned is compared as it is seen.
    #[test]
    fn turned_pages_are_compared_as_they_are_seen() {
        let of = |quarters: u8| {
            let page = json!({ "box": "0 0 200 100", "quarters": quarters, "texts": [["a", "10 20 15 20"]] });
            placed(&Answer::deserialize(&page).unwrap()).unwrap()[0].1
        };
        assert_eq!(
            [of(0), of(1), of(2), of(3)],
            [[10.0, 15.0, 80.0], [20.0, 20.0, 10.0], [185.0, 190.0, 20.0], [80.0, 80.0, 190.0]]
        );
    }

    /// spec 070 FR21: the pages that are looked at are spread over the file, and the inputs are those of the manifest.
    #[test]
    fn pages_are_spread_over_a_file() {
        assert_eq!(spread(3), [0, 1, 2]);
        assert_eq!((spread(1000).len(), spread(1000)[0], spread(1000)[MOST - 1]), (MOST, 0, 999));
        assert!(inputs_of(MANIFEST).contains(&"fips186-4") && !inputs_of(MANIFEST).contains(&"encoding"));
    }
}
