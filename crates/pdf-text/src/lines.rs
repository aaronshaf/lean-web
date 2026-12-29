//! The lines of a page: glyphs that stand on one base, with what is set above or below it as scripts of what is beside them. `X` with
//! a small `n` below it is written `X_n`, and with more than one sign `X_{n-1}`; above it, `^`. What stands over a stroke is divided by
//! what is below it, `(a + b)/c`.

use std::rc::Rc;

use crate::content::{Drawing, Glyph, Picture, Rule, Shown};
use crate::font::Font;

/// A line of text.
#[derive(Clone, Debug, PartialEq)]
pub struct Line {
    /// What stands between wide gaps, from the left.
    pub cells: Vec<Cell>,
    /// In points, from the top of the page.
    pub base: f64,
    /// That of most of its letters.
    pub size: f64,
    pub is_bold: bool,
    pub is_italic: bool,
    pub is_fixed: bool,
    /// Whether the text runs up or down the page, or stands on its head.
    pub is_turned: bool,
    /// How many glyphs it begins with that are bold.
    pub bold: usize,
    /// How many it begins with that are italic.
    pub italic: usize,
    /// Whether the file marks all of it as an artifact.
    pub is_artifact: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Cell {
    pub text: String,
    pub left: f64,
    pub right: f64,
    /// Whether all its letters are bold.
    pub is_bold: bool,
}

impl Line {
    pub fn left(&self) -> f64 {
        self.cells.first().map_or(0.0, |cell| cell.left)
    }

    pub fn right(&self) -> f64 {
        self.cells.last().map_or(0.0, |cell| cell.right)
    }

    /// The text, with three spaces between its cells.
    pub fn text(&self) -> String {
        self.cells.iter().map(|cell| cell.text.as_str()).collect::<Vec<_>>().join("   ")
    }
}

/// Where a picture is, in a line or in one of its own.
pub const PICTURE: char = '▯';

/// The lines of a page from the top to the bottom, and then those that are turned.
pub fn lines(shown: &Shown) -> Vec<Line> {
    // Acrobat marks places with a letter of no width.
    let is_mark = |glyph: &Glyph| glyph.right - glyph.left < 0.01 && glyph.size < 2.0;
    let is_of = |glyph: &&Glyph, quarters: u8| {
        glyph.quarters == quarters && !glyph.text.is_empty() && !is_mark(glyph)
    };
    let of = |quarters: u8| shown.glyphs.iter().filter(move |glyph| is_of(glyph, quarters)).cloned();
    let mut glyphs: Vec<Glyph> = of(0).collect();
    glyphs.extend(signs(&glyphs, &shown.drawings));
    glyphs.extend(bars(&glyphs, &shown.rules));
    let (signs, pictures) = pictures(&glyphs, &shown.pictures);
    glyphs.extend(signs);
    let mut found = upright(glyphs, &shown.rules, &shown.slants);
    found.extend(pictures.iter().map(of_a_picture));
    found.sort_by(|a, b| a.base.total_cmp(&b.base).then(a.left().total_cmp(&b.left())));
    for quarters in 1..4 {
        let turned = of(quarters).map(|glyph| turn(glyph, shown)).collect();
        found.extend(upright(turned, &[], &[]).into_iter().map(|line| Line { is_turned: true, ..line }));
    }
    found
}

/// The signs that are drawn, each on the base of the letter beside it.
fn signs(glyphs: &[Glyph], drawings: &[Drawing]) -> Vec<Glyph> {
    let of = |drawing: &Drawing| {
        let text = drawing.sign()?;
        let [left, right, top, bottom] = drawing.bounds();
        let gap = |glyph: &Glyph| (left - glyph.right).max(glyph.left - right);
        let is_beside = |glyph: &&Glyph| {
            !is_blank(glyph)
                && glyph.base > top
                && glyph.base < bottom + 0.1 * glyph.size
                && gap(glyph) < glyph.size
                && glyph.size > 0.6 * (bottom - top)
        };
        // A script beside it has another base than its line.
        let order = |a: &&Glyph, b: &&Glyph| b.size.total_cmp(&a.size).then(gap(a).total_cmp(&gap(b)));
        let letter = glyphs.iter().filter(is_beside).min_by(order)?;
        Some(Glyph { text: text.to_string(), left, right, ..letter.clone() })
    };
    drawings.iter().filter_map(of).collect()
}

/// The line that stands for a picture.
fn of_a_picture(place: &Rule) -> Line {
    let cell = Cell { text: PICTURE.to_string(), left: place.left, right: place.right, is_bold: false };
    Line {
        cells: vec![cell],
        base: place.bottom,
        size: 0.0,
        is_bold: false,
        is_italic: false,
        is_fixed: false,
        is_turned: false,
        bold: 0,
        italic: 0,
        is_artifact: false,
    }
}

/// The signs that pictures show, each on the base of the letters beside it, and the pictures that are no signs of a line.
fn pictures(glyphs: &[Glyph], pictures: &[Picture]) -> (Vec<Glyph>, Vec<Rule>) {
    let font = Rc::new(Font::plain("Picture"));
    let of = |place: &Rule, text: &str| {
        let Rule { left, right, top, bottom } = *place;
        let gap = |glyph: &Glyph| (left - glyph.right).max(glyph.left - right).max(0.0);
        let is_in =
            |glyph: &Glyph| glyph.base > top - 0.1 * glyph.size && glyph.base < bottom + 0.6 * glyph.size;
        let is_beside = |glyph: &&Glyph| {
            !is_blank(glyph)
                && is_in(glyph)
                && gap(glyph) < 3.0 * glyph.size
                && bottom - top < 2.5 * glyph.size
        };
        let order = |a: &&Glyph, b: &&Glyph| b.size.total_cmp(&a.size).then(gap(a).total_cmp(&gap(b)));
        let letter = glyphs.iter().filter(is_beside).min_by(order)?;
        let (text, font) = (text.to_string(), font.clone());
        Some(Glyph { text, left, right, font, quarters: 0, is_artifact: false, ..letter.clone() })
    };
    // Text on a picture is that of a figure.
    let is_under = |place: &Rule| {
        glyphs.iter().any(|glyph| {
            let is_across = middle(glyph) > place.left && middle(glyph) < place.right;
            !is_blank(glyph)
                && is_across
                && glyph.base > place.top
                && glyph.base < place.bottom + 0.2 * glyph.size
        })
    };
    let (mut signs, mut others) = (Vec::new(), Vec::new());
    for Picture { place, signs: own } in pictures {
        let mark = if is_under(place) { None } else { of(place, &PICTURE.to_string()) };
        match (own.is_empty(), mark) {
            // One without a letter beside it, as the end of a tall brace, stands by itself.
            (false, _) => signs.extend(own.iter().map(|(place, sign)| {
                let Rule { left, right, bottom, .. } = *place;
                let (text, font) = (sign.clone(), font.clone());
                let alone = Glyph {
                    text,
                    left,
                    right,
                    base: bottom,
                    size: 10.0,
                    font,
                    quarters: 0,
                    is_artifact: false,
                };
                of(place, sign).unwrap_or(alone)
            })),
            (true, Some(mark)) => signs.push(mark),
            (true, None) => others.push(*place),
        }
    }
    (signs, others)
}

/// `‖` where a file draws it as two strokes, as FIPS 180-4 does between the words of a hash. Two lines beside each other in a table are
/// joined to others.
fn bars(glyphs: &[Glyph], rules: &[Rule]) -> Vec<Glyph> {
    let is_near = |a: f64, b: f64| (a - b).abs() < 0.7;
    let mut found = Vec::new();
    for first in rules.iter().filter(|rule| !rule.is_across()) {
        let is_second = |other: &&Rule| {
            let gap = other.left - first.left;
            !other.is_across()
                && gap > 1.2
                && gap < 3.5
                && is_near(other.top, first.top)
                && is_near(other.bottom, first.bottom)
        };
        let Some(second) = rules.iter().find(is_second) else { continue };
        let is_joined = rules.iter().any(|other| {
            let is_over = other.left < second.right + 0.7 && other.right > first.left - 0.7;
            let ends = [other.top, other.bottom];
            let touches = |end: f64| ends.iter().any(|own| is_near(*own, end));
            let is_same =
                is_near(other.top, first.top) && is_near(other.bottom, first.bottom) && !other.is_across();
            is_over && !is_same && (touches(first.top) || touches(first.bottom))
        });
        let height = first.bottom - first.top;
        let gap = |glyph: &Glyph| (first.left - glyph.right).max(glyph.left - second.right);
        let is_beside = |glyph: &&Glyph| {
            let is_in = glyph.base > first.top && glyph.base < first.bottom + 0.1 * glyph.size;
            !is_blank(glyph) && is_in && gap(glyph) < 0.8 * glyph.size
        };
        let beside: Vec<&Glyph> = glyphs.iter().filter(is_beside).collect();
        let is_between = beside.iter().any(|glyph| glyph.right < first.left + 1.0)
            && beside.iter().any(|glyph| glyph.left > second.right - 1.0);
        let largest = beside.into_iter().max_by(|a, b| a.size.total_cmp(&b.size));
        let is_of_a_line = |glyph: &&Glyph| height > glyph.size && height < 2.5 * glyph.size;
        if let Some(letter) = largest.filter(is_of_a_line).filter(|_| is_between && !is_joined) {
            found.push(Glyph {
                text: "‖".to_string(),
                left: first.left,
                right: second.right,
                ..letter.clone()
            });
        }
    }
    found
}

/// A glyph where it is when the page is turned so that its text is upright. How wide it is, is not kept: half its size does.
fn turn(glyph: Glyph, shown: &Shown) -> Glyph {
    let (left, base) = match glyph.quarters {
        1 => (shown.height - glyph.base, glyph.left),
        2 => (shown.width - glyph.right, shown.height - glyph.base),
        _ => (glyph.base, shown.width - glyph.left),
    };
    let right = if glyph.quarters == 2 { shown.width - glyph.left } else { left + glyph.size / 2.0 };
    Glyph { left, right, base, ..glyph }
}

fn upright(glyphs: Vec<Glyph>, rules: &[Rule], slants: &[Rule]) -> Vec<Line> {
    let glyphs = with_accents(with_indexes(without_doubles(glyphs)));
    let glyphs = with_limits(with_fractions(with_slashes(glyphs, slants), rules));
    let mut lines: Vec<Line> = rows(glyphs).into_iter().map(line).collect();
    lines.sort_by(|a, b| a.base.total_cmp(&b.base).then(a.left().total_cmp(&b.left())));
    lines
}

fn is_blank(glyph: &Glyph) -> bool {
    glyph.text.trim().is_empty()
}

fn middle(glyph: &Glyph) -> f64 {
    (glyph.left + glyph.right) / 2.0
}

/// Some programs make a text bold by writing it twice, the second time a little to the side.
fn without_doubles(glyphs: Vec<Glyph>) -> Vec<Glyph> {
    let mut found: Vec<Glyph> = Vec::with_capacity(glyphs.len());
    for glyph in glyphs {
        let is_there = found.iter().rev().take(200).any(|other| {
            other.text == glyph.text
                && (other.base - glyph.base).abs() < 0.06 * glyph.size
                && (other.left - glyph.left).abs() < 0.06 * glyph.size
        });
        if !is_there || is_blank(&glyph) {
            found.push(glyph);
        }
    }
    found
}

/// The small number over the start of a root says which root it is. It goes in front of the sign: `^3√2`.
fn with_indexes(mut glyphs: Vec<Glyph>) -> Vec<Glyph> {
    let roots: Vec<Glyph> = glyphs.iter().filter(|glyph| glyph.text == "√").cloned().collect();
    for root in roots {
        let is_index = |glyph: &Glyph| {
            glyph.size < 0.85 * root.size
                && !is_blank(glyph)
                && middle(glyph) < middle(&root)
                && glyph.right > root.left
                && glyph.base < root.base - 0.1 * root.size
                && glyph.base > root.base - root.size
        };
        let (index, others): (Vec<Glyph>, Vec<Glyph>) =
            std::mem::take(&mut glyphs).into_iter().partition(is_index);
        glyphs = others;
        let number: String = index.iter().map(|glyph| glyph.text.as_str()).collect();
        for glyph in glyphs
            .iter_mut()
            .filter(|glyph| glyph.text == "√" && glyph.left == root.left && glyph.base == root.base)
        {
            glyph.text = if number.is_empty() { "√".to_string() } else { format!("^{number}√") };
        }
    }
    glyphs
}

/// Accents, and the stroke of `≠`, are glyphs of their own over another one. They go behind it, as Unicode has them.
fn with_accents(glyphs: Vec<Glyph>) -> Vec<Glyph> {
    let is_accent = |glyph: &Glyph| glyph.text.chars().count() == 1 && accent(&glyph.text).is_some();
    let (accents, mut others): (Vec<Glyph>, Vec<Glyph>) = glyphs.into_iter().partition(is_accent);
    for own in accents {
        let mark = accent(&own.text).unwrap_or_default();
        // One without a width stands to the left of its place; the stroke of TeX's fonts to the right.
        let place = match own.right - own.left < 0.05 * own.size {
            true if mark == '\u{338}' => own.left + 0.38 * own.size,
            true => own.left - 0.36 * own.size,
            false => middle(&own),
        };
        let is_under = |glyph: &&mut Glyph| {
            !is_blank(glyph)
                && glyph.left - 0.3 * own.size < place
                && glyph.right + 0.3 * own.size > place
                && (glyph.base - own.base).abs() < 0.9 * own.size
        };
        let far = |glyph: &Glyph| (middle(glyph) - place).abs() + (glyph.base - own.base).abs() / 2.0;
        match others.iter_mut().filter(is_under).min_by(|a, b| far(a).total_cmp(&far(b))) {
            Some(glyph) => {
                glyph.text.push(mark);
                glyph.text = composed(&glyph.text);
            }
            None => others.push(own),
        }
    }
    others
}

/// The mark that an accent is when it stands over a letter.
fn accent(text: &str) -> Option<char> {
    Some(match text.chars().next()? {
        'ˆ' | '\u{302}' => '\u{302}',
        '˜' | '\u{303}' => '\u{303}',
        '¯' | 'ˉ' | '\u{304}' | '\u{305}' => '\u{304}',
        '´' | '\u{301}' => '\u{301}',
        '\u{300}' => '\u{300}',
        '¨' | '\u{308}' => '\u{308}',
        '˚' | '\u{30A}' => '\u{30A}',
        'ˇ' | '\u{30C}' => '\u{30C}',
        '\u{337}' | '\u{338}' => '\u{338}',
        _ => return None,
    })
}

/// One character for what Unicode has one for, among those of the pinned texts.
fn composed(text: &str) -> String {
    const ALL: [(&str, &str); 21] = [
        ("=\u{338}", "≠"),
        ("∈\u{338}", "∉"),
        ("≡\u{338}", "≢"),
        ("a\u{301}", "á"),
        ("e\u{301}", "é"),
        ("e\u{300}", "è"),
        ("i\u{301}", "í"),
        ("ı\u{301}", "í"),
        ("o\u{301}", "ó"),
        ("u\u{301}", "ú"),
        ("a\u{308}", "ä"),
        ("e\u{308}", "ë"),
        ("ı\u{308}", "ï"),
        ("o\u{308}", "ö"),
        ("u\u{308}", "ü"),
        ("O\u{308}", "Ö"),
        ("U\u{308}", "Ü"),
        ("c\u{30C}", "č"),
        ("s\u{30C}", "š"),
        ("n\u{303}", "ñ"),
        ("l\u{338}", "ł"),
    ];
    ALL.iter().find(|(of, _)| *of == text).map_or(text.to_string(), |(_, one)| one.to_string())
}

/// A slanted stroke between two glyphs is a slash.
fn with_slashes(mut glyphs: Vec<Glyph>, slants: &[Rule]) -> Vec<Glyph> {
    for slant in slants {
        let is_beside = |glyph: &&Glyph, gap: f64| {
            !is_blank(glyph)
                && gap > -0.4 * glyph.size
                && gap < 0.6 * glyph.size
                && glyph.base < slant.bottom + 0.1 * glyph.size
                && glyph.base > slant.top + 0.4 * glyph.size
        };
        let before = glyphs.iter().find(|glyph| is_beside(glyph, slant.left - glyph.right));
        let after = glyphs.iter().find(|glyph| is_beside(glyph, glyph.left - slant.right));
        let Some((before, after)) = before.zip(after) else { continue };
        let letter = if is_tall(before) { after } else { before };
        let (left, right) = (slant.left.max(before.right), slant.right.max(before.right));
        let slash = Glyph { text: "/".to_string(), left, right, ..letter.clone() };
        glyphs.push(slash);
    }
    glyphs
}

/// The line over what is in a root, as one glyph: `√(k − 1)`. With one sign it has no brackets.
fn root(glyphs: &mut Vec<Glyph>, line: &Rule) -> bool {
    let is_its = |glyph: &Glyph| {
        glyph.text.ends_with('√')
            && (line.left - glyph.right).abs() < 0.3 * glyph.size
            && line.top < glyph.base - 0.4 * glyph.size
            && line.top > glyph.base - 2.0 * glyph.size
    };
    let Some(at) = glyphs.iter().position(is_its) else { return false };
    let sign = glyphs.remove(at);
    let is_inside = |glyph: &Glyph| {
        middle(glyph) > line.left - 0.05 * sign.size
            && middle(glyph) < line.right + 0.1 * sign.size
            && glyph.base > line.top
            && glyph.base < sign.base + 0.8 * sign.size
    };
    let (inside, outside): (Vec<Glyph>, Vec<Glyph>) = std::mem::take(glyphs).into_iter().partition(is_inside);
    *glyphs = outside;
    let own = rows(inside);
    // Its first line is that of the root.
    let base = own.iter().max_by(|a, b| a.size.total_cmp(&b.size)).map_or(sign.base, |row| row.base);
    let text = own.into_iter().map(|row| self::line(row).text()).collect::<Vec<_>>().join(" ");
    let text = if text.chars().count() == 1 { text } else { format!("({text})") };
    glyphs.push(Glyph { text: format!("{}{text}", sign.text), right: line.right, base, ..sign });
    true
}

/// Write each fraction and each root as one glyph, the shortest first, since one can be in another. The stroke of a fraction is a third of
/// the size above the base of the line that it is in, and what is beside it says so: under a line of prose nothing is.
fn with_fractions(mut glyphs: Vec<Glyph>, rules: &[Rule]) -> Vec<Glyph> {
    let mut strokes: Vec<&Rule> =
        rules.iter().filter(|rule| rule.is_across() && rule.right - rule.left < 400.0).collect();
    strokes.sort_by(|a, b| (a.right - a.left).total_cmp(&(b.right - b.left)));
    for stroke in strokes {
        if root(&mut glyphs, stroke) {
            continue;
        }
        let base_of = |glyph: &Glyph| {
            let gap = (stroke.left - glyph.right).max(glyph.left - stroke.right);
            let is_beside = !is_blank(glyph) && gap > -0.1 * glyph.size && gap < 0.8 * glyph.size;
            let below = glyph.base - stroke.top;
            (is_beside && below > 0.12 * glyph.size && below < 0.42 * glyph.size)
                .then_some((glyph.base, glyph.size))
        };
        let Some((base, size)) = glyphs.iter().find_map(base_of) else { continue };
        let is_over = |glyph: &Glyph| {
            // A script of what is above can be higher.
            let highest = if glyph.size < 0.85 * size { 1.15 } else { 0.8 };
            middle(glyph) > stroke.left - 0.1 * size
                && middle(glyph) < stroke.right + 0.1 * size
                && glyph.base > stroke.top - highest * size
                && glyph.base < stroke.bottom + 1.2 * size
        };
        let (inside, outside): (Vec<Glyph>, Vec<Glyph>) = glyphs.into_iter().partition(is_over);
        let (above, below): (Vec<Glyph>, Vec<Glyph>) =
            inside.iter().cloned().partition(|glyph| glyph.base < stroke.top + 0.05 * size);
        glyphs = outside;
        let is_one = |part: &[Glyph]| part.iter().any(|glyph| !is_blank(glyph));
        if !is_one(&above) || !is_one(&below) {
            glyphs.extend(inside);
            continue;
        }
        let part = |part: Vec<Glyph>| {
            let lines: Vec<String> = rows(part).into_iter().map(|row| line(row).text()).collect();
            let text = lines.join(" ");
            let is_simple = !text.contains([' ', '+', '-', '−', '/', '⋅', '·', '*', '∥']);
            if is_simple { text } else { format!("({text})") }
        };
        let first = above[0].clone();
        let text = format!("{}/{}", part(above), part(below));
        glyphs.push(Glyph { text, left: stroke.left, right: stroke.right, base, size, ..first });
    }
    glyphs
}

/// A glyph that has another size than the text beside it, and is no script: tall brackets, sums, roots.
fn is_tall(glyph: &Glyph) -> bool {
    const TALL: &str = "()[]{}|‖∥⟨⟩⌈⌉⌊⌋⎛⎜⎝⎞⎟⎠⎡⎢⎣⎤⎥⎦⎧⎨⎩⎪⎫⎬⎭∑∏∫√⋃⋂";
    glyph.text.chars().count() == 1 && TALL.contains(&glyph.text)
}

/// A row of glyphs that belong together, with its base and the size of most of its letters.
struct Row {
    base: f64,
    size: f64,
    glyphs: Vec<Glyph>,
}

/// Glyphs next to each other on one base, of one size.
struct Piece {
    glyphs: Vec<Glyph>,
    left: f64,
    right: f64,
    base: f64,
    size: f64,
    is_tall: bool,
}

fn pieces(mut glyphs: Vec<Glyph>) -> Vec<Piece> {
    glyphs.sort_by(|a, b| a.base.total_cmp(&b.base).then(a.left.total_cmp(&b.left)));
    // Those of one base, though a sum of small numbers makes it a little different.
    let mut same: Vec<Vec<Glyph>> = Vec::new();
    for glyph in glyphs {
        match same.last_mut().filter(|row| glyph.base - row[0].base < 0.05 * glyph.size.max(1.0)) {
            Some(row) => row.push(glyph),
            None => same.push(vec![glyph]),
        }
    }
    let mut found: Vec<Piece> = Vec::new();
    for mut row in same {
        row.sort_by(|a, b| a.left.total_cmp(&b.left));
        let first = found.len();
        for glyph in row {
            let joins = found[first..].last().is_some_and(|piece| {
                let is_near = glyph.left - piece.right < 0.6 * piece.size;
                is_near && (glyph.size - piece.size).abs() < 0.08 * piece.size
            });
            let is_blank = is_blank(&glyph);
            match found.last_mut().filter(|_| joins) {
                Some(piece) => {
                    if !is_blank {
                        piece.right = piece.right.max(glyph.right);
                        piece.is_tall &= is_tall(&glyph);
                    }
                    piece.glyphs.push(glyph);
                }
                None if is_blank => {}
                None => found.push(Piece {
                    left: glyph.left,
                    right: glyph.right,
                    base: glyph.base,
                    size: glyph.size,
                    is_tall: is_tall(&glyph),
                    glyphs: vec![glyph],
                }),
            }
        }
    }
    found
}

/// A row that is being made: its base, its size, and its pieces.
type Open = (f64, f64, Vec<Piece>);

/// The rows of some glyphs. What is small and beside something larger, a little above or below its base, is in the row of that.
fn rows(glyphs: Vec<Glyph>) -> Vec<Row> {
    let mut left = pieces(glyphs);
    // The largest first: what is small may belong to one of them. A tall bracket opens no row while there are others.
    let order = |a: &Piece, b: &Piece| {
        a.is_tall
            .cmp(&b.is_tall)
            .then(b.size.total_cmp(&a.size))
            .then(a.base.total_cmp(&b.base))
            .then(a.left.total_cmp(&b.left))
    };
    left.sort_by(order);
    let mut open: Vec<Open> = Vec::new();
    while !left.is_empty() {
        let first = left.remove(0);
        // All that has this size, before anything smaller.
        let same = left
            .iter()
            .take_while(|piece| piece.size > 0.98 * first.size && piece.is_tall == first.is_tall)
            .count();
        let mut waiting: Vec<Piece> = std::iter::once(first).chain(left.drain(..same)).collect();
        while !waiting.is_empty() {
            let next = waiting.iter().position(|piece| place(piece, &open).is_some());
            let piece = waiting.remove(next.unwrap_or(0));
            match place(&piece, &open) {
                Some(row) => open[row].2.push(piece),
                None => open.push((piece.base, piece.size, vec![piece])),
            }
            // A bracket is what the next piece can stand beside.
            while let Some(i) = left.iter().position(|piece| piece.is_tall && place(piece, &open).is_some()) {
                let tall = left.remove(i);
                if let Some(row) = place(&tall, &open) {
                    open[row].2.push(tall);
                }
            }
        }
    }
    let row = |(base, size, pieces): Open| Row {
        base,
        size,
        glyphs: pieces.into_iter().flat_map(|piece| piece.glyphs).collect(),
    };
    open.into_iter().map(row).collect()
}

/// The nearest row that a piece can be in.
fn place(piece: &Piece, open: &[Open]) -> Option<usize> {
    let far = |i: &usize| (open[*i].0 - piece.base).abs();
    let nearest = |is: &dyn Fn(&Open) -> bool| {
        (0..open.len()).filter(|i| is(&open[*i])).min_by(|a, b| far(a).total_cmp(&far(b)))
    };
    let is_on = |(base, size, pieces): &Open| {
        let far = (piece.base - base).abs();
        // A formula in a line of prose can be a little off its base.
        let is_little = far < 0.3 * size && piece.size > 0.8 * size;
        far < 0.08 * size || is_little && !pieces.iter().any(|other| covers(other, piece))
    };
    let is_script = |(base, size, pieces): &Open| {
        piece.size < 0.9 * size
            && piece.base > base - 0.95 * size
            && piece.base < base + 0.6 * size
            && pieces.iter().any(|other| is_beside(other, piece))
    };
    let is_bracket = |(base, size, pieces): &Open| {
        let is_beside =
            |other: &Piece| other.left < piece.right + 0.8 * size && other.right > piece.left - 0.8 * size;
        (piece.base - base).abs() < 0.7 * size.max(piece.size) && pieces.iter().any(is_beside)
    };
    if piece.is_tall {
        nearest(&is_on).or_else(|| nearest(&is_bracket))
    } else {
        nearest(&is_on).or_else(|| nearest(&is_script))
    }
}

/// Whether two pieces share more than a little of the line.
fn covers(a: &Piece, b: &Piece) -> bool {
    a.right.min(b.right) - a.left.max(b.left) > 0.2 * a.size.min(b.size)
}

/// Whether the small piece stands behind the other one, over it or under it, or right in front of it.
fn is_beside(other: &Piece, small: &Piece) -> bool {
    let near = 0.45 * other.size;
    small.left < other.right + near && small.right > other.left - near
}

/// So far apart, in parts of the size, are glyphs with a space between them, and columns.
const SPACE: f64 = 0.16;
const COLUMN: f64 = 1.0;

/// The smallest gap between two columns in a line. The words of a line that is as long as the others can stand far apart, all as far
/// as each other.
fn column(glyphs: &[Glyph], size: f64) -> f64 {
    let shown: Vec<&Glyph> = glyphs.iter().filter(|glyph| !is_blank(glyph)).collect();
    let gaps = shown.windows(2).map(|two| two[1].left - two[0].right).filter(|gap| *gap > SPACE * size);
    let mut gaps: Vec<f64> = gaps.collect();
    gaps.sort_by(f64::total_cmp);
    let middle = gaps.get(gaps.len() / 2).copied().unwrap_or(0.0);
    let same = gaps.iter().filter(|gap| (*gap - middle).abs() < 0.25 * middle).count();
    if gaps.len() > 3 && same * 4 > gaps.len() * 3 {
        (1.6 * middle).max(COLUMN * size)
    } else {
        COLUMN * size
    }
}

/// Scripts that are open behind a glyph: those above it, or those below.
struct Scripts {
    glyphs: Vec<Glyph>,
    is_above: bool,
    base: f64,
    size: f64,
    right: f64,
}

impl Scripts {
    fn new(glyph: &Glyph, is_above: bool) -> Scripts {
        let Glyph { base, size, right, .. } = *glyph;
        Scripts { glyphs: vec![glyph.clone()], is_above, base, size, right }
    }

    /// Whether a glyph goes on with them, where the line has this base and size: on their base, or as a script of them.
    fn takes(&self, glyph: &Glyph, base: f64, size: f64) -> bool {
        let off = glyph.base - self.base;
        let is_near = glyph.left - self.right < 0.5 * self.size;
        // One that is as large as those of the line is of the line, though it stands lower.
        let is_as_large = glyph.size > 0.95 * self.size && glyph.size < (0.9 * size).max(1.1 * self.size);
        let is_bracket = is_tall(glyph) && is_as_large && off.abs() < (glyph.base - base).abs();
        let is_on = off.abs() <= 0.12 * self.size && (glyph.size - self.size).abs() < 0.15 * self.size;
        let is_script = glyph.size < 0.92 * self.size && off > -0.95 * self.size && off < 0.6 * self.size;
        is_near && (is_bracket || is_on || is_script)
    }

    /// With more than one sign they have braces.
    fn text(self) -> String {
        let sign = if self.is_above { '^' } else { '_' };
        let cells = write(self.glyphs, self.base, self.size, false);
        let inside = cells.into_iter().map(|cell| cell.text).collect::<Vec<_>>().join(" ");
        let is_one = inside.chars().filter(|c| !('\u{300}'..='\u{36F}').contains(c)).count() == 1;
        if is_one { format!("{sign}{inside}") } else { format!("{sign}{{{inside}}}") }
    }
}

/// Write glyphs from the left to the right, where the line, or the script, has this base and size.
fn write(mut glyphs: Vec<Glyph>, base: f64, size: f64, is_line: bool) -> Vec<Cell> {
    glyphs.sort_by(|a, b| a.left.total_cmp(&b.left));
    let column = if is_line { column(&glyphs, size) } else { f64::MAX };
    let mut cells: Vec<Cell> = Vec::new();
    let mut cell: Option<Cell> = None;
    let mut open: Vec<Scripts> = Vec::new();
    let mut is_after_space = false;
    let close = |open: &mut Vec<Scripts>, cell: &mut Option<Cell>| {
        open.sort_by_key(|scripts| scripts.is_above);
        for scripts in open.drain(..) {
            let text = scripts.text();
            if let Some(cell) = cell {
                cell.text += &text;
            }
        }
    };
    for glyph in &glyphs {
        if is_blank(glyph) {
            is_after_space = true;
            continue;
        }
        let off = glyph.base - base;
        let is_large =
            glyph.size > 0.85 * size && (off.abs() <= 0.12 * size || is_line && off.abs() < 0.3 * size);
        // Word sets a script only a little lower. Small capitals are on the same base.
        let is_same = off.abs() <= 0.03 * size || off.abs() <= 0.12 * size && glyph.size > 0.72 * size;
        // A prime stands over the number behind the letter, and not behind it: `W′_{63}`.
        let is_prime = glyph.text == "′" && off.abs() < 0.3 * size && glyph.size > 0.7 * size;
        if let (true, Some(cell)) = (is_prime, &mut cell)
            && open.iter().any(|open| glyph.left < open.right)
        {
            cell.text.push('′');
            continue;
        }
        let is_bracket = is_tall(glyph) && glyph.size > 0.95 * size && off.abs() < 0.7 * size;
        let taking = if (is_large || is_sum(glyph)) && !is_bracket {
            None
        } else {
            open.iter().position(|open| open.takes(glyph, base, size))
        };
        if let (Some(i), Some(cell)) = (taking, &mut cell) {
            open[i].right = open[i].right.max(glyph.right);
            open[i].glyphs.push(glyph.clone());
            cell.right = cell.right.max(glyph.right);
            is_after_space = false;
            continue;
        }
        let gap = cell.as_ref().map_or(0.0, |cell| glyph.left - cell.right);
        if gap > column {
            close(&mut open, &mut cell);
            cells.extend(cell.take());
        }
        let is_own = is_large || is_bracket || is_same || is_sum(glyph);
        let is_there = open.iter().any(|open| open.is_above == (off < 0.0));
        if is_own || is_there {
            close(&mut open, &mut cell);
        }
        let own = cell.get_or_insert_with(|| Cell {
            text: String::new(),
            left: glyph.left,
            right: glyph.left,
            is_bold: true,
        });
        let is_apart = is_after_space && gap > 0.05 * size || gap > SPACE * size;
        if is_own && is_apart && !own.text.is_empty() {
            own.text.push(' ');
        }
        is_after_space = false;
        own.right = own.right.max(glyph.right);
        own.is_bold &= glyph.font.is_bold;
        if is_own {
            own.text += &glyph.text;
        } else {
            open.push(Scripts::new(glyph, off < 0.0));
        }
    }
    close(&mut open, &mut cell);
    cells.extend(cell);
    cells
}

/// Whether a glyph begins with the sign of a sum, a product or a union. Its limits can be there already.
fn is_sum(glyph: &Glyph) -> bool {
    glyph.text.starts_with(['∑', '∏', '⋃', '⋂', '⨁'])
}

/// Write each sum, product and union with what stands under and over it as one glyph on the base of its line.
fn with_limits(mut glyphs: Vec<Glyph>) -> Vec<Glyph> {
    let sums: Vec<Glyph> = glyphs.iter().filter(|glyph| is_sum(glyph)).cloned().collect();
    for sum in sums {
        let size = sum.size;
        // Its line is that of the nearest letter: a sum of TeX's hangs down from its own base.
        let gap = |glyph: &Glyph| (sum.left - glyph.right).max(glyph.left - sum.right);
        let is_letter = |glyph: &&Glyph| {
            !is_blank(glyph)
                && !is_sum(glyph)
                && !is_tall(glyph)
                && (glyph.size - size).abs() < 0.3 * size
                && (glyph.base - sum.base).abs() < 1.2 * size
                && gap(glyph) > -0.1 * size
                && gap(glyph) < 3.0 * size
        };
        let letter = glyphs.iter().filter(is_letter).min_by(|a, b| gap(a).total_cmp(&gap(b)));
        let Some((base, size)) = letter.map(|letter| (letter.base, letter.size)) else { continue };
        let mut text = sum.text.clone();
        for is_above in [false, true] {
            let is_there = |glyph: &Glyph| {
                let far = (glyph.base - base).abs();
                glyph.size < 0.85 * size
                    && (glyph.base < base) == is_above
                    && far > 0.45 * size
                    && far < 2.4 * size
            };
            // The small glyphs next to each other that are over its middle.
            let small: Vec<Glyph> =
                glyphs.iter().filter(|glyph| is_there(glyph) && !is_blank(glyph)).cloned().collect();
            let run = rows(small).into_iter().flat_map(|row| {
                let mut glyphs = row.glyphs;
                glyphs.sort_by(|a, b| a.left.total_cmp(&b.left));
                let mut runs: Vec<Vec<Glyph>> = Vec::new();
                for glyph in glyphs {
                    let last = runs.last_mut().filter(|run| {
                        let right = run.iter().map(|glyph| glyph.right).fold(f64::MIN, f64::max);
                        glyph.left - right < 0.7 * glyph.size
                    });
                    match last {
                        Some(run) => run.push(glyph),
                        None => runs.push(vec![glyph]),
                    }
                }
                runs.into_iter().map(move |run| (run, row.base, row.size))
            });
            let is_over = |(run, ..): &(Vec<Glyph>, f64, f64)| {
                let left = run.iter().map(|glyph| glyph.left).fold(f64::MAX, f64::min);
                let right = run.iter().map(|glyph| glyph.right).fold(f64::MIN, f64::max);
                left < middle(&sum) && right > middle(&sum)
            };
            let far = |(_, own, _): &(Vec<Glyph>, f64, f64)| (own - base).abs();
            let Some((run, own_base, own_size)) =
                run.filter(is_over).min_by(|a, b| far(a).total_cmp(&far(b)))
            else {
                continue;
            };
            glyphs.retain(|glyph| !run.iter().any(|own| own.left == glyph.left && own.base == glyph.base));
            text += &Scripts { glyphs: run, is_above, base: own_base, size: own_size, right: 0.0 }.text();
        }
        glyphs.retain(|glyph| !(is_sum(glyph) && glyph.left == sum.left && glyph.base == sum.base));
        glyphs.push(Glyph { text, base, size, ..sum });
    }
    glyphs
}

fn line(row: Row) -> Line {
    let Row { base, size, glyphs } = row;
    let letters: Vec<&Glyph> =
        glyphs.iter().filter(|glyph| !is_blank(glyph) && glyph.size > 0.9 * size).collect();
    let most =
        |is: &dyn Fn(&Glyph) -> bool| letters.iter().filter(|glyph| is(glyph)).count() * 2 > letters.len();
    let (is_bold, is_italic) = (most(&|glyph| glyph.font.is_bold), most(&|glyph| glyph.font.is_italic));
    let is_fixed = most(&|glyph| glyph.font.is_fixed);
    let mut order: Vec<&&Glyph> = letters.iter().collect();
    order.sort_by(|a, b| a.left.total_cmp(&b.left));
    let bold = order.iter().take_while(|glyph| glyph.font.is_bold).count();
    let italic = order.iter().take_while(|glyph| glyph.font.is_italic).count();
    let is_artifact = glyphs.iter().all(|glyph| glyph.is_artifact);
    let cells = write(glyphs, base, size, true);
    Line { cells, base, size, is_bold, is_italic, is_fixed, is_turned: false, bold, italic, is_artifact }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Glyphs next to each other, each half as wide as its size.
    fn text(text: &str, left: f64, base: f64, size: f64) -> Vec<Glyph> {
        let font = Rc::new(Font::plain("Times"));
        let glyph = |(i, c): (usize, char)| {
            let left = left + i as f64 * size / 2.0;
            let font = font.clone();
            Glyph {
                text: c.to_string(),
                left,
                right: left + size / 2.0,
                base,
                size,
                font,
                quarters: 0,
                is_artifact: false,
            }
        };
        text.chars().enumerate().map(glyph).collect()
    }

    fn read(glyphs: &[Vec<Glyph>], rules: &[Rule], slants: &[Rule]) -> Vec<String> {
        let (rules, slants) = (rules.to_vec(), slants.to_vec());
        let shown =
            Shown { glyphs: glyphs.concat(), rules, slants, width: 600.0, height: 800.0, ..Shown::default() };
        lines(&shown).iter().map(Line::text).collect()
    }

    fn across(left: f64, right: f64, at: f64) -> Rule {
        Rule { left, right, top: at, bottom: at + 0.4 }
    }

    /// spec 004 FR25: what is set above and below a letter is its scripts, and scripts have scripts; capitals that are only smaller
    /// are letters.
    #[test]
    fn scripts_are_written() {
        // `X` with `n-1` below and `2` above at one place, and then `=`.
        let of = |ends: &[Vec<Glyph>]| read(&[&[text("X", 10.0, 100.0, 12.0)], ends].concat(), &[], &[]);
        let (below, above) = (text("n-1", 16.0, 102.0, 8.0), text("2", 16.0, 95.0, 8.0));
        assert_eq!(of(&[below.clone(), above.clone(), text("=1", 29.0, 100.0, 12.0)]), ["X_{n-1}^2=1"]);
        assert_eq!(of(&[above.clone(), text("+Y", 21.0, 100.0, 12.0)]), ["X^2+Y"]);
        // A script of a script: 2 with 2 above, and m above that.
        let second = text("m", 20.0, 91.0, 5.5);
        assert_eq!(of(&[above, second, text(")", 24.0, 100.0, 12.0)]), ["X^{2^m})"]);
        // Word sets a script only a little lower, `K_r`; small capitals are on the same base.
        assert_eq!(of(&[text("r", 16.0, 100.5, 8.0), text("=", 20.0, 100.0, 12.0)]), ["X_r="]);
        assert_eq!(of(&[text("OR", 16.0, 100.0, 9.6)]), ["XOR"]);
        // `W′_{63}`, where the prime is between the digits, and a bracket that hangs down behind an index.
        let prime = [text("6", 16.0, 102.0, 8.0), text("′", 18.0, 100.0, 12.0), text("3", 20.0, 102.0, 8.0)];
        assert_eq!(of(&prime), ["X′_{63}"]);
        assert_eq!(
            of(&[text("1", 16.0, 102.0, 8.0), text("(", 20.0, 101.5, 14.0), text("Y", 28.0, 100.0, 12.0)]),
            ["X_1(Y"]
        );
    }

    /// spec 004 FR25: a fraction is written with its stroke, what stands over and under a sum as its scripts, and an accent with its
    /// letter.
    #[test]
    fn formulas_are_lines() {
        // z = (a+b)/c, where the stroke stands a third of the size above the base.
        let glyphs = [
            text("z=", 10.0, 100.0, 12.0),
            text("a+b", 24.0, 92.0, 12.0),
            text("c", 30.0, 107.0, 12.0),
            text("+1", 44.0, 100.0, 12.0),
        ];
        assert_eq!(read(&glyphs, &[across(24.0, 42.0, 96.5)], &[]), ["z= (a+b)/c +1"]);
        // Under a line of prose the same stroke divides nothing: a line below it, and nothing beside it.
        let prose = [text("a+b", 24.0, 92.0, 12.0), text("c", 30.0, 107.0, 12.0)];
        assert_eq!(read(&prose, &[across(24.0, 42.0, 96.5)], &[]), ["a+b", "c"]);
        let sum = [
            text("x", 10.0, 100.0, 12.0),
            text("∑", 20.0, 90.0, 12.0),
            text("n", 21.0, 84.0, 8.0),
            text("i=0", 17.0, 112.0, 8.0),
            text("a", 30.0, 100.0, 12.0),
        ];
        assert_eq!(read(&sum, &[], &[]), ["x ∑_{i=0}^n a"]);
        let accents = [
            text("f", 10.0, 100.0, 12.0),
            vec![Glyph { right: 20.0, ..text("\u{302}", 20.0, 98.0, 12.0)[0].clone() }],
        ];
        assert_eq!(read(&accents, &[], &[]), ["f\u{302}"]);
        // A slash that is drawn as a line.
        let slash = Rule { left: 16.0, top: 90.0, right: 20.0, bottom: 102.0 };
        assert_eq!(
            read(&[text("n", 10.0, 100.0, 12.0), text("8", 20.0, 100.0, 12.0)], &[], &[slash]),
            ["n/8"]
        );
        // The index of a root.
        let root = [text("√", 10.0, 100.0, 12.0), text("3", 9.0, 95.0, 6.0), text("2", 16.0, 100.0, 12.0)];
        assert_eq!(read(&root, &[], &[]), ["^3√2"]);
        // The line over it says how far it goes.
        let root = [text("√k-1-1", 10.0, 100.0, 12.0)];
        assert_eq!(read(&root, &[across(16.0, 34.0, 90.0)], &[]), ["√(k-1)-1"]);
        assert_eq!(read(&root, &[across(16.0, 22.0, 90.0)], &[]), ["√k-1-1"]);
    }

    /// spec 004 FR25: brackets and one sign that a file draws as outlines are in the line that they stand in.
    #[test]
    fn drawn_signs_are_read() {
        let bow = |left: f64, turn: f64| {
            let across = [2.0, 1.0, 0.0, 0.0, 0.0, 1.0, 2.0, 1.8, 0.6, 0.6, 1.8]
                .map(|x| left + 1.0 + turn * (x - 1.0));
            let down = [90.0, 91.0, 94.0, 96.0, 99.0, 101.0, 102.0, 101.8, 97.0, 95.0, 90.2];
            Drawing { ends: across.into_iter().zip(down).collect(), curves: 8 }
        };
        let glyphs = [text("F", 10.0, 100.0, 12.0), text("x,y", 19.0, 100.0, 12.0)];
        let mut shown = Shown { glyphs: glyphs.concat(), width: 600.0, height: 800.0, ..Shown::default() };
        shown.drawings = vec![bow(16.5, 1.0), bow(37.5, -1.0)];
        assert_eq!(lines(&shown)[0].text(), "F(x,y)");
        // Two strokes between letters are a sign of their own, and in a table they are its lines.
        let down = |at: f64| Rule { left: at, right: at + 0.3, top: 88.0, bottom: 104.0 };
        let bars = Shown { glyphs: glyphs.concat(), rules: vec![down(16.4), down(18.3)], ..Shown::default() };
        assert_eq!(lines(&bars)[0].text(), "F‖x,y");
        let table = Shown { rules: vec![down(16.4), down(18.3), across(5.0, 50.0, 88.0)], ..bars };
        assert_eq!(lines(&table)[0].text(), "F x,y");
        // A picture is there with a mark, in the line or in one of its own.
        let picture = |left: f64, top: f64| Picture {
            place: Rule { left, right: left + 6.0, top, bottom: top + 12.0 },
            signs: Vec::new(),
        };
        let pictures = vec![picture(41.0, 91.0), picture(300.0, 400.0)];
        let marked = Shown { glyphs: glyphs.concat(), pictures, ..Shown::default() };
        assert_eq!(lines(&marked).iter().map(Line::text).collect::<Vec<_>>(), ["F x,y ▯", "▯"]);
        // Two circles of a figure say nothing.
        shown.drawings = vec![Drawing { ends: vec![(16.0, 90.0), (20.0, 95.0), (16.0, 100.0)], curves: 2 }];
        assert_eq!(lines(&shown)[0].text(), "F x,y");
    }

    /// spec 004 FR25: wide gaps are between the columns of a table, and in a line that is stretched they are between words.
    #[test]
    fn columns_are_told_from_words() {
        let words = |gap: f64| {
            let word = |i: usize| text("ab", 10.0 + i as f64 * (12.0 + gap), 100.0, 12.0);
            read(&(0..6).map(word).collect::<Vec<_>>(), &[], &[])
        };
        assert_eq!(words(4.0), ["ab ab ab ab ab ab"]);
        assert_eq!(words(14.0), ["ab ab ab ab ab ab"]);
        let columns = [text("ab", 10.0, 100.0, 12.0), text("cd", 60.0, 100.0, 12.0)];
        assert_eq!(read(&columns, &[], &[]), ["ab   cd"]);
    }

    /// spec 004 FR25: text that runs up the page is read from its own left, and a text that is written twice to look bold is there once.
    #[test]
    fn turned_and_doubled_text() {
        let up = |i: usize, text: &str| Glyph {
            text: text.into(),
            left: 100.0,
            right: 100.0,
            base: 300.0 - 6.0 * i as f64,
            quarters: 1,
            ..self::text("x", 0.0, 0.0, 12.0)[0].clone()
        };
        assert_eq!(read(&[vec![up(1, "p"), up(0, "u")]], &[], &[]), ["up"]);
        assert_eq!(read(&[text("ab", 10.0, 100.0, 12.0), text("ab", 10.3, 100.0, 12.0)], &[], &[]), ["ab"]);
    }
}
