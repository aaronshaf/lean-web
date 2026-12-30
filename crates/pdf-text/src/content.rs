//! What a page shows (ISO 32000-1, 8 and 9): its glyphs with their places, and the straight lines that tables are drawn with.
//!
//! What a file marks as an artifact of its pages is kept apart, the headers and footers: nobody wrote them, the program that made the
//! pages added them (14.8.2.2). Other artifacts can be text that this program did not know what to do with, as a row of a table is in
//! FIPS 197.

use std::collections::BTreeMap;
use std::rc::Rc;

use anyhow::{Context as _, Result, ensure};

use crate::file::{File, Page};
use crate::font::{Font, UNKNOWN};
use crate::names::Names;
use crate::object::{Dictionary, Object, Reader, Stream};

/// A glyph on a page. Places are in points, from the left and from the top of the page as it is shown.
#[derive(Clone, Debug)]
pub struct Glyph {
    pub text: String,
    pub left: f64,
    pub right: f64,
    /// Of the line that it stands on.
    pub base: f64,
    /// Of the font, in points.
    pub size: f64,
    pub font: Rc<Font>,
    /// How far the text is turned, in quarters, against the clock.
    pub quarters: u8,
    pub is_artifact: bool,
    /// The marked content that it is in, by which the structure of a tagged file finds it.
    pub mark: Option<Mark>,
}

/// Marked content with a number (14.7.4.4). The numbers of a drawing inside of a page are its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Mark {
    /// The object of the drawing, or nothing for the contents of the page itself.
    pub drawing: Option<u32>,
    pub number: u32,
}

/// A straight line, or a thin box, across or down.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Rule {
    pub left: f64,
    pub top: f64,
    pub right: f64,
    pub bottom: f64,
}

impl Rule {
    pub fn is_across(&self) -> bool {
        self.right - self.left >= self.bottom - self.top
    }
}

/// A straight line that goes neither across nor down.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Slant {
    pub low: (f64, f64),
    pub high: (f64, f64),
    /// Whether it is an edge of a small shape that is filled and has no curves, as the head of an arrow is, or a dash of a line
    /// that is drawn as a thin shape.
    pub is_of_a_head: bool,
}

impl Slant {
    /// Whether it goes from the left below to the right above, as steep and as high as a slash.
    pub fn is_like_slash(&self) -> bool {
        let (width, height) = (self.high.0 - self.low.0, self.low.1 - self.high.1);
        (6.0..30.0).contains(&height) && width > 0.2 * height && width < 0.6 * height
    }
}

/// What a page shows.
#[derive(Clone, Debug, Default)]
pub struct Shown {
    pub glyphs: Vec<Glyph>,
    pub rules: Vec<Rule>,
    /// Straight lines that go neither across nor down, from their lower end to the upper one.
    pub slants: Vec<Slant>,
    /// Glyphs of which nobody knows the character: their codes, and which they are.
    pub strangers: Vec<(u32, usize)>,
    /// Outlines with curves that are filled, as letters are that somebody draws.
    pub drawings: Vec<Drawing>,
    /// Pictures made of points.
    pub pictures: Vec<Picture>,
    /// The headers and footers that the file marks as such. They are no part of what the page says.
    pub of_page: Vec<Glyph>,
    pub width: f64,
    pub height: f64,
}

/// A picture made of points.
#[derive(Clone, Debug, PartialEq)]
pub struct Picture {
    pub place: Rule,
    /// What one sees of it, cut where nothing is above or below: where each part is, and which sign it shows. Nothing where somebody has
    /// not looked at all of them, or where the picture has no mask.
    pub signs: Vec<(Rule, String)>,
}

/// An outline that is filled, by the ends of its parts, the curves among them.
#[derive(Clone, Debug, PartialEq)]
pub struct Drawing {
    pub ends: Vec<(f64, f64)>,
    /// How many of its parts are curves.
    pub curves: usize,
}

impl Drawing {
    /// The sign that it is in a line of text. Quartz draws the brackets that are higher than the letters: a bow of eight curves, whose
    /// middle is to the left of its ends for the first one of a pair. And the addendum to SP 800-38A has one `⊕` like this, in the
    /// decryption of CBC-CS1: a ring and a cross.
    pub fn sign(&self) -> Option<&'static str> {
        let [left, right, top, bottom] = self.bounds();
        let (width, height) = (right - left, bottom - top);
        if (self.ends.len(), self.curves) == (47, 32) && (width - height).abs() < 0.05 * height {
            return Some("⊕");
        }
        let is_bow = (self.ends.len(), self.curves) == (11, 8) && height > 2.0 * width;
        let middle = self.ends.iter().filter(|end| (end.1 - (top + bottom) / 2.0).abs() < 0.2 * height);
        let (count, sum) = middle.fold((0, 0.0), |(count, sum), end| (count + 1, sum + end.0));
        (is_bow && count > 0).then(|| if sum / f64::from(count) < (left + right) / 2.0 { "(" } else { ")" })
    }

    /// Its left and right end, its top and its bottom.
    pub fn bounds(&self) -> [f64; 4] {
        let least = |values: &mut dyn Iterator<Item = f64>| values.fold(f64::MAX, f64::min);
        let most = |values: &mut dyn Iterator<Item = f64>| values.fold(f64::MIN, f64::max);
        let across = || self.ends.iter().map(|end| end.0);
        let down = || self.ends.iter().map(|end| end.1);
        [least(&mut across()), most(&mut across()), least(&mut down()), most(&mut down())]
    }
}

/// `[a b c d e f]`: a place x, y goes to ax + cy + e, bx + dy + f (8.3.3).
#[derive(Clone, Copy, Debug)]
struct Matrix([f64; 6]);

impl Matrix {
    const SAME: Matrix = Matrix([1.0, 0.0, 0.0, 1.0, 0.0, 0.0]);

    /// First `self`, then `next`.
    fn then(self, next: Matrix) -> Matrix {
        let ([a, b, c, d, e, f], [p, q, r, s, t, u]) = (self.0, next.0);
        Matrix([
            a * p + b * r,
            a * q + b * s,
            c * p + d * r,
            c * q + d * s,
            e * p + f * r + t,
            e * q + f * s + u,
        ])
    }

    fn at(self, x: f64, y: f64) -> (f64, f64) {
        let [a, b, c, d, e, f] = self.0;
        (a * x + c * y + e, b * x + d * y + f)
    }

    /// Where a part of a picture is, by its left and right end and by its top and bottom. The whole fills the square from 0 to 1, which has
    /// its first row at the top (8.9.5.2).
    fn square(self, [left, right, top, bottom]: [f64; 4]) -> Rule {
        let corners =
            [(left, top), (right, top), (left, bottom), (right, bottom)].map(|(x, y)| self.at(x, 1.0 - y));
        let least = |of: fn(&(f64, f64)) -> f64| corners.iter().map(of).fold(f64::MAX, f64::min);
        let most = |of: fn(&(f64, f64)) -> f64| corners.iter().map(of).fold(f64::MIN, f64::max);
        Rule {
            left: least(|at| at.0),
            right: most(|at| at.0),
            top: least(|at| at.1),
            bottom: most(|at| at.1),
        }
    }
}

/// The state of the graphics, as far as text needs it.
#[derive(Clone, Debug)]
struct State {
    matrix: Matrix,
    font: Option<Rc<Font>>,
    size: f64,
    letters: f64,
    words: f64,
    scale: f64,
    leading: f64,
    rise: f64,
    /// Whether text is written without being shown (9.3.6, table 106).
    is_hidden: bool,
    /// Whether what is filled, and what is stroked, is white: on a white page it shows nothing.
    is_white: (bool, bool),
    /// The drawing that is being drawn, by its object, and the marked content that it, or the page, is in.
    drawing: Option<u32>,
    mark: Option<Mark>,
}

/// Content that is no part of what the author says.
#[derive(Clone, Copy, PartialEq)]
enum Artifact {
    OfPage,
    Other,
}

pub struct Reading<'a> {
    file: &'a File,
    names: &'a Names,
    fonts: BTreeMap<u32, Rc<Font>>,
}

/// So deep can a drawing be in another one.
const DEEPEST: usize = 16;

impl<'a> Reading<'a> {
    pub fn new(file: &'a File, names: &'a Names) -> Reading<'a> {
        Reading { file, names, fonts: BTreeMap::new() }
    }

    pub fn page(&mut self, page: &Page) -> Result<Shown> {
        let [left, bottom, right, top] = page.bounds;
        // The page as it is shown, with its top at 0.
        let (matrix, width, height) = match page.quarters {
            1 => (Matrix([0.0, 1.0, 1.0, 0.0, -bottom, -left]), top - bottom, right - left),
            2 => (Matrix([-1.0, 0.0, 0.0, 1.0, right, -bottom]), right - left, top - bottom),
            3 => (Matrix([0.0, -1.0, -1.0, 0.0, top, right]), top - bottom, right - left),
            _ => (Matrix([1.0, 0.0, 0.0, -1.0, -left, top]), right - left, top - bottom),
        };
        let mut shown = Shown { width, height, ..Shown::default() };
        let state = State {
            matrix,
            font: None,
            size: 0.0,
            letters: 0.0,
            words: 0.0,
            scale: 1.0,
            leading: 0.0,
            rise: 0.0,
            is_hidden: false,
            is_white: (false, false),
            drawing: None,
            mark: None,
        };
        let operators = self.file.contents_of(page)?;
        self.run(&operators, &page.resources, state, &mut shown, 0)?;
        Ok(shown)
    }

    /// A picture, whose mask says which of its points one sees (11.6.5.3). SM3's standard has many of its signs as pictures, several in one,
    /// and with much around them that is empty.
    fn picture(&self, stream: &Stream, matrix: Matrix) -> Result<Picture> {
        let place = matrix.square([0.0, 1.0, 0.0, 1.0]);
        let mut picture = Picture { place, signs: Vec::new() };
        let Some(Object::Stream(mask)) = self.file.get(&stream.dictionary, "SMask")? else {
            return Ok(picture);
        };
        let number = |key: &str| -> Result<usize> {
            let number = self.file.get(&mask.dictionary, key)?.and_then(|n| n.integer());
            Ok(usize::try_from(number.with_context(|| format!("a mask without `{key}`"))?)?)
        };
        let (width, height, bits) = (number("Width")?, number("Height")?, number("BitsPerComponent")?);
        if bits != 1 {
            return Ok(picture);
        }
        let points = self.file.contents(&mask)?;
        let row = width.div_ceil(8);
        ensure!(points.len() >= row * height, "a mask with fewer points than it says");
        let is_seen = |x: usize, y: usize| points[y * row + x / 8] >> (7 - x % 8) & 1 == 1;
        let is_there = |x: usize| (0..height).any(|y| is_seen(x, y));
        let part = |at: usize, of: usize| at as f64 / of as f64;
        let mut from = 0;
        while let Some(left) = (from..width).find(|x| is_there(*x)) {
            let right = (left..width).find(|x| !is_there(*x)).unwrap_or(width);
            let is_row = |y: &usize| (left..right).any(|x| is_seen(x, *y));
            let (top, bottom) =
                ((0..height).find(is_row).unwrap_or(0), (0..height).rfind(is_row).unwrap_or(0) + 1);
            let shape: Vec<u8> = (top..bottom)
                .flat_map(|y| (left..right).map(move |x| (x, y)))
                .map(|(x, y)| u8::from(is_seen(x, y)))
                .collect();
            let ends = [part(left, width), part(right, width), part(top, height), part(bottom, height)];
            // Two shapes of another width can have the same points one after the other.
            let number = number_of(&[&u32::try_from(right - left)?.to_be_bytes()[..], &shape].concat());
            let Some(sign) = self.names.of_font(SHAPES).find(|(own, _)| **own == number) else {
                return Ok(Picture { place, signs: Vec::new() });
            };
            picture.signs.push((matrix.square(ends), sign.1.clone()));
            from = right;
        }
        Ok(picture)
    }

    fn font(&mut self, resources: &Dictionary, name: &str) -> Result<Rc<Font>> {
        let fonts = self.file.dictionary(resources, "Font")?;
        let font = fonts.get(name).with_context(|| format!("the font {name} is not there"))?;
        let number = if let Object::Reference(number) = font { Some(*number) } else { None };
        if let Some(font) = number.and_then(|number| self.fonts.get(&number)) {
            return Ok(font.clone());
        }
        let font = self.file.resolve(font)?;
        let font = font.dictionary().with_context(|| format!("the font {name} is no dictionary"))?;
        let font =
            Rc::new(Font::read(self.file, font, self.names).with_context(|| format!("the font {name}"))?);
        if let Some(number) = number {
            self.fonts.insert(number, font.clone());
        }
        Ok(font)
    }

    fn run(
        &mut self,
        operators: &[u8],
        resources: &Dictionary,
        first: State,
        shown: &mut Shown,
        depth: usize,
    ) -> Result<()> {
        ensure!(depth < DEEPEST, "drawings in drawings without an end");
        let mut reader = Reader::new(operators, 0);
        let mut state = first;
        let mut saved: Vec<State> = Vec::new();
        let mut before: Vec<Object> = Vec::new();
        // Of the text, and of the start of its line (9.4.2).
        let (mut text, mut line) = (Matrix::SAME, Matrix::SAME);
        // Marked content: whether each is an artifact, and which, and the number that each has.
        let mut marked: Vec<Option<Artifact>> = Vec::new();
        let mut marks: Vec<Option<Mark>> = Vec::new();
        // The path that is being made: where it is, where it began, and its straight parts.
        let mut path: Vec<[(f64, f64); 2]> = Vec::new();
        let (mut here, mut start) = ((0.0, 0.0), (0.0, 0.0));
        let mut drawing = Drawing { ends: Vec::new(), curves: 0 };
        while let Some(object) = reader.next()? {
            let Object::Word(word) = object else {
                before.push(object);
                continue;
            };
            let numbers: Vec<f64> = before.iter().filter_map(Object::number).collect();
            let number = |i: usize| numbers.get(i).copied().unwrap_or(0.0);
            let matrix = || Matrix([number(0), number(1), number(2), number(3), number(4), number(5)]);
            let is_of_page = marked.contains(&Some(Artifact::OfPage));
            let is_artifact = marked.iter().any(Option::is_some);
            let mark = marks.iter().rev().flatten().next().copied().or(state.mark);
            let next_line = |down: f64, line: &mut Matrix| {
                *line = Matrix([1.0, 0.0, 0.0, 1.0, 0.0, down]).then(*line);
                *line
            };
            match word.as_str() {
                "q" => saved.push(state.clone()),
                // Some writers have one more of these than of the others.
                "Q" => state = saved.pop().unwrap_or(state),
                "cm" => state.matrix = matrix().then(state.matrix),
                "BT" => (text, line) = (Matrix::SAME, Matrix::SAME),
                "Tc" => state.letters = number(0),
                "Tw" => state.words = number(0),
                "Tz" => state.scale = number(0) / 100.0,
                "TL" => state.leading = number(0),
                "Ts" => state.rise = number(0),
                "Tr" => state.is_hidden = matches!(number(0) as i64, 3 | 7),
                // White in gray, RGB or CMYK (8.6.4). A colour of another space is not white.
                "g" | "rg" | "k" | "G" | "RG" | "K" | "sc" | "scn" | "SC" | "SCN" => {
                    let is_white = match (word.as_str(), numbers.as_slice()) {
                        ("k" | "K", [0.0, 0.0, 0.0, 0.0]) => true,
                        ("k" | "K", _) => false,
                        (_, all) => !all.is_empty() && all.len() != 2 && all.iter().all(|n| *n == 1.0),
                    };
                    let is_fill = word.chars().next().is_some_and(char::is_lowercase);
                    if is_fill { state.is_white.0 = is_white } else { state.is_white.1 = is_white }
                }
                "Tf" => {
                    let name = before.first().and_then(Object::name).context("a font without a name")?;
                    state.font = Some(self.font(resources, name)?);
                    state.size = number(0);
                }
                "gs" => {
                    let name = before.first().and_then(Object::name).unwrap_or_default();
                    let states = self.file.dictionary(resources, "ExtGState")?;
                    let entries = self.file.dictionary(&states, name)?;
                    if let Some(Object::Array(font)) = self.file.get(&entries, "Font")? {
                        let size = font.get(1).and_then(Object::number).unwrap_or(0.0);
                        let own = [("F".to_string(), font[0].clone())].into();
                        let own = [("Font".to_string(), Object::Dictionary(own))].into();
                        (state.font, state.size) = (Some(self.font(&own, "F")?), size);
                    }
                }
                "Td" | "TD" => {
                    if word == "TD" {
                        state.leading = -number(1);
                    }
                    line = Matrix([1.0, 0.0, 0.0, 1.0, number(0), number(1)]).then(line);
                    text = line;
                }
                "Tm" => (text, line) = (matrix(), matrix()),
                "T*" => text = next_line(-state.leading, &mut line),
                "Tj" | "TJ" | "'" | "\"" => {
                    if word == "\"" {
                        (state.words, state.letters) = (number(0), number(1));
                    }
                    if word == "'" || word == "\"" {
                        text = next_line(-state.leading, &mut line);
                    }
                    let mut apart = Shown { height: shown.height, ..Shown::default() };
                    let mut one = |object: &Object| -> Result<()> {
                        match object {
                            Object::String(string) => {
                                let into = if is_of_page { &mut apart } else { &mut *shown };
                                let into = (!state.is_hidden).then_some(into);
                                text = show(string, &state, text, (is_artifact, mark), into)?;
                            }
                            other => {
                                let back = other.number().unwrap_or(0.0) / 1000.0 * state.size * state.scale;
                                text = Matrix([1.0, 0.0, 0.0, 1.0, -back, 0.0]).then(text);
                            }
                        }
                        Ok(())
                    };
                    match before.last() {
                        Some(Object::Array(all)) => all.iter().try_for_each(one)?,
                        Some(object @ Object::String(_)) => one(object)?,
                        _ => {}
                    }
                    shown.of_page.extend(apart.glyphs);
                }
                "BMC" | "BDC" => {
                    let tag = before.first().and_then(Object::name).unwrap_or_default();
                    let entries = match before.get(1) {
                        Some(Object::Name(name)) => {
                            let lists = self.file.dictionary(resources, "Properties")?;
                            self.file.dictionary(&lists, name)?
                        }
                        Some(object) => object.dictionary().cloned().unwrap_or_default(),
                        None => Dictionary::new(),
                    };
                    let kind = self.file.get(&entries, "Type")?;
                    let is_of_page = kind.as_ref().and_then(Object::name) == Some("Pagination");
                    let artifact = if is_of_page { Artifact::OfPage } else { Artifact::Other };
                    marked.push((tag == "Artifact").then_some(artifact));
                    let number = self.file.get(&entries, "MCID")?.and_then(|n| n.integer());
                    let number = number.and_then(|n| u32::try_from(n).ok());
                    marks.push(number.map(|number| Mark { drawing: state.drawing, number }));
                }
                "EMC" => {
                    marked.pop();
                    marks.pop();
                }
                "Do" => {
                    let name = before.first().and_then(Object::name).unwrap_or_default();
                    let objects = self.file.dictionary(resources, "XObject")?;
                    if let Some(Object::Stream(stream)) = self.file.get(&objects, name)? {
                        let kind = self.file.get(&stream.dictionary, "Subtype")?;
                        if kind.as_ref().and_then(Object::name) == Some("Image") && !is_of_page {
                            let picture = self.picture(&stream, state.matrix)?;
                            shown.pictures.push(picture);
                        }
                        if kind.as_ref().and_then(Object::name) == Some("Form") && !is_of_page {
                            let own = self.file.get(&stream.dictionary, "Matrix")?;
                            let own = own.as_ref().and_then(Object::array).unwrap_or_default();
                            let own: Vec<f64> = own.iter().filter_map(Object::number).collect();
                            let own = <[f64; 6]>::try_from(own).map_or(Matrix::SAME, Matrix);
                            let number = match objects.get(name) {
                                Some(Object::Reference(number)) => Some(*number),
                                _ => None,
                            };
                            let mark = marks.iter().rev().flatten().next().copied().or(state.mark);
                            let inside = State {
                                matrix: own.then(state.matrix),
                                drawing: number,
                                mark,
                                ..state.clone()
                            };
                            let mut resources = resources.clone();
                            resources.extend(self.file.dictionary(&stream.dictionary, "Resources")?);
                            let operators = self.file.contents(&stream)?;
                            self.run(&operators, &resources, inside, shown, depth + 1)?;
                        }
                    }
                }
                // A picture in place: its entries, `ID`, one space, and its bytes up to `EI`.
                "ID" => {
                    let rest = &operators[reader.at..];
                    let is_end = |at: &usize| {
                        rest[*at..].starts_with(b"EI")
                            && rest.get(at.wrapping_sub(1)).is_some_and(|b| crate::object::is_space(*b))
                            && rest.get(at + 2).is_none_or(|b| crate::object::is_space(*b))
                    };
                    let end = (1..rest.len()).find(is_end).context("a picture without an end")?;
                    if !is_of_page {
                        let place = state.matrix.square([0.0, 1.0, 0.0, 1.0]);
                        // SEC 2 has the lines of its tables like this.
                        match (place.right - place.left).min(place.bottom - place.top) < 2.0 {
                            true => shown.rules.push(place),
                            false => shown.pictures.push(Picture { place, signs: Vec::new() }),
                        }
                    }
                    reader.at += end + 2;
                }
                "m" => {
                    here = state.matrix.at(number(0), number(1));
                    start = here;
                    drawing.ends.push(here);
                }
                "l" => {
                    let to = state.matrix.at(number(0), number(1));
                    path.push([here, to]);
                    here = to;
                    drawing.ends.push(here);
                }
                "c" | "v" | "y" => {
                    let end = if word == "c" { 4 } else { 2 };
                    here = state.matrix.at(number(end), number(end + 1));
                    drawing.ends.push(here);
                    drawing.curves += 1;
                }
                "h" => {
                    path.push([here, start]);
                    here = start;
                }
                "re" => {
                    let (x, y, w, h) = (number(0), number(1), number(2), number(3));
                    let corners = [(x, y), (x + w, y), (x + w, y + h), (x, y + h)];
                    let corners = corners.map(|(x, y)| state.matrix.at(x, y));
                    path.extend([0, 1, 2, 3].map(|i| [corners[i], corners[(i + 1) % 4]]));
                    (here, start) = (corners[0], corners[0]);
                }
                "S" | "s" | "f" | "F" | "f*" | "B" | "B*" | "b" | "b*" => {
                    let is_filled = !matches!(word.as_str(), "S" | "s");
                    let is_white = if is_filled { state.is_white.0 } else { state.is_white.1 };
                    if !is_of_page && !is_white {
                        shown.rules.extend(path.iter().filter_map(rule));
                        // A small triangle that is filled is the head of an arrow.
                        // A file can leave its last edge out, as filling closes it. One that draws it closes it itself.
                        let is_closed = path.first().zip(path.last()).is_some_and(|(first, last)| {
                            (first[0].0 - last[1].0).abs() < 0.3 && (first[0].1 - last[1].1).abs() < 0.3
                        });
                        let is_small =
                            path.iter().all(|[from, to]| (from.0 - to.0).hypot(from.1 - to.1) < 8.0);
                        // Its corners, without a part that goes back to where it began or is no part at all.
                        let is_point =
                            |[from, to]: &&[(f64, f64); 2]| (from.0 - to.0).hypot(from.1 - to.1) < 0.05;
                        let corners = path.iter().filter(|part| !is_point(part)).count();
                        let is_triangle = match corners {
                            2 => is_filled,
                            3 => is_filled || is_closed,
                            _ => false,
                        };
                        // A small shape that is filled and has no curves is of a drawing: the head of an arrow, or a dash of a
                        // line that is drawn as a thin shape, as in the figures of X.501.
                        let is_head =
                            drawing.curves == 0 && is_small && (is_triangle || is_filled && corners > 3);
                        let parts = path.iter().filter_map(slant);
                        let parts = parts.map(|slant| Slant { is_of_a_head: is_head, ..slant });
                        shown.slants.extend(parts);
                        if is_filled && drawing.curves > 0 {
                            shown.drawings.push(drawing.clone());
                        }
                    }
                    path.clear();
                    drawing = Drawing { ends: Vec::new(), curves: 0 };
                }
                "n" => {
                    path.clear();
                    drawing = Drawing { ends: Vec::new(), curves: 0 };
                }
                _ => {}
            }
            before.clear();
        }
        Ok(())
    }
}

/// The name of the shapes among what people have read.
const SHAPES: &str = "SHAPES";

/// A number for some bytes: the upper half of their hash by FNV-1a in 64 bits. That's enough to tell some hundred shapes apart.
fn number_of(bytes: &[u8]) -> u32 {
    const START: u64 = 0xcbf2_9ce4_8422_2325;
    let hash = bytes.iter().fold(START, |hash, b| (hash ^ u64::from(*b)).wrapping_mul(0x100_0000_01b3));
    u32::try_from(hash >> 32).unwrap_or_default()
}

/// A part of a path that goes across or down.
fn rule([from, to]: &[(f64, f64); 2]) -> Option<Rule> {
    let rule = Rule {
        left: from.0.min(to.0),
        right: from.0.max(to.0),
        top: from.1.min(to.1),
        bottom: from.1.max(to.1),
    };
    let (width, height) = (rule.right - rule.left, rule.bottom - rule.top);
    (width.min(height) < 0.5 && width.max(height) > 4.0).then_some(rule)
}

/// A part of a path that is neither across nor down.
fn slant([from, to]: &[(f64, f64); 2]) -> Option<Slant> {
    let (low, high) = if from.1 > to.1 { (*from, *to) } else { (*to, *from) };
    let is_one = (low.0 - high.0).abs() >= 0.5 && low.1 - high.1 >= 0.5;
    is_one.then_some(Slant { low, high, is_of_a_head: false })
}

/// Show a string, and give the matrix of the text after it (9.4.4).
fn show(
    string: &[u8],
    state: &State,
    mut text: Matrix,
    (is_artifact, mark): (bool, Option<Mark>),
    mut shown: Option<&mut Shown>,
) -> Result<Matrix> {
    let font = state.font.as_ref().context("text without a font")?;
    for code in font.codes(string) {
        let own = Matrix([state.size * state.scale, 0.0, 0.0, state.size, 0.0, state.rise]);
        let matrix = own.then(text).then(state.matrix);
        let space = state.letters + if code.is_space { state.words } else { 0.0 };
        let width = (code.width * state.size + space) * state.scale;
        if let Some(shown) = &mut shown {
            let [a, b, c, d, ..] = matrix.0;
            let (from, to) = (matrix.at(0.0, -code.drop), matrix.at(code.width, -code.drop));
            // The page goes down, so text that is upright has a negative `d`.
            let quarters = match (a.abs() >= b.abs(), a >= 0.0, b <= 0.0) {
                (true, true, _) => 0,
                (false, _, true) => 1,
                (true, false, _) => 2,
                (false, _, false) => 3,
            };
            if code.text.is_none() {
                shown.strangers.push((code.code, shown.glyphs.len()));
            }
            shown.glyphs.push(Glyph {
                text: code.text.map_or(UNKNOWN.to_string(), str::to_string),
                left: from.0.min(to.0),
                right: from.0.max(to.0),
                base: from.1,
                size: c.hypot(d) * font.scale,
                font: font.clone(),
                quarters,
                is_artifact,
                mark,
            });
        }
        text = Matrix([1.0, 0.0, 0.0, 1.0, width, 0.0]).then(text);
    }
    Ok(text)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: what a mask lets through is cut into its shapes, each with its place on the page, and a picture with a shape that
    /// nobody has looked at shows nothing.
    #[test]
    fn pictures_are_cut_into_signs() {
        // Eight points by four: `|` in the first column, and a square of two at the end.
        let mask = [0b1000_0000, 0b1000_0011, 0b1000_0011, 0b1000_0000];
        let mut file =
            b"%PDF-1.4\n1 0 obj << /Width 8 /Height 4 /BitsPerComponent 1 /Length 4 >> stream\n".to_vec();
        file.extend(mask);
        file.extend(b"\nendstream endobj\n");
        let second = file.len();
        file.extend(b"2 0 obj << /Subtype /Image /SMask 1 0 R /Length 0 >> stream\n\nendstream endobj\n");
        let table = file.len();
        let entries = format!("{:010} 00000 n \n{second:010} 00000 n \n", 9);
        file.extend(
            format!("xref\n0 3\n0000000000 65535 f \n{entries}trailer << >>\nstartxref\n{table}").bytes(),
        );
        let file = File::read(file).unwrap();
        let Object::Stream(picture) = file.object(2).unwrap() else { panic!("no picture") };
        // As large as 80 by 40 points, with its lower left corner 10 points from the left and 100 from the top.
        let matrix = Matrix([80.0, 0.0, 0.0, -40.0, 10.0, 100.0]);
        let shape = |width: u32, points: &[u8]| number_of(&[&width.to_be_bytes()[..], points].concat());
        let of = |known: &[(u32, &str)]| {
            let names = Names::with(SHAPES, known);
            Reading::new(&file, &names).picture(&picture, matrix).unwrap()
        };
        let (bar, square) = ((shape(1, &[1; 4]), "|"), (shape(2, &[1; 4]), "□"));
        let whole = Rule { left: 10.0, right: 90.0, top: 60.0, bottom: 100.0 };
        let read = of(&[bar, square]);
        assert_eq!(read.place, whole);
        let expected = [
            (Rule { left: 10.0, right: 20.0, top: 60.0, bottom: 100.0 }, "|".to_string()),
            (Rule { left: 70.0, right: 90.0, top: 70.0, bottom: 90.0 }, "□".to_string()),
        ];
        assert_eq!(read.signs, expected);
        assert!(of(&[bar]).signs.is_empty());
    }
}
