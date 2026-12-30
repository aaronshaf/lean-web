//! Signs that a file draws, or shows as pictures, each as a glyph in the line that it stands in.

use std::rc::Rc;

use crate::content::{Drawing, Glyph, Picture, Rule};
use crate::font::Font;
use crate::lines::{Cell, Line, PICTURE, is_blank, middle};

/// The signs that are drawn, each on the base of the letter beside it.
pub fn signs(glyphs: &[Glyph], drawings: &[Drawing]) -> Vec<Glyph> {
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
pub fn of_a_picture(place: &Rule) -> Line {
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
        plain: 0,
        is_artifact: false,
    }
}

/// The signs that pictures show, each on the base of the letters beside it, and the pictures that are no signs of a line.
pub fn pictures(glyphs: &[Glyph], pictures: &[Picture]) -> (Vec<Glyph>, Vec<Rule>) {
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
                    mark: None,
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
pub fn bars(glyphs: &[Glyph], rules: &[Rule]) -> Vec<Glyph> {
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

/// `⊞`, which the paper on RIPEMD-160 draws as a box with a cross.
pub fn boxes(glyphs: &[Glyph], rules: &[Rule]) -> Vec<Glyph> {
    let is_near = |a: f64, b: f64| (a - b).abs() < 0.8;
    let of = |top: &Rule| {
        let width = top.right - top.left;
        let is_across = |down: f64| {
            let is_it = |rule: &Rule| {
                rule.is_across()
                    && is_near(rule.left, top.left)
                    && is_near(rule.right, top.right)
                    && is_near(rule.top, down)
            };
            rules.iter().any(is_it)
        };
        let is_down = |left: f64| {
            let is_it = |rule: &Rule| {
                !rule.is_across()
                    && is_near(rule.left, left)
                    && is_near(rule.top, top.top)
                    && is_near(rule.bottom, top.top + width)
            };
            rules.iter().any(is_it)
        };
        let is_box = top.is_across()
            && (4.0..12.0).contains(&width)
            && is_across(top.top + width / 2.0)
            && is_across(top.top + width)
            && [0.0, width / 2.0, width].iter().all(|across| is_down(top.left + across));
        let gap = |glyph: &Glyph| (top.left - glyph.right).max(glyph.left - top.right);
        let is_beside = |glyph: &&Glyph| {
            !is_blank(glyph)
                && glyph.base > top.top + 0.5 * width
                && glyph.base < top.top + 1.3 * width
                && gap(glyph) < 2.0 * glyph.size
        };
        let order = |a: &&Glyph, b: &&Glyph| b.size.total_cmp(&a.size).then(gap(a).total_cmp(&gap(b)));
        let letter = glyphs.iter().filter(is_beside).min_by(order).filter(|_| is_box)?;
        Some(Glyph { text: "⊞".to_string(), left: top.left, right: top.right, ..letter.clone() })
    };
    rules.iter().filter_map(of).collect()
}

/// `_` where a file draws it as a thin box on the base of a line, in the gap between two words: X.509 joins `attribute_certificates` so,
/// three times on one page, in green.
pub fn underscores(glyphs: &[Glyph], rules: &[Rule]) -> Vec<Glyph> {
    let of = |rule: &Rule| {
        let width = rule.right - rule.left;
        // A little below the base, as `_` is.
        let is_on = |glyph: &&Glyph| {
            let below = (rule.top - glyph.base) / glyph.size;
            !is_blank(glyph) && below > 0.0 && below < 0.25
        };
        let gap = |glyph: &Glyph, is_before: bool| {
            if is_before { rule.left - glyph.right } else { glyph.left - rule.right }
        };
        let is_next = |glyph: &&Glyph, is_before: bool| {
            is_on(glyph)
                && glyph.text.starts_with(char::is_alphabetic)
                && gap(glyph, is_before).abs() < 0.1 * glyph.size
        };
        let before = glyphs.iter().find(|glyph| is_next(glyph, true))?;
        let after = glyphs.iter().find(|glyph| is_next(glyph, false))?;
        let is_over =
            |glyph: &Glyph| is_on(&glyph) && middle(glyph) > rule.left && middle(glyph) < rule.right;
        // The underline of a link goes on under the words beside.
        let is_of_line = |other: &Rule| {
            let gap = (other.left - rule.right).max(rule.left - other.right);
            let is_other = (other.right - other.left - width).abs() > 0.5;
            other.is_across() && (other.top - rule.top).abs() < 0.5 && gap < 1.0 && is_other
        };
        let is_alone = !glyphs.iter().any(is_over) && !rules.iter().any(is_of_line);
        let is_thin = rule.bottom - rule.top < 0.8 && width > 0.3 * before.size && width < 0.8 * before.size;
        let is_one = is_alone && is_thin && (before.base - after.base).abs() < 0.05 * before.size;
        is_one.then(|| Glyph { text: "_".to_string(), left: rule.left, right: rule.right, ..before.clone() })
    };
    let mut found: Vec<Glyph> = Vec::new();
    for glyph in rules.iter().filter(|rule| rule.is_across()).filter_map(of) {
        if !found
            .iter()
            .any(|other| (other.left - glyph.left).abs() < 0.5 && (other.base - glyph.base).abs() < 0.5)
        {
            found.push(glyph);
        }
    }
    found
}
