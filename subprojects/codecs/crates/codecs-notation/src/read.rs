//! What is read of a text: each piece of its notation, in its section, with the text's slips corrected.

use anyhow::{Context as _, Result, bail, ensure};

use crate::markdown::{self, Kind, Section};
use crate::parse;
use crate::signs::{Form, Piece, Sign};
use crate::spec::Spec;
use crate::tree::Item;

/// A sign that a text has too much, or that it lacks.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Correction {
    section: String,
    piece: usize,
    goes: bool,
    /// The number of the sign in the piece, from 1.
    at: usize,
    sign: String,
    /// What it is instead, when it only is another one.
    by: Option<String>,
    /// The page of `docs/spec-issues/` that says why.
    page: String,
}

fn corrections(source: &str) -> Result<Vec<Correction>> {
    let mut all = Vec::new();
    for line in source.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let mut words: Vec<&str> = line.split_whitespace().collect();
        let by = (words.len() == 7 && words[2] == "=").then(|| words.remove(5).to_string());
        let [section, piece, what, at, sign, page] = words[..] else { bail!("a correction is no `{line}`") };
        ensure!(
            ["-", "+"].contains(&what) || by.is_some(),
            "a sign goes or comes, or is another one, and `{what}` is none of these"
        );
        let number = |own: &str| own.parse().with_context(|| format!("`{own}` in the place of a number"));
        let (piece, at) = (number(piece)?, number(at)?);
        let (section, sign, page) = (section.into(), sign.into(), page.into());
        all.push(Correction { section, piece, goes: what != "+", at, sign, by, page });
    }
    Ok(all)
}

/// A piece, and what it says.
#[derive(Clone, Debug)]
pub struct Read {
    pub section: String,
    pub title: String,
    /// Which piece of the section it is, from 1.
    pub piece: usize,
    /// Its file and line, for messages.
    pub place: String,
    pub is_syntax: bool,
    pub items: Vec<Item>,
    signs: Piece,
    source: String,
    corrections: Vec<Correction>,
}

/// A piece that nothing is made of.
pub struct Open {
    pub section: String,
    pub piece: usize,
    pub place: String,
    pub why: String,
    /// Whether that is as it should be.
    pub is_meant: bool,
}

/// Every piece of these sections.
pub fn pieces(spec: &Spec, sections: &[Section]) -> Result<(Vec<Read>, Vec<Open>)> {
    pieces_with(spec, sections, corrections(spec.corrections)?)
}

/// The same with these corrections, all of which have to have their place.
fn pieces_with(
    spec: &Spec,
    sections: &[Section],
    mut corrections: Vec<Correction>,
) -> Result<(Vec<Read>, Vec<Open>)> {
    let (mut all, mut open) = (Vec::new(), Vec::new());
    for section in sections {
        let is_piece = |kind: Kind| matches!(kind, Kind::Syntax | Kind::Code);
        for (at, block) in section.blocks.iter().filter(|block| is_piece(block.kind)).enumerate() {
            let (number, piece) = (&section.number, at + 1);
            let place = markdown::at(section, block);
            let form = if block.kind == Kind::Syntax { Form::Table } else { Form::Code };
            if let Some((.., why)) = spec.left_out.iter().find(|(own, nth, _)| own == number && *nth == piece)
            {
                open.push(Open {
                    section: number.clone(),
                    piece,
                    place,
                    why: why.to_string(),
                    is_meant: true,
                });
                continue;
            }
            let own = |one: &mut Correction| one.section == *number && one.piece == piece;
            let mut own: Vec<_> = corrections.extract_if(.., own).collect();
            let read = Piece::cut(&block.source, form, block.line).and_then(|signs| {
                own.extend(comma(number, piece, &signs.signs));
                let is_list = spec.arrays == Some((&**number, piece));
                let signs_read = corrected(&signs.signs, &own)?;
                let items = if is_list { parse::arrays(&signs_read)? } else { parse::items(&signs_read)? };
                Ok(Read {
                    section: number.clone(),
                    title: section.title.clone(),
                    piece,
                    place: place.clone(),
                    is_syntax: block.kind == Kind::Syntax,
                    items,
                    signs,
                    source: block.source.clone(),
                    corrections: own,
                })
            });
            match read {
                Ok(read) => all.push(read),
                Err(why) => {
                    let why = format!("{why:#}");
                    open.push(Open { section: number.clone(), piece, place, why, is_meant: false });
                }
            }
        }
    }
    if let Some(one) = corrections.first() {
        bail!("{} has no piece {} to correct", one.section, one.piece);
    }
    Ok((all, open))
}

/// The comma behind a formula, where the sentence goes on in which it stands. It is no sign of the notation, and no slip.
fn comma(section: &str, piece: usize, signs: &[Sign]) -> Option<Correction> {
    let last = signs.last().filter(|sign| sign.text == ",")?;
    let (section, sign, page) = (section.to_string(), last.text.clone(), String::new());
    Some(Correction { section, piece, goes: true, at: signs.len(), sign, by: None, page })
}

/// The signs of a piece with their numbers, a line of the source in a line, for who writes a correction.
pub fn numbered(sections: &[Section], section: &str, piece: usize) -> Result<String> {
    let own = sections.iter().find(|one| one.number == section).context("no such section")?;
    let mut blocks = own.blocks.iter().filter(|block| matches!(block.kind, Kind::Syntax | Kind::Code));
    let block = blocks.nth(piece.saturating_sub(1)).context("no such piece")?;
    let form = if block.kind == Kind::Syntax { Form::Table } else { Form::Code };
    let (mut out, mut line) = (String::new(), 0);
    for (at, sign) in Piece::cut(&block.source, form, block.line)?.signs.iter().enumerate() {
        if sign.line != line {
            line = sign.line;
            out.push_str(&format!("\n{line:5}:"));
        }
        out.push_str(&format!(" {}`{}`", at + 1, sign.text));
    }
    Ok(out)
}

/// The signs of a piece as they are meant.
fn corrected(signs: &[Sign], corrections: &[Correction]) -> Result<Vec<Sign>> {
    let mut signs: Vec<Sign> = signs.to_vec();
    // From the last one to the first, so that the numbers of the others stay.
    for one in corrections.iter().rev() {
        if one.goes {
            let there = one.at.checked_sub(1).and_then(|at| signs.get(at));
            ensure!(there.is_some_and(|sign| sign.text == one.sign), "sign {} is no `{}`", one.at, one.sign);
            match &one.by {
                Some(by) => signs[one.at - 1].text.clone_from(by),
                None => drop(signs.remove(one.at - 1)),
            }
        } else {
            ensure!((2..=signs.len() + 1).contains(&one.at), "there is no sign {}", one.at);
            let mut own = signs[one.at - 2].clone();
            own.text.clone_from(&one.sign);
            signs.insert(one.at - 1, own);
        }
    }
    Ok(signs)
}

impl Read {
    /// The piece as the text has it.
    pub fn source(&self) -> &str {
        &self.source
    }

    /// The signs of what was read, as the text has them.
    pub fn signs(&self) -> Vec<String> {
        let mut signs = Vec::new();
        self.items.iter().for_each(|item| item.signs(&mut signs));
        for one in &self.corrections {
            if one.by.is_some() {
                signs[one.at - 1].clone_from(&one.sign);
            } else if one.goes {
                signs.insert((one.at - 1).min(signs.len()), one.sign.clone());
            } else if one.at <= signs.len() {
                signs.remove(one.at - 1);
            }
        }
        signs
    }

    /// Whether what was read gives the piece again, byte for byte.
    pub fn check(&self) -> Result<()> {
        let again = self.signs.with(&self.signs()).with_context(|| self.place.clone())?;
        ensure!(again == self.source, "{}: another piece than the text has", self.place);
        Ok(())
    }
}

/// The pieces of a text of our own.
#[cfg(test)]
pub fn own_pieces(sections: &[Section]) -> Vec<Read> {
    let (all, open) = pieces_with(&Spec { left_out: &[], ..crate::spec::AV1 }, sections, vec![]).unwrap();
    assert!(open.is_empty(), "{}", open[0].why);
    all
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::readings::Readings;
    use crate::spec::{AV1, VP9};

    fn cut(source: &str) -> Piece {
        Piece::cut(source, Form::Code, 1).unwrap()
    }

    /// spec 068 FR21: a slip is corrected where it is, and what was read gives the text back with it.
    #[test]
    fn slips_are_corrected() {
        let read = |source: &str, own: &str| {
            let (signs, own) = (cut(source), corrections(own).unwrap());
            Read {
                section: "1".into(),
                title: String::new(),
                piece: 1,
                place: String::new(),
                is_syntax: false,
                items: parse::items(&corrected(&signs.signs, &own).unwrap()).unwrap(),
                signs,
                source: source.into(),
                corrections: own,
            }
        };
        let own = corrections("# no\na.1 2 - 4 ) page\na.1 2 + 8 } page\n").unwrap();
        let signs = cut("a = b ) + { c").signs;
        let texts: Vec<_> = corrected(&signs, &own).unwrap().into_iter().map(|sign| sign.text).collect();
        assert_eq!(texts.join(" "), "a = b + { c }");
        assert!(corrected(&cut("a = b").signs, &own).is_err());
        for wrong in ["a.1 2 - 4 )", "a.1 2 ? 4 ) page", "a.1 b - 4 ) page"] {
            assert!(corrections(wrong).is_err(), "{wrong}");
        }
        let own = read("a[ 1 ] = b )\nwhile ( c ) {\n  d++\n", "1 1 - 7 ) page\n1 1 + 15 } page\n");
        own.check().unwrap();
        assert_eq!(own.items.len(), 2);
        // A sign that is another one, and what has to stand behind it.
        let own = read(
            "aa = Bb_1\ncc = 1\n",
            "1 1 = 3 Bb_1 bb page\n1 1 + 4 [ page\n1 1 + 4 1 page\n1 1 + 4 ] page\n",
        );
        own.check().unwrap();
        assert_eq!(own.items, read("aa = bb[ 1 ]\ncc = 1\n", "").items);
        assert!(corrected(&cut("aa = cc").signs, &corrections("1 1 = 3 Bb bb page\n").unwrap()).is_err());
        // A formula with the comma of the sentence around it.
        let (signs, plain) = (cut("a = max( b, c ),"), cut("a = max( b, c )"));
        let own: Vec<_> = comma("1", 1, &signs.signs).into_iter().collect();
        assert!(
            own.len() == 1 && comma("1", 1, &plain.signs).is_none() && parse::items(&signs.signs).is_err()
        );
        let texts = |all: &[Sign]| all.iter().map(|sign| sign.text.clone()).collect::<Vec<_>>();
        assert_eq!(texts(&corrected(&signs.signs, &own).unwrap()), texts(&plain.signs));
    }

    /// Every correction of a text has a page that explains it, with its row in the list of pages, and an entry in DIFFERENCES.md that leads there; and there is no
    /// entry for another.
    fn have_pages(spec: &Spec, title: &str) {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        let read = |path: &str| {
            std::fs::read_to_string(root.join(path)).unwrap_or_else(|why| panic!("{path}: {why}"))
        };
        let (list, differences) = (read("docs/spec-issues/README.md"), read("DIFFERENCES.md"));
        let readings = Readings::parse(spec.readings).unwrap();
        let mut pages: Vec<String> =
            corrections(spec.corrections).unwrap().into_iter().map(|own| own.page).collect();
        pages.extend(readings.pages().into_iter().map(str::to_string));
        pages.sort();
        pages.dedup();
        for page in &pages {
            assert!(root.join(format!("docs/spec-issues/{page}.md")).is_file(), "no page {page}");
            assert!(list.contains(&format!("\n| [{page}]({page}.md) | ")), "no row for {page}");
        }
        let own = differences.split("\n## ").find(|own| own.starts_with(&format!("{title}\n"))).unwrap();
        let entries =
            own.split("(docs/spec-issues/").skip(1).filter_map(|own| Some(own.split_once(".md)")?.0));
        let entries: Vec<&str> = entries.collect();
        assert!(pages.iter().all(|page| entries.contains(&&**page)), "{pages:?} are not all in {entries:?}");
        // The others are rules of a decoder.
        for page in entries {
            assert!(root.join(format!("docs/spec-issues/{page}.md")).is_file(), "no page {page}");
        }
    }

    /// spec 068 FR21, spec 004 FR26: every correction of AV1's text has its page, and its entry in DIFFERENCES.md.
    #[test]
    fn corrections_of_av1_have_a_page_and_an_entry() {
        have_pages(&AV1, "AV1");
    }

    /// spec 068 FR7, spec 004 FR26: the same for VP9's.
    #[test]
    fn corrections_of_vp9_have_a_page_and_an_entry() {
        have_pages(&VP9, "VP9");
    }
}
