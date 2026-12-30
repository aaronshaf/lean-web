//! What a tagged PDF says of its own structure (ISO 32000-2, 14.7 and 14.8): which of its glyphs are a heading, a paragraph or a cell of a
//! table. Nobody has to find that out from where they stand on the page.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

use crate::content::{Glyph, Mark, Reading, Shown};
use crate::edits::{self, Edit, Remark, Style};
use crate::file::File;
use crate::lines::SPACE;
use crate::names::Names;
use crate::object::{Dictionary, Object};

/// A part of the text, with what is in it.
#[derive(Clone, Debug, Default)]
pub struct Element {
    /// `Table`, `TR` or `H2`: a name of the file's own is followed to the standard one that its role map has for it.
    pub kind: String,
    pub parts: Vec<Part>,
    /// Such as `ColSpan` of a cell.
    pub attributes: Dictionary,
    /// The number of its object, by which one names it.
    pub object: u32,
}

#[derive(Clone, Debug)]
pub enum Part {
    Element(Element),
    /// Marked content of a page, which counts from 0.
    Content(usize, Mark),
    /// Something of a page that is no content of it, such as the field of a link.
    Object(u32),
}

impl Element {
    pub fn elements(&self) -> impl Iterator<Item = &Element> {
        self.parts
            .iter()
            .filter_map(|part| if let Part::Element(element) = part { Some(element) } else { None })
    }

    /// Every element below it with one of these kinds, in the order of the text, and of those in each other the outer one.
    pub fn below<'a>(&'a self, kinds: &[&str]) -> Vec<&'a Element> {
        let mut found = Vec::new();
        self.find(kinds, &mut found);
        found
    }

    fn find<'a>(&'a self, kinds: &[&str], found: &mut Vec<&'a Element>) {
        for element in self.elements() {
            if kinds.contains(&element.kind.as_str()) {
                found.push(element);
            } else {
                element.find(kinds, found);
            }
        }
    }
}

impl Part {
    /// The marked content that it has, also below it.
    fn contents(&self, found: &mut Vec<(usize, Mark)>) {
        match self {
            Part::Element(element) => element.parts.iter().for_each(|part| part.contents(found)),
            Part::Content(page, mark) => found.push((*page, *mark)),
            Part::Object(_) => {}
        }
    }
}

/// A letter of a text, or what somebody has put in between.
#[derive(Clone, Debug, PartialEq)]
pub struct Letter {
    pub text: String,
    /// The page, which counts from 0, and the glyph there; of what is put in, the one that it stands behind.
    pub page: usize,
    pub glyph: usize,
    pub is_bold: bool,
    pub is_italic: bool,
    pub is_fixed: bool,
    /// Whether it stands higher than the letters around it, or lower.
    pub script: Script,
    /// Whether it is the first one of its line.
    pub is_first: bool,
    /// The correction that has put it in, by the number of its object.
    pub edit: Option<u32>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Script {
    #[default]
    No,
    Above,
    Below,
}

/// A tagged PDF: its structure, and what its pages show.
pub struct Tagged {
    pub root: Element,
    pub pages: Vec<Shown>,
    /// The glyphs of each marked content, in the order in which they are drawn.
    places: BTreeMap<(usize, Mark), Vec<usize>>,
    /// The corrections that stand on its pages, and the remarks beside them.
    pub edits: Vec<Edit>,
    pub remarks: Vec<Remark>,
    /// The glyphs that a correction strikes out, by the page, and what it puts in behind one.
    struck: BTreeSet<(usize, usize)>,
    put: BTreeMap<(usize, usize), Vec<usize>>,
    /// Glyphs of which nobody knows the character, by the font and the code.
    pub unknown: BTreeMap<(String, u32), usize>,
}

/// So deep are elements in each other, at most.
const DEEPEST: usize = 64;

impl Tagged {
    pub fn read(bytes: Vec<u8>, names: &Names) -> Result<Tagged> {
        let file = File::read(bytes)?;
        let all = file.pages()?;
        let numbers: BTreeMap<u32, usize> =
            all.iter().enumerate().map(|(i, page)| (page.number, i)).collect();
        let catalog = file.dictionary(&file.trailer, "Root")?;
        let tree = file.dictionary(&catalog, "StructTreeRoot")?;
        ensure!(!tree.is_empty(), "it has no structure: it is no tagged PDF");
        let roles = file.dictionary(&tree, "RoleMap")?;
        let mut root = Element { kind: "StructTreeRoot".to_string(), ..Element::default() };
        let from = Reader { file: &file, pages: &numbers, roles: &roles };
        if let Some(kids) = tree.get("K") {
            from.parts(kids, None, &mut root.parts, 0)?;
        }
        let mut reading = Reading::new(&file, names);
        let mut pages = Vec::new();
        let mut places: BTreeMap<(usize, Mark), Vec<usize>> = BTreeMap::new();
        let mut unknown: BTreeMap<(String, u32), usize> = BTreeMap::new();
        let (mut edits, mut remarks) = (Vec::new(), Vec::new());
        for (i, page) in all.iter().enumerate() {
            let shown = reading.page(page).with_context(|| format!("page {}", i + 1))?;
            for (code, glyph) in &shown.strangers {
                *unknown.entry((shown.glyphs[*glyph].font.name.clone(), *code)).or_default() += 1;
            }
            for (glyph, mark) in
                shown.glyphs.iter().enumerate().filter_map(|(at, glyph)| Some((at, glyph.mark?)))
            {
                places.entry((i, mark)).or_default().push(glyph);
            }
            let (own, beside) =
                edits::of_a_page(&file, page, i, &shown).with_context(|| format!("page {}", i + 1))?;
            edits.extend(own);
            remarks.extend(beside);
            pages.push(shown);
        }
        let mut struck = BTreeSet::new();
        let mut put: BTreeMap<(usize, usize), Vec<usize>> = BTreeMap::new();
        for (number, edit) in edits.iter().enumerate() {
            struck.extend(edit.struck.iter().map(|glyph| (edit.page, *glyph)));
            if let Some(at) = edit.at.filter(|_| !edit.text.is_empty()) {
                put.entry((edit.page, at)).or_default().push(number);
            }
        }
        Ok(Tagged { root, pages, places, edits, remarks, struck, put, unknown })
    }

    /// Leave out a correction, by the number of its object: what it strikes out stays, and nothing is put in.
    pub fn undo(&mut self, object: u32) {
        for edit in self.edits.iter_mut().filter(|edit| edit.object == object) {
            let struck = std::mem::take(&mut edit.struck);
            struck.into_iter().for_each(|glyph| _ = self.struck.remove(&(edit.page, glyph)));
            edit.text.clear();
        }
    }

    /// The letters of an element, with its corrections or as it was printed. A letter of a correction that begins a new line there is a line
    /// feed.
    pub fn letters(&self, element: &Element, is_corrected: bool) -> Vec<Letter> {
        self.letters_of(&element.parts, is_corrected)
    }

    /// The letters of some parts of an element that follow on each other.
    pub fn letters_of(&self, parts: &[Part], is_corrected: bool) -> Vec<Letter> {
        let mut contents = Vec::new();
        parts.iter().for_each(|part| part.contents(&mut contents));
        let mut pieces: Vec<Piece> = Vec::new();
        // Of the glyph before, by which one sees where a line begins.
        let mut last: Option<(usize, f64, f64)> = None;
        // The line and the size of the last letter that is no script.
        let mut line = (0.0, 0.0);
        for (page, mark) in contents {
            for at in self.places.get(&(page, mark)).into_iter().flatten() {
                let glyph = &self.pages[page].glyphs[*at];
                let is_first = last.is_none_or(|(before, base, right)| {
                    before != page
                        || (glyph.base - base).abs() > 0.9 * glyph.size
                        || glyph.left < right - 3.0 * glyph.size
                });
                // Some files write no space, and go on farther to the right.
                let is_apart =
                    !is_first && last.is_some_and(|(.., right)| glyph.left - right > SPACE * glyph.size);
                last = Some((page, glyph.base, glyph.right));
                let (off, size) = (glyph.base - line.0, line.1);
                let is_script =
                    !is_first && glyph.size < 0.9 * size && (0.1 * size..size).contains(&off.abs());
                let script = match is_script {
                    true if off < 0.0 => Script::Above,
                    true => Script::Below,
                    false => {
                        line = (glyph.base, glyph.size);
                        Script::No
                    }
                };
                let letter = Letter {
                    text: glyph.text.clone(),
                    page,
                    glyph: *at,
                    is_bold: glyph.font.is_bold,
                    is_italic: glyph.font.is_italic,
                    is_fixed: glyph.font.is_fixed,
                    script,
                    is_first,
                    edit: None,
                };
                let put = self.put.get(&(page, *at)).filter(|_| is_corrected).into_iter().flatten();
                let put = put.map(|number| &self.edits[*number]);
                let as_piece = |edit| Piece::Edit(edit, Letter { is_first: false, ..letter.clone() });
                if is_apart && !glyph.text.starts_with(char::is_whitespace) {
                    pieces.push(Piece::Glyph(Letter { text: " ".into(), ..letter.clone() }));
                }
                pieces.extend(put.clone().filter(|edit| edit.is_before).map(as_piece));
                if !is_corrected || !self.struck.contains(&(page, *at)) {
                    pieces.push(Piece::Glyph(letter.clone()));
                }
                pieces.extend(put.filter(|edit| !edit.is_before).map(as_piece));
            }
        }
        self.joined(&pieces)
    }

    /// The letters of what follows on each other. A correction has no spaces around it that the text does not have, for whoever writes one
    /// writes only its words: here it gets them.
    fn joined(&self, pieces: &[Piece]) -> Vec<Letter> {
        let is_word = |c: Option<char>| c.is_some_and(char::is_alphanumeric);
        let is_space = |c: Option<char>| c.is_none_or(char::is_whitespace);
        let is = |c: Option<char>, signs: &str| c.is_some_and(|c| signs.contains(c));
        let mut letters: Vec<Letter> = Vec::new();
        for (at, piece) in pieces.iter().enumerate() {
            let (edit, own) = match piece {
                Piece::Glyph(letter) => {
                    letters.push(letter.clone());
                    continue;
                }
                Piece::Edit(edit, own) => (edit, own),
            };
            let own = Letter { edit: Some(edit.object), ..own.clone() };
            let space = Letter { text: " ".into(), is_bold: false, is_italic: false, ..own.clone() };
            let text = edit.words();
            let (first, last) = (text.chars().next(), text.chars().last());
            let before = letters
                .iter()
                .rev()
                .find(|letter| !letter.text.is_empty())
                .and_then(|letter| letter.text.chars().last());
            let after = pieces[at + 1..]
                .iter()
                .map(Piece::text)
                .find(|text| !text.is_empty())
                .and_then(|text| text.chars().next());
            // What stands in the place of others has a space where they had one. What is put between two words has none, and gets it.
            let had = |at: Option<&usize>| {
                at.is_some_and(|at| is_space(self.pages[edit.page].glyphs[*at].text.chars().next()))
            };
            let is_between = edit.struck.is_empty();
            let has_space = |is_needed: bool, struck: Option<&usize>| {
                if is_between { is_needed && !edit.is_part } else { had(struck) }
            };
            if !is_space(before)
                && !is_space(first)
                && has_space(is_word(first) || is(first, "([\"“‘<{"), edit.struck.first())
            {
                letters.push(space.clone());
            }
            for run in &edit.text {
                let Style { is_bold, is_italic, script } = run.style;
                letters.extend(run.text.chars().map(|c| {
                    let text = if matches!(c, '\r' | '\u{2028}' | '\u{2029}') {
                        "\n".to_string()
                    } else {
                        c.to_string()
                    };
                    Letter { text, is_bold, is_italic, script, ..own.clone() }
                }));
            }
            let is_end = is_word(last) || is(last, ")]\"”’,;:.>}?");
            if !is_space(last) && !is_space(after) && has_space(is_word(after) && is_end, edit.struck.last())
            {
                letters.push(space);
            }
        }
        letters
    }

    /// The glyphs that no element has, by their pages, but those that the file marks as no part of the text. A text is read whole where there
    /// are none.
    pub fn strays(&self) -> BTreeMap<usize, Vec<usize>> {
        let mut contents = Vec::new();
        self.root.parts.iter().for_each(|part| part.contents(&mut contents));
        let known: BTreeSet<(usize, Mark)> = contents.into_iter().collect();
        let mut found: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (page, shown) in self.pages.iter().enumerate() {
            for (at, glyph) in shown.glyphs.iter().enumerate() {
                let is_known = glyph.mark.is_some_and(|mark| known.contains(&(page, mark)));
                if !is_known && !glyph.is_artifact && !glyph.text.trim().is_empty() {
                    found.entry(page).or_default().push(at);
                }
            }
        }
        found
    }

    /// The glyph that a letter is.
    pub fn glyph(&self, letter: &Letter) -> &Glyph {
        &self.pages[letter.page].glyphs[letter.glyph]
    }
}

/// A glyph, or a correction at its place.
enum Piece<'a> {
    Glyph(Letter),
    Edit(&'a Edit, Letter),
}

impl Piece<'_> {
    fn text(&self) -> String {
        match self {
            Piece::Glyph(letter) => letter.text.clone(),
            Piece::Edit(edit, _) => edit.words(),
        }
    }
}

/// What reads the elements.
struct Reader<'a> {
    file: &'a File,
    /// The pages by the numbers of their objects.
    pages: &'a BTreeMap<u32, usize>,
    roles: &'a Dictionary,
}

impl Reader<'_> {
    /// What an entry `K` has: an element, the number of marked content, or several of them.
    fn parts(&self, kids: &Object, page: Option<usize>, found: &mut Vec<Part>, depth: usize) -> Result<()> {
        ensure!(depth < DEEPEST, "elements in elements without an end");
        let object = if let Object::Reference(number) = kids { *number } else { 0 };
        match self.file.resolve(kids)? {
            Object::Array(all) => {
                for one in &all {
                    self.parts(one, page, found, depth + 1)?;
                }
            }
            Object::Integer(number) => {
                let page = page.context("marked content without a page")?;
                found.push(Part::Content(page, Mark { drawing: None, number: u32::try_from(number)? }));
            }
            Object::Dictionary(entries) => {
                let page = match entries.get("Pg") {
                    Some(Object::Reference(number)) => Some(
                        *self.pages.get(number).with_context(|| format!("the object {number} is no page"))?,
                    ),
                    Some(_) => bail!("a page that is no reference"),
                    None => page,
                };
                let kind = self.file.get(&entries, "Type")?;
                match kind.as_ref().and_then(Object::name) {
                    Some("MCR") => {
                        let number = self.file.get(&entries, "MCID")?.and_then(|n| n.integer());
                        let number = u32::try_from(number.context("marked content without a number")?)?;
                        let drawing = match entries.get("Stm") {
                            Some(Object::Reference(number)) => Some(*number),
                            _ => None,
                        };
                        let page = page.context("marked content without a page")?;
                        found.push(Part::Content(page, Mark { drawing, number }));
                    }
                    Some("OBJR") => {
                        if let Some(Object::Reference(number)) = entries.get("Obj") {
                            found.push(Part::Object(*number));
                        }
                    }
                    _ => found.push(Part::Element(self.element(&entries, page, object, depth)?)),
                }
            }
            Object::Null => {}
            other => bail!("{other:?} is no part of the structure"),
        }
        Ok(())
    }

    fn element(
        &self,
        entries: &Dictionary,
        page: Option<usize>,
        object: u32,
        depth: usize,
    ) -> Result<Element> {
        let kind = self.file.get(entries, "S")?;
        let mut kind = kind.as_ref().and_then(Object::name).context("an element without a type")?.to_string();
        for _ in 0..DEEPEST {
            match self.file.get(self.roles, &kind)? {
                Some(Object::Name(role)) if role != kind => kind = role,
                _ => break,
            }
        }
        let mut attributes = Dictionary::new();
        let own = match self.file.get(entries, "A")? {
            Some(Object::Array(all)) => all,
            Some(one) => vec![one],
            None => vec![],
        };
        for one in &own {
            // Between them can be numbers of revisions.
            if let Some(entries) = self.file.resolve(one)?.dictionary() {
                attributes.extend(entries.clone());
            }
        }
        let mut element = Element { kind, parts: Vec::new(), attributes, object };
        if let Some(kids) = entries.get("K") {
            self.parts(kids, page, &mut element.parts, depth + 1)?;
        }
        Ok(element)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A tagged PDF of one page. `shown` are texts with the number of their marked content (none for one that is not marked), their place and
    /// their font, `F1` or the italic `F2`, with its size where that is not 10; `structure` is what the root of the structure has; `notes` are annotations.
    fn pdf(shown: &[(Option<u32>, &str, f64, f64, &str)], structure: &str, notes: &[&str]) -> Vec<u8> {
        let contents: String = shown
            .iter()
            .map(|(mark, text, x, y, font)| {
                let (font, size) = font.split_once(' ').unwrap_or((font, "10"));
                let shown = format!("BT /{font} {size} Tf 1 0 0 1 {x} {y} Tm ({text}) Tj ET\n");
                match mark {
                    Some(number) => format!("/P << /MCID {number} >> BDC {shown}EMC\n"),
                    None => shown,
                }
            })
            .collect();
        let widths = "500 ".repeat(224);
        let font = |name: &str| {
            format!(
                "<< /Type /Font /Subtype /Type1 /Encoding /WinAnsiEncoding /FirstChar 32 /BaseFont /{name} /Widths [{widths}] >>"
            )
        };
        let references: Vec<String> = (0..notes.len()).map(|i| format!("{} 0 R", 20 + i)).collect();
        let mut objects = vec![
            "<< /Type /Catalog /Pages 2 0 R /StructTreeRoot 7 0 R >>".to_string(),
            "<< /Kids [3 0 R] /MediaBox [0 0 600 800] /Resources << /Font << /F1 5 0 R /F2 6 0 R >> >> >>"
                .to_string(),
            format!("<< /Type /Page /Contents 4 0 R /Annots [{}] >>", references.join(" ")),
            format!("<< /Length {} >> stream\n{contents}\nendstream", contents.len()),
            font("Times-Roman"),
            font("Times-Italic"),
            format!("<< /RoleMap << /Own /P >> /K [{structure}] >>"),
        ];
        objects.resize(19, "null".to_string());
        objects.extend(notes.iter().map(|note| (*note).to_string()));
        let mut file = b"%PDF-1.7\n".to_vec();
        let mut table = format!("0 {}\n0000000000 65535 f \n", objects.len() + 1);
        for (i, object) in objects.iter().enumerate() {
            table += &format!("{:010} 00000 n \n", file.len());
            file.extend(format!("{} 0 obj {object} endobj\n", i + 1).bytes());
        }
        let at = file.len();
        file.extend(format!("xref\n{table}trailer << /Root 1 0 R >>\nstartxref\n{at}\n%%EOF").bytes());
        file
    }

    fn read(shown: &[(Option<u32>, &str, f64, f64, &str)], structure: &str, notes: &[&str]) -> Tagged {
        Tagged::read(pdf(shown, structure, notes), &Names::small()).unwrap()
    }

    fn text(letters: &[Letter]) -> String {
        letters.iter().map(|letter| letter.text.as_str()).collect()
    }

    /// spec 004 FR25: the elements of a tagged file are in the order of its structure and not of its page, with their attributes, under the
    /// standard name of their kind, and the letters of each are its marked content.
    #[test]
    fn a_structure_is_read() {
        let shown = [
            (Some(1), "one", 300.0, 700.0, "F1"),
            (Some(0), "Title", 60.0, 700.0, "F2"),
            (Some(2), "two", 300.0, 688.0, "F1"),
            (None, "7", 300.0, 20.0, "F1"),
        ];
        let cell =
            "<< /S /TD /A << /O /Table /ColSpan 2 >> /K [1 << /Type /MCR /Pg 3 0 R /MCID 2 >>] /Pg 3 0 R >>";
        let structure = format!("<< /S /Own /K 0 /Pg 3 0 R >> << /S /Table /K << /S /TR /K [{cell}] >> >>");
        let tagged = read(&shown, &structure, &[]);
        let kinds: Vec<&str> = tagged.root.elements().map(|element| element.kind.as_str()).collect();
        assert_eq!(kinds, ["P", "Table"]);
        let title = tagged.letters(tagged.root.below(&["P"])[0], true);
        assert_eq!(text(&title), "Title");
        assert!(title.iter().all(|letter| letter.is_italic) && title[0].is_first && !title[1].is_first);
        let cell = tagged.root.below(&["TD"])[0];
        assert_eq!(cell.attributes.get("ColSpan"), Some(&Object::Integer(2)));
        let letters = tagged.letters(cell, true);
        assert_eq!(text(&letters), "onetwo");
        assert!(letters[3].is_first && !letters[2].is_first);
        // The number of the page is in no element.
        assert_eq!(tagged.strays().into_iter().collect::<Vec<_>>(), [(0, vec![11])]);
    }

    /// spec 004 FR25: a gap between two letters is a space, where a file writes none.
    #[test]
    fn a_gap_is_a_space() {
        let shown = [
            (Some(0), "ab", 60.0, 700.0, "F1"),
            (Some(0), "cd", 72.0, 700.0, "F1"),
            (Some(0), "ef", 82.0, 700.0, "F1"),
        ];
        let tagged = read(&shown, "<< /S /P /K 0 /Pg 3 0 R >>", &[]);
        assert_eq!(text(&tagged.letters(&tagged.root, true)), "ab cdef");
    }

    /// spec 004 FR25: a smaller letter that stands higher or lower than the others of its line is a script, and what follows it is none.
    #[test]
    fn a_script_is_small_and_off_the_line() {
        let shown = [
            (Some(0), "a", 60.0, 700.0, "F1"),
            (Some(0), "1", 65.0, 704.0, "F1 6"),
            (Some(0), "b", 68.0, 700.0, "F1"),
            (Some(0), "n", 73.0, 698.0, "F1 6"),
            (Some(0), "c", 76.0, 700.0, "F1 6"),
        ];
        let tagged = read(&shown, "<< /S /P /K 0 /Pg 3 0 R >>", &[]);
        let scripts: Vec<Script> =
            tagged.letters(&tagged.root, true).into_iter().map(|letter| letter.script).collect();
        assert_eq!(scripts, [Script::No, Script::Above, Script::No, Script::Below, Script::No]);
    }

    /// spec 004 FR25: what a correction strikes out is not in the text and what it puts in is, with the spaces that it needs and in its own
    /// style; and the text as it was printed is there too.
    #[test]
    fn corrections_are_made() {
        // `The old word stays.`, five points a letter from 60 on.
        let shown = [(Some(0), "The old word stays.", 60.0, 700.0, "F1")];
        let quads = |from: f64, to: f64| format!("[{from} 710 {to} 710 {from} 698 {to} 698]");
        let struck = quads(80.0, 95.0);
        let rich = "<body><p>new <span style=\"font-style:italic\">&amp; good</span></p></body>";
        let caret = format!(
            "<< /Subtype /Caret /Subj (Issue #1) /Rect [94 697 96 703] /Contents (new & good) /RC ({rich}) >>"
        );
        let strike = format!(
            "<< /Subtype /StrikeOut /IRT 20 0 R /RT /Group /Rect [80 698 95 710] /QuadPoints {struck} >>"
        );
        let second = "<< /Subtype /Caret /Rect [119 697 121 703] /Contents (here) >>".to_string();
        let state = "<< /Subtype /Text /IRT 20 0 R /State (Completed) /Rect [0 0 1 1] >>".to_string();
        let remark =
            "<< /Subtype /Text /Rect [130 697 132 703] /Subj (Issue #2) /Contents (A remark.) >>".to_string();
        let notes = [caret, strike, second, state, remark];
        let tagged =
            read(&shown, "<< /S /P /K 0 /Pg 3 0 R >>", &notes.iter().map(String::as_str).collect::<Vec<_>>());
        let letters = tagged.letters(&tagged.root, true);
        assert_eq!(text(&letters), "The new & good word here stays.");
        assert_eq!(text(&tagged.letters(&tagged.root, false)), "The old word stays.");
        let of_first: Vec<&Letter> = letters.iter().filter(|letter| letter.edit == Some(20)).collect();
        assert_eq!(of_first.len(), 10);
        assert!(!of_first[0].is_italic && of_first[4].is_italic && of_first[9].is_italic);
        assert_eq!(tagged.edits[0].state, "Completed");
        assert_eq!(tagged.edits[0].words(), "new & good");
        let remarks: Vec<(u32, &str)> =
            tagged.remarks.iter().map(|remark| (remark.object, remark.text.as_str())).collect();
        assert_eq!(remarks, [(24, "A remark.")]);
    }

    /// spec 004 FR25: letters that a word lacks are put into it where somebody has said that they are such, and a sign that somebody has put
    /// into the middle of a word belongs behind it.
    #[test]
    fn a_correction_finds_its_place_in_a_word() {
        let shown = [(Some(0), "A mising word", 60.0, 700.0, "F1")];
        // Behind the first `s`, and one letter before the end.
        let notes = [
            "<< /Subtype /Caret /Rect [84 697 86 703] /Contents (s) >>",
            "<< /Subtype /Caret /Rect [119 697 121 703] /Contents (, too) >>",
        ];
        let mut tagged = read(&shown, "<< /S /P /K 0 /Pg 3 0 R >>", &notes);
        assert_eq!(text(&tagged.letters(&tagged.root, true)), "A mis s ing word, too");
        tagged.edits[0].is_part = true;
        assert_eq!(text(&tagged.letters(&tagged.root, true)), "A missing word, too");
    }

    /// spec 004 FR25: a file without a structure is no tagged one.
    #[test]
    fn a_file_without_structure_is_refused() {
        let file = b"%PDF-1.4\n1 0 obj << /Pages 2 0 R >> endobj\n2 0 obj << /Kids [] >> endobj\n";
        let table = "xref\n0 3\n0000000000 65535 f \n0000000009 00000 n \n0000000042 00000 n \n";
        let file = [
            &file[..],
            format!("{table}trailer << /Root 1 0 R >>\nstartxref\n{}\n%%EOF", file.len()).as_bytes(),
        ]
        .concat();
        let refused = Tagged::read(file, &Names::small()).err().unwrap().to_string();
        assert!(refused.contains("no structure"), "{refused}");
    }
}
