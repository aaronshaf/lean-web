//! Texts that are PDFs and say their own structure (ISO 32000-2, 14.8), as sections with blocks like those of `markdown`: H.264, H.265, H.222.0 and the
//! newer texts of ISO. Which letters are a heading, a paragraph or a cell of a table is in the file, and nobody has to find it out from the page.
//!
//! Word writes these files, and puts some lists below a link of another page. So the blocks are taken by their places: from page to page, from the top to
//! the bottom. No letter is lost: each is in a block, or in the table of contents.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, ensure};
use pdf_text::structure::{Element, Letter, Part, Script, Tagged};

use crate::markdown::{Block, Kind, Section};

/// Something of a page, before it is known which section it is in.
struct Piece {
    page: usize,
    /// Of its highest letter, in points from the top of its first page.
    top: f64,
    kind: Kind,
    source: String,
    /// Of a heading: its level.
    level: usize,
}

/// Which smaller letters are written as scripts, `_{…}` and `^{…}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scripts {
    /// Those that stand a tenth of their line's height off it. The sentences of a text are counted with these.
    Far,
    /// Every one that stands off its line at all: H.264 has its subscripts a point below it.
    All,
}

struct Reader<'a> {
    tagged: &'a Tagged,
    scripts: Scripts,
    pieces: Vec<Piece>,
    /// The letters that are in a piece or in a table of contents.
    seen: BTreeSet<(usize, usize)>,
}

/// The sections of such a text.
pub fn sections(tagged: &Tagged, file: &'static str, scripts: Scripts) -> Result<Vec<Section>> {
    let mut reader = Reader { tagged, scripts, pieces: Vec::new(), seen: BTreeSet::new() };
    reader.element(&tagged.root);
    reader.has_every_letter()?;
    let mut pieces = reader.pieces;
    pieces.sort_by_key(|own| (own.page, own.top.round() as i64));
    let mut all: Vec<Section> = Vec::new();
    for piece in pieces {
        if piece.kind == Kind::Heading {
            let (number, title) = numbered(&piece.source);
            all.push(Section { number, title, file, blocks: vec![] });
        }
        let block = Block {
            kind: piece.kind,
            line: piece.page + 1,
            depth: piece.level,
            source: piece.source,
            units: None,
        };
        if let Some(section) = all.last_mut() {
            section.blocks.push(block);
        }
    }
    ensure!(!all.is_empty(), "no headings");
    Ok(all)
}

/// The number of a heading and its title: `8.3.1`, `A` for `Annex A`, or nothing and the title.
fn numbered(heading: &str) -> (String, String) {
    let words: Vec<&str> = heading.split_whitespace().collect();
    let words = if words.first() == Some(&"Annex") { &words[1..] } else { &words[..] };
    let is_number = |own: &str| {
        let mut parts = own.split('.');
        let first = parts.next().unwrap_or_default();
        let is_letter = first.len() == 1 && first.starts_with(|c: char| c.is_ascii_uppercase());
        let is_digits = |own: &str| !own.is_empty() && own.chars().all(|c| c.is_ascii_digit());
        (is_letter || is_digits(first)) && parts.all(is_digits)
    };
    match words.split_first() {
        Some((first, rest)) if is_number(first.trim_end_matches('.')) => {
            (first.trim_end_matches('.').to_string(), rest.join(" "))
        }
        _ => (String::new(), words.join(" ")),
    }
}

/// Elements that stand in a line with others. A link of Word can have a list below it, and then it is none.
fn is_inline(part: &Part) -> bool {
    const BLOCKS: [&str; 7] = ["L", "LI", "P", "Table", "Note", "Sect", "Art"];
    match part {
        Part::Element(own) => {
            !BLOCKS.contains(&&*own.kind)
                && !matches!(&*own.kind, "Figure" | "Caption" | "LBody")
                && !is_heading(&own.kind)
                && own.below(&BLOCKS).is_empty()
        }
        _ => true,
    }
}

/// Whether an element is a drawing: Word has these as sections without anything in them but letters.
fn is_drawing(own: &Element) -> bool {
    own.kind == "Figure" || own.kind == "Sect" && own.elements().next().is_none()
}

fn is_heading(kind: &str) -> bool {
    kind.len() == 2 && kind.starts_with('H') && kind.ends_with(|c: char| c.is_ascii_digit())
}

/// Letters as the text has them: a new line where one begins, and `_{…}` and `^{…}` around what stands lower or higher.
pub fn text(letters: &[Letter]) -> String {
    let mut out = String::new();
    let mut open = Script::No;
    for letter in letters {
        let is_blank = letter.text.trim().is_empty();
        let script = if is_blank && open != Script::No { open } else { letter.script };
        if script != open {
            if open != Script::No {
                out.push('}');
            }
            match script {
                Script::No => {}
                Script::Below => out.push_str("_{"),
                Script::Above => out.push_str("^{"),
            }
            open = script;
        }
        if letter.is_first && !out.is_empty() && !out.ends_with('\n') {
            out.push('\n');
        }
        out.push_str(&letter.text);
    }
    if open != Script::No {
        out.push('}');
    }
    out
}

impl Reader<'_> {
    /// What some letters say.
    fn says(&self, letters: &[Letter]) -> String {
        if self.scripts == Scripts::Far {
            return text(letters);
        }
        let mut own = letters.to_vec();
        let (mut base, mut size) = (0.0, 0.0);
        for letter in &mut own {
            let glyph = self.tagged.glyph(letter);
            let off = glyph.base - base;
            let is_off = (0.03 * size..size).contains(&off.abs());
            letter.script = match !letter.is_first && glyph.size < 0.9 * size && is_off {
                true if off < 0.0 => Script::Above,
                true => Script::Below,
                false => {
                    (base, size) = (glyph.base, glyph.size);
                    Script::No
                }
            };
        }
        text(&own)
    }

    fn element(&mut self, own: &Element) {
        match &*own.kind {
            "TOC" => self.see(&self.tagged.letters(own, false)),
            "Table" => self.table(own),
            _ if is_drawing(own) => self.block(&own.parts, Kind::Picture, 0),
            "Caption" => self.block(&own.parts, Kind::Caption, 0),
            "Note" => own.elements().for_each(|one| self.element(one)),
            kind if is_heading(kind) => {
                let level = kind[1..].parse().unwrap_or(1);
                self.block(&own.parts, Kind::Heading, level);
            }
            _ => self.parts(&flat(own)),
        }
    }

    /// The parts of an element: those that stand in a line are a block together.
    fn parts(&mut self, parts: &[Part]) {
        for run in parts.chunk_by(|a, b| is_inline(a) && is_inline(b)) {
            match run {
                [Part::Element(one)] if !is_inline(&run[0]) => self.element(one),
                _ => self.block(run, Kind::Prose, 0),
            }
        }
    }

    fn see(&mut self, letters: &[Letter]) {
        self.seen.extend(letters.iter().map(|letter| (letter.page, letter.glyph)));
    }

    fn block(&mut self, parts: &[Part], kind: Kind, level: usize) {
        let letters = self.tagged.letters_of(parts, false);
        self.see(&letters);
        let source = self.says(&letters);
        let kind = match kind {
            Kind::Prose if source.trim().is_empty() => Kind::Space,
            Kind::Prose if is_caption(&source) => Kind::Caption,
            Kind::Prose if source.trim_start().starts_with("NOTE") => Kind::Note,
            Kind::Prose if is_formula(&source) || is_class(&source) => Kind::Code,
            Kind::Heading if source.trim().is_empty() => Kind::Space,
            own => own,
        };
        let Some((page, top)) = self.place(&letters) else { return };
        // How far a paragraph is indented says under which other one it stands.
        let level = match (kind, letters.iter().find(|own| !own.text.trim().is_empty())) {
            (Kind::Prose | Kind::Code, Some(first)) if self.scripts == Scripts::All => {
                self.tagged.glyph(first).left.round().max(0.0) as usize
            }
            _ => level,
        };
        self.pieces.push(Piece { page, top, kind, source, level });
    }

    /// Where some letters begin.
    fn place(&self, letters: &[Letter]) -> Option<(usize, f64)> {
        let page = letters.iter().map(|letter| letter.page).min()?;
        let own = letters.iter().filter(|letter| letter.page == page);
        Some((page, own.map(|letter| self.tagged.glyph(letter).base).fold(f64::MAX, f64::min)))
    }

    /// A table, a line for each row and a bar before each cell.
    fn table(&mut self, own: &Element) {
        let mut source = String::new();
        let mut first: Vec<String> = Vec::new();
        let letters = self.tagged.letters(own, false);
        self.see(&letters);
        for row in own.below(&["TR"]) {
            let cells: Vec<String> = row
                .elements()
                .map(|cell| self.says(&self.tagged.letters(cell, false)).trim_end().replace('\n', " "))
                .collect();
            if first.is_empty() {
                first = cells.iter().map(|cell| cell.trim().to_string()).collect();
            }
            source.push_str(&format!("| {} |\n", cells.join(" | ")));
        }
        let is_syntax =
            first.iter().skip(1).any(|cell| matches!(&**cell, "Descriptor" | "Mnemonic" | "Type"));
        let kind = if is_syntax { Kind::Syntax } else { Kind::Table };
        let Some((page, top)) = self.place(&letters) else { return };
        self.pieces.push(Piece { page, top, kind, source, level: 0 });
    }

    /// Take the letters that no element has, but for those that the file marks as no part of the text, and the lines that are the same on nearly every page: whom
    /// a copy was sold to.
    fn has_every_letter(&mut self) -> Result<()> {
        let mut lost: BTreeMap<usize, Vec<Letter>> = BTreeMap::new();
        for (page, shown) in self.tagged.pages.iter().enumerate() {
            for (at, glyph) in shown.glyphs.iter().enumerate() {
                if !glyph.is_artifact && !glyph.text.trim().is_empty() && !self.seen.contains(&(page, at)) {
                    lost.entry(page).or_default().push(Letter {
                        text: glyph.text.clone(),
                        page,
                        glyph: at,
                        is_bold: false,
                        is_italic: false,
                        is_fixed: false,
                        script: Script::No,
                        is_first: false,
                        edit: None,
                    });
                }
            }
        }
        let line_of = |own: &Letter| self.tagged.pages[own.page].glyphs[own.glyph].base.round() as i64;
        let lines = |letters: &[Letter]| -> BTreeMap<i64, String> {
            let mut all: BTreeMap<i64, String> = BTreeMap::new();
            letters.iter().for_each(|own| all.entry(line_of(own)).or_default().push_str(&own.text));
            all
        };
        let again = repeated(lost.values().map(|own| lines(own)), self.tagged.pages.len());
        for letters in lost.values_mut() {
            let own = lines(letters);
            letters.retain(|one| !again.contains(&(line_of(one), own[&line_of(one)].clone())));
        }
        // A formula that is drawn and that nobody has marked.
        for letters in lost.into_values() {
            let Some((page, top)) = self.place(&letters) else { continue };
            self.pieces.push(Piece { page, top, kind: Kind::Picture, source: text(&letters), level: 0 });
        }
        Ok(())
    }
}

/// The lines that more than nine in ten of so many pages have at the same place.
fn repeated(pages: impl Iterator<Item = BTreeMap<i64, String>>, count: usize) -> BTreeSet<(i64, String)> {
    let mut all: BTreeMap<(i64, String), usize> = BTreeMap::new();
    pages.flatten().for_each(|line| *all.entry(line).or_default() += 1);
    all.into_iter().filter(|(_, times)| times * 10 > count * 9).map(|(line, _)| line).collect()
}

/// The parts of an element, those of the body of an item among them.
fn flat(own: &Element) -> Vec<Part> {
    let mut all = Vec::new();
    for part in &own.parts {
        match part {
            Part::Element(one) if one.kind == "LBody" => all.extend(flat(one)),
            other => all.push(other.clone()),
        }
    }
    all
}

/// Whether a paragraph is in ISO's language for the description of syntax: it has a class and its braces (ISO/IEC 14496-1, 8).
fn is_class(source: &str) -> bool {
    let has_word =
        source.split_whitespace().any(|own| matches!(own, "class" | "aligned(8)" | "map" | "unsigned"));
    has_word && source.contains('{') && (source.contains('}') || source.contains(';'))
}

/// `Table 9-1 – …`, `Figure 6-7 – …`
fn is_caption(source: &str) -> bool {
    let mut words = source.split_whitespace();
    let is_named = matches!(words.next(), Some("Table" | "Figure"));
    let is_numbered = words.next().is_some_and(|own| own.contains(|c: char| c.is_ascii_digit()));
    is_named && is_numbered && words.next().is_some_and(|own| matches!(own, "–" | "—" | "-"))
}

/// Whether a paragraph is a formula or pseudo-code: it has its number at its end, `(8-58)`, or it has no words but those of the notation.
fn is_formula(source: &str) -> bool {
    let text = source.trim();
    let has_number = text.rsplit_once('(').is_some_and(|(before, number)| {
        let own = number.strip_suffix(')').unwrap_or_default();
        let is_number = |own: &str| !own.is_empty() && own.chars().all(|c| c.is_ascii_digit());
        let is_place = |own: &str| is_number(own) || own.len() == 1 && own.starts_with(char::is_uppercase);
        !before.trim().is_empty() && own.split_once('-').is_some_and(|(a, b)| is_place(a) && is_number(b))
    });
    const WORDS: [&str; 7] = ["if", "else", "for", "while", "do", "return", "break"];
    let is_plain =
        |word: &str| word.len() > 1 && word.chars().all(|c| c.is_ascii_lowercase()) && !WORDS.contains(&word);
    let words = text.split(|c: char| !c.is_alphanumeric() && c != '_').filter(|word| is_plain(word)).count();
    let has_sign = text.contains(" = ") || text.contains("+=") || text.contains("++");
    has_number && words < 8 || has_sign && words == 0 && !text.ends_with(['.', ':', ';', ','])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 068 FR21: the number of a heading, as the texts write it.
    #[test]
    fn headings_have_numbers() {
        let own = |heading: &str| {
            let (number, title) = numbered(heading);
            format!("{number}|{title}")
        };
        assert_eq!(own("8.3.1.2  Specification of A "), "8.3.1.2|Specification of A");
        assert_eq!(own("Annex A  Profiles"), "A|Profiles");
        assert_eq!(own("A.2.1  Baseline"), "A.2.1|Baseline");
        assert_eq!(own("Bibliography"), "|Bibliography");
        assert_eq!(own("LIST OF FIGURES"), "|LIST OF FIGURES");
    }

    /// spec 068 FR21: a formula is told from a sentence by its number, or by having no words.
    #[test]
    fn formulas_are_told_from_sentences() {
        assert!(is_formula("x = InverseRasterScan( mbAddr, 16, 16, w, 0 )   (6-3) "));
        assert!(is_formula("if( IdrPicFlag  = =  1 )\n  a = 0\nelse\n  a = b "));
        assert!(!is_formula("The width of a is that of b, as Equation (8-6) has it. "));
        assert!(!is_formula("–  If the value is a = 1, b is 2. "));
        assert!(is_caption("Table 9-1 – Bit strings") && !is_caption("Table 9-1 has the lids"));
    }

    /// spec 004 FR25: a line that nearly every page has at the same place is no part of a text, and what one page has beside it is.
    #[test]
    fn lines_of_every_page_are_no_text() {
        let page = |lines: &[(i64, &str)]| {
            lines.iter().map(|&(at, says)| (at, says.to_string())).collect::<BTreeMap<_, _>>()
        };
        let sold = (12, "Sold to a miller");
        let mut pages = vec![page(&[sold]); 19];
        // The same words at another place, and a formula that is drawn, are the text's.
        pages.push(page(&[sold, (40, "Sold to a miller"), (94, "a = b")]));
        assert_eq!(repeated(pages.clone().into_iter(), 20), [(12, "Sold to a miller".to_string())].into());
        // Not when a page in ten is without it.
        assert_eq!(repeated(pages.into_iter(), 23), BTreeSet::new());
    }
}
