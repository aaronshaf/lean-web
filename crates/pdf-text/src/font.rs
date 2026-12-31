//! The fonts of a PDF (ISO 32000-1, 9.5 to 9.10): what each code of a string stands for, and how wide it is.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

use crate::file::File;
use crate::names::{Names, drop, own_of_unicode};
use crate::object::{Dictionary, Object, Reader};

/// What stands for a glyph that nothing says the character of.
pub const UNKNOWN: char = '\u{FFFD}';

#[derive(Clone, Debug)]
pub struct Font {
    /// Without the six letters that a part of a font has in front; for one without a name `#` with its first and last code.
    pub name: String,
    pub is_bold: bool,
    pub is_italic: bool,
    /// Whether all its glyphs are as wide as each other, as in a typewriter's.
    pub is_fixed: bool,
    has_two_bytes: bool,
    texts: BTreeMap<u32, String>,
    /// In parts of the size.
    widths: BTreeMap<u32, f64>,
    /// The width of a code that has none.
    other: f64,
    /// How far below their own base that of their line is, for the signs that hang down, in parts of the size.
    drops: BTreeMap<u32, f64>,
    /// The size of its letters where a text has the size 1. Fonts that are drawn by operators have their own units.
    pub scale: f64,
}

/// A code of a string.
#[derive(Clone, Debug)]
pub struct Code<'a> {
    pub code: u32,
    /// Nothing where nobody knows.
    pub text: Option<&'a str>,
    /// In parts of the size.
    pub width: f64,
    /// How far below its own base that of its line is, in parts of the size.
    pub drop: f64,
    /// Whether it is the one byte 32, which the space between words widens (9.3.3).
    pub is_space: bool,
}

impl Font {
    pub fn read(file: &File, font: &Dictionary, names: &Names) -> Result<Font> {
        let kind = file.get(font, "Subtype")?;
        let kind = kind.as_ref().and_then(Object::name).context("a font without a kind")?;
        let base = file.get(font, "BaseFont")?;
        let base = base.as_ref().and_then(Object::name).unwrap_or_default().to_string();
        let mut name = base.split_once('+').map_or(base.as_str(), |(_, name)| name).to_string();
        if name.is_empty() {
            let code = |key: &str| {
                Ok::<_, anyhow::Error>(file.get(font, key)?.and_then(|n| n.integer()).unwrap_or(0))
            };
            name = format!("#{}-{}", code("FirstChar")?, code("LastChar")?);
        }
        let is_composite = kind == "Type0";
        let below = file.get(font, "DescendantFonts")?.and_then(|all| all.array()?.first().cloned());
        let below = below.map(|font| file.resolve(&font)).transpose()?;
        let inner = below.as_ref().and_then(Object::dictionary).unwrap_or(font);
        let descriptor = file.dictionary(inner, "FontDescriptor")?;
        let mut read = Font {
            is_bold: is_bold(&name),
            is_italic: is_italic(&name),
            is_fixed: is_fixed(&name),
            has_two_bytes: is_composite,
            texts: BTreeMap::new(),
            widths: BTreeMap::new(),
            other: 0.0,
            drops: BTreeMap::new(),
            scale: if kind == "Type3" { size_of_drawings(file, font)? } else { 1.0 },
            name,
        };
        if is_composite {
            let encoding = file.get(font, "Encoding")?;
            let encoding = encoding.as_ref().and_then(Object::name);
            ensure!(encoding == Some("Identity-H"), "the font {} has the encoding {encoding:?}", read.name);
            read.widths_of_two_bytes(file, inner)?;
        } else {
            let texts = read.encoding(file, font, names)?;
            read.texts =
                texts.into_iter().map(|(code, text)| (code, settled(&text, &read.name, names))).collect();
            if kind != "Type3" {
                let own = names_of(file, font)?.into_iter().map(|(code, name)| (code, drop(&name)));
                read.drops = own.filter(|(_, drop)| *drop > 0.0).collect();
            }
            read.widths_of_one_byte(file, font, &descriptor, kind, names)?;
        }
        // The codes of a composite font are the numbers of its glyphs, the same in every file; those of a drawn one are its own, and
        // so are those of TeX's fonts for lines. A part of a TrueType font has other ones in every file, and a whole one has letters.
        let read_as = if is_composite || kind != "TrueType" { &read.name } else { &base };
        let is_whole = kind == "TrueType" && !base.contains('+');
        // What the file says of a code, unless a font of the first type has a name for its glyph. Acrobat makes maps by the code alone
        // where it has none: in FIPS 197 `fi` is `f`, and the stroke of `≠` is `6`.
        if let Some(Object::Stream(map)) = file.get(font, "ToUnicode")? {
            let own: BTreeSet<u32> = match kind {
                "Type1" | "MMType1" => names_of(file, font)?
                    .into_iter()
                    .filter(|(_, name)| names.text(name, false).is_some())
                    .map(|(code, _)| code)
                    .collect(),
                _ => BTreeSet::new(),
            };
            let map = to_unicode(&file.contents(&map)?)?;
            // A part of a TrueType font numbers its glyphs as it likes. A code that its map leaves out can be anything, whatever letter the
            // code is elsewhere: in SM4's standard `2` is a small 1.
            if kind == "TrueType" && base.contains('+') {
                read.texts.retain(|code, _| map.contains_key(code));
            }
            let map = map.into_iter();
            // Nor counts what says nothing: a character for private use, or the one that writers put where they don't know it themselves.
            let is_known =
                |c: char| c != UNKNOWN && !c.is_control() && !('\u{E000}'..='\u{F8FF}').contains(&c);
            for (code, text) in map.filter(|(_, text)| !is_doubled(text)) {
                let text = settled(&text, &read.name, names);
                let is_named = own.contains(&code) && read.texts.contains_key(&code);
                if !is_named && text.chars().all(is_known) {
                    read.texts.insert(code, text);
                }
            }
        }
        for (code, text) in names.of_font(read_as).filter(|_| !is_whole) {
            read.texts.insert(*code, text.clone());
        }
        Ok(read)
    }

    /// A font that says nothing but its name.
    pub fn plain(name: &str) -> Font {
        let (is_bold, is_italic, is_fixed) = (is_bold(name), is_italic(name), is_fixed(name));
        let (texts, widths, drops) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
        let name = name.to_string();
        Font {
            name,
            is_bold,
            is_italic,
            is_fixed,
            has_two_bytes: false,
            texts,
            widths,
            other: 0.5,
            drops,
            scale: 1.0,
        }
    }

    /// What each code stands for, where somebody knows.
    pub fn texts(&self) -> impl Iterator<Item = (u32, &str)> {
        self.texts.iter().map(|(code, text)| (*code, text.as_str()))
    }

    /// The codes of a string.
    pub fn codes<'a>(&'a self, string: &'a [u8]) -> impl Iterator<Item = Code<'a>> {
        let size = if self.has_two_bytes { 2 } else { 1 };
        string.chunks(size).map(move |bytes| {
            let code = bytes.iter().fold(0, |code, b| code << 8 | u32::from(*b));
            Code {
                code,
                text: self.texts.get(&code).map(String::as_str),
                width: self.widths.get(&code).copied().unwrap_or(self.other),
                drop: self.drops.get(&code).copied().unwrap_or(0.0),
                is_space: size == 1 && code == 32,
            }
        })
    }

    fn widths_of_one_byte(
        &mut self,
        file: &File,
        font: &Dictionary,
        descriptor: &Dictionary,
        kind: &str,
        names: &Names,
    ) -> Result<()> {
        // Those of a font that is drawn by operators are in its own units (9.6.5).
        let matrix = file.get(font, "FontMatrix")?.filter(|_| kind == "Type3");
        let unit = matrix.as_ref().and_then(|all| all.array()?.first()?.number()).unwrap_or(0.001).abs();
        self.other = file.get(descriptor, "MissingWidth")?.and_then(|n| n.number()).unwrap_or(0.0) * unit;
        if let Some(Object::Array(widths)) = file.get(font, "Widths")? {
            let first = file.get(font, "FirstChar")?.and_then(|n| n.integer()).unwrap_or(0);
            for (i, width) in widths.iter().enumerate() {
                let width = file.resolve(width)?.number().context("a width that is no number")?;
                self.widths.insert(u32::try_from(first)? + u32::try_from(i)?, width * unit);
            }
            return Ok(());
        }
        let metrics = names.metrics(&self.name);
        let metrics = metrics.with_context(|| format!("the font {} has no widths", self.name))?;
        for (code, text) in &self.texts {
            // By the character: the encoding of the font may not be the one of the metrics.
            let is_same = |name: &str| {
                names.text(name, false).is_some_and(|own| settled(&own, &self.name, names) == *text)
            };
            let same = metrics.widths.iter().find(|(name, _)| is_same(name));
            let own = metrics.codes.get(code).and_then(|name| metrics.widths.get(name));
            self.widths.insert(*code, same.map(|(_, width)| width).or(own).copied().unwrap_or(0.0) / 1000.0);
        }
        Ok(())
    }

    /// The widths of glyphs by their numbers: `c [w1 w2 …]`, or `first last w` (9.7.4.3).
    fn widths_of_two_bytes(&mut self, file: &File, font: &Dictionary) -> Result<()> {
        self.other = file.get(font, "DW")?.and_then(|n| n.number()).unwrap_or(1000.0) / 1000.0;
        let map = file.get(font, "CIDToGIDMap")?;
        let is_plain = map.as_ref().is_none_or(|map| matches!(map, Object::Name(_) | Object::Stream(_)));
        ensure!(is_plain, "the glyphs of {} are numbered in another way", self.name);
        let Some(Object::Array(all)) = file.get(font, "W")? else { return Ok(()) };
        let all: Vec<Object> = all.iter().map(|one| file.resolve(one)).collect::<Result<_>>()?;
        let mut at = 0;
        while at < all.len() {
            let number = |i: usize| all.get(i).and_then(Object::number).context("no number in the widths");
            let first = number(at)? as u32;
            if let Some(Object::Array(widths)) = all.get(at + 1) {
                for (i, width) in widths.iter().enumerate() {
                    let width = file.resolve(width)?.number().context("a width that is no number")?;
                    self.widths.insert(first + u32::try_from(i)?, width / 1000.0);
                }
                at += 2;
            } else {
                let (last, width) = (number(at + 1)? as u32, number(at + 2)?);
                self.widths.extend((first..=last.min(0xFFFF)).map(|code| (code, width / 1000.0)));
                at += 3;
            }
        }
        Ok(())
    }

    /// What each byte stands for, by the encoding that the font names or has itself (9.6.6).
    fn encoding(&self, file: &File, font: &Dictionary, names: &Names) -> Result<BTreeMap<u32, String>> {
        let encoding = file.get(font, "Encoding")?;
        let named = encoding.as_ref().and_then(|encoding| match encoding {
            Object::Name(name) => Some(name.clone()),
            Object::Dictionary(entries) => entries.get("BaseEncoding")?.name().map(str::to_string),
            _ => None,
        });
        let is_dingbat = self.name.contains("Dingbats");
        let own = names_of(file, font)?;
        let mut texts = BTreeMap::new();
        match named.as_deref() {
            Some(name @ ("WinAnsiEncoding" | "MacRomanEncoding")) => {
                for code in 32..=255_u8 {
                    if let Some(c) = names.of_code(name, code) {
                        texts.insert(u32::from(code), c.to_string());
                    }
                }
            }
            // Without one of its own it has that of the standard fonts, which Times has too.
            Some("StandardEncoding") | None if !has_program(file, font)? => {
                let standard = names.metrics(&self.name).or_else(|| names.metrics("Times-Roman"));
                for (code, name) in standard.map(|metrics| &metrics.codes).into_iter().flatten() {
                    texts.extend(names.text(name, is_dingbat).map(|text| (*code, text)));
                }
            }
            Some("StandardEncoding") | None => {}
            Some(other) => bail!("the font {} has the encoding {other}", self.name),
        }
        for (code, name) in own {
            match names.text(&name, is_dingbat) {
                Some(text) => texts.insert(code, text),
                None => texts.remove(&code),
            };
        }
        Ok(texts)
    }
}

/// Whether the program of a font of the first type is there, with the names of its glyphs.
fn has_program(file: &File, font: &Dictionary) -> Result<bool> {
    let descriptor = file.dictionary(font, "FontDescriptor")?;
    let Some(Object::Stream(program)) = file.get(&descriptor, "FontFile")? else { return Ok(false) };
    Ok(of_a_program(&file.contents(&program)?).is_some())
}

/// The size of the letters of a font that is drawn by operators: its box is about as high as a line.
fn size_of_drawings(file: &File, font: &Dictionary) -> Result<f64> {
    let numbers = |key: &str| -> Result<Vec<f64>> {
        let all = file.get(font, key)?;
        Ok(all
            .as_ref()
            .and_then(Object::array)
            .unwrap_or_default()
            .iter()
            .filter_map(Object::number)
            .collect())
    };
    let (bounds, matrix) = (numbers("FontBBox")?, numbers("FontMatrix")?);
    let height = bounds.get(3).unwrap_or(&0.0) - bounds.get(1).unwrap_or(&0.0);
    let height = height * matrix.get(3).unwrap_or(&0.001).abs();
    Ok(if height > 0.0 { height } else { 1.0 })
}

fn is_bold(name: &str) -> bool {
    ["Bold", "CMBX", "Black", "-Medi", "CMB1", "CMMIB", "Heavy", "Demi"]
        .iter()
        .any(|sign| name.contains(sign))
}

fn is_italic(name: &str) -> bool {
    ["Italic", "Oblique", "CMTI", "CMMI", "CMSL", "-Ital", "Ital", "Slanted"]
        .iter()
        .any(|sign| name.contains(sign))
}

fn is_fixed(name: &str) -> bool {
    ["Courier", "CMTT", "Mono", "Consolas", "Typewriter", "LMTT"].iter().any(|sign| name.contains(sign))
}

/// The names of the glyphs of a font by their codes: those of its program, and what its dictionary has instead.
pub fn names_of(file: &File, font: &Dictionary) -> Result<BTreeMap<u32, String>> {
    let descriptor = file.dictionary(font, "FontDescriptor")?;
    let mut found = match file.get(&descriptor, "FontFile")? {
        Some(Object::Stream(program)) => of_a_program(&file.contents(&program)?).unwrap_or_default(),
        _ => BTreeMap::new(),
    };
    let encoding = file.get(font, "Encoding")?;
    let differences = encoding.as_ref().and_then(Object::dictionary);
    let differences = differences.map(|entries| file.get(entries, "Differences")).transpose()?.flatten();
    let mut code = 0;
    for one in differences.as_ref().and_then(Object::array).unwrap_or_default() {
        match file.resolve(one)? {
            Object::Name(name) => {
                found.insert(code, name);
                code += 1;
            }
            other => code = u32::try_from(other.integer().context("no code among differences")?)?,
        }
    }
    Ok(found)
}

/// The encoding that a font of the first type has in its program: `dup 65 /A put`.
fn of_a_program(program: &[u8]) -> Option<BTreeMap<u32, String>> {
    let text = String::from_utf8_lossy(program);
    let (head, _) = text.split_once("eexec")?;
    let (_, encoding) = head.split_once("/Encoding")?;
    if encoding.trim_start().starts_with("StandardEncoding") {
        return None;
    }
    let mut codes = BTreeMap::new();
    for entry in encoding.split("dup ").skip(1) {
        let mut words = entry.split_whitespace();
        let (code, name) = (words.next()?.parse().ok(), words.next()?.strip_prefix('/'));
        if let (Some(code), Some(name), Some("put")) = (code, name, words.next()) {
            codes.insert(code, name.to_string());
        }
    }
    Some(codes)
}

/// A map from codes to characters (9.10.3): `<0041> <0041>` between `beginbfchar` and `endbfchar`, and ranges.
pub fn to_unicode(map: &[u8]) -> Result<BTreeMap<u32, String>> {
    let code = |bytes: &[u8]| bytes.iter().fold(0_u32, |code, b| code << 8 | u32::from(*b));
    let text = |bytes: &[u8]| {
        let units: Vec<u16> =
            bytes.chunks(2).map(|two| two.iter().fold(0, |unit, b| unit << 8 | u16::from(*b))).collect();
        String::from_utf16_lossy(&units)
    };
    let mut texts = BTreeMap::new();
    let mut reader = Reader::new(map, 0);
    let mut before: Vec<Object> = Vec::new();
    loop {
        // Between these there can be operators of PostScript, which no dictionary of a PDF has.
        if reader.eat("<<") || reader.eat(">>") {
            continue;
        }
        let Some(object) = reader.next()? else { break };
        match &object {
            Object::Word(word) if word == "endbfchar" => {
                for two in before.chunks(2) {
                    if let [Object::String(from), Object::String(to)] = two {
                        texts.insert(code(from), text(to));
                    }
                }
            }
            Object::Word(word) if word == "endbfrange" => {
                for three in before.chunks(3) {
                    let [Object::String(first), Object::String(last), to] = three else { continue };
                    let (first, last) = (code(first), code(last).min(0xFFFF));
                    for (i, from) in (first..=last).enumerate() {
                        let to = match to {
                            Object::Array(all) => all.get(i).and_then(Object::string).map(text),
                            // The last character counts up.
                            Object::String(start) => {
                                let mut to: Vec<char> = text(start).chars().collect();
                                let next = to
                                    .pop()
                                    .and_then(|c| char::from_u32(u32::from(c) + u32::try_from(i).ok()?));
                                to.extend(next);
                                Some(to.into_iter().collect())
                            }
                            _ => None,
                        };
                        texts.extend(to.map(|to| (from, to)));
                    }
                }
            }
            Object::Word(_) => before.clear(),
            _ => {
                before.push(object);
                continue;
            }
        }
        before.clear();
    }
    Ok(texts)
}

/// Whether a map has a letter of mathematics twice for one glyph. Acrobat makes such maps, and the letter can be a wrong one: nothing
/// that they say of such a glyph counts.
fn is_doubled(text: &str) -> bool {
    let letters: Vec<char> = text.chars().collect();
    matches!(letters[..], [a, b] if a == b && u32::from(a) > 0xFFFF)
}

/// What a text of a font is in characters that have a meaning: those that Word has for the font Symbol are Symbol's codes, letters of
/// mathematics are letters, and a ligature is what it joins.
fn settled(text: &str, font: &str, names: &Names) -> String {
    let mut out = String::new();
    for c in text.chars() {
        match u32::from(c) {
            code @ 0xF020..=0xF0FF if font.contains("Symbol") => {
                out += &names.of_symbol(code - 0xF000).unwrap_or(UNKNOWN.to_string());
            }
            0xF0A7 if font.contains("Wingdings") => out.push('▪'),
            0xFB00 => out += "ff",
            0xFB01 => out += "fi",
            0xFB02 => out += "fl",
            0xFB03 => out += "ffi",
            0xFB04 => out += "ffl",
            // Pages writes a tab for a space, and the sign between a function and its argument is as wide as one.
            0x09 | 0x0A | 0x0D | 0xA0 | 0x2000..=0x200A | 0x202F | 0x205F | 0x2061 => out.push(' '),
            0xAD => out.push('-'),
            0x200B..=0x200F | 0x2060 | 0x2062..=0x2064 | 0xFEFF => {}
            code => out.push(plain(code).unwrap_or(own_of_unicode(c))),
        }
    }
    out
}

/// The letter that one of the letters of mathematics is, whatever its style: `𝑓`, `𝐴`, `𝛼`, `𝟎`.
pub fn plain(code: u32) -> Option<char> {
    const GREEK: &str = "ΑΒΓΔΕΖΗΘΙΚΛΜΝΞΟΠΡϴΣΤΥΦΧΨΩ∇αβγδεζηθικλμνξοπρςστυφχψω∂ϵϑϰϕϱϖ";
    match code {
        0x1D400..=0x1D6A3 => {
            let i = (code - 0x1D400) % 52;
            char::from_u32(if i < 26 { 0x41 + i } else { 0x61 + i - 26 })
        }
        0x1D6A4 => Some('ı'),
        0x1D6A5 => Some('ȷ'),
        0x1D6A8..=0x1D7CB => GREEK.chars().nth(((code - 0x1D6A8) % 58) as usize),
        0x1D7CE..=0x1D7FF => char::from_u32(0x30 + (code - 0x1D7CE) % 10),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn map(text: &str) -> Vec<(u32, String)> {
        to_unicode(text.as_bytes()).unwrap().into_iter().collect()
    }

    /// spec 004 FR25: a font's own map from codes to characters, in every form that ISO 32000-1 gives it.
    #[test]
    fn maps_are_read() {
        let text = "/CIDSystemInfo << /Registry (Times-Roman+0) def /Supplement 0 def >> def
            1 begincodespacerange <00> <FF> endcodespacerange
            2 beginbfchar <41> <0042> <0102> <D835DC53> endbfchar
            2 beginbfrange <43> <45> <0061> <46> <47> [<00660066> <0031>] endbfrange
            1 beginbfchar <48> <0009> endbfchar";
        let expected = [
            (0x41, "B"),
            (0x43, "a"),
            (0x44, "b"),
            (0x45, "c"),
            (0x46, "ff"),
            (0x47, "1"),
            (0x48, "\t"),
            (0x102, "𝑓"),
        ];
        assert_eq!(map(text), expected.map(|(code, text)| (code, text.to_string())));
    }

    /// spec 004 FR25: characters that have a meaning: letters of mathematics are letters, ligatures what they join, and what Word has
    /// for the font Symbol is that font's code.
    #[test]
    fn characters_are_settled() {
        let names = Names::small();
        let settled = |text: &str, font: &str| settled(text, font, &names);
        assert_eq!(settled("𝑓𝐁𝟎𝛼𝚤", "CambriaMath"), "fB0αı");
        assert_eq!(settled("e\u{FB03}\u{A0}\u{AD}\tx\u{200B}", "Times"), "effi - x");
        assert_eq!(settled("\u{F061}\u{F0A3}", "SymbolMT"), "α\u{FFFD}");
        assert_eq!(settled("\u{F8EE}", "SymbolMT"), "⎡");
        assert!(is_doubled("𝑒𝑒") && !is_doubled("ee") && !is_doubled("𝑒𝑓"));
    }

    /// spec 004 FR25: the names of glyphs in a font's program.
    #[test]
    fn programs_have_names() {
        let program = b"/Encoding 256 array\n0 1 255 {1 index exch /.notdef put} for\ndup 40 /braceleftBigg put\nreadonly def eexec \x01";
        assert_eq!(of_a_program(program), Some([(40, "braceleftBigg".to_string())].into()));
        assert_eq!(of_a_program(b"/Encoding StandardEncoding def eexec"), None);
    }
}
