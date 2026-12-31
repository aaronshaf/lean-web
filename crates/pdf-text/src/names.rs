//! What the names and the codes of glyphs stand for, and how wide those of the standard fonts are: by Adobe's published lists,
//! and by the indexes of the Encoding Standard.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};

/// The input with Adobe's lists of the names of glyphs, `glyphlist.txt` and `zapfdingbats.txt`.
pub const GLYPHS: &str = "adobe-glyph-list";
/// The input with the metrics of the 14 fonts that a PDF can name without having them, `Times-Roman.afm` and the others.
pub const METRICS: &str = "adobe-core14-metrics";
/// The input with the indexes `index-windows-1252.txt` and `index-macintosh.txt`.
pub const ENCODINGS: &str = "encoding";

/// Names that TeX's fonts have, and Adobe's list has not. Those of the sizes of tall signs end in `big`, `Big`, `bigg` and `Bigg`, and
/// in `text` and `display`.
const OF_TEX: [(&str, &str); 36] = [
    ("angbracketleft", "⟨"),
    ("angbracketright", "⟩"),
    ("arrownortheast", "↗"),
    ("arrowsoutheast", "↘"),
    ("bardbl", "‖"),
    ("ceilingleft", "⌈"),
    ("ceilingright", "⌉"),
    ("circlecopyrt", "◯"),
    ("circledivide", "⊘"),
    ("circledot", "⊙"),
    ("circleminus", "⊖"),
    ("floorleft", "⌊"),
    ("floorright", "⌋"),
    ("greatermuch", "≫"),
    ("intersectiontext", "⋂"),
    ("intersectiondisplay", "⋂"),
    ("latticetop", "⊤"),
    ("lessmuch", "≪"),
    ("lscript", "ℓ"),
    ("mapsto", "↦"),
    ("nabla", "∇"),
    ("negationslash", "\u{338}"),
    ("owner", "∋"),
    ("perpendicular", "⊥"),
    ("prime", "′"),
    ("product", "∏"),
    ("similarequal", "≃"),
    ("slashbig", "/"),
    ("square", "□"),
    ("star", "⋆"),
    ("summation", "∑"),
    ("suppress", "\u{337}"),
    ("triangleright", "▷"),
    ("turnstileleft", "⊢"),
    ("uniondisplay", "⋃"),
    ("visiblespace", "␣"),
];

pub struct Names {
    glyphs: BTreeMap<String, String>,
    dingbats: BTreeMap<String, String>,
    /// By the code.
    windows: Vec<char>,
    macintosh: Vec<char>,
    metrics: BTreeMap<String, Metrics>,
    /// What people have read of glyphs that no file says: by the font, and the code.
    read: BTreeMap<String, BTreeMap<u32, String>>,
}

/// The metrics of one of the 14 fonts.
#[derive(Clone, Debug, Default)]
pub struct Metrics {
    /// The names of the glyphs by their codes in the font's own encoding.
    pub codes: BTreeMap<u32, String>,
    /// In thousandths of the size.
    pub widths: BTreeMap<String, f64>,
}

impl Names {
    /// Read the lists in these directories.
    pub fn read(glyphs: &Path, metrics: &Path, encodings: &Path) -> Result<Names> {
        let text =
            |path: &Path| fs::read_to_string(path).with_context(|| format!("reading {}", path.display()));
        let mut own = BTreeMap::new();
        for entry in fs::read_dir(metrics).with_context(|| format!("reading {}", metrics.display()))? {
            let path = entry?.path();
            if path.extension().is_some_and(|extension| extension == "afm") {
                let name = path.file_stem().unwrap_or_default().to_string_lossy().into_owned();
                own.insert(name, metrics_of(&text(&path)?));
            }
        }
        ensure!(own.len() == 14, "{} fonts in {}, and not 14", own.len(), metrics.display());
        Ok(Names {
            glyphs: list(&text(&glyphs.join("glyphlist.txt"))?),
            dingbats: list(&text(&glyphs.join("zapfdingbats.txt"))?),
            windows: codes(&text(&encodings.join("index-windows-1252.txt"))?, &OF_WINDOWS)?,
            macintosh: codes(&text(&encodings.join("index-macintosh.txt"))?, &OF_MACINTOSH)?,
            metrics: own,
            read: read_by_people(include_str!("glyphs.txt"))?,
        })
    }

    /// The same without what somebody has read of the glyphs of single files: only what a file says itself, and what everybody can know of names and codes.
    pub fn of_files_alone(self) -> Names {
        Names { read: BTreeMap::new(), ..self }
    }

    /// A few names, for tests, and what somebody has read of a font.
    #[cfg(test)]
    pub fn with(font: &str, read: &[(u32, &str)]) -> Names {
        let read = read.iter().map(|(code, text)| (*code, text.to_string())).collect();
        Names { read: [(font.to_string(), read)].into(), ..Names::small() }
    }

    /// A few names, for tests here and of the programs that read PDFs.
    #[doc(hidden)]
    pub fn small() -> Names {
        let glyphs = list(
            "# a comment\nA;0041\nalpha;03B1\nbraceleft;007B\nspace;0020\ntwochars;05D3 05B2\nparenlefttp;F8EB\n",
        );
        let metrics = "C 97 ; WX 631 ; N alpha ; B 41 -18 622 500 ;\nC -1 ; WX 250 ; N A ; B 0 0 0 0 ;";
        Names {
            glyphs,
            dingbats: list("a10;2721"),
            windows: codes("  0\t0x20AC\t€", &OF_WINDOWS).unwrap(),
            macintosh: codes("  0\t0x00C4\tÄ", &OF_MACINTOSH).unwrap(),
            metrics: [
                ("Symbol".to_string(), metrics_of(metrics)),
                ("Times-Bold".to_string(), Metrics::default()),
            ]
            .into(),
            read: BTreeMap::new(),
        }
    }

    /// What a glyph with this name stands for, by the rules of Adobe's list: `a_b` is two, and what is behind a full stop says how
    /// it is drawn.
    pub fn text(&self, name: &str, is_dingbat: bool) -> Option<String> {
        let name = name.split('.').next().filter(|name| !name.is_empty())?;
        name.split('_').map(|part| self.part(part, is_dingbat)).collect()
    }

    fn part(&self, name: &str, is_dingbat: bool) -> Option<String> {
        if is_dingbat && let Some(text) = self.dingbats.get(name) {
            return Some(text.clone());
        }
        if let Some(text) = self.glyphs.get(name) {
            return Some(text.clone());
        }
        let hexadecimal = |digits: &str| {
            let is_one = !digits.is_empty() && digits.bytes().all(|b| matches!(b, b'0'..=b'9' | b'A'..=b'F'));
            is_one.then(|| u32::from_str_radix(digits, 16).ok()).flatten().and_then(char::from_u32)
        };
        if let Some(digits) = name.strip_prefix("uni").filter(|digits| digits.len() % 4 == 0) {
            let all = digits.as_bytes().chunks(4).map(|four| hexadecimal(std::str::from_utf8(four).ok()?));
            return all.collect::<Option<String>>().filter(|text| !text.is_empty());
        }
        if let Some(c) = name.strip_prefix('u').filter(|n| (4..=6).contains(&n.len())).and_then(hexadecimal) {
            return Some(c.to_string());
        }
        let of_tex =
            |name: &str| OF_TEX.iter().find(|(own, _)| *own == name).map(|(_, text)| text.to_string());
        let without_size =
            ["big", "Big", "bigg", "Bigg", "text", "display"].iter().find_map(|size| name.strip_suffix(size));
        of_tex(name)
            .or_else(|| without_size.and_then(|name| self.glyphs.get(name).cloned().or_else(|| of_tex(name))))
    }

    /// What a code stands for in an encoding with a name (ISO 32000-1, Annex D).
    pub fn of_code(&self, encoding: &str, code: u8) -> Option<char> {
        let codes = if encoding == "WinAnsiEncoding" { &self.windows } else { &self.macintosh };
        codes.get(usize::from(code)).copied().filter(|c| *c >= ' ')
    }

    /// The metrics of a font that is one of the 14, also by the names that Windows has for them.
    pub fn metrics(&self, font: &str) -> Option<&Metrics> {
        let name = font.replace("PSMT", "").replace("PS", "").replace("MT", "");
        let (family, style) = name.split_once([',', '-']).unwrap_or((&name, ""));
        let is_bold = style.contains("Bold");
        let is_italic = style.contains("Italic") || style.contains("Oblique");
        let style = match family {
            "Times" | "TimesNewRoman" | "Times New Roman" => match (is_bold, is_italic) {
                (false, false) => "Times-Roman",
                (true, false) => "Times-Bold",
                (false, true) => "Times-Italic",
                (true, true) => "Times-BoldItalic",
            },
            "Helvetica" | "Arial" => match (is_bold, is_italic) {
                (false, false) => "Helvetica",
                (true, false) => "Helvetica-Bold",
                (false, true) => "Helvetica-Oblique",
                (true, true) => "Helvetica-BoldOblique",
            },
            "Courier" | "CourierNew" | "Courier New" => match (is_bold, is_italic) {
                (false, false) => "Courier",
                (true, false) => "Courier-Bold",
                (false, true) => "Courier-Oblique",
                (true, true) => "Courier-BoldOblique",
            },
            other => other,
        };
        self.metrics.get(style)
    }

    /// What somebody has read of the glyphs of a font, by their codes.
    pub fn of_font(&self, name: &str) -> impl Iterator<Item = (&u32, &String)> {
        self.read.get(name).into_iter().flatten()
    }

    /// What a code stands for in the font Symbol. Word gives the codes of this font a place among the characters of private use.
    pub fn of_symbol(&self, code: u32) -> Option<String> {
        let name = self.metrics.get("Symbol")?.codes.get(&code)?;
        self.text(name, false)
    }
}

/// How far below its own base the base of its line is, for a glyph of TeX's fonts that hangs down from there, in parts of its size. TeX
/// sets the middle of a bracket at the axis of the formula, a quarter above the base, and these are 1.2, 1.8, 2.4 and 3 times as high as
/// the size, but for a little over their base. A root goes to the top of what is in it.
pub fn drop(name: &str) -> f64 {
    const ROOT: &str = "radical";
    match name.rsplit_once(['b', 'B']).map(|(sign, _)| (sign, &name[sign.len()..])) {
        _ if name == ROOT => 0.8,
        Some((ROOT, "big")) => 0.95,
        Some((_, "big")) => 0.81,
        Some((_, "Big")) => 1.11,
        Some((_, "bigg")) => 1.41,
        Some((_, "Bigg")) => 1.71,
        _ => 0.0,
    }
}

/// The page `glyphs.txt`: a line with a font, and below it codes with what they show.
fn read_by_people(page: &str) -> Result<BTreeMap<String, BTreeMap<u32, String>>> {
    let mut found: BTreeMap<String, BTreeMap<u32, String>> = BTreeMap::new();
    let mut font = None;
    for line in page.lines().filter(|line| !line.starts_with("# ") && !line.trim().is_empty()) {
        if !line.starts_with(' ') {
            font = Some(line.trim().to_string());
            continue;
        }
        let font = font.clone().context("codes in front of the first font")?;
        let words: Vec<&str> = line.split_whitespace().collect();
        for two in words.chunks(2) {
            let [code, shows] = two else { bail!("`{}` has no glyph in `{line}`", two[0]) };
            let text = match *shows {
                "SPACE" => " ",
                "HYPHEN" => "-",
                // A line has no text.
                "-" => "",
                text => text,
            };
            let read =
                code.strip_prefix('x').map_or_else(|| code.parse(), |code| u32::from_str_radix(code, 16));
            let code = read.with_context(|| format!("no code: `{code}`"))?;
            let before = found.entry(font.clone()).or_default().insert(code, text.to_string());
            ensure!(before.is_none(), "{font} has the code {code} twice");
        }
    }
    Ok(found)
}

/// A list of names: `Aacute;00C1`, or `dalethatafpatah;05D3 05B2`.
fn list(text: &str) -> BTreeMap<String, String> {
    let entries = text.lines().filter(|line| !line.starts_with('#')).filter_map(|line| line.split_once(';'));
    let read = |codes: &str| {
        let codes = codes.split_whitespace();
        codes
            .map(|code| u32::from_str_radix(code, 16).ok().and_then(char::from_u32))
            .collect::<Option<String>>()
    };
    entries
        .filter_map(|(name, codes)| Some((name.to_string(), read(codes)?)))
        .map(|(name, text)| (name, text.chars().map(own_of_unicode).collect()))
        .collect()
}

/// The parts of tall brackets, and a letter, which the list has among the characters for private use, by those that Unicode has now.
pub fn own_of_unicode(c: char) -> char {
    const OWN: [(char, char); 31] = [
        ('\u{F6BE}', 'ȷ'),
        ('\u{F6D9}', '©'),
        ('\u{F6DA}', '®'),
        ('\u{F6DB}', '™'),
        ('\u{F8E5}', '⎺'),
        ('\u{F8E6}', '⏐'),
        ('\u{F8E7}', '⎯'),
        ('\u{F8E8}', '®'),
        ('\u{F8E9}', '©'),
        ('\u{F8EA}', '™'),
        ('\u{F8EB}', '⎛'),
        ('\u{F8EC}', '⎜'),
        ('\u{F8ED}', '⎝'),
        ('\u{F8EE}', '⎡'),
        ('\u{F8EF}', '⎢'),
        ('\u{F8F0}', '⎣'),
        ('\u{F8F1}', '⎧'),
        ('\u{F8F2}', '⎨'),
        ('\u{F8F3}', '⎩'),
        ('\u{F8F4}', '⎪'),
        ('\u{F8F5}', '⎮'),
        ('\u{F8F6}', '⎞'),
        ('\u{F8F7}', '⎟'),
        ('\u{F8F8}', '⎠'),
        ('\u{F8F9}', '⎤'),
        ('\u{F8FA}', '⎥'),
        ('\u{F8FB}', '⎦'),
        ('\u{F8FC}', '⎫'),
        ('\u{F8FD}', '⎬'),
        ('\u{F8FE}', '⎭'),
        ('\u{F6D9}', '©'),
    ];
    OWN.iter().find(|(of, _)| *of == c).map_or(c, |(_, own)| *own)
}

/// Where the encodings of a PDF differ from the indexes (ISO 32000-1, D.2): a code of Windows above the space that has no character is a
/// bullet, 0xAD is a second hyphen, and Macintosh's 0xDB is the sign of any currency.
const OF_WINDOWS: [(u8, char); 7] =
    [(0x7F, '•'), (0x81, '•'), (0x8D, '•'), (0x8F, '•'), (0x90, '•'), (0x9D, '•'), (0xAD, '-')];
const OF_MACINTOSH: [(u8, char); 1] = [(0xDB, '¤')];

/// The characters by their codes, from an index, which begins with the code 128: `0`, `0x20AC` and `€ (EURO SIGN)` with a
/// tab between them.
fn codes(index: &str, own: &[(u8, char)]) -> Result<Vec<char>> {
    let mut codes: Vec<char> = (0..=127_u8).map(char::from).chain(std::iter::repeat_n('\0', 128)).collect();
    for line in index.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()) {
        let mut fields = line.split_whitespace();
        let pointer: usize = fields.next().context("an empty line")?.parse()?;
        let code = fields.next().and_then(|code| u32::from_str_radix(code.trim_start_matches("0x"), 16).ok());
        let place = codes.get_mut(128 + pointer).context("a pointer that no byte has")?;
        *place = code.and_then(char::from_u32).context("no character")?;
    }
    for (code, c) in own {
        codes[usize::from(*code)] = *c;
    }
    Ok(codes)
}

/// The lines `C 65 ; WX 722 ; N A ; B 15 0 706 674 ;` of a font's metrics.
fn metrics_of(text: &str) -> Metrics {
    let mut metrics = Metrics::default();
    for line in text.lines().filter(|line| line.starts_with("C ")) {
        let field = |key: &str| line.split(';').find_map(|part| part.trim().strip_prefix(key)).map(str::trim);
        let (Some(code), Some(width), Some(name)) = (field("C "), field("WX "), field("N ")) else {
            continue;
        };
        if let Ok(code) = code.parse() {
            metrics.codes.insert(code, name.to_string());
        }
        metrics.widths.insert(name.to_string(), width.parse().unwrap_or(0.0));
    }
    metrics
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: what a name stands for, by the rules that Adobe gives with its list, and by TeX's own names.
    #[test]
    fn names_stand_for_characters() {
        let names = Names::small();
        for (name, text) in [
            ("alpha", Some("α")),
            ("A.small", Some("A")),
            ("A_alpha", Some("Aα")),
            ("twochars", Some("\u{5D3}\u{5B2}")),
            ("parenlefttp", Some("⎛")),
            ("uni00410042", Some("AB")),
            ("uni004", None),
            ("u1D453", Some("𝑓")),
            ("braceleftBigg", Some("{")),
            ("summationdisplay", Some("∑")),
            ("negationslash", Some("\u{338}")),
            (".notdef", None),
            ("a10", None),
        ] {
            assert_eq!(names.text(name, false).as_deref(), text, "{name}");
        }
        assert_eq!(names.text("a10", true).as_deref(), Some("✡"));
        assert_eq!(
            (names.of_code("WinAnsiEncoding", 0x80), names.of_code("MacRomanEncoding", 0x80)),
            (Some('€'), Some('Ä'))
        );
        assert_eq!(
            (names.of_code("WinAnsiEncoding", 0xAD), names.of_code("WinAnsiEncoding", 7)),
            (Some('-'), None)
        );
        assert_eq!(names.of_symbol(97).as_deref(), Some("α"));
        assert_eq!(names.metrics("Symbol").map(|metrics| metrics.widths["A"]), Some(250.0));
        assert!(names.metrics("TimesNewRomanPS-BoldMT").is_some() && names.metrics("Garamond").is_none());
    }

    /// spec 004 FR25: signs that hang down from their base go to that of their line.
    #[test]
    fn tall_signs_hang_down() {
        let of = [
            "parenleftbig",
            "bracketrightBig",
            "ceilingleftbigg",
            "braceleftBigg",
            "radical",
            "radicalbig",
            "b",
            "Bigg",
        ];
        assert_eq!(of.map(drop), [0.81, 1.11, 1.41, 1.71, 0.8, 0.95, 0.0, 1.71]);
    }

    /// spec 004 FR25: what people have read is there once for each font and code, and in the form that the page says.
    #[test]
    fn the_page_of_glyphs_is_read() {
        let all = read_by_people(include_str!("glyphs.txt")).unwrap();
        let shows = |font: &str, code: u32| all[font][&code].as_str();
        assert_eq!(
            (shows("#123-125", 123), shows("Calibri", 3), shows("Calibri", 882), shows("LINE10", 0)),
            ("{", " ", "-", "")
        );
        for page in ["  1 a", "Font\n  1", "Font\n  x a", "Font\n  1 a  1 b"] {
            assert!(read_by_people(page).is_err(), "{page}");
        }
    }
}
