//! The words of a file, as text: a page without its marks, what the strings of JSON say, the lines of a PDF.

use std::io::Read as _;

use anyhow::{Context as _, Result};
use pdf_text::content::Reading;
use pdf_text::{File, Names, lines};

/// What is no text by the ending of its name.
const OTHERS: [&str; 16] = [
    "png", "jpg", "jpeg", "gif", "ico", "woff", "woff2", "ttf", "otf", "wasm", "zip", "tar", "tgz", "xz",
    "bin", "lock",
];

/// The text of a file, by the name that it has. Nothing for a picture, a program or another file that is no text. Which characters the glyphs
/// of a PDF are takes the names of glyphs.
pub fn text_of(path: &str, bytes: Vec<u8>, names: Option<&Names>) -> Result<Option<String>> {
    let name = path.to_lowercase();
    let extension = name.rsplit_once('.').map_or("", |(_, extension)| extension);
    if OTHERS.contains(&extension) {
        return Ok(None);
    }
    match extension {
        "pdf" => {
            let names = names.with_context(|| format!("no names of glyphs for {path}"))?;
            of_pdf(bytes, names).map(Some).with_context(|| format!("reading {path}"))
        }
        "gz" => {
            let mut unpacked = Vec::new();
            flate2::read::GzDecoder::new(&bytes[..])
                .read_to_end(&mut unpacked)
                .with_context(|| format!("unpacking {path}"))?;
            text_of(path.rsplit_once('.').map_or("", |(name, _)| name), unpacked, names)
        }
        "json" => match serde_json::from_slice(&bytes) {
            Ok(value) => {
                let mut strings = String::new();
                of_json(&value, &mut strings);
                Ok(Some(of_page(&strings)))
            }
            // Some files with comments have this name too.
            Err(_) => Ok(decoded(bytes)),
        },
        "html" | "htm" | "xhtml" | "xml" | "svg" | "bs" | "emu" | "md" | "markdown" => {
            Ok(decoded(bytes).map(|text| of_page(&text)))
        }
        _ => Ok(decoded(bytes)),
    }
}

/// UTF-8, or Latin-1, in which any bytes are a text; nothing where one is a zero, which no text has.
fn decoded(bytes: Vec<u8>) -> Option<String> {
    if bytes.contains(&0) {
        return None;
    }
    Some(
        String::from_utf8(bytes)
            .unwrap_or_else(|other| other.as_bytes().iter().map(|b| char::from(*b)).collect()),
    )
}

fn of_json(value: &serde_json::Value, out: &mut String) {
    match value {
        serde_json::Value::String(text) => {
            out.push_str(text);
            out.push('\n');
        }
        serde_json::Value::Array(values) => values.iter().for_each(|value| of_json(value, out)),
        serde_json::Value::Object(values) => values.values().for_each(|value| of_json(value, out)),
        _ => {}
    }
}

/// The lines of a PDF, as its pages have them. A word that a line cuts in two is whole again: `cryp-` and `tographic`.
fn of_pdf(bytes: Vec<u8>, names: &Names) -> Result<String> {
    let file = File::read(bytes)?;
    let mut reading = Reading::new(&file, names);
    let mut text = String::new();
    for (i, page) in file.pages()?.iter().enumerate() {
        let shown = reading.page(page).with_context(|| format!("page {}", i + 1))?;
        for line in lines::lines(&shown) {
            let line = line.text();
            let is_cut = text.strip_suffix("-\n").is_some_and(|text| text.ends_with(char::is_alphabetic));
            if is_cut && line.starts_with(char::is_lowercase) {
                text.truncate(text.len() - "-\n".len());
            }
            text += &line;
            text.push('\n');
        }
    }
    Ok(text)
}

/// Elements in the middle of a line: `<var>n</var>th` is one word.
const IN_A_LINE: [&str; 30] = [
    "a", "abbr", "b", "bdi", "bdo", "big", "cite", "code", "del", "dfn", "em", "font", "i", "ins", "kbd",
    "mark", "q", "s", "samp", "small", "span", "strong", "sub", "sup", "time", "tt", "u", "var", "wbr",
    "emu-val",
];

/// The ids that a page gives to its parts, `<emu-clause id="sec-lamps">`: by these, others refer to it.
pub fn ids_of(path: &str, bytes: &[u8]) -> Vec<String> {
    let name = path.to_lowercase();
    let extension = name.rsplit_once('.').map_or("", |(_, extension)| extension);
    if !matches!(extension, "html" | "htm" | "xhtml" | "xml" | "bs" | "emu") {
        return vec![];
    }
    let page = String::from_utf8_lossy(bytes);
    let mut ids = Vec::new();
    for (at, start) in page.match_indices("id=") {
        if !page[..at].ends_with(char::is_whitespace) {
            continue;
        }
        let value = &page[at + start.len()..];
        let end = match value.chars().next() {
            Some(mark @ ('"' | '\'')) => value[1..].find(mark).map(|end| 1..1 + end),
            _ => value.find(|c: char| c.is_whitespace() || c == '>').map(|end| 0..end),
        };
        ids.extend(end.map(|end| value[end].to_string()));
    }
    ids
}

/// A page as its reader sees it, with every end of a line where the page has it, so that what is found keeps the number of its line.
pub fn of_page(page: &str) -> String {
    let mut out = String::with_capacity(page.len());
    let mut rest = page;
    let pass = |out: &mut String, passed: &str| out.extend(passed.chars().filter(|c| *c == '\n'));
    while let Some(at) = rest.find(['<', '&']) {
        out.push_str(&rest[..at]);
        rest = &rest[at..];
        if let Some(comment) = rest.strip_prefix("<!--") {
            let end = comment.find("-->").map_or(rest.len(), |end| "<!--".len() + end + "-->".len());
            pass(&mut out, &rest[..end]);
            rest = &rest[end..];
        } else if rest[1..].starts_with(|c: char| c.is_ascii_alphabetic() || c == '/' || c == '!')
            && rest.starts_with('<')
        {
            let end = end_of_tag(rest);
            let name = rest[1..end].trim_start_matches('/');
            let name =
                name.split(|c: char| !c.is_ascii_alphanumeric() && c != '-').next().unwrap_or_default();
            let name = name.to_ascii_lowercase();
            if !IN_A_LINE.contains(&&name[..]) {
                out.push(' ');
            }
            pass(&mut out, &rest[..end]);
            let is_closed = rest[..end].ends_with("/>");
            let is_open = !rest.starts_with("</") && !is_closed;
            rest = &rest[end..];
            // What a page does and how it looks are no words of it.
            if is_open && matches!(&name[..], "script" | "style") {
                let end = rest.to_ascii_lowercase().find(&format!("</{name}")).unwrap_or(rest.len());
                pass(&mut out, &rest[..end]);
                rest = &rest[end..];
            }
        } else if let Some((character, length)) = reference(rest) {
            out.push(character);
            rest = &rest[length..];
        } else {
            out.push_str(&rest[..1]);
            rest = &rest[1..];
        }
    }
    out.push_str(rest);
    out
}

/// Where a tag ends, whose attributes can have a `>` in quotation marks. One that never ends is a sign and no tag.
fn end_of_tag(text: &str) -> usize {
    let mut quoted = None;
    for (i, c) in text.char_indices() {
        match (quoted, c) {
            (None, '"' | '\'') => quoted = Some(c),
            (None, '>') => return i + 1,
            (Some(mark), _) if mark == c => quoted = None,
            _ => {}
        }
    }
    // An apostrophe that opens nothing.
    text.find('>').map_or(1, |end| end + 1)
}

/// How long a reference is at most, with its two marks.
const LONGEST: usize = 34;

/// `&#x2019;` and `&amp;`, each with the character that it stands for and its length. A name that is not known is a space: hardly one of
/// them stands for a letter.
fn reference(text: &str) -> Option<(char, usize)> {
    let end = text.bytes().take(LONGEST).position(|byte| byte == b';')?;
    let name = &text[1..end];
    let number = name.strip_prefix('#').and_then(|number| match number.strip_prefix(['x', 'X']) {
        Some(digits) => u32::from_str_radix(digits, 16).ok(),
        None => number.parse().ok(),
    });
    let character = match name {
        "amp" => '&',
        "lt" => '<',
        "gt" => '>',
        "quot" => '"',
        "apos" => '\'',
        "ldquo" => '“',
        "rdquo" => '”',
        "lsquo" => '‘',
        "rsquo" => '’',
        "shy" => '\u{AD}',
        _ if number.is_some() => number.and_then(char::from_u32).unwrap_or(' '),
        _ if !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric()) => ' ',
        _ => return None,
    };
    Some((character, end + 1))
}

#[cfg(test)]
mod tests {
    use std::io::Write as _;

    use super::*;

    fn text(path: &str, bytes: &[u8]) -> Option<String> {
        text_of(path, bytes.to_vec(), None).unwrap()
    }

    /// spec 003 FR14: a page is read as somebody reads it: without its tags, its comments, its programs and its styles. What is on a line of
    /// it stays there.
    #[test]
    fn a_page_is_what_its_reader_sees() {
        let lines = |page: &str| -> Vec<String> {
            of_page(page)
                .split('\n')
                .map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "))
                .collect()
        };
        let page = "<p title=\"a > b\">The <var>n</var>th <em>lamp</em>\nis &amp; stays&#x20;lit</p><p>Next<br/>one</p>";
        assert_eq!(lines(page), ["The nth lamp", "is & stays lit Next one"]);
        let page =
            "<!-- a\nlamp -->\n<style>\np { }\n</style><script src=x>\nlamp()</SCRIPT>\nlit<script/>there";
        assert_eq!(lines(page), ["", "", "", "", "", "", "lit there"]);
        assert_eq!(lines("a < b, a &lt; b, 1 &nosuch; 2, x & y, don't"), ["a < b, a < b, 1 2, x & y, don't"]);
        assert_eq!(lines("<!-- never ends"), [""]);
    }

    /// spec 003 FR14: every kind of file that a text comes in is read, and what is no text has none.
    #[test]
    fn files_are_read_by_their_kind() {
        assert_eq!(text("a.txt", b"one lamp").as_deref(), Some("one lamp"));
        assert_eq!(text("a.HTML", b"<b>one</b> lamp").as_deref(), Some("one lamp"));
        assert_eq!(
            text("a.json", br#"{"title":"one","c":["<b>lamp</b>",{"d":2}]}"#).as_deref(),
            Some("lamp\none\n")
        );
        assert_eq!(text("a.json", b"// one\n{}").as_deref(), Some("// one\n{}"));
        assert_eq!(text("a.txt", b"caf\xE9").as_deref(), Some("café"));
        assert_eq!(text("a.txt", b"one\0lamp"), None);
        assert_eq!(text("a.png", b"one lamp"), None);
        let mut packed = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::fast());
        packed.write_all(b"one <i>lamp</i>").unwrap();
        assert_eq!(text("a.html.gz", &packed.finish().unwrap()).as_deref(), Some("one lamp"));
        assert!(text_of("a.pdf", b"%PDF-1.4".to_vec(), None).is_err());
    }
}
