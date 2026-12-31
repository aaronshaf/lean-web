//! `pdf/jbig2`: the conformance data that the ITU gives out with T.88 (K.2), ten streams, each with the pictures of its pages (spec 070 FR6, FR21); and the
//! cases of `tests/profiles/t88/`, streams for which PDFium does otherwise than the text, each with the pixels that both give (spec 004 FR20).
//!
//! Every pixel has to be the same. The archive stands among those of the text. What most of these streams do that the text doesn't allow is in the
//! expectations, each with the page that says it.

use std::io::{Cursor, Read as _};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, GIVEN, Given, Inputs, Suite, Verdict};
use serde::Deserialize;
use serde_json::{Value, json};

pub struct Itu;

/// The beginning of the archive's name, and the ends of what is in it: a stream, and the picture of a page by its number, from 0 on.
const ARCHIVE: &str = "JBIG2_ConformanceData";
const STREAM: &str = ".jb2";
const PICTURE: &str = ".bmp";

/// The cases about T.88, from the sub-project's own `tests/`, and what the names of these begin with in the suite.
const PROFILES: &str = "../../../tests/profiles/t88";
const CASES: &str = "profiles";

/// The profile that does as the text says, and the decoder that both browsers have.
const STANDARD: &str = "standard";
pub const PDFIUM: &str = "pdfium";

/// A picture of two values, or of more, for which there are no rows.
#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(default, rename_all = "camelCase")]
struct Picture {
    width: usize,
    height: usize,
    /// Rows of bits as hexadecimal digits, 1 for black, each with whole bytes.
    rows: String,
    wrong: String,
    /// Whether another picture has to come out, for `Pdf` hasn't what does it.
    not_yet: bool,
}

impl Suite for Itu {
    fn name(&self) -> &str {
        "jbig2"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let files = files(&archive(inputs.directory("t88")?)?)?;
        let mut cases = Vec::new();
        for (name, stream) in files.iter().filter(|(name, _)| name.ends_with(STREAM)) {
            let name = name.trim_end_matches(STREAM);
            for (i, picture) in files.iter().filter_map(|(own, bytes)| Some((page_of(own, name)?, bytes))) {
                let expected = bitmap(picture).with_context(|| format!("the page {i} of {name}"))?;
                cases.push(Case {
                    id: format!("{name}/{}", i + 1),
                    request: json!({ "jbig2": { "file": hex(stream), "page": i + 1 } }),
                    expected: json!({ "width": expected.width, "height": expected.height, "rows": expected.rows }),
                });
            }
        }
        ensure!(!cases.is_empty(), "the archive has no streams");
        for (name, stream) in given(&inputs.own().join(PROFILES))? {
            cases.extend(stream.gives.iter().map(|(profile, (is_not_yet, rows))| Case {
                id: format!("{CASES}/{name}/{profile}"),
                request: json!({ "jbig2": { "data": stream.data } }),
                // The filter of a PDF has 0 for black.
                expected: json!({ "rows": rows, "notYet": is_not_yet }),
            }));
        }
        Ok(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let (Ok(ours), Ok(expected)) = (Picture::deserialize(answer), Picture::deserialize(&case.expected))
        else {
            return Verdict::fail("no answer about a picture");
        };
        let is_not_yet = expected.not_yet;
        let is_same = ours == Picture { not_yet: false, ..expected };
        if is_not_yet {
            return match is_same {
                true => Verdict::fail("does what is said not to be there yet"),
                false => Verdict::pass(),
            };
        }
        if !ours.wrong.is_empty() {
            return Verdict::fail(ours.wrong);
        }
        match is_same {
            true => Verdict::pass(),
            false => Verdict::fail("another picture"),
        }
    }
}

/// A stream that decoders read in several ways.
pub struct Stream {
    pub width: usize,
    pub height: usize,
    /// Hexadecimal digits.
    pub data: String,
    /// By the profiles: whether `Pdf` doesn't have it yet, and the rows, 0 for black, as hexadecimal digits.
    pub gives: std::collections::BTreeMap<String, (bool, String)>,
}

/// The cases of a folder by their names: `jbig2 <width> <height> <stream>`, and for each profile its rows, `#` for black.
pub fn given(folder: &Path) -> Result<Vec<(String, Stream)>> {
    let mut all = Vec::new();
    for entry in std::fs::read_dir(folder).with_context(|| format!("reading {}", folder.display()))? {
        let path = entry?.path();
        let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?.to_string();
        ensure!(path.extension().is_some_and(|ending| ending == GIVEN), "{} is no case", path.display());
        let own = Given::read(&std::fs::read_to_string(&path)?).with_context(|| name.clone())?;
        all.push((name.clone(), of_given(&own).with_context(|| name)?));
    }
    ensure!(!all.is_empty(), "{} has no cases", folder.display());
    all.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(all)
}

fn of_given(given: &Given) -> Result<Stream> {
    let words: Vec<&str> = given.input.split(' ').collect();
    let ["jbig2", width, height, data] = words[..] else {
        bail!("`{}` is not `jbig2 <width> <height> <stream>`", given.input)
    };
    let (width, height): (usize, usize) = (width.parse()?, height.parse()?);
    let row = |line: &String| -> Result<String> {
        let is_right = line.len() == width && line.bytes().all(|byte| b"#.".contains(&byte));
        ensure!(is_right, "`{line}` is no row of {width} pixels");
        let byte = |own: &[u8]| {
            let bit = |i: usize| own.get(i).map_or(0, |pixel| u8::from(*pixel != b'#')) << (7 - i);
            (0..8).map(bit).sum()
        };
        Ok(hex(&line.as_bytes().chunks(8).map(byte).collect::<Vec<u8>>()))
    };
    let mut gives = std::collections::BTreeMap::new();
    for (profile, lines) in &given.gives {
        let is_not_yet = given.not_yet.contains(profile);
        ensure!(
            profile == STANDARD && !is_not_yet || profile == PDFIUM && is_not_yet,
            "there are `{STANDARD}`, and `{PDFIUM}`, which isn't there yet"
        );
        ensure!(lines.len() == height, "`{profile}` gives {} rows of {height}", lines.len());
        gives.insert(profile.clone(), (is_not_yet, lines.iter().map(row).collect::<Result<String>>()?));
    }
    Ok(Stream { width, height, data: data.to_string(), gives })
}

/// The archive of the streams, which is one of those that the text came with.
fn archive(directory: &Path) -> Result<PathBuf> {
    let mut found = Vec::new();
    let mut open = vec![directory.to_path_buf()];
    while let Some(directory) = open.pop() {
        for entry in
            std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?
        {
            let path = entry?.path();
            let is_ours = path.file_name().is_some_and(|name| name.to_string_lossy().starts_with(ARCHIVE));
            if path.is_dir() {
                open.push(path);
            } else if is_ours {
                found.push(path);
            }
        }
    }
    ensure!(found.len() == 1, "{} archives {ARCHIVE}… in {}", found.len(), directory.display());
    Ok(found.remove(0))
}

/// The files of an archive by their names without directories.
fn files(path: &Path) -> Result<Vec<(String, Vec<u8>)>> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let mut archive = zip::ZipArchive::new(Cursor::new(bytes))?;
    let mut found = Vec::new();
    for i in 0..archive.len() {
        let mut file = archive.by_index(i)?;
        let name = file.name()?.rsplit('/').next().unwrap_or_default().to_string();
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes)?;
        found.push((name, bytes));
    }
    found.sort();
    Ok(found)
}

/// The number in `<stream>_TT01.bmp`.
fn page_of(name: &str, stream: &str) -> Option<usize> {
    name.strip_prefix(stream)?.strip_prefix("_TT")?.strip_suffix(PICTURE)?.parse().ok()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// A bitmap of Windows with one bit for a pixel and two colors, the darker one of which is black. Its last row stands first, and each has whole words.
/// Of one with more colors only the size is read.
fn bitmap(bytes: &[u8]) -> Result<Picture> {
    let number = |at: usize, size: usize| -> Result<usize> {
        let own = bytes.get(at..at + size).context("it ends in its header")?;
        Ok(own.iter().rev().fold(0, |all, byte| all << 8 | usize::from(*byte)))
    };
    ensure!(bytes.starts_with(b"BM"), "it is no bitmap");
    let (data, header) = (number(10, 4)?, number(14, 4)?);
    let (width, height, bits) = (number(18, 4)?, number(22, 4)?, number(28, 2)?);
    let mut picture = Picture { width, height, ..Picture::default() };
    if bits != 1 {
        return Ok(picture);
    }
    let light = |at: usize| (0..3).map(|i| number(at + i, 1)).sum::<Result<usize>>();
    let is_turned = light(14 + header)? < light(18 + header)?;
    let stride = width.div_ceil(32) * 4;
    for y in (0..height).rev() {
        let row = bytes.get(data + y * stride..data + (y + 1) * stride).context("it ends in a row")?;
        for (i, byte) in row.iter().take(width.div_ceil(8)).enumerate() {
            let own = if is_turned { !byte } else { *byte };
            let kept = if width < 8 * (i + 1) { 0xffu8 << (8 * (i + 1) - width) } else { 0xff };
            picture.rows.push_str(&hex(&[own & kept]));
        }
    }
    Ok(picture)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A bitmap of 9 by 2 pixels, whose lower row is black at its ends.
    fn own(colors: [[u8; 4]; 2], rows: [[u8; 4]; 2]) -> Vec<u8> {
        let mut bytes = b"BM".to_vec();
        bytes.extend([0; 8]);
        bytes.extend(62u32.to_le_bytes());
        bytes.extend(40u32.to_le_bytes());
        bytes.extend(9u32.to_le_bytes());
        bytes.extend(2u32.to_le_bytes());
        bytes.extend([1, 0, 1, 0]);
        bytes.extend([0; 24]);
        colors.iter().for_each(|color| bytes.extend(color));
        rows.iter().for_each(|row| bytes.extend(row));
        bytes
    }

    /// spec 070 FR21: a bitmap is read from its last row on, black is the darker color whichever of the two it is, and what stands behind a row is nothing.
    #[test]
    fn bitmaps_are_read() {
        let (black, white) = ([0; 4], [255, 255, 255, 0]);
        let rows = [[0x7f, 0x7f, 9, 9], [0xff, 0xff, 9, 9]];
        let picture = bitmap(&own([black, white], rows)).unwrap();
        assert_eq!((picture.width, picture.height, picture.rows.as_str()), (9, 2, "00008080"));
        assert_eq!(bitmap(&own([white, black], rows)).unwrap().rows, "ff807f00");
        assert!(bitmap(b"BM").is_err());
        assert!(bitmap(&own([white, black], rows)[..66]).is_err());
    }

    /// spec 070 FR21: a picture belongs to the stream whose name it begins with, by the number behind that.
    #[test]
    fn pictures_have_their_streams() {
        assert_eq!(page_of("a_TT1_TT02.bmp", "a_TT1"), Some(2));
        assert_eq!(page_of("a_TT10_TT00.bmp", "a_TT1"), None);
        assert_eq!(page_of("a.bmp", "a"), None);
    }

    /// spec 070 FR21: another picture is said, and why there is none.
    #[test]
    fn answers_are_judged() {
        let case = |rows: &str| Case {
            id: "a/1".into(),
            request: json!({}),
            expected: json!({ "width": 8, "height": 1, "rows": rows }),
        };
        let answer = json!({ "width": 8, "height": 1, "rows": "ff", "faults": 0 });
        assert_eq!(Itu.judge(&case("ff"), &answer), Verdict::pass());
        assert_eq!(Itu.judge(&case("fe"), &answer), Verdict::fail("another picture"));
        assert_eq!(Itu.judge(&case("ff"), &json!({ "wrong": "6.5.10" })), Verdict::fail("6.5.10"));
    }

    /// spec 004 FR20: a case has the rows of each profile, and one that is not there yet has to come out otherwise.
    #[test]
    fn cases_have_the_rows_of_each_profile() {
        let text = "# not yet: pdfium\n# Why.\n\njbig2 9 2 00ff\n\nstandard:\n#........\n.........\npdfium:\n.........\n........#\n";
        let own = of_given(&Given::read(text).unwrap()).unwrap();
        assert_eq!((own.width, own.height, own.data.as_str()), (9, 2, "00ff"));
        assert_eq!(own.gives["standard"], (false, "7f80ff80".into()));
        assert_eq!(own.gives["pdfium"], (true, "ff80ff00".into()));
        for (from, to) in [
            ("jbig2", "gif"),
            ("9 2", "9 3"),
            ("9 2", "8 2"),
            ("........#", "........o"),
            ("# not yet: pdfium\n", ""),
            ("pdfium", "webkit"),
        ] {
            let given = Given::read(&text.replace(from, to));
            assert!(given.and_then(|given| of_given(&given)).is_err(), "{to}");
        }
        let judged = |not_yet: bool, rows: &str| {
            let expected = json!({ "rows": "7fff", "notYet": not_yet });
            let case = Case { id: "profiles/a/b".into(), request: json!({}), expected };
            Itu.judge(&case, &json!({ "rows": rows })) == Verdict::pass()
        };
        assert!(judged(false, "7fff") && !judged(false, "ffff"));
        assert!(!judged(true, "7fff") && judged(true, "ffff"));
    }
}
