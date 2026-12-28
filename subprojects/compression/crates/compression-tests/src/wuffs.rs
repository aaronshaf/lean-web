//! The streams of google/wuffs' tests (spec 062 FR15): those of files next to what they come from, and the images of its
//! small GIFs, whose values a text next to them has.

use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use conformance::Case;
use serde_json::{Value, json};

use crate::case::{Format, Hex, crc32};
use crate::vectors::{case, output, read};

/// The streams of `test/data/`.
pub fn cases(data: &Path) -> Result<Vec<Case>> {
    let mut cases = streams(data, "")?;
    cases.extend(streams(&data.join("artificial-deflate"), "artificial-deflate/")?);
    let gifs = data.join("artificial-gif");
    for name in names(&gifs)?.iter().filter(|name| name.ends_with(".gif")) {
        let about = read(&gifs.join(format!("{name}.make-artificial.txt")))?;
        cases
            .extend(images_of(name, &std::fs::read(gifs.join(name))?, &about).with_context(|| name.clone())?);
    }
    ensure!(cases.len() > 30, "only {} streams in {}", cases.len(), data.display());
    Ok(cases)
}

fn names(directory: &Path) -> Result<Vec<String>> {
    let mut names = Vec::new();
    for entry in std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))? {
        names.push(entry?.file_name().into_string().ok().context("a name that is no text")?);
    }
    names.sort();
    Ok(names)
}

/// The files with a stream by their names: `<text>.<format>`, or `<text>.decompressed` has the text.
fn streams(directory: &Path, prefix: &str) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for name in names(directory)? {
        let Some((text, extension)) = name.rsplit_once('.') else { continue };
        let format = match extension {
            "deflate" => Some(Format::Deflate),
            "zlib" => Some(Format::Zlib),
            "gz" => Some(Format::Gzip),
            "giflzw" => None,
            _ => continue,
        };
        let mut stream = std::fs::read(directory.join(&name))?;
        let known = directory.join(format!("{name}.decompressed"));
        // `romeo.txt.fixed-huff.deflate` is another stream for the text of `romeo.txt.deflate`.
        let known = if known.exists() { known } else { directory.join(text.trim_end_matches(".fixed-huff")) };
        let expected = std::fs::read(&known).with_context(|| format!("reading {}", known.display()))?;
        let about = directory.join(format!("{name}.make-artificial.txt"));
        let about = if about.exists() { read(&about)? } else { String::new() };
        let id = format!("wuffs/{prefix}{name}");
        cases.push(match format {
            Some(format) => case(id, format, stream, ending(&about, &expected)),
            // The minimum code size comes before the codes.
            None => image(id, stream.remove(0), &stream, output(&expected)),
        });
    }
    Ok(cases)
}

/// How a stream ends, by the text about it: "we should return an error, as it is indeed invalid input". What comes out before
/// is there for such a stream too.
fn ending(about: &str, expected: &[u8]) -> Value {
    let words = about.replace(['#', '\n'], " ");
    let mut expected = output(expected);
    if words.split_whitespace().collect::<Vec<_>>().join(" ").contains("we should return an error") {
        expected["ended"] = json!("error");
    }
    expected
}

/// An image's codes. The other formats have a reference decoder; for GIF's LZW it is Wuffs' own.
fn image(id: String, size: u8, codes: &[u8], expected: Value) -> Case {
    let codes = Hex(codes.to_vec());
    Case { id, request: json!({ "format": "lzw", "size": size, "data": codes, "rules": "wuffs" }), expected }
}

/// The images of a GIF. A line such as `lzw 2 0x00 0x01` of the text next to it has the minimum code size and the values
/// of one, in their order. Where the codes themselves are written out it is for one that is not in the table, after as
/// many values as the image has: "The frame area is 4 pixels and we supply 4 but then an invalid LZW code."
fn images_of(name: &str, gif: &[u8], about: &str) -> Result<Vec<Case>> {
    let images = images(gif)?;
    let mut lines = about.lines().filter_map(|line| line.strip_prefix("lzw "));
    let mut cases = Vec::new();
    for (i, Image { area, size, codes }) in images.iter().enumerate() {
        let id = format!("wuffs/artificial-gif/{name}/{}", i + 1);
        let expected = match lines.next() {
            Some(line) => {
                let mut words = line.split_whitespace();
                let given: u8 = words.next().context("a line without a size")?.parse()?;
                ensure!(given == *size, "a size of {size}, not {given}");
                let values = words.map(|word| u8::from_str_radix(word.trim_start_matches("0x"), 16));
                output(&values.collect::<Result<Vec<_>, _>>()?)
            }
            None => {
                ensure!(about.contains("but then an invalid LZW code"), "nothing about the image {}", i + 1);
                json!({ "ended": "error.unknownCode", "size": area, "crc32": crc32(&vec![0; *area]) })
            }
        };
        cases.push(image(id, *size, codes, expected));
    }
    ensure!(lines.next().is_none(), "more lines than images");
    Ok(cases)
}

struct Image {
    /// How many pixels it has.
    area: usize,
    /// The LZW minimum code size.
    size: u8,
    /// Its data sub-blocks, one after the other.
    codes: Vec<u8>,
}

/// The images of a GIF, by the blocks of GIF89a: §17 to §20, §22 and §23 to §27.
fn images(gif: &[u8]) -> Result<Vec<Image>> {
    let byte = |place: usize| gif.get(place).copied().map(usize::from).context("a GIF that is cut");
    let colors = |flags: usize| if flags & 0x80 == 0 { 0 } else { 3 << ((flags & 7) + 1) };
    let mut place = 13 + colors(byte(10)?);
    let mut images = Vec::new();
    // The sub-blocks from a place on, and the place after the block without bytes that ends them.
    let sub_blocks = |mut place: usize| -> Result<(Vec<u8>, usize)> {
        let mut found = Vec::new();
        while byte(place)? != 0 {
            let end = place + 1 + byte(place)?;
            found.extend_from_slice(gif.get(place + 1..end).context("a GIF that is cut")?);
            place = end;
        }
        Ok((found, place + 1))
    };
    loop {
        match byte(place)? {
            0x3b => return Ok(images),
            0x21 => place = sub_blocks(place + 2)?.1,
            0x2c => {
                let number = |at: usize| -> Result<usize> { Ok(byte(at)? + 256 * byte(at + 1)?) };
                let area = number(place + 5)? * number(place + 7)?;
                place += 10 + colors(byte(place + 9)?);
                let size = gif[place];
                let (codes, after) = sub_blocks(place + 1)?;
                images.push(Image { area, size, codes });
                place = after;
            }
            other => anyhow::bail!("a block that begins with {other}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR15: a stream is invalid when the text about it says so, over the ends of its lines too.
    #[test]
    fn texts_say_which_streams_are_invalid() {
        let about = "# In terms of the Wuffs implementation, we\n# should return an error, as it is indeed invalid input\n";
        assert_eq!(ending(about, b"")["ended"], "error");
        assert_eq!(ending(about, b"")["size"], 0);
        assert_eq!(ending("# A block of 3 bytes.\n", b"abc"), output(b"abc"));
    }

    /// spec 062 FR15: an image is found behind tables and extensions, with its sub-blocks put together.
    #[test]
    fn images_are_read_from_their_blocks() {
        let mut gif = b"GIF89a\x02\0\x01\0\x80\0\0abcdef".to_vec();
        gif.extend(
            b"\x21\xf9\x04\0\0\0\0\0\x2c\0\0\0\0\x02\0\x01\0\x81ABCDEFGHIJKL\x02\x02\x84\xf1\x01\x07\0\x3b",
        );
        let found = images(&gif).unwrap();
        assert_eq!((found.len(), found[0].area, found[0].size), (1, 2, 2));
        assert_eq!(found[0].codes, [0x84, 0xf1, 7]);
        assert!(images(&gif[..gif.len() - 1]).is_err());
        let cases = images_of("a.gif", &gif, "# but then an invalid LZW code.\n").unwrap();
        assert_eq!(cases[0].expected["size"], 2);
        let cases = images_of("a.gif", &gif, "lzw 2 0x00 0x01\n").unwrap();
        assert_eq!(cases[0].expected, output(&[0, 1]));
        assert!(images_of("a.gif", &gif, "lzw 3 0x00\n").is_err() && images_of("a.gif", &gif, "").is_err());
    }
}
