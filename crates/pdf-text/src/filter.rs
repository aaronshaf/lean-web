//! How the bytes of a stream are packed (ISO 32000-1, 7.4). The filters of pictures are not here: a picture is no text.

use std::io::Read as _;

use anyhow::{Context as _, Result, bail, ensure};

use crate::object::{Dictionary, Object, is_space};

/// Whether a filter is one of pictures (table 6).
pub fn is_of_pictures(name: &str) -> bool {
    ["CCITTFaxDecode", "CCF", "JBIG2Decode", "DCTDecode", "DCT", "JPXDecode"].contains(&name)
}

/// The bytes that a filter gives for `data`.
pub fn apply(name: &str, parameters: &Dictionary, data: &[u8]) -> Result<Vec<u8>> {
    match name {
        "FlateDecode" | "Fl" => {
            let mut out = Vec::new();
            // Data that ends early, or without its checksum, can lack text. No pinned file has such.
            flate2::read::ZlibDecoder::new(data).read_to_end(&mut out).context("inflating a stream")?;
            predicted(out, parameters)
        }
        "LZWDecode" | "LZW" => {
            let is_early = parameters.get("EarlyChange").and_then(Object::integer) != Some(0);
            predicted(lzw(data, is_early)?, parameters)
        }
        "ASCIIHexDecode" | "AHx" => hexadecimal(data),
        "ASCII85Decode" | "A85" => ascii85(data),
        "RunLengthDecode" | "RL" => run_lengths(data),
        _ => bail!("the filter {name} is not read"),
    }
}

/// Undo the predictor that made the data easier to pack (7.4.4.4).
fn predicted(data: Vec<u8>, parameters: &Dictionary) -> Result<Vec<u8>> {
    let entry = |key: &str, default: usize| {
        parameters.get(key).and_then(Object::integer).and_then(|n| usize::try_from(n).ok()).unwrap_or(default)
    };
    let predictor = entry("Predictor", 1);
    if predictor < 2 {
        return Ok(data);
    }
    let (colors, bits, columns) = (entry("Colors", 1), entry("BitsPerComponent", 8), entry("Columns", 1));
    let pixel = (colors * bits).div_ceil(8).max(1);
    let row = (colors * bits * columns).div_ceil(8);
    ensure!(predictor >= 10, "the predictor {predictor} is not read");
    ensure!(row > 0, "rows without a column");
    let mut out: Vec<u8> = Vec::with_capacity(data.len());
    let mut above = vec![0_u8; row];
    // Each row says its own filter, whatever number is in the parameters.
    for line in data.chunks(row + 1) {
        let mut now = vec![0_u8; row];
        for (i, value) in line[1..].iter().enumerate() {
            let left = if i < pixel { 0 } else { now[i - pixel] };
            let up = above[i];
            let corner = if i < pixel { 0 } else { above[i - pixel] };
            let guess = match line[0] {
                0 => 0,
                1 => left,
                2 => up,
                3 => ((u16::from(left) + u16::from(up)) / 2) as u8,
                4 => paeth(left, up, corner),
                other => bail!("a row with the filter {other}"),
            };
            now[i] = value.wrapping_add(guess);
        }
        out.extend(&now[..line.len() - 1]);
        above = now;
    }
    Ok(out)
}

fn paeth(left: u8, up: u8, corner: u8) -> u8 {
    let guess = i16::from(left) + i16::from(up) - i16::from(corner);
    let far = |value: u8| (guess - i16::from(value)).abs();
    if far(left) <= far(up) && far(left) <= far(corner) {
        left
    } else if far(up) <= far(corner) {
        up
    } else {
        corner
    }
}

fn lzw(data: &[u8], is_early: bool) -> Result<Vec<u8>> {
    const CLEAR: usize = 256;
    const END: usize = 257;
    let mut out = Vec::new();
    // What each code from 258 on stands for: where it is in `out`, and how long.
    let mut table: Vec<(usize, usize)> = Vec::new();
    let mut last: Option<(usize, usize)> = None;
    let (mut held, mut bits) = (0_u32, 0);
    for b in data {
        held = held << 8 | u32::from(*b);
        bits += 8;
        // The table here is one text behind that of the writer, which is what `EarlyChange` is about.
        let next = 258 + table.len() + usize::from(is_early);
        let width = match next {
            0..=511 => 9,
            512..=1023 => 10,
            1024..=2047 => 11,
            _ => 12,
        };
        if bits < width {
            continue;
        }
        bits -= width;
        let code = (held >> bits) as usize & ((1 << width) - 1);
        held &= (1 << bits) - 1;
        if code == CLEAR {
            table.clear();
            last = None;
            continue;
        }
        if code == END {
            return Ok(out);
        }
        let start = out.len();
        let (from, length) = match code {
            0..=255 => {
                out.push(code as u8);
                (start, 1)
            }
            _ => {
                let known = table.get(code - 258).copied();
                // The code that is made with this very one: the last text and its first letter.
                let (from, length) = match (known, last) {
                    (Some(place), _) => place,
                    (None, Some((from, length))) if code - 258 == table.len() => (from, length + 1),
                    _ => bail!("a code of LZW that is not known: {code}"),
                };
                for i in from..from + length {
                    out.push(out[i]);
                }
                (start, length)
            }
        };
        if let Some((from, length)) = last
            && table.len() < 4096 - 258
        {
            table.push((from, length + 1));
        }
        last = Some((from, length));
    }
    Ok(out)
}

fn hexadecimal(data: &[u8]) -> Result<Vec<u8>> {
    let digits = data.iter().take_while(|b| **b != b'>').filter(|b| !is_space(**b));
    let digits: Vec<u8> = digits
        .map(|b| char::from(*b).to_digit(16).map(|d| d as u8).context("no hexadecimal digit"))
        .collect::<Result<_>>()?;
    Ok(digits.chunks(2).map(|two| two[0] << 4 | two.get(1).copied().unwrap_or(0)).collect())
}

fn ascii85(data: &[u8]) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    let mut group: Vec<u32> = Vec::with_capacity(5);
    let value =
        |group: &[u32]| group.iter().fold(0_u32, |all, digit| all.wrapping_mul(85).wrapping_add(*digit));
    for b in data.iter().take_while(|b| **b != b'~').filter(|b| !is_space(**b)) {
        match b {
            b'z' if group.is_empty() => out.extend([0; 4]),
            b'!'..=b'u' => {
                group.push(u32::from(b - b'!'));
                if group.len() == 5 {
                    out.extend(value(&group).to_be_bytes());
                    group.clear();
                }
            }
            other => bail!("the byte {other} is no digit of base 85"),
        }
    }
    if !group.is_empty() {
        let count = group.len() - 1;
        group.resize(5, 84);
        out.extend(&value(&group).to_be_bytes()[..count]);
    }
    Ok(out)
}

fn run_lengths(data: &[u8]) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    let mut at = 0;
    while let Some(length) = data.get(at).copied().filter(|length| *length != 128) {
        let length = usize::from(length);
        if length < 128 {
            out.extend(data.get(at + 1..at + 2 + length).context("a run that is cut short")?);
            at += 2 + length;
        } else {
            let b = data.get(at + 1).context("a run that is cut short")?;
            out.extend(std::iter::repeat_n(*b, 257 - length));
            at += 2;
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parameters(entries: &[(&str, i64)]) -> Dictionary {
        entries.iter().map(|(key, value)| (key.to_string(), Object::Integer(*value))).collect()
    }

    /// spec 004 FR25: the filters give what was packed.
    #[test]
    fn filters_unpack() {
        let none = Dictionary::new();
        // `n`, `a`, `na`, `nan`, `an`, `ana` and `!`: the codes 110, 97, 258, 260, 259, 262 and 33. The third code from the start is of a
        // text that is there already, and 260 and 262 are made with the very code that has them.
        let packed = [0x80, 0x1B, 0x8C, 0x30, 0x28, 0x24, 0x0E, 0x0C, 0x21, 0x80, 0x80];
        assert_eq!(apply("LZWDecode", &none, &packed).unwrap(), b"nananananana!");
        assert_eq!(apply("ASCIIHexDecode", &none, b"48 65 6C 6c 7>").unwrap(), b"Hellp");
        assert_eq!(apply("ASCII85Decode", &none, b"87cURD]i,\"Ebo80~>").unwrap(), b"Hello World!");
        assert_eq!(apply("ASCII85Decode", &none, b"z87cUR~>").unwrap(), b"\0\0\0\0Hell");
        assert_eq!(
            apply("RunLengthDecode", &none, &[2, 1, 2, 3, 254, 9, 128, 7]).unwrap(),
            [1, 2, 3, 9, 9, 9]
        );
        assert!(apply("DCTDecode", &none, b"").is_err());
        // Packed by zlib, and the same that ends early: what is left could be without words.
        let packed = [0x78, 0x9c, 0xf3, 0x48, 0xcd, 0xc9, 0xc9, 0x07, 0x00, 0x05, 0x8c, 0x01, 0xf5];
        assert_eq!(apply("FlateDecode", &none, &packed).unwrap(), b"Hello");
        assert!(apply("FlateDecode", &none, &packed[..7]).is_err());
    }

    /// spec 004 FR25: each row of a predicted table is read by its own filter.
    #[test]
    fn predictors_are_undone() {
        let columns = parameters(&[("Predictor", 12), ("Columns", 3)]);
        let rows = [[0, 10, 20, 30], [1, 1, 1, 1], [2, 1, 1, 1], [3, 1, 1, 1], [4, 1, 1, 1]];
        let unpacked = predicted(rows.concat(), &columns).unwrap();
        let expected = [[10, 20, 30], [1, 2, 3], [2, 3, 4], [2, 3, 4], [3, 4, 5]];
        assert_eq!(unpacked, expected.concat());
        assert!(predicted(vec![9, 0, 0, 0], &columns).is_err());
        assert_eq!(predicted(vec![1, 2], &parameters(&[("Predictor", 1)])).unwrap(), [1, 2]);
    }
}
