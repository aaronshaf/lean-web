//! The container in which video codecs' test data comes: a header of 32 bytes, and before each piece of a stream its size and its time, with 12 bytes.
//! No text describes it but the programs that write it, and no browser reads it, so it is no part of the library.

use anyhow::{Context as _, Result, ensure};

const HEADER: usize = 32;
const BEFORE_EACH: usize = 12;

/// The pieces of a file, each what a decoder is given at once.
pub fn pieces(data: &[u8]) -> Result<Vec<&[u8]>> {
    ensure!(data.starts_with(b"DKIF") && data.len() >= HEADER, "no IVF");
    let all = pieces_of_anything(data);
    let used: usize = all.iter().map(|piece| piece.len() + BEFORE_EACH).sum();
    ensure!(used + HEADER == data.len(), "an IVF file that ends in the middle of a piece");
    Ok(all)
}

/// The same for a file that somebody has damaged: up to where a size does not fit.
pub fn pieces_of_anything(data: &[u8]) -> Vec<&[u8]> {
    let mut all = Vec::new();
    let mut rest = data.get(HEADER..).unwrap_or_default();
    while let Some((size, after)) = rest.split_first_chunk::<4>() {
        let size = u32::from_le_bytes(*size) as usize;
        let Some(own) = after.get(BEFORE_EACH - 4..).and_then(|own| own.get(..size)) else { break };
        all.push(own);
        rest = &after[BEFORE_EACH - 4 + size..];
    }
    all
}

/// Which codec a file has, by the four letters behind the sizes of the header: `AV01`.
pub fn codec(data: &[u8]) -> Result<&str> {
    let own = data.get(8..12).context("no IVF")?;
    std::str::from_utf8(own).context("the name of a codec")
}

/// Bytes as a runner takes them.
pub fn hexadecimal(data: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut all = String::with_capacity(2 * data.len());
    for byte in data {
        let _ = write!(all, "{byte:02x}");
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 068 FR19: a file is cut into its pieces, and one that is cut off is refused where it has to be whole.
    #[test]
    fn files_are_cut_into_pieces() {
        let mut data = b"DKIF\0\0\x20\0AV01".to_vec();
        data.resize(HEADER, 0);
        for own in [&b"abc"[..], b"", b"de"] {
            data.extend((own.len() as u32).to_le_bytes());
            data.extend([0; 8]);
            data.extend(own);
        }
        assert_eq!(pieces(&data).unwrap(), [&b"abc"[..], b"", b"de"]);
        assert_eq!(codec(&data).unwrap(), "AV01");
        let cut = &data[..data.len() - 1];
        assert!(pieces(cut).is_err());
        assert_eq!(pieces_of_anything(cut), [&b"abc"[..], b""]);
        assert!(pieces_of_anything(b"DK").is_empty());
    }
}
