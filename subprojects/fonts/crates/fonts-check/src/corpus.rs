//! The font files of the pinned inputs: the test fonts of HarfBuzz, and fonts that people use.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result};
use sha2::{Digest as _, Sha256};

/// Where fonts are: an input, and the directories of it that have them.
const PLACES: &[(&str, &[&str])] =
    &[("font-corpus", &[""]), ("harfbuzz", &["test/api/fonts", "test/shape/data", "test/subset/data/fonts"])];

#[derive(Clone, Debug)]
pub struct FontFile {
    /// `<input>/<path>`, without spaces.
    pub id: String,
    pub path: PathBuf,
    /// For each font of the file the tags of its tables, each once, in the order of the file.
    pub fonts: Vec<Vec<String>>,
}

/// Every font file there is, each once: a second file with the same bytes is left out.
pub fn fonts<'a>(directory: impl Fn(&str) -> Result<&'a Path>) -> Result<Vec<FontFile>> {
    let mut fonts = Vec::new();
    let mut seen = BTreeSet::new();
    for (input, directories) in PLACES {
        let root = directory(input)?;
        let mut files = Vec::new();
        for directory in *directories {
            walk(&root.join(directory), &mut files)?;
        }
        files.sort();
        for path in files {
            let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            if !is_font(&bytes) || !seen.insert(Sha256::digest(&bytes)) {
                continue;
            }
            let inside = path.strip_prefix(root)?.to_string_lossy();
            let inside: String = inside.chars().map(|c| if c.is_whitespace() { '_' } else { c }).collect();
            fonts.push(FontFile { id: format!("{input}/{inside}"), fonts: tables(&bytes), path });
        }
    }
    Ok(fonts)
}

fn walk(directory: &Path, files: &mut Vec<PathBuf>) -> Result<()> {
    let entries = std::fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?;
    for entry in entries {
        let path = entry?.path();
        if path.is_dir() { walk(&path, files)? } else { files.push(path) }
    }
    Ok(())
}

/// Whether a file begins as a font or a font collection does.
fn is_font(bytes: &[u8]) -> bool {
    matches!(bytes.get(..4), Some([0, 1, 0, 0] | b"OTTO" | b"true" | b"ttcf"))
}

/// The tags of the tables of each font of a file.
fn tables(bytes: &[u8]) -> Vec<Vec<String>> {
    let number = |at: usize, size: usize| -> Option<usize> {
        Some(bytes.get(at..at + size)?.iter().fold(0, |n, byte| n * 0x100 + usize::from(*byte)))
    };
    let directories = match bytes.starts_with(b"ttcf") {
        true => (0..number(8, 4).unwrap_or(0)).map_while(|k| number(12 + 4 * k, 4)).collect(),
        false => vec![0],
    };
    let of_font = |start: usize| {
        let mut tags: Vec<String> = Vec::new();
        for k in 0..number(start + 4, 2).unwrap_or(0) {
            let Some(tag) = bytes.get(start + 12 + 16 * k..start + 16 + 16 * k) else { break };
            let tag: String = tag.iter().map(|byte| char::from(*byte)).collect();
            if !tags.contains(&tag) {
                tags.push(tag);
            }
        }
        tags
    };
    directories.into_iter().map(of_font).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR1, FR9: a file of the corpus says which tables its fonts have, also when it ends in its directory.
    #[test]
    fn a_file_names_its_tables() {
        let directory = |tags: &[&[u8]]| {
            let mut bytes = vec![0, 1, 0, 0, 0, tags.len().to_be_bytes()[7], 0, 0, 0, 0, 0, 0];
            for tag in tags {
                bytes.extend(*tag);
                bytes.extend([0; 12]);
            }
            bytes
        };
        let font = directory(&[b"cvt ", b"head", b"cvt "]);
        assert_eq!(tables(&font), [["cvt ", "head"]]);
        assert_eq!(tables(&font[..30]), [["cvt "]]);
        let mut collection = b"ttcf\0\x01\0\0\0\0\0\x02\0\0\0\x14\0\0\0\x50".to_vec();
        collection.extend([&font[..], &directory(&[b"OS/2"])].concat());
        assert_eq!(tables(&collection), [vec!["cvt ", "head"], vec!["OS/2"]]);
        assert!(is_font(&font) && is_font(&collection) && !is_font(b"wOFF") && !is_font(b"ab"));
    }
}
