//! The files of the Unicode Character Database, as UAX #44 §4.2 says that they are read.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};

/// How many code points there are.
pub const CODE_POINTS: usize = 0x11_0000;

/// The first code point of a range, and the last one.
pub type Range = (u32, u32);

/// The range of all code points.
pub const ALL: Range = (0, 0x10_FFFF);

/// The files of a version, by their names.
pub struct Files {
    pub version: String,
    texts: BTreeMap<String, String>,
}

impl Files {
    pub fn read(version: &str, directory: &Path) -> Result<Files> {
        let mut texts = BTreeMap::new();
        let entries = std::fs::read_dir(directory).with_context(|| {
            format!("no {}: `cargo xtask fetch unicode` brings the database", directory.display())
        })?;
        for entry in entries {
            let entry = entry?;
            let name = entry.file_name().to_string_lossy().into_owned();
            let text = std::fs::read_to_string(entry.path()).with_context(|| format!("reading {name}"))?;
            texts.insert(name, text);
        }
        Ok(Files { version: version.to_string(), texts })
    }

    /// The text of a file, which has to say that it is of this version. Only `UnicodeData.txt` does not say one.
    pub fn text(&self, name: &str) -> Result<&str> {
        let text = self.texts.get(name).with_context(|| format!("no {name} in version {}", self.version))?;
        let (short, _) = self.version.rsplit_once('.').context("a version has three numbers")?;
        let says = |line: &str| {
            line.contains(&format!("-{}.txt", self.version))
                || line.strip_prefix("@version ").is_some_and(|version| version.trim() == self.version)
                || line
                    .strip_prefix("# Version: ")
                    .is_some_and(|version| [short, &self.version].contains(&version.trim()))
        };
        ensure!(
            name == "UnicodeData.txt" || text.lines().take(30).any(says),
            "{name} is not of version {}",
            self.version
        );
        Ok(text)
    }

    /// What `read` makes of the fields of each line of a file. An error says where it is.
    pub fn each(&self, name: &str, read: impl FnMut(&[&str]) -> Result<()>) -> Result<()> {
        each(self.text(name)?, read).with_context(|| format!("{name} of {}", self.version))
    }

    /// The default values that the lines of a file with "@missing" give, each for a range: "Each successive @missing line
    /// specifies an overriding range value for all previous @missing definitions" (§4.2.10).
    pub fn missing(&self, name: &str) -> Result<Vec<(Range, Vec<String>)>> {
        let lines = self.text(name)?.lines().filter_map(|line| line.strip_prefix("# @missing:"));
        lines
            .map(|line| {
                let mut fields = line.split(';').map(str::trim);
                let points = range(fields.next().context("no range")?)?;
                Ok((points, fields.map(str::to_string).collect()))
            })
            .collect::<Result<_>>()
            .with_context(|| format!("@missing in {name} of {}", self.version))
    }

    /// A version whose files are these.
    #[cfg(test)]
    pub fn of(version: &str, texts: &[(&str, &str)]) -> Files {
        let own = |(name, text): &(&str, &str)| {
            let stem = name.trim_end_matches(".txt");
            (name.to_string(), format!("# {stem}-{version}.txt\n{text}"))
        };
        Files { version: version.to_string(), texts: texts.iter().map(own).collect() }
    }
}

/// What `read` makes of the fields of each line that has data: "all characters from the number sign to the end of the line are
/// considered part of the comment", and semicolons are between the fields (§4.2.4, §4.2.2).
pub fn each(text: &str, mut read: impl FnMut(&[&str]) -> Result<()>) -> Result<()> {
    for (number, line) in text.lines().enumerate() {
        let data = line.split('#').next().unwrap_or_default().trim();
        if !data.is_empty() && !data.starts_with('@') {
            let fields: Vec<&str> = data.split(';').map(str::trim).collect();
            read(&fields).with_context(|| format!("line {}: {line}", number + 1))?;
        }
    }
    Ok(())
}

/// One code point, in hexadecimal digits.
pub fn point(text: &str) -> Result<u32> {
    let is_one = (4..=6).contains(&text.len()) && text.bytes().all(|byte| byte.is_ascii_hexdigit());
    ensure!(is_one, "`{text}` is no code point");
    let point = u32::from_str_radix(text, 16)?;
    ensure!(point <= ALL.1, "`{text}` is beyond the code points");
    Ok(point)
}

/// Some code points with spaces between them, or none.
pub fn points(text: &str) -> Result<Vec<u32>> {
    text.split_whitespace().map(point).collect()
}

/// `0041..005A`, or one code point.
pub fn range(text: &str) -> Result<Range> {
    let (first, last) = text.split_once("..").unwrap_or((text, text));
    let range = (point(first)?, point(last)?);
    ensure!(range.0 <= range.1, "`{text}` ends before it begins");
    Ok(range)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 061 FR1: what a line of the database says, and what is none.
    #[test]
    fn lines_have_fields_and_comments() {
        let mut seen = Vec::new();
        each("# a\n\n0041..005A ; Lu # A..Z\n@Part1\n00AA;Lo;\n", |fields| {
            seen.push((range(fields[0])?, fields[1..].join("|")));
            Ok(())
        })
        .unwrap();
        assert_eq!(seen, [((0x41, 0x5A), "Lu".to_string()), ((0xAA, 0xAA), "Lo|".to_string())]);
        assert_eq!(points("0041 10FFFF").unwrap(), [0x41, 0x10_FFFF]);
        for wrong in ["41", "110000", "005A..0041", "0041.0042", "+041"] {
            assert!(range(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 061 FR1, spec 003 FR12: a file of another version is refused, and one that is not there.
    #[test]
    fn a_file_is_of_its_version() {
        let mut files = Files::of("2.1.0", &[("Blocks.txt", "# @missing: 0000..10FFFF; No_Block\n")]);
        assert_eq!(files.missing("Blocks.txt").unwrap(), [(ALL, vec!["No_Block".to_string()])]);
        assert!(files.text("Scripts.txt").is_err());
        files.version = "2.1.1".to_string();
        assert!(files.text("Blocks.txt").is_err());
    }
}
