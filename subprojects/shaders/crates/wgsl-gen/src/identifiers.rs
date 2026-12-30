//! The characters of identifiers: the properties XID_Start and XID_Continue of the version of Unicode that WGSL names.

use anyhow::{Context as _, Result, ensure};

/// Ranges of code points, both ends included, in order and with something between them.
pub type Ranges = Vec<(u32, u32)>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Letters {
    pub start: Ranges,
    pub continues: Ranges,
}

impl Letters {
    /// From `DerivedCoreProperties.txt`.
    pub fn read(text: &str) -> Result<Letters> {
        Ok(Letters { start: property(text, "XID_Start")?, continues: property(text, "XID_Continue")? })
    }
}

/// The code points with a property. The file says at the end of each property how many there are.
fn property(text: &str, name: &str) -> Result<Ranges> {
    let mut out = Ranges::new();
    let mut is_inside = false;
    for line in text.lines() {
        let (data, comment) = line.split_once('#').unwrap_or((line, ""));
        if let Some((points, own)) = data.split_once(';') {
            is_inside = own.trim() == name;
            if !is_inside {
                continue;
            }
            let (low, high) = points.trim().split_once("..").unwrap_or((points.trim(), points.trim()));
            let point = |digits: &str| {
                u32::from_str_radix(digits, 16).with_context(|| format!("`{digits}` in {name}"))
            };
            let (low, high) = (point(low)?, point(high)?);
            ensure!(low <= high && out.last().is_none_or(|last| last.1 < low), "{name} is not in order");
            match out.last_mut() {
                Some(last) if last.1 + 1 == low => last.1 = high,
                _ => out.push((low, high)),
            }
        } else if let Some(total) = comment.trim().strip_prefix("Total code points:").filter(|_| is_inside) {
            let count: u32 = out.iter().map(|(low, high)| high - low + 1).sum();
            ensure!(
                total.trim() == count.to_string(),
                "{name} has {count} code points, and the file says{total}"
            );
            is_inside = false;
        }
    }
    ensure!(!out.is_empty(), "no code point has {name}");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    const FILE: &str = "# A comment\n0041..0042 ; Alphabetic # L&\n# Total code points: 2\n\n0041..0042 ; XID_Start # x\n0043 ; XID_Start\n\
        0061 ; XID_Start\n\n# Total code points: 4\n\n0030 ; XID_Continue\n\n# Total code points: 1\n";

    /// spec 067 FR1: the characters of identifiers are those that Unicode's file lists.
    #[test]
    fn a_property_has_its_ranges() {
        let letters = Letters::read(FILE).unwrap();
        assert_eq!(
            letters,
            Letters { start: vec![(0x41, 0x43), (0x61, 0x61)], continues: vec![(0x30, 0x30)] }
        );
    }

    /// spec 067 FR1: a file with a line less than it says is refused.
    #[test]
    fn a_wrong_file_is_refused() {
        for (from, to) in [
            ("0043 ;", "0044 ;"),
            ("0061 ; XID_Start\n", ""),
            ("0061", "0040"),
            ("0030", "3x"),
            ("XID_Continue", "X"),
        ] {
            assert!(Letters::read(&FILE.replace(from, to)).is_err() == (from != "0043 ;"), "{from}");
        }
    }
}
