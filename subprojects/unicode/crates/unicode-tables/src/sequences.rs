//! The files that are no properties of single code points: the mapping of domains, the collation elements, and the sequences of emoji
//! and of variation selectors (spec 061 FR1).

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};

use crate::data::Runs;
use crate::files::{CODE_POINTS, Files, Range, point, points, range};

/// The statuses of `IdnaMappingTable.txt` (UTS #46 §5, table 2b), in the order of `Unicode.IdnaStatus`.
pub const STATUSES: &[&str] = &["valid", "ignored", "mapped", "deviation", "disallowed"];
/// What it says of valid characters that IDNA2008 excludes.
pub const IDNA_2008: &[&str] = &["", "NV8", "XV8"];

/// `IdnaMappingTable.txt`.
pub struct Idna {
    /// For each code point the place of its status, and three more for each place of what is said of IDNA2008.
    pub runs: Runs,
    /// The mappings of those that are mapped, and of the deviations.
    pub mappings: BTreeMap<u32, Vec<u32>>,
}

pub fn idna(files: &Files) -> Result<Idna> {
    let mut numbers: Vec<Option<u32>> = vec![None; CODE_POINTS];
    let mut mappings = BTreeMap::new();
    files.each("IdnaMappingTable.txt", |fields| {
        let (first, last) = range(fields[0])?;
        let status = STATUSES.iter().position(|status| *status == fields[1]);
        let status = status.with_context(|| format!("the status {}", fields[1]))?;
        let has_mapping = ["mapped", "deviation"].contains(&fields[1]);
        let excluded = fields.get(3).copied().unwrap_or_default();
        let excluded = IDNA_2008.iter().position(|known| *known == excluded);
        let excluded = excluded.with_context(|| format!("{} of IDNA2008", fields[3]))?;
        ensure!(excluded == 0 || fields[1] == "valid", "IDNA2008 excludes what is not valid");
        let to = fields.get(2).copied().unwrap_or_default();
        ensure!(has_mapping || to.is_empty(), "a mapping of what is {}", fields[1]);
        for c in first..=last {
            let number = &mut numbers[c as usize];
            ensure!(number.is_none(), "U+{c:04X} has two statuses");
            *number = Some(u32::try_from(status + STATUSES.len() * excluded)?);
            if has_mapping {
                mappings.insert(c, points(to)?);
            }
        }
        Ok(())
    })?;
    let mut runs: Runs = Vec::new();
    for (c, number) in (0..).zip(&numbers) {
        let number = number.with_context(|| format!("U+{c:04X} is not in IdnaMappingTable.txt"))?;
        if runs.last().is_none_or(|(_, last)| *last != number) {
            runs.push((c, number));
        }
    }
    Ok(Idna { runs, mappings })
}

/// A collation element: its weights, one for each level, and whether it is a variable one (UTS #10 §3.1, §12.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Element {
    pub is_variable: bool,
    pub weights: [u32; 3],
}

impl Element {
    /// All of it in one number: a bit, 16 bits, 9 and 5, the first one lowest.
    pub fn number(self) -> Result<u32> {
        let [primary, secondary, tertiary] = self.weights;
        ensure!(primary < 1 << 16 && secondary < 1 << 9 && tertiary < 1 << 5, "{self:?} has larger weights");
        Ok(u32::from(self.is_variable) | primary << 1 | secondary << 17 | tertiary << 26)
    }
}

/// `allkeys.txt`, the default table of collation elements (DUCET).
pub struct Keys {
    /// By the characters: one, or several for a contraction.
    pub elements: BTreeMap<Vec<u32>, Vec<Element>>,
    /// `@implicitweights`: the ranges of scripts whose characters have weights by a base (UTS #10 §10.1.3).
    pub implicit: Vec<(Range, u32)>,
}

pub fn keys(files: &Files) -> Result<Keys> {
    let mut implicit = Vec::new();
    for line in files.text("allkeys.txt")?.lines().filter(|line| line.starts_with('@')) {
        let line = line.split('#').next().unwrap_or_default().trim();
        if let Some(rest) = line.strip_prefix("@implicitweights ") {
            let (own, base) = rest.split_once(';').context("no base")?;
            implicit.push((range(own.trim())?, u32::from_str_radix(base.trim(), 16)?));
        } else {
            ensure!(line.starts_with("@version "), "`{line}` in allkeys.txt");
        }
    }
    let mut elements = BTreeMap::new();
    files.each("allkeys.txt", |fields| {
        ensure!(fields.len() == 2, "{} fields and not 2", fields.len());
        let own = elements_of(fields[1])?;
        ensure!(elements.insert(points(fields[0])?, own).is_none(), "{} has two entries", fields[0]);
        Ok(())
    })?;
    Ok(Keys { elements, implicit })
}

/// `[.1C47.0020.0002][*0209.0020.0002]`: collation elements as the file writes them, a variable one with a star.
pub fn elements_of(text: &str) -> Result<Vec<Element>> {
    let mut found = Vec::new();
    for own in text.split_inclusive(']') {
        let own = own.strip_prefix('[').and_then(|own| own.strip_suffix(']')).context("no brackets")?;
        let is_variable = own.starts_with('*');
        let weights: Vec<u32> =
            own[1..].split('.').map(|weight| u32::from_str_radix(weight, 16)).collect::<Result<_, _>>()?;
        ensure!(own.starts_with(['.', '*']) && weights.len() == 3, "`{own}` is no collation element");
        found.push(Element { is_variable, weights: [weights[0], weights[1], weights[2]] });
    }
    ensure!(!found.is_empty(), "no collation element");
    Ok(found)
}

/// The properties of strings (UTS #51 §1.4 and the files of its data), in the order of `Unicode.EmojiSequence`.
pub const EMOJI: &[&str] = &[
    "Basic_Emoji",
    "Emoji_Keycap_Sequence",
    "RGI_Emoji_Modifier_Sequence",
    "RGI_Emoji_Flag_Sequence",
    "RGI_Emoji_Tag_Sequence",
    "RGI_Emoji_ZWJ_Sequence",
];

/// Of which of them a string is, by the place in the list: no string is in two of the files' lists.
pub fn emoji(files: &Files) -> Result<BTreeMap<Vec<u32>, u32>> {
    let mut found = BTreeMap::new();
    for file in ["emoji-sequences.txt", "emoji-zwj-sequences.txt"] {
        files.each(file, |fields| {
            ensure!(fields.len() == 3, "{} fields and not 3", fields.len());
            let place = EMOJI.iter().position(|known| *known == fields[1]);
            let place = u32::try_from(place.with_context(|| format!("the property {}", fields[1]))?)?;
            let (first, last) = if fields[0].contains(' ') { (0, 0) } else { range(fields[0])? };
            let strings: Vec<Vec<u32>> = match last {
                0 => vec![points(fields[0])?],
                _ => (first..=last).map(|c| vec![c]).collect(),
            };
            for string in strings {
                ensure!(found.insert(string, place).is_none(), "{} is in two lists", fields[0]);
            }
            Ok(())
        })?;
    }
    Ok(found)
}

/// Where a glyph of a standardized variant is for (`StandardizedVariants.txt`), a bit for each.
const SHAPES: &[&str] = &["isolate", "initial", "medial", "final"];

/// The characters with a variation selector that have a meaning. For each a number: 1 for an emoji's text presentation, 2 for its
/// emoji presentation, and 4 for others, with 8 and so on for the shapes that these are for, if they are for some only.
pub fn variants(files: &Files) -> Result<BTreeMap<Vec<u32>, u32>> {
    let mut found = BTreeMap::new();
    let mut add = |fields: &[&str], number: u32| -> Result<()> {
        let sequence = points(fields[0])?;
        ensure!(sequence.len() == 2, "{} is no variation sequence", fields[0]);
        ensure!(found.insert(sequence, number).is_none(), "{} is there twice", fields[0]);
        Ok(())
    };
    files.each("emoji-variation-sequences.txt", |fields| match fields.get(1) {
        Some(&"text style") => add(fields, 1),
        Some(&"emoji style") => add(fields, 2),
        style => bail!("the style {style:?}"),
    })?;
    files.each("StandardizedVariants.txt", |fields| {
        ensure!(fields.len() == 3, "{} fields and not 3", fields.len());
        let mut number = 4;
        for shape in fields[2].split_whitespace() {
            let place = SHAPES.iter().position(|known| *known == shape);
            number |= 8 << place.with_context(|| format!("the shape {shape}"))?;
        }
        add(fields, number)
    })?;
    Ok(found)
}

/// A line of `NormalizationCorrections.txt`: a code point, its mapping before and after, and the version that corrected it.
pub type Correction = (u32, Vec<u32>, Vec<u32>, String);

pub fn corrections(files: &Files) -> Result<Vec<Correction>> {
    let mut found = Vec::new();
    files.each("NormalizationCorrections.txt", |fields| {
        ensure!(fields.len() == 4, "{} fields and not 4", fields.len());
        found.push((point(fields[0])?, points(fields[1])?, points(fields[2])?, fields[3].to_string()));
        Ok(())
    })?;
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 061 FR1, FR5: elements as the collation table writes them.
    #[test]
    fn elements_have_three_weights() {
        let own = |is_variable, weights| Element { is_variable, weights };
        let read = elements_of("[.1C47.0020.0002][*0209.0127.001F]").unwrap();
        assert_eq!(read, [own(false, [0x1C47, 0x20, 2]), own(true, [0x209, 0x127, 0x1F])]);
        assert_eq!(read[1].number().unwrap(), 1 | 0x209 << 1 | 0x127 << 17 | 0x1F << 26);
        for wrong in ["", "[.1C47.0020]", ".1C47.0020.0002", "[+1C47.0020.0002]", "[.1C47.0020.0002.0001]"] {
            assert!(elements_of(wrong).is_err(), "{wrong}");
        }
        assert!(own(false, [0, 0x200, 0]).number().is_err());
    }
}
