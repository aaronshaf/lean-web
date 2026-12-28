//! Reading the files of the Unicode Character Database (UAX #44) and of UTS #51.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};

/// An interval of code points, both ends included.
pub type Range = (u32, u32);

/// The last code point.
pub const LAST: u32 = 0x10_FFFF;

/// The files of one version of the database.
pub struct Files {
    directory: PathBuf,
    pub version: String,
}

impl Files {
    pub fn new(directory: &Path, version: &str) -> Files {
        Files { directory: directory.to_path_buf(), version: version.to_string() }
    }

    /// The text of a file. A file that names its version has to name the version set's.
    pub fn text(&self, name: &str) -> Result<String> {
        let path = self.directory.join(name);
        let text = std::fs::read_to_string(&path).with_context(|| path.display().to_string())?;
        // `UnicodeData.txt` has no comments, so no version either.
        if name != "UnicodeData.txt" {
            let found = version_of(&text).with_context(|| name.to_string())?;
            let same = found == self.version || self.version.strip_suffix(".0") == Some(&found);
            ensure!(same, "{name} is of Unicode {found}, and the version set names {}", self.version);
        }
        Ok(text)
    }

    /// The intervals of each value in a file of properties.
    pub fn properties(&self, name: &str) -> Result<BTreeMap<String, Vec<Range>>> {
        read_properties(&self.text(name)?).with_context(|| name.to_string())
    }
}

/// The version a file names: in its first line, `# DerivedCoreProperties-18.0.0.txt`, or in a line of its
/// own, `# Version: 18.0`.
pub fn version_of(text: &str) -> Result<String> {
    let first = text.lines().next().context("an empty file")?;
    let named = first.rsplit_once('-').and_then(|(_, rest)| rest.strip_suffix(".txt"));
    if let Some(version) = named.filter(|version| version.starts_with(|c: char| c.is_ascii_digit())) {
        return Ok(version.to_string());
    }
    let header = text.lines().take_while(|line| line.starts_with('#'));
    let version = header.filter_map(|line| line.strip_prefix("# Version: ")).next();
    Ok(version.with_context(|| format!("no version in `{first}`"))?.trim().to_string())
}

/// A code point in hexadecimal.
fn point(hex: &str) -> Result<u32> {
    let point = u32::from_str_radix(hex.trim(), 16).with_context(|| format!("not a code point: `{hex}`"))?;
    ensure!(point <= LAST, "beyond the last code point: `{hex}`");
    Ok(point)
}

/// Code points in hexadecimal with spaces between them.
fn points(text: &str) -> Result<Vec<u32>> {
    text.split_whitespace().map(point).collect()
}

/// `41..5A` or `41`.
fn range(text: &str) -> Result<Range> {
    let (low, high) = text.split_once("..").unwrap_or((text, text));
    let range = (point(low)?, point(high)?);
    ensure!(range.0 <= range.1, "an interval that ends before it starts: `{text}`");
    Ok(range)
}

/// The fields of each line that has some, without its comment.
fn lines(text: &str) -> impl Iterator<Item = (usize, Vec<&str>)> {
    text.lines().enumerate().filter_map(|(number, line)| {
        let line = line.split('#').next().unwrap_or("").trim();
        (!line.is_empty()).then(|| (number + 1, line.split(';').map(str::trim).collect()))
    })
}

/// `read` for each line, with the line in the error.
fn each_line(text: &str, mut read: impl FnMut(&[&str]) -> Result<()>) -> Result<()> {
    for (number, fields) in lines(text) {
        read(&fields).with_context(|| format!("line {number}: {}", fields.join(";")))?;
    }
    Ok(())
}

/// The intervals of each property value of a file whose lines are `<range> ; <value> # comment`.
pub fn read_properties(text: &str) -> Result<BTreeMap<String, Vec<Range>>> {
    let mut properties: BTreeMap<String, Vec<Range>> = BTreeMap::new();
    each_line(text, |fields| {
        ensure!(fields.len() > 1, "no `;`");
        // Some properties have a second field, a value of their own: `InCB; Linker`.
        properties.entry(fields[1..].join("=")).or_default().push(range(fields[0])?);
        Ok(())
    })?;
    Ok(properties.into_iter().map(|(value, ranges)| (value, joined(ranges))).collect())
}

/// The same set of code points in as few intervals as possible, in order.
pub fn joined(mut ranges: Vec<Range>) -> Vec<Range> {
    ranges.sort_unstable();
    let mut out: Vec<Range> = Vec::with_capacity(ranges.len());
    for (low, high) in ranges {
        match out.last_mut() {
            Some(last) if low <= last.1.saturating_add(1) => last.1 = last.1.max(high),
            _ => out.push((low, high)),
        }
    }
    out
}

/// The code points that are in none of the intervals, which are in order.
pub fn complement(ranges: &[Range]) -> Vec<Range> {
    let mut out = Vec::new();
    let mut next = 0;
    for &(low, high) in ranges {
        if next < low {
            out.push((next, low - 1));
        }
        next = high + 1;
    }
    if next <= LAST {
        out.push((next, LAST));
    }
    out
}

/// The intervals of `ranges` without the code points of `others`, both in order.
pub fn without(ranges: &[Range], others: &[Range]) -> Vec<Range> {
    let mut hidden = complement(ranges);
    hidden.extend(others);
    complement(&joined(hidden))
}

/// What `UnicodeData.txt` says about a character that this project asks about.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Character {
    pub combining_class: u32,
    /// Whether the mapping is a compatibility mapping, and what it maps to.
    pub decomposition: Option<(bool, Vec<u32>)>,
    pub upper: Option<u32>,
    pub lower: Option<u32>,
}

/// The characters of `UnicodeData.txt` with a class, a decomposition or a case mapping. Those of a range
/// (`<Hangul Syllable, First>`) have none of them.
pub fn read_characters(text: &str) -> Result<BTreeMap<u32, Character>> {
    let mut characters = BTreeMap::new();
    each_line(text, |fields| {
        ensure!(fields.len() == 15, "{} fields and not 15", fields.len());
        let mapping = |field: &str| (!field.is_empty()).then(|| point(field)).transpose();
        let decomposition = match fields[5].strip_prefix('<') {
            _ if fields[5].is_empty() => None,
            None => Some((false, points(fields[5])?)),
            Some(rest) => {
                let (_, mapping) = rest.split_once('>').context("no `>`")?;
                Some((true, points(mapping)?))
            }
        };
        let combining_class = fields[3].parse().context("no combining class")?;
        let (upper, lower) = (mapping(fields[12])?, mapping(fields[13])?);
        let character = Character { combining_class, decomposition, upper, lower };
        if character != Character::default() {
            ensure!(!fields[1].ends_with("First>"), "a range of characters with a mapping");
            characters.insert(point(fields[0])?, character);
        }
        Ok(())
    })?;
    Ok(characters)
}

/// The full lowercase mapping and the full uppercase mapping of a code point.
pub type Casing = (Vec<u32>, Vec<u32>);

/// The full lowercase and uppercase mappings of `SpecialCasing.txt`, those that no condition restricts.
/// Conditions are for a language, but for one: `Final_Sigma`, which the semantics knows. A new one is an
/// error, since the semantics would have to know it.
pub fn read_special_casing(text: &str) -> Result<BTreeMap<u32, Casing>> {
    let mut mappings = BTreeMap::new();
    let mut contexts = BTreeSet::new();
    each_line(text, |fields| {
        // `<code>; <lower>; <title>; <upper>; (<condition_list>;)?`
        ensure!(fields.len() >= 5, "too few fields");
        let conditions = if fields.len() > 5 { fields[4] } else { "" };
        if conditions.is_empty() {
            mappings.insert(point(fields[0])?, (points(fields[1])?, points(fields[3])?));
        } else if !conditions.split_whitespace().any(|c| c.len() == 2 && c.chars().all(char::is_lowercase)) {
            contexts.insert((fields[0].to_string(), conditions.to_string()));
        }
        Ok(())
    })?;
    let known = BTreeSet::from([("03A3".to_string(), "Final_Sigma".to_string())]);
    ensure!(contexts == known, "conditions that are not of a language: {contexts:?}");
    Ok(mappings)
}

/// scf(C): the mappings of `CaseFolding.txt` with the status C (common) or S (simple).
pub fn read_simple_folding(text: &str) -> Result<BTreeMap<u32, u32>> {
    let mut mappings = BTreeMap::new();
    each_line(text, |fields| {
        ensure!(fields.len() >= 3, "too few fields");
        match fields[1] {
            "C" | "S" => {
                ensure!(mappings.insert(point(fields[0])?, point(fields[2])?).is_none(), "two mappings");
            }
            "F" | "T" => {}
            status => bail!("the status `{status}`"),
        }
        Ok(())
    })?;
    Ok(mappings)
}

/// A value of a property in `PropertyValueAliases.txt`.
#[derive(Debug, PartialEq, Eq)]
pub struct Value {
    /// The long name, which is the canonical one.
    pub name: String,
    /// The short name, then the others.
    pub aliases: Vec<String>,
    /// The short names of the values it is the union of, if it is one: `gc ; L ; Letter # Ll | Lm | …`.
    pub parts: Vec<String>,
}

/// The values of the property with the short name `property`.
pub fn read_values(text: &str, property: &str) -> Result<Vec<Value>> {
    let mut values = Vec::new();
    for line in text.lines() {
        let (fields, comment) = line.split_once('#').unwrap_or((line, ""));
        let fields: Vec<&str> = fields.split(';').map(str::trim).collect();
        if fields[0] != property {
            continue;
        }
        ensure!(fields.len() > 2, "too few fields: {line}");
        let aliases = fields[1..2].iter().chain(&fields[3..]).map(|s| (*s).to_string()).collect();
        let parts = if comment.contains('|') {
            comment.split('|').map(|s| s.trim().to_string()).collect()
        } else {
            vec![]
        };
        values.push(Value { name: fields[2].to_string(), aliases, parts });
    }
    ensure!(!values.is_empty(), "no value of {property}");
    Ok(values)
}

/// The scripts that `ScriptExtensions.txt` lists, by their short names, with the code points of each.
pub fn read_script_extensions(text: &str) -> Result<BTreeMap<String, Vec<Range>>> {
    let mut scripts: BTreeMap<String, Vec<Range>> = BTreeMap::new();
    each_line(text, |fields| {
        ensure!(fields.len() == 2, "{} fields and not 2", fields.len());
        for script in fields[1].split_whitespace() {
            scripts.entry(script.to_string()).or_default().push(range(fields[0])?);
        }
        Ok(())
    })?;
    Ok(scripts.into_iter().map(|(script, ranges)| (script, joined(ranges))).collect())
}

/// The code points and the sequences of each property of strings in the files of UTS #51.
pub fn read_sequences(text: &str, properties: &mut BTreeMap<String, Strings>) -> Result<()> {
    each_line(text, |fields| {
        ensure!(fields.len() >= 2, "too few fields");
        let strings = properties.entry(fields[1].to_string()).or_default();
        let sequence = fields[0].split_whitespace().count() > 1;
        if sequence {
            strings.sequences.insert(points(fields[0])?);
        } else {
            strings.points.push(range(fields[0])?);
        }
        Ok(())
    })
}

/// A property of strings: the single code points with it, and the longer sequences.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Strings {
    pub points: Vec<Range>,
    pub sequences: BTreeSet<Vec<u32>>,
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 012 FR6: intervals and single code points, comments, and values with a field of their own.
    #[test]
    fn reads_the_lines_of_a_property_file() {
        let text = "# X-18.0.0.txt\n\n0041..005A    ; ID_Start # L&  [26] A..Z\n00AA ; ID_Start # Lo\n\
                    005B ; ID_Start\n094D ; InCB; Linker # Mn\n";
        let properties = read_properties(text).unwrap();
        assert_eq!(properties["ID_Start"], [(0x41, 0x5B), (0xAA, 0xAA)]);
        assert_eq!(properties["InCB=Linker"], [(0x94D, 0x94D)]);
        assert!(read_properties("41 ID_Start").is_err());
        assert!(read_properties("5A..41 ; ID_Start").is_err());
        assert!(read_properties("110000 ; ID_Start").is_err());
    }

    /// spec 012 FR6: the version in a file is the one its first line names, or the line for it.
    #[test]
    fn reads_the_version_of_a_file() {
        assert_eq!(version_of("# DerivedCoreProperties-18.0.0.txt\n").unwrap(), "18.0.0");
        assert_eq!(version_of("# emoji-sequences.txt\n#\n# Version: 18.0\n").unwrap(), "18.0");
        assert!(version_of("no version here\n").is_err());
        assert!(version_of("# emoji.txt\n0041\n# Version: 18.0\n").is_err());
    }

    /// spec 012 FR6: the complement of a set of code points, and a set without another one.
    #[test]
    fn computes_with_intervals() {
        assert_eq!(complement(&[]), [(0, LAST)]);
        assert_eq!(complement(&[(0, 4), (6, 6), (9, LAST)]), [(5, 5), (7, 8)]);
        assert_eq!(without(&[(1, 9), (20, 30)], &[(3, 4), (9, 22)]), [(1, 2), (5, 8), (23, 30)]);
        assert_eq!(without(&[(1, 9)], &[(0, 10)]), []);
    }

    /// spec 012 FR6: the fields of `UnicodeData.txt` that count, and characters that have none of them.
    #[test]
    fn reads_characters() {
        let text = "0041;LATIN CAPITAL LETTER A;Lu;0;L;;;;;N;;;;0061;\n\
                    00C5;A WITH RING;Lu;0;L;0041 030A;;;;N;;;;00E5;\n\
                    00BC;ONE QUARTER;No;0;ON;<fraction> 0031 2044 0034;;;1/4;N;;;;;\n\
                    030A;RING ABOVE;Mn;230;NSM;;;;;N;;;;;\n\
                    AC00;<Hangul Syllable, First>;Lo;0;L;;;;;N;;;;;\n";
        let characters = read_characters(text).unwrap();
        assert_eq!(characters.keys().copied().collect::<Vec<_>>(), [0x41, 0xBC, 0xC5, 0x30A]);
        assert_eq!(characters[&0x41].lower, Some(0x61));
        assert_eq!(characters[&0xC5].decomposition, Some((false, vec![0x41, 0x30A])));
        assert_eq!(characters[&0xBC].decomposition, Some((true, vec![0x31, 0x2044, 0x34])));
        assert_eq!(characters[&0x30A].combining_class, 230);
        assert!(read_characters("0041;A;Lu").is_err());
    }

    /// spec 012 FR6: mappings for a language are left out, and a condition of another kind that the
    /// semantics does not know is refused.
    #[test]
    fn reads_special_casing() {
        let text = "00DF; 00DF; 0053 0073; 0053 0053; # SHARP S\n03A3; 03C2; 03A3; 03A3; Final_Sigma; # SIGMA\n\
                    0049; 0131; 0049; 0049; tr Not_Before_Dot; # I\n";
        assert_eq!(
            read_special_casing(text).unwrap(),
            BTreeMap::from([(0xDF, (vec![0xDF], vec![0x53, 0x53]))])
        );
        let error = read_special_casing(&format!("{text}0069; 0069; 0069; 0049; At_End; # I\n")).unwrap_err();
        assert!(error.to_string().contains("At_End"), "{error}");
        assert!(read_special_casing("00DF; 00DF; 0053 0073; 0053 0053; #").is_err());
    }

    /// spec 012 FR6: a simple folding is one of the status C or S.
    #[test]
    fn reads_simple_folding() {
        let text = "0041; C; 0061; # A\n00DF; F; 0073 0073; # SHARP S\n1E9E; S; 00DF; # SHARP S\n0049; T; 0131; # I\n";
        assert_eq!(read_simple_folding(text).unwrap(), BTreeMap::from([(0x41, 0x61), (0x1E9E, 0xDF)]));
        assert!(read_simple_folding("0041; X; 0061; # A\n").is_err());
    }

    /// spec 012 FR6: the canonical name of a value, its aliases, and the values it is the union of.
    #[test]
    fn reads_values() {
        let text = "gc ; Cc ; Control ; cntrl\ngc ; LC ; Cased_Letter # Ll | Lt | Lu\nsc ; Latn ; Latin\n";
        let values = read_values(text, "gc").unwrap();
        assert_eq!(
            (&values[0].name[..], &values[0].aliases[..]),
            ("Control", &["Cc".into(), "cntrl".into()][..])
        );
        assert_eq!(values[1].parts, ["Ll", "Lt", "Lu"]);
        assert!(read_values(text, "scx").is_err());
    }

    /// spec 012 FR6: a line of `ScriptExtensions.txt` counts for each script in it.
    #[test]
    fn reads_script_extensions() {
        let scripts = read_script_extensions("00B7 ; Avst Latn #Po DOT\n02C9..02CB ; Latn # Lm\n").unwrap();
        assert_eq!(scripts["Latn"], [(0xB7, 0xB7), (0x2C9, 0x2CB)]);
        assert_eq!(scripts["Avst"], [(0xB7, 0xB7)]);
    }

    /// spec 012 FR6: a property of strings has code points and longer sequences.
    #[test]
    fn reads_sequences() {
        let mut properties = BTreeMap::new();
        read_sequences(
            "231A..231B ; Basic_Emoji ; watch\n00A9 FE0F ; Basic_Emoji ; copyright\n",
            &mut properties,
        )
        .unwrap();
        let basic = &properties["Basic_Emoji"];
        assert_eq!(basic.points, [(0x231A, 0x231B)]);
        assert_eq!(basic.sequences, BTreeSet::from([vec![0xA9, 0xFE0F]]));
    }
}
