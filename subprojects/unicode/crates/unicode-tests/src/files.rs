//! The files of a version, read for the suites. `unicode-tables`, which makes Lean's tables of the same files, has a reader of its
//! own: what one of them reads wrongly, the other one finds.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};

/// Some code points.
pub type Points = Vec<u32>;

/// The files of one version.
pub struct Files<'a> {
    pub directory: &'a Path,
}

pub fn number(digits: &str) -> Result<u32> {
    u32::from_str_radix(digits.trim(), 16).with_context(|| format!("`{digits}` is no code point"))
}

/// `0041 030A`.
pub fn points(text: &str) -> Result<Points> {
    text.split_whitespace().map(number).collect()
}

/// `0041..005A`, or one of them.
pub fn range(text: &str) -> Result<(u32, u32)> {
    let (first, last) = text.split_once("..").unwrap_or((text, text));
    Ok((number(first)?, number(last)?))
}

impl Files<'_> {
    pub fn text(&self, name: &str) -> Result<String> {
        let path = self.directory.join(name);
        std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
    }

    /// The fields of every line that has some, without its comment. An empty last one is what follows the last semicolon.
    pub fn lines(&self, name: &str) -> Result<Vec<Vec<String>>> {
        let text = self.text(name)?;
        let data = text.lines().map(|line| line.split('#').next().unwrap_or_default().trim());
        let found: Vec<Vec<String>> = data
            .filter(|line| !line.is_empty() && !line.starts_with('@'))
            .map(|line| line.split(';').map(|field| field.trim().to_string()).collect())
            .collect();
        ensure!(!found.is_empty(), "{name} says nothing");
        Ok(found)
    }

    /// Strings of code points with what a file says of each: `make` gives that from the fields. A line can be for a range.
    pub fn strings(
        &self,
        name: &str,
        make: impl Fn(&[String]) -> String,
    ) -> Result<BTreeMap<Points, String>> {
        let mut found = BTreeMap::new();
        for fields in self.lines(name)? {
            let strings: Vec<Points> = match fields[0].contains("..") {
                true => {
                    let (first, last) = range(&fields[0])?;
                    (first..=last).map(|c| vec![c]).collect()
                }
                false => vec![points(&fields[0])?],
            };
            for string in strings {
                ensure!(found.insert(string, make(&fields)).is_none(), "{name} has {} twice", fields[0]);
            }
        }
        Ok(found)
    }

    /// Each property of `PropertyAliases.txt` with its names.
    pub fn properties(&self) -> Result<Vec<Vec<String>>> {
        self.lines("PropertyAliases.txt")
    }

    /// The names of the values of each property, by its short name (`PropertyValueAliases.txt`).
    pub fn values(&self) -> Result<BTreeMap<String, Vec<Vec<String>>>> {
        let mut found: BTreeMap<String, Vec<Vec<String>>> = BTreeMap::new();
        for mut fields in self.lines("PropertyValueAliases.txt")? {
            let property = fields.remove(0);
            found.entry(property).or_default().push(fields);
        }
        Ok(found)
    }
}
