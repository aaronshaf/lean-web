//! The response files of NIST's Cryptographic Algorithm Validation System: lines `name = value` in groups with empty lines
//! between them, under sections in brackets that say what holds for the groups after them.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result};

/// A group of lines, with the sections it is under.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Group {
    /// What stands in the brackets above it, such as `L = 32` or `ENCRYPT`.
    pub sections: Vec<String>,
    /// The values by name. A line that is only a name, such as `FAIL`, has an empty value.
    pub values: BTreeMap<String, String>,
}

impl Group {
    pub fn get(&self, name: &str) -> Result<&str> {
        let value = self.values.get(name).map(String::as_str);
        value.with_context(|| format!("a group has no `{name}`: {:?}", self.values))
    }

    pub fn has(&self, name: &str) -> bool {
        self.values.contains_key(name)
    }

    pub fn number(&self, name: &str) -> Result<usize> {
        let value = self.get(name)?;
        value.parse().with_context(|| format!("`{name}` is no number: {value}"))
    }

    /// The value that a section gives a name.
    pub fn section(&self, name: &str) -> Result<&str> {
        let values = self.sections.iter().filter_map(|section| section.split_once('='));
        let value = values.filter(|(n, _)| n.trim() == name).map(|(_, value)| value.trim()).next_back();
        value.with_context(|| format!("no section `{name}` in {:?}", self.sections))
    }

    pub fn is_under(&self, section: &str) -> bool {
        self.sections.iter().any(|s| s == section)
    }
}

/// The groups of a file, and its comments, without `#`: some say what holds for the groups, such as the length of a salt.
pub fn read(path: &Path) -> Result<(Vec<Group>, Vec<String>)> {
    let text = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let text = String::from_utf8_lossy(&text);
    let comments = text.lines().filter_map(|line| line.trim().strip_prefix('#'));
    Ok((parse(&text), comments.map(|comment| comment.trim().to_string()).collect()))
}

fn parse(text: &str) -> Vec<Group> {
    let mut groups = Vec::new();
    let mut current = Group::default();
    // Whether the last line that said something was a section: then one more section belongs to it.
    let mut in_sections = false;
    for line in text.lines().map(str::trim) {
        if line.starts_with('#') {
            continue;
        }
        let ends = line.is_empty() || line.starts_with('[');
        if ends && !current.values.is_empty() {
            groups.push(current.clone());
            current.values.clear();
        }
        if let Some(section) = line.strip_prefix('[') {
            if !in_sections {
                current.sections.clear();
            }
            current.sections.push(section.trim_end_matches(']').trim().to_string());
            in_sections = true;
        } else if !line.is_empty() {
            let (name, value) = line.split_once('=').unwrap_or((line, ""));
            // A name that the group already has begins the next one: a file may lack the empty line between two groups, and
            // the first must not be lost.
            if current.values.contains_key(name.trim()) {
                groups.push(current.clone());
                current.values.clear();
            }
            current.values.insert(name.trim().to_string(), value.trim().to_string());
            in_sections = false;
        }
    }
    if !current.values.is_empty() {
        groups.push(current);
    }
    groups
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 063 FR6: a group ends at an empty line or a section; sections that follow each other hold together, and the ones
    /// after a group replace those before it.
    #[test]
    fn groups_have_their_sections() {
        let text = "# CAVS\n[Keylen = 128]\n[IVlen = 96]\n\nCount = 0\nKey = 00\nFAIL\n\nCount = 1\n[Keylen = 256]\nCount = 2\n";
        let groups = parse(text);
        let read: Vec<_> =
            groups.iter().map(|g| (g.section("Keylen").unwrap(), g.get("Count").unwrap())).collect();
        assert_eq!(read, [("128", "0"), ("128", "1"), ("256", "2")]);
        assert!(groups[0].has("FAIL") && !groups[1].has("FAIL"));
        assert_eq!(groups[1].section("IVlen").unwrap(), "96");
        assert!(groups[2].section("IVlen").is_err());
    }

    /// spec 063 FR6: two groups without an empty line between them are two all the same.
    #[test]
    fn no_group_is_overwritten() {
        let groups = parse("[mod = 1024]\nMsg = 00\nS = 01\nMsg = 02\nS = 03\n");
        let read: Vec<_> = groups.iter().map(|g| (g.get("Msg").unwrap(), g.get("S").unwrap())).collect();
        assert_eq!(read, [("00", "01"), ("02", "03")]);
        assert!(groups.iter().all(|g| g.section("mod").unwrap() == "1024"));
    }
}
