//! The errata of RFCs, from the RFC Editor's list of all of them.

use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use flate2::read::GzDecoder;
use serde::Deserialize;

use crate::sections::Number;

/// The input with the list.
pub const INPUT: &str = "rfc-errata";

/// The file of that input.
const FILE: &str = "errata.json.gz";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Erratum {
    pub id: u32,
    /// `rfc8032`
    pub text: String,
    /// The section that it corrects, where the list names one that can be read.
    pub section: Option<String>,
}

/// An entry of the list.
#[derive(Deserialize)]
struct Entry {
    errata_id: String,
    #[serde(rename = "doc-id")]
    text: String,
    errata_status_code: String,
    errata_type_code: String,
    section: Option<String>,
}

/// The technical errata that the RFC Editor verified, or holds for the next version of the text. A rejected one is wrong, a
/// reported one nobody has looked at yet, and an editorial one changes nothing that a text says.
pub fn read(directory: &Path) -> Result<Vec<Erratum>> {
    let path = directory.join(FILE);
    let file = std::fs::File::open(&path).with_context(|| format!("opening {}", path.display()))?;
    let entries: Vec<Entry> = serde_json::from_reader(GzDecoder::new(file))
        .with_context(|| format!("reading {}", path.display()))?;
    ensure!(entries.len() > 1000, "{} has only {} errata", path.display(), entries.len());
    of_list(entries)
}

fn of_list(entries: Vec<Entry>) -> Result<Vec<Erratum>> {
    let counts = |entry: &Entry| {
        entry.errata_type_code == "Technical"
            && matches!(entry.errata_status_code.as_str(), "Verified" | "Held for Document Update")
    };
    let mut found = Vec::new();
    for entry in entries.into_iter().filter(counts) {
        let id = entry.errata_id.parse().with_context(|| format!("erratum {}", entry.errata_id))?;
        let digits = entry.text.trim_start_matches("RFC").trim_start_matches('0');
        let section = entry.section.as_deref().and_then(section);
        found.push(Erratum { id, text: format!("rfc{digits}"), section });
    }
    found.sort_by_key(|erratum| erratum.id);
    Ok(found)
}

/// The section of `4.3.1.`, `Appendix A.2 says:` and `Section 5.1.7`.
fn section(field: &str) -> Option<String> {
    let mut words = field.trim().split([' ', ',', ':', '\n', '\r', '(']).filter(|word| !word.is_empty());
    let first = words.next()?;
    let is_named = matches!(first.to_lowercase().as_str(), "section" | "appendix" | "in");
    let mut word = if is_named { words.next()? } else { first };
    if matches!(word.to_lowercase().as_str(), "section" | "appendix" | "the") {
        word = words.next()?;
    }
    Number::parse(word.trim_end_matches('.')).map(|number| number.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: an erratum counts when it is technical, and verified or held; its section is read where it is one.
    #[test]
    fn errata_are_chosen() {
        let list = r#"[
            {"errata_id": "5930", "doc-id": "RFC8032", "errata_status_code": "Verified", "errata_type_code": "Technical",
             "section": "6", "notes": "…"},
            {"errata_id": "6", "doc-id": "RFC0793", "errata_status_code": "Held for Document Update",
             "errata_type_code": "Technical", "section": "Appendix A.2 says:"},
            {"errata_id": "7", "doc-id": "RFC8032", "errata_status_code": "Verified", "errata_type_code": "Editorial",
             "section": "5"},
            {"errata_id": "8", "doc-id": "RFC8032", "errata_status_code": "Rejected", "errata_type_code": "Technical",
             "section": "5"},
            {"errata_id": "9", "doc-id": "RFC8032", "errata_status_code": "Reported", "errata_type_code": "Technical",
             "section": "5"}
        ]"#;
        let found = of_list(serde_json::from_str(list).unwrap()).unwrap();
        let expected =
            |id, text: &str, section: &str| Erratum { id, text: text.into(), section: Some(section.into()) };
        assert_eq!(found, [expected(6, "rfc793", "A.2"), expected(5930, "rfc8032", "6")]);
        for (field, expected) in [
            ("4.3.1.", Some("4.3.1")),
            ("Section 5.1.7", Some("5.1.7")),
            ("In Section 3.1: ", Some("3.1")),
            ("B.2, pg. 9", Some("B.2")),
            ("GLOBAL", None),
            ("In the Appendix, it says:\n", None),
            ("", None),
        ] {
            assert_eq!(section(field).as_deref(), expected, "{field}");
        }
    }
}
