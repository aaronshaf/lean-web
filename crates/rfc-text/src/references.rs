//! The lists of references of an RFC: which text each of its labels stands for.

use std::collections::BTreeSet;

use units::citations::{Labels, text_of_an_entry};

use crate::pages::indentation;
use crate::sections::{Rfc, Section, words};

/// What the labels stand for, and which of the texts are no part of what the RFC says.
#[derive(Clone, Debug, Default)]
pub struct References {
    pub labels: Labels,
    /// The texts that only the list of informative references has: "normative references are essential to implementing or
    /// understanding the content of the RFC and informative references provide additional information" (RFC 7322, 4.8.6).
    /// In a list that is not divided, papers and books are such, and no standard is.
    pub informative: BTreeSet<String>,
}

/// Whether a section is a list of references, by its title: `References`, `10.2.  Informative References`. `LZ77 Backward
/// Reference` is none.
pub fn is_list(section: &Section) -> bool {
    const KINDS: [&str; 5] = ["normative", "informative", "informational", "non", "external"];
    let title = words(&section.title);
    let last = title.split_last();
    last.is_some_and(|(last, before)| {
        matches!(last.as_str(), "references" | "reference")
            && before.iter().all(|word| KINDS.contains(&word.as_str()))
    })
}

impl References {
    pub fn of(rfc: &Rfc) -> References {
        let mut labels = Labels::new();
        let (mut normative, mut informative) = (BTreeSet::new(), BTreeSet::new());
        for section in rfc.sections.iter().filter(|section| is_list(section)) {
            let title = words(&section.title);
            let has = |word: &str| title.iter().any(|other| other == word);
            let is_informative = has("informative") || has("informational") || has("non");
            let is_divided = is_informative || has("normative");
            for (label, entry) in entries(section) {
                let text = text_of_an_entry(&label, &entry);
                let name = text.clone().unwrap_or_else(|| format!("[{label}]"));
                let is_informative = is_informative || !is_divided && text.is_none() && !is_standard(&entry);
                if is_informative { &mut informative } else { &mut normative }.insert(name);
                labels.insert(label, text);
            }
        }
        informative.retain(|text| !normative.contains(text));
        References { labels, informative }
    }
}

/// Whether an entry is a standard that has no name here: `ISO/IEC 10646`, `ANSI X9.62`.
fn is_standard(entry: &str) -> bool {
    const BODIES: [&str; 18] = [
        "3GPP", "ANSI", "BCP", "CCITT", "ECMA", "ETSI", "FIPS", "IEC", "IEEE", "ISO", "ITU", "NIST", "PKCS",
        "STD", "TIA", "W3C", "X3", "X9",
    ];
    entry.split(|c: char| !c.is_alphanumeric()).any(|word| BODIES.contains(&word))
}

/// The entries of a list: `[RFC8446]  Rescorla, E., "The Transport Layer Security …`, each up to the next one.
fn entries(section: &Section) -> Vec<(String, String)> {
    let mut found: Vec<(String, String)> = Vec::new();
    let mut margin = None;
    for line in section.paragraphs.iter().flat_map(|paragraph| &paragraph.lines) {
        let inside = line.trim_start().strip_prefix('[').and_then(|rest| rest.split_once(']'));
        let start = inside.filter(|(label, rest)| {
            let is_label = !label.is_empty() && !label.contains('[') && label.len() < 60;
            let is_apart = rest.is_empty() || rest.starts_with(' ');
            // What a line of an entry can begin with stands further to the right.
            is_label && is_apart && margin.is_none_or(|margin| indentation(line) <= margin + 2)
        });
        match (start, found.last_mut()) {
            (Some((label, rest)), _) => {
                margin.get_or_insert(indentation(line));
                found.push((label.to_string(), rest.trim().to_string()));
            }
            (None, Some((_, entry))) => {
                entry.push(' ');
                entry.push_str(line.trim());
            }
            (None, None) => {}
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: what the labels stand for, and which texts only give more information.
    #[test]
    fn lists_of_references_are_read() {
        let rfc = Rfc::read(
            "1.  Keys\n\n   See [HTTP].\n\n2.  References\n\n2.1.  Normative References\n\n   \
             [HTTP]     Fielding, R., Ed., \"HTTP Semantics\", STD 97, RFC 9110,\n              [Online] June 2022.\n   \
             [RFC8174]  Leiba, B., \"Uppercase in RFC 2119 Key Words\",\n              BCP 14, RFC 8174, May 2017.\n\n   \
             [SHS]      NIST, \"Secure Hash Standard\", FIPS\n              PUB 180-4, August 2015.\n\n   [KNUTH]\n              \
             Knuth, D., \"The Art of Computer Programming\".\n\n2.2.  Informative References\n\n   [SEC1]     Certicom, \"SEC 1: \
             Elliptic Curve Cryptography\".\n\n   [OLD]      \"HTTP\", RFC 9110.\n\n   [DSS]      \"Digital Signature Standard\", \
             DOI 10.6028/NIST.FIPS.186-5.\n",
        );
        let References { labels, informative } = References::of(&rfc);
        let shown: Vec<String> = labels
            .iter()
            .map(|(label, text)| format!("{label}={}", text.as_deref().unwrap_or("?")))
            .collect();
        assert_eq!(
            shown.join(" "),
            "DSS=fips186-5 HTTP=rfc9110 KNUTH=? OLD=rfc9110 RFC8174=rfc8174 SEC1=sec1 SHS=fips180-4"
        );
        assert_eq!(informative.into_iter().collect::<Vec<_>>(), ["fips186-5", "sec1"]);
        let is_of =
            |title: &str| Rfc::read(&format!("1.  {title}\n\n   [A]  B.\n")).sections.iter().any(is_list);
        assert!(
            is_of("References") && is_of("Non-Normative References") && !is_of("Literal with Name Reference")
        );
        let rfc = Rfc::read(
            "1.  Keys\n\n   See [A].\n\n2.  References\n\n   [A]  Doe, J., \"On Keys\".\n   [B]  ISO/IEC 10646.\n   [C]  RFC 822.\n",
        );
        assert_eq!(References::of(&rfc).informative.into_iter().collect::<Vec<_>>(), ["[A]"]);
    }
}
