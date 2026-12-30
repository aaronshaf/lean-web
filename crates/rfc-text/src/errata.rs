//! The errata of RFCs, from the RFC Editor's list of all of them, and from the pages of those that are younger than its copy here.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use flate2::read::GzDecoder;
use serde::Deserialize;

use crate::sections::Number;

/// The input with the list.
pub const INPUT: &str = "rfc-errata";

/// The input with the pages, `rfc8878-9223.html`. The RFC Editor changes a page in its place, so the repository has these, as it has the list.
pub const LATER: &str = "rfc-errata-later";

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
    #[serde(default)]
    orig_text: Option<String>,
    #[serde(default)]
    correct_text: Option<String>,
}

/// What the RFC Editor makes of an erratum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Verified,
    Held,
    Reported,
    Rejected,
}

impl Status {
    fn named(name: &str) -> Result<Status> {
        Ok(match name {
            "Verified" => Status::Verified,
            "Held for Document Update" => Status::Held,
            "Reported" => Status::Reported,
            "Rejected" => Status::Rejected,
            _ => bail!("no status `{name}`"),
        })
    }
}

/// An erratum with its words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Published {
    /// `rfc8032`
    pub text: String,
    pub status: Status,
    /// What the text says, and what it should say.
    pub written: String,
    pub becomes: String,
}

/// The title of a section with its number in the text, and with that which it has by an erratum: RFC 2046 has two sections 9, and the first one
/// is 8 (erratum 509).
pub type Renumbered = (String, String);

/// The numbers of sections that verified errata correct, by the names of the texts.
pub fn numbers(directory: &Path, texts: &[&str]) -> Result<BTreeMap<String, Vec<Renumbered>>> {
    let mut found: BTreeMap<String, Vec<Renumbered>> = BTreeMap::new();
    for own in published(directory, None, texts)?.into_values() {
        if let Some(titles) = renumbered(&own) {
            found.entry(own.text).or_default().push(titles);
        }
    }
    Ok(found)
}

fn renumbered(own: &Published) -> Option<Renumbered> {
    let [written, becomes] = [own.written.trim(), own.becomes.trim()];
    // `9.` and `Security Considerations`
    let parts = |title: &str| -> Option<(Number, String)> {
        let (number, words) = title.split_once(char::is_whitespace).filter(|_| !title.contains('\n'))?;
        let digits = number.strip_suffix('.')?;
        Some((Number::parse(digits)?, words.trim().to_string()))
    };
    let ((before, title), (after, same)) = (parts(written)?, parts(becomes)?);
    let is_one = own.status == Status::Verified && before != after && title == same;
    is_one.then(|| (written.to_string(), becomes.to_string()))
}

/// A text with these numbers, each at its title, which stands at the margin once.
pub fn with_numbers(text: String, numbers: &[Renumbered]) -> Result<String> {
    let mut lines: Vec<&str> = text.split('\n').collect();
    if numbers.is_empty() {
        return Ok(text);
    }
    for (written, becomes) in numbers {
        let is_it = |line: &&str| line.trim_end() == written;
        ensure!(
            lines.iter().filter(|line| is_it(line)).count() == 1,
            "`{written}` is no title of one section"
        );
        lines.iter_mut().filter(|line| is_it(line)).for_each(|line| *line = becomes);
    }
    Ok(lines.join("\n"))
}

/// The errata of some texts with their words, by their numbers: those of the list, and those that have a page, where the pages are here.
pub fn published(list: &Path, pages: Option<&Path>, texts: &[&str]) -> Result<BTreeMap<u32, Published>> {
    let mut found = BTreeMap::new();
    for entry in entries(list)? {
        let text = name_of(&entry.text);
        if !texts.contains(&text.as_str()) {
            continue;
        }
        let number = entry.errata_id.parse().with_context(|| format!("erratum {}", entry.errata_id))?;
        let status = Status::named(&entry.errata_status_code).with_context(|| format!("erratum {number}"))?;
        let [written, becomes] = [entry.orig_text, entry.correct_text].map(Option::unwrap_or_default);
        found.insert(number, Published { text, status, written, becomes });
    }
    let Some(pages) = pages else { return Ok(found) };
    for entry in std::fs::read_dir(pages).with_context(|| format!("reading {}", pages.display()))? {
        let path = entry?.path();
        let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
        let (text, number) = name.split_once('-').with_context(|| format!("`{name}` names no erratum"))?;
        if texts.contains(&text) {
            let page =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            let own = of_page(text, &page).with_context(|| path.display().to_string())?;
            found.insert(number.parse().with_context(|| format!("erratum {number}"))?, own);
        }
    }
    Ok(found)
}

/// An erratum by its page: the status, and the two texts, which are between `says:`, `It should say:` and `Notes:`.
fn of_page(text: &str, page: &str) -> Result<Published> {
    let after = |start: &str| page.split_once(start).map(|(_, rest)| rest);
    let status = after("Status:").and_then(|rest| rest.split_once("<dd")).context("no status")?.1;
    let status = status.split_once("</dd>").context("no status")?.0;
    // What is outside of the marks of elements.
    let status: String =
        status.split('<').filter_map(|part| part.split_once('>')).map(|(_, text)| text).collect();
    let words = |before: &str| -> Result<String> {
        let inside = after(before).and_then(|rest| rest.split_once("<pre")).context("no text")?.1;
        let inside = inside.split_once("<code>").and_then(|(_, rest)| rest.split_once("</code></pre>"));
        let inside = inside.with_context(|| format!("nothing after `{before}`"))?.0;
        ensure!(!inside.contains('<'), "`{before}` has other elements");
        let signs =
            [("&lt;", "<"), ("&gt;", ">"), ("&quot;", "\""), ("&#x27;", "'"), ("&#39;", "'"), ("&amp;", "&")];
        Ok(signs.iter().fold(inside.to_string(), |text, (name, sign)| text.replace(name, sign)))
    };
    Ok(Published {
        text: text.to_string(),
        status: Status::named(&status.split_whitespace().collect::<Vec<_>>().join(" "))?,
        written: words(" says:")?,
        becomes: words("It should say:")?,
    })
}

/// The technical errata that the RFC Editor verified, or holds for the next version of the text. A rejected one is wrong, a
/// reported one nobody has looked at yet, and an editorial one changes nothing that a text says.
pub fn read(directory: &Path) -> Result<Vec<Erratum>> {
    of_list(entries(directory)?)
}

fn entries(directory: &Path) -> Result<Vec<Entry>> {
    let path = directory.join(FILE);
    let file = std::fs::File::open(&path).with_context(|| format!("opening {}", path.display()))?;
    let entries: Vec<Entry> = serde_json::from_reader(GzDecoder::new(file))
        .with_context(|| format!("reading {}", path.display()))?;
    ensure!(entries.len() > 1000, "{} has only {} errata", path.display(), entries.len());
    Ok(entries)
}

/// `rfc793` of `RFC0793`.
fn name_of(text: &str) -> String {
    format!("rfc{}", text.trim_start_matches("RFC").trim_start_matches('0'))
}

fn of_list(entries: Vec<Entry>) -> Result<Vec<Erratum>> {
    let counts = |entry: &Entry| {
        entry.errata_type_code == "Technical"
            && matches!(entry.errata_status_code.as_str(), "Verified" | "Held for Document Update")
    };
    let mut found = Vec::new();
    for entry in entries.into_iter().filter(counts) {
        let id = entry.errata_id.parse().with_context(|| format!("erratum {}", entry.errata_id))?;
        let section = entry.section.as_deref().and_then(section);
        found.push(Erratum { id, text: name_of(&entry.text), section });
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

    /// spec 003 FR8: a page has the words of its erratum with their signs, and one without them is refused.
    #[test]
    fn pages_have_the_words() {
        let page = "<dt>Status:</dt>\n <dd\n class=\"a\">\n <span class=\"c\">Held for  Document Update</span> </dd><p> Section 3 says:\n</p><pre class=\"b\"><code>a &lt; b\n  \
                    &amp;amp;</code></pre><p>It should say:</p><pre><code>&quot;c&quot;</code></pre><p>Notes:</p><pre><code>d</code></pre>";
        let own = of_page("rfc1", page).unwrap();
        assert_eq!(
            (own.status, own.written.as_str(), own.becomes.as_str()),
            (Status::Held, "a < b\n  &amp;", "\"c\"")
        );
        for (from, to) in [
            ("Held for", "Kept for"),
            ("It should say:", "It should be:"),
            ("&quot;c", "<b>c"),
            ("Status:", "State:"),
        ] {
            assert!(of_page("rfc1", &page.replace(from, to)).is_err(), "{to}");
        }
    }

    /// spec 003 FR7, spec 004 FR25: a section has the number that a verified erratum gives it, and only one with the same title gets one.
    #[test]
    fn numbers_of_sections_are_corrected() {
        let own = [("9.  Two".to_string(), "8.  Two".to_string())];
        let text = "\n7.  One\n\n   Words of 9.  Two\n\n9.  Two\n\n9.  Three\n".to_string();
        let numbered = with_numbers(text.clone(), &own).unwrap();
        assert_eq!(numbered, text.replace("\n9.  Two", "\n8.  Two"));
        assert_eq!(with_numbers(text.clone(), &[]).unwrap(), text);
        assert!(with_numbers(numbered, &own).is_err());
        assert!(with_numbers(format!("{text}9.  Two\n"), &own).is_err());
        let title = |status, written: &str, becomes: &str| {
            renumbered(&Published {
                text: "rfc1".into(),
                status,
                written: written.into(),
                becomes: becomes.into(),
            })
        };
        assert_eq!(
            title(Status::Verified, " 9.  Two\r\n", "8. Two"),
            Some(("9.  Two".into(), "8. Two".into()))
        );
        for (status, written, becomes) in [
            (Status::Held, "9.  Two", "8.  Two"),
            (Status::Verified, "9.  Two", "8.  Three"),
            (Status::Verified, "9.  Two", "9.  Two"),
            (Status::Verified, "9.  Two\n\n   Words", "8.  Two\n\n   Words"),
            (Status::Verified, "MD2 to Historic Status", "MD4 to Historic Status"),
        ] {
            assert_eq!(title(status, written, becomes), None, "{written}");
        }
    }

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
