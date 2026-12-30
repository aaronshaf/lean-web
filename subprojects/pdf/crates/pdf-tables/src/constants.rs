//! What stands in the text of a clause and in no table: the bytes that a password is filled up with, the fourteen fonts, and the types of
//! structure elements that only one of the two namespaces has (spec 070 FR3, FR8).

use anyhow::{Context as _, Result, ensure};

use crate::text::{Form, Whole};

/// What a password that is too short is filled up with (7.6.4.3.2).
const PADDING: (&str, usize) = ("7.6.4.3.2", 32);

/// The fourteen fonts that every viewer has (9.6.2.2).
const FONTS: (&str, usize) = ("9.6.2.2", 14);

/// The names behind the colon of a clause, each with a dash before it, in one paragraph or in several.
fn names(whole: &Whole, clause: &str, count: usize) -> Result<Vec<String>> {
    let section = whole.sections.iter().find(|section| section.clause == clause);
    let section = section.with_context(|| format!("there is no clause {clause}"))?;
    let all: Vec<String> = section.paragraphs.iter().map(|paragraph| paragraph.text()).collect();
    let all = all.join(" ");
    let (_, behind) = all.split_once(": - ").with_context(|| format!("clause {clause} has no list"))?;
    let mut found: Vec<String> = Vec::new();
    for item in behind.split(" - ") {
        let name = item.split(' ').next().unwrap_or_default();
        ensure!(name.chars().all(|c| c.is_ascii_alphanumeric() || c == '-'), "`{name}` is no name");
        found.push(name.to_string());
    }
    ensure!(
        found.len() == count,
        "clause {clause} has {} names where {count} have to be: {found:?}",
        found.len()
    );
    Ok(found)
}

/// The two lists of annex M: the types that only the older namespace has, and then those that only the newer one has.
const ONLY_IN_ONE: (&str, [(&str, &str); 2]) = (
    "M",
    [
        ("onlyInOlderNamespace", "The types that only the namespace for PDF 1.7 has"),
        ("onlyInNewerNamespace", "The types that only the namespace for PDF 2.0 has"),
    ],
);

/// The items of a list: names, some with a number that `n` in them has to be greater than.
type Items = Vec<(String, Option<u32>)>;

/// The lists of a clause, each behind a paragraph that is no item: their items as names, some with a number that `n` in them has to be greater
/// than, as in `Hn (where n > 6)`. Nothing else is taken.
fn lists(whole: &Whole, clause: &str) -> Result<Vec<Items>> {
    let section = whole.sections.iter().find(|section| section.clause == clause);
    let section = section.with_context(|| format!("there is no clause {clause}"))?;
    let mut found: Vec<Items> = Vec::new();
    let mut is_inside = false;
    for paragraph in &section.paragraphs {
        let text = paragraph.text();
        if !matches!(paragraph.form, Form::Item) {
            is_inside = false;
            continue;
        }
        let item = text.trim_start_matches(['•', ' ']);
        let (name, rest) = item.split_once(' ').unwrap_or((item, ""));
        let greater = match rest.strip_prefix("(where n > ").and_then(|rest| rest.strip_suffix(')')) {
            Some(number) => Some(number.parse::<u32>()?),
            None => {
                ensure!(rest.is_empty(), "`{item}` in clause {clause} is no name");
                None
            }
        };
        if !is_inside {
            found.push(Vec::new());
        }
        is_inside = true;
        found.last_mut().context("no list")?.push((name.to_string(), greater));
    }
    Ok(found)
}

/// The bytes between `<` and `>` in a clause, two digits for each, on as many lines as they need. A clause has them once.
fn bytes(whole: &Whole, clause: &str, count: usize) -> Result<Vec<u8>> {
    let section = whole.sections.iter().find(|section| section.clause == clause);
    let section = section.with_context(|| format!("there is no clause {clause}"))?;
    let texts: Vec<String> = section.paragraphs.iter().map(|paragraph| paragraph.text()).collect();
    let is_line = |text: &str| {
        let inside = text.strip_prefix('<').unwrap_or(text);
        let inside = inside.strip_suffix('>').unwrap_or(inside);
        !inside.is_empty()
            && inside.split(' ').all(|byte| byte.len() == 2 && u8::from_str_radix(byte, 16).is_ok())
    };
    let lines: Vec<&str> = texts.iter().map(String::as_str).filter(|text| is_line(text)).collect();
    let all = lines.join(" ");
    let inside = all.strip_prefix('<').and_then(|all| all.strip_suffix('>'));
    let inside = inside.filter(|inside| !inside.contains(['<', '>']));
    let inside = inside.with_context(|| format!("clause {clause} has not one string of bytes"))?;
    let found = inside.split(' ').map(|byte| u8::from_str_radix(byte, 16)).collect::<Result<Vec<_>, _>>()?;
    ensure!(found.len() == count, "clause {clause} has {} bytes where {count} have to be", found.len());
    Ok(found)
}

pub fn lean(whole: &Whole) -> Result<String> {
    let (clause, count) = PADDING;
    let bytes: Vec<String> = bytes(whole, clause, count)?.iter().map(|byte| format!("{byte:#04x}")).collect();
    let lines: Vec<String> = bytes.chunks(16).map(|line| line.join(", ")).collect();
    let (clause_of_fonts, count) = FONTS;
    let fonts: Vec<String> =
        self::names(whole, clause_of_fonts, count)?.iter().map(|name| format!("\"{name}\"")).collect();
    let fonts: Vec<String> = fonts.chunks(5).map(|line| line.join(", ")).collect();
    let fonts = format!(
        "/-- The fonts that every viewer has ({clause_of_fonts}). -/\ndef standardFonts : List String := [\n  {}]\n\n",
        fonts.join(",\n  ")
    );
    let (clause_of_lists, names) = ONLY_IN_ONE;
    let found = lists(whole, clause_of_lists)?;
    ensure!(found.len() == names.len(), "clause {clause_of_lists} has {} lists", found.len());
    let mut of_namespaces = String::new();
    for ((name, says), items) in names.iter().zip(&found) {
        let items: Vec<String> = items
            .iter()
            .map(|(item, greater)| {
                let greater = greater.map_or("none".to_string(), |greater| format!("some {greater}"));
                format!("(\"{item}\", {greater})")
            })
            .collect();
        let items: Vec<String> = items.chunks(6).map(|line| line.join(", ")).collect();
        of_namespaces += &format!(
            "/-- {says} (annex {clause_of_lists}), with what `n` is greater than. -/\ndef {name} : List (String × Option Nat) := [\n  {}]\n\n",
            items.join(",\n  ")
        );
    }
    Ok(format!(
        "namespace Pdf.Gen\n\n/-- What a password that is too short is filled up with ({clause}). -/\ndef passwordPadding : ByteArray := ⟨#[\n  {}]⟩\n\n\
         {fonts}{of_namespaces}end Pdf.Gen\n",
        lines.join(",\n  ")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::text::{Paragraph, Section};
    use crate::words::tests::letters;

    /// spec 070 FR3: the items behind each paragraph of a clause are a list, and an item that is more than a name stops the reader.
    #[test]
    fn a_clause_has_lists() {
        let whole = |items: &[(&str, Form)]| {
            let paragraph = |(text, form): &(&str, Form)| Paragraph { letters: letters(text), form: *form };
            let paragraphs = items.iter().map(paragraph).collect();
            Whole {
                sections: vec![Section { clause: "M".into(), paragraphs, ..Section::default() }],
                ..Whole::default()
            }
        };
        let of = |items: &[(&str, Form)]| lists(&whole(items), "M").map_err(|why| why.to_string());
        let (text, item) = (Form::Text, Form::Item);
        let two = of(&[
            ("One:", text),
            ("• Ab", item),
            ("• Cn (where n > 6)", item),
            ("Two:", text),
            ("• D", item),
        ]);
        let expected =
            vec![vec![("Ab".to_string(), None), ("Cn".to_string(), Some(6))], vec![("D".to_string(), None)]];
        assert_eq!(two, Ok(expected));
        assert!(of(&[("• Ab and more", item)]).unwrap_err().contains("no name"));
        assert!(lists(&whole(&[]), "N").unwrap_err().to_string().contains("no clause"));
    }

    /// spec 070 FR3: the names behind a colon are read, and another number of them stops the reader.
    #[test]
    fn a_clause_has_names() {
        let paragraph = |text: &str| Paragraph { letters: letters(text), form: Form::Text };
        let whole = Whole {
            sections: vec![Section {
                clause: "9.1".into(),
                paragraphs: vec![paragraph("They are as follows: - Ab - Ab-Cd - E")],
                ..Section::default()
            }],
            ..Whole::default()
        };
        assert_eq!(names(&whole, "9.1", 3).unwrap(), ["Ab", "Ab-Cd", "E"]);
        assert!(names(&whole, "9.1", 2).unwrap_err().to_string().contains("has 3 names"));
    }

    /// spec 070 FR8: the bytes of a clause are read over its lines, and one that has another number of them, or none, stops the reader.
    #[test]
    fn a_clause_has_bytes() {
        let whole = |texts: &[&str]| {
            let paragraph = |text: &&str| Paragraph { letters: letters(text), form: Form::Text };
            let paragraphs = texts.iter().map(paragraph).collect();
            Whole {
                sections: vec![Section { clause: "7.1".into(), paragraphs, ..Section::default() }],
                ..Whole::default()
            }
        };
        let of = |texts: &[&str]| bytes(&whole(texts), "7.1", 3).map_err(|why| why.to_string());
        assert_eq!(of(&["Some bytes:", "<01 AB", "ff>", "And more."]), Ok(vec![1, 0xab, 0xff]));
        assert!(of(&["<01 AB>"]).unwrap_err().contains("has 2 bytes"));
        assert!(of(&["<01 AB ff", "And more."]).unwrap_err().contains("not one string"));
        assert!(of(&["<01 AB ff>", "<01 AB ff>"]).unwrap_err().contains("not one string"));
        assert!(bytes(&whole(&[]), "7.2", 3).unwrap_err().to_string().contains("no clause"));
    }
}
