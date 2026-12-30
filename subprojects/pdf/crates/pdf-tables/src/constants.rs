//! Bytes that stand in the text of a clause and in no table: what a password is filled up with (spec 070 FR8).

use anyhow::{Context as _, Result, ensure};

use crate::text::Whole;

/// What a password that is too short is filled up with (7.6.4.3.2).
const PADDING: (&str, usize) = ("7.6.4.3.2", 32);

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
    Ok(format!(
        "namespace Pdf.Gen\n\n/-- What a password that is too short is filled up with ({clause}). -/\ndef passwordPadding : ByteArray := ⟨#[\n  {}]⟩\n\nend \
         Pdf.Gen\n",
        lines.join(",\n  ")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::text::{Form, Paragraph, Section};
    use crate::words::tests::letters;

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
