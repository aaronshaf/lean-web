//! The media types that the text registers (PNG 3, annex A): of each what a program needs, and that is its names, how its files begin and how
//! they are called.

use anyhow::{Context as _, Result, ensure};
use rfc_text::phrases::in_one_line;
use rfc_text::reading::Reading;

use super::chunks::hexadecimal;
use crate::lean::{self, Module};

/// What a registration has, by the words above it, in the order of the alphabet. "Additional information:" and "Name:" are such words, too.
const LABELS: [&str; 24] = [
    "Additional information:",
    "Applications which use this media:",
    "Author/Change controller:",
    "Deprecated alias names for this type:",
    "Email:",
    "Encoding considerations:",
    "File extension(s):",
    "Fragment identifier considerations:",
    "General Comments:",
    "Intended usage:",
    "Interoperability considerations:",
    "Macintosh file type code:",
    "Magic number(s):",
    "Media subtype name:",
    "Media type name:",
    "Name:",
    "Object Identifiers:",
    "Optional parameters:",
    "Person to contact for further information:",
    "Provisional registration? (standards tree only):",
    "Published specification:",
    "Required parameters:",
    "Restrictions on usage:",
    "Security considerations:",
];

/// Those that are read, in the order of the fields of the structure.
const READ: [&str; 5] = [
    "Media type name:",
    "Media subtype name:",
    "Deprecated alias names for this type:",
    "Magic number(s):",
    "File extension(s):",
];

const WHY: &str = "it is for those who keep the register of media types, and a program needs only their names, how the files begin and how \
                   they are called";

/// What a registration says under the labels that are read. Everything else is left out.
fn registration(png: &mut Reading, name: &str) -> Result<[String; READ.len()]> {
    let own = name.strip_prefix('§').context("no name of a section")?;
    let section = png
        .sections()
        .iter()
        .find(|section| section.name == own)
        .with_context(|| format!("there is no {name}"))?;
    let words = |paragraph| in_one_line(std::slice::from_ref(paragraph)).0.trim_end().to_string();
    let paragraphs: Vec<String> = section.paragraphs.iter().map(words).collect();
    let mut found = [const { None }; READ.len()];
    let mut place = None;
    for paragraph in paragraphs {
        let is_label = LABELS.contains(&paragraph.as_str());
        if is_label {
            place = READ.iter().position(|label| *label == paragraph);
        }
        match place {
            Some(i) => {
                let read = png.paragraph(name, &paragraph)?.text();
                ensure!(read == paragraph, "`{paragraph}` goes on with `{read}`");
                ensure!(is_label || found[i].is_none(), "{name} has two answers to `{}`", READ[i]);
                if !is_label {
                    found[i] = Some(paragraph);
                }
            }
            None => png.leave(name, &paragraph, WHY)?,
        }
    }
    let said = found
        .into_iter()
        .zip(READ)
        .map(|(own, label)| own.with_context(|| format!("{name} does not say `{label}`")));
    said.collect::<Result<Vec<_>>>()?.try_into().ok().context("as many as there are labels")
}

/// The module with both.
pub fn module(png: &mut Reading) -> Result<Module> {
    let mut out = Module::new(
        "Png.MediaTypes",
        "PNG 3",
        "The media types that the text registers (PNG 3 annex A).",
        &[],
    );
    out.put(
        "/-- A media type, as far as a program needs its registration (annex A). -/\nstructure MediaType where\n  /-- \"Media type name\", and \"Media \
         subtype name\". -/\n  type : String\n  subtype : String\n  /-- \"Deprecated alias names for this type\", whole. -/\n  aliases : List String\n  \
         /-- \"Magic number(s)\": the first bytes of a file. -/\n  magic : ByteArray\n  /-- \"File extension(s)\", with their full stop. -/\n  \
         extensions : List String",
    );
    let list = |said: &str| -> Vec<String> {
        if said == "N/A" { Vec::new() } else { said.split(", ").map(lean::string).collect() }
    };
    for (section, name) in [("§A.1", "imagePng"), ("§A.2", "imageApng")] {
        let [of, sub, aliases, magic, extensions] = registration(png, section)?;
        let value = format!(
            "{{ type := {}, subtype := {}, aliases := {}, magic := {}, extensions := {} }}",
            lean::string(&of),
            lean::string(&sub),
            lean::list(&list(&aliases)),
            lean::bytes(&hexadecimal(&magic)?),
            lean::list(&list(&extensions)),
        );
        out.define(name, &format!("`{of}/{sub}` ({section})."), "MediaType", &value);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::html;
    use crate::page::Page;

    /// spec 066 FR11, FR18: a registration answers each question that is read, once, and everything else in it is left out.
    #[test]
    fn registrations_have_answers() {
        let read = |lines: &[&str]| -> Result<[String; READ.len()]> {
            let paragraphs: String = lines.iter().map(|line| format!("<p>{line}</p>")).collect();
            let page = format!(
                "<html><body><section><h2><bdi class=\"secno\">A. </bdi>B</h2>{paragraphs}</section></body></html>"
            );
            let page = Page::read(&html::read(&page)?)?;
            registration(&mut Reading::of_sections(page.text.clone(), &[])?, "§A")
        };
        let all = [
            READ[0], "a", READ[1], "b", "Email:", "somebody", READ[2], "N/A", READ[3], "89 50", READ[4], ".b",
        ];
        assert_eq!(read(&all).unwrap(), ["a", "b", "N/A", "89 50", ".b"]);
        assert!(read(&all[..10]).is_err() && read(&[&all[..], &["again"]].concat()).is_err());
    }
}
