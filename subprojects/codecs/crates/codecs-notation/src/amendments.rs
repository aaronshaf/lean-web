//! Amendments of ISO's texts. The file says of its paragraphs what they are and not which are headings, so that all of an amendment is below its foreword. But it says
//! what it changes: a paragraph with nothing but the number of a section, and then what is put there, new sections with numbers of their own among them.

use crate::markdown::{Block, Kind, Section};

/// The place that a paragraph names and the title behind it: `Subclause 6.4.5`, `6.5.41   Constrained extents grid`, `Annex A`. The one of another section comes with
/// `Replace` or `Add` and is none.
fn place(source: &str) -> Option<(String, String)> {
    let source = source.trim();
    let words: Vec<&str> = source.split_whitespace().collect();
    let named = matches!(words.first(), Some(&("Clause" | "Clauses" | "Subclause" | "Subclauses" | "Annex")));
    let words = if named { &words[1..] } else { &words[..] };
    let (first, rest) = words.split_first()?;
    let number = first.trim_end_matches(',');
    let mut parts = number.split('.');
    let chapter = parts.next()?;
    let is_letter = chapter.len() == 1 && chapter.starts_with(|c: char| c.is_ascii_uppercase());
    let is_number = |own: &str| !own.is_empty() && own.len() < 3 && own.bytes().all(|b| b.is_ascii_digit());
    let below: Vec<&str> = parts.collect();
    if !(is_letter || is_number(chapter))
        || !below.iter().all(|own| is_number(own))
        || below.is_empty() && !named
    {
        return None;
    }
    // `6.5.18.1, 6.5.19.1, …` is one place, by its first section. A title has a wide space before it, and is short.
    let is_list = first.ends_with(',') || rest.first() == Some(&"and");
    let title = if is_list { String::new() } else { rest.join(" ") };
    let is_title =
        rest.is_empty() || is_list || named || title.len() < 90 && !title.ends_with(['.', ':', ';']);
    is_title.then(|| (number.to_string(), title))
}

/// An amendment by the places that it names, `Amendment 1, 6.5.41`, and `Amendment 1` for what stands before the first of them. Its annexes have headings of their own.
pub fn sections(own: Vec<Section>, number: usize) -> Vec<Section> {
    let mut all: Vec<Section> = Vec::new();
    for section in own {
        let name = match &*section.number {
            "" => format!("Amendment {number}"),
            own => format!("Amendment {number}, {own}"),
        };
        let is_cut = section.number.is_empty();
        let head = |place: &str, title: &str, block: &Block| Section {
            number: place.to_string(),
            title: title.to_string(),
            file: section.file,
            blocks: vec![Block { kind: Kind::Heading, ..block.clone() }],
        };
        let mut last =
            Section { number: name, title: section.title.clone(), file: section.file, blocks: vec![] };
        for block in section.blocks {
            match place(&block.source).filter(|_| is_cut && block.kind == Kind::Prose) {
                Some((place, title)) => {
                    let next = head(&format!("Amendment {number}, {place}"), &title, &block);
                    all.push(std::mem::replace(&mut last, next));
                }
                None => last.blocks.push(block),
            }
        }
        all.push(last);
    }
    // A place that only names the next one below it says nothing.
    all.retain(|own| own.blocks.iter().any(|block| !matches!(block.kind, Kind::Heading | Kind::Space)));
    all
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: an amendment is cut by the sections that it changes and those that it adds, and an instruction that names a section begins none.
    #[test]
    fn an_amendment_is_cut_by_its_places() {
        let of = |source: &str| place(source).map(|(number, title)| format!("{number}|{title}"));
        assert_eq!(of("Subclause 6.4.5").as_deref(), Some("6.4.5|"));
        assert_eq!(of("6.5.41   Lids of boxes").as_deref(), Some("6.5.41|Lids of boxes"));
        assert_eq!(of("Clauses 6.5.18.1, 6.5.19.1, 6.5.20.1").as_deref(), Some("6.5.18.1|"));
        assert_eq!(of("Annex A").as_deref(), Some("A|"));
        assert_eq!(of("Annex O and Annex P").as_deref(), Some("O|"));
        for none in [
            "Add the following after subclause 6.4.9:",
            "A lid",
            "2 lids are there",
            "6.5 lids fit on the box, which is enough for all.",
            "",
        ] {
            assert_eq!(of(none), None, "{none}");
        }
        let block = |source: &str| Block {
            kind: Kind::Prose,
            line: 1,
            depth: 0,
            source: source.to_string(),
            units: None,
        };
        let foreword = Section {
            number: String::new(),
            title: "Foreword".into(),
            file: "amendment-1.pdf",
            blocks: [
                "It is new.",
                "Subclause 6",
                "Subclause 6.4",
                "Replace:",
                "6.5.1   Lids",
                "They are blue.",
            ]
            .map(block)
            .to_vec(),
        };
        let annex = Section {
            number: "O".into(),
            title: "Keys".into(),
            file: "amendment-1.pdf",
            blocks: vec![block("6.4"), block("They fit.")],
        };
        let all = sections(vec![foreword, annex], 1);
        let found: Vec<(&str, usize)> =
            all.iter().map(|own| (own.number.as_str(), own.blocks.len())).collect();
        assert_eq!(
            found,
            [("Amendment 1", 1), ("Amendment 1, 6.4", 2), ("Amendment 1, 6.5.1", 2), ("Amendment 1, O", 2)]
        );
    }
}
