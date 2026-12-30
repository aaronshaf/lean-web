//! The algorithms that a text says in a sentence, with no list under it (spec 020 FR1): “The `length` getter steps are to return this's length.”, “To
//! ⟦unset⟧ a _flag_, set _flag_ to false.”, “A node is ⟦alone⟧ if its parent is null.” They are nearly half of what a text like DOM says outside of its
//! lists.
//!
//! `web whole` makes an entry of each that the phrasebook reads, as it does of a list: what introduces the step is its first line, and what the rest
//! of the sentence says is its step. The rest is a part of the text's own sentence, so the check reads it again and the round trip prints it back,
//! word for word and link for link, and whoever has read the wordings of the text has read the entry (spec 004 FR25). What the phrasebook does not
//! read stays open, as a sentence that somebody writes an entry for.

use super::*;
use crate::vocabulary::{Meaning, Operation};
use notation::whatwg::{DEFINES, Other};

/// An algorithm in a sentence, as if it were a list with one step.
pub struct Said {
    pub listed: Listed,
    pub heading: bulk::Heading,
}

/// What a sentence introduces a condition with, and what is then said of it.
const CONDITION: &[&str] = &[" if and only if ", " if, and only if, ", " if:", " if ", " when "];

/// The words that go on with what an algorithm takes, behind a comma: “To ⟦x⟧ _a_, given _b_ and, optionally, _c_, …”.
const GO_ON: &[&str] = &[
    "a",
    "an",
    "and",
    "as",
    "by",
    "for",
    "from",
    "given",
    "if",
    "in",
    "into",
    "it",
    "of",
    "on",
    "optional",
    "optionally",
    "or",
    "relative",
    "that",
    "the",
    "to",
    "using",
    "when",
    "where",
    "whether",
    "which",
    "whose",
    "with",
];

/// Where the first of some words stands outside of parentheses, code and strings, and where it ends.
fn outside(text: &str, words: &[&str], from: usize) -> Option<(usize, usize)> {
    let (mut depth, mut quoted) = (0usize, false);
    for (at, c) in text.char_indices() {
        if at >= from
            && depth == 0
            && !quoted
            && let Some(word) = words.iter().find(|word| text[at..].starts_with(**word))
        {
            return Some((at, at + word.len()));
        }
        match c {
            '`' | '"' => quoted = !quoted,
            '(' if !quoted => depth += 1,
            ')' if !quoted => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    None
}

/// Where the step of “To ⟦x⟧ _a_, given _b_, do it.” begins: behind the first comma or colon after which nothing goes on with what it takes.
fn step_of_to(text: &str) -> Option<usize> {
    let mut from = 0;
    while let Some((_, end)) = outside(text, &[", ", ": "], from) {
        let rest = &text[end..];
        let next = rest.split([' ', ',', '.', ':']).next().unwrap_or_default();
        let is_word = !next.is_empty() && next.chars().all(|c| c.is_ascii_alphabetic() || c == '-');
        // “…, if _x_ is null, then return …” is a step, and “…, if given, …” is not.
        if is_word && !GO_ON.contains(&next.to_lowercase().as_str())
            || next == "if" && rest.contains(" then ")
        {
            return Some(end);
        }
        from = end;
    }
    None
}

/// The step that the rest of a sentence says, for what introduces it: “A node is ⟦alone⟧ if … its parent is null.” is “Return true if its parent is
/// null; otherwise false.”
pub fn as_a_step(rest: &Text, introduced: &str) -> Text {
    let ends = |word: &str| introduced.trim_end().ends_with(word);
    let is_condition = !introduced.starts_with("To ")
        && !introduced.contains(" steps")
        && [" if", " when", " only if,", " if:", " are true"].iter().any(|word| ends(word));
    if !is_condition {
        return rest.clone();
    }
    let test = rest.slice(0, rest.trim_end_matches('.').len()).trimmed();
    Text::of(&[&"Return true if ", &test, &"; otherwise false."])
}

/// What “it” is in such a step: what the introduction names first, when the entry takes that.
pub fn it(header: &file::Header, introduced: &str) -> Option<String> {
    let own = |param: &Term| param.parts().get(1).map(|alias| alias.text().to_string());
    let first = header.params.iter().find_map(own)?;
    let named = introduced.split('_').nth(1).filter(|_| introduced.contains('_'));
    match named {
        // “A node _a_ is ⟦near⟧ a node _b_ if …”
        Some(alias) if alias != first => None,
        _ => Some(first),
    }
}

/// The definition that a sentence has, when it has one.
fn defined(sentence: &Text) -> Option<&str> {
    let mut found = sentence.links().iter().filter_map(|link| link.target.strip_prefix(DEFINES));
    let first = found.next()?;
    found.next().is_none().then_some(first)
}

/// The header that the meaning of a definition gives.
fn of_meaning(op: &Operation) -> bulk::Heading {
    let params = op.params.iter().map(|p| (p.alias.clone(), p.optional)).collect();
    bulk::Heading { name: op.name.clone(), params, throws: op.throws, defaults: vec![], also: vec![] }
}

/// The parts of a paragraph that say an algorithm each: the unit that it is, where its step begins, where it ends, and the header if it is no
/// member's.
fn parts_of(
    web: &Web,
    words: &Vocabulary,
    other: &Other,
) -> Vec<(String, usize, usize, Option<bulk::Heading>)> {
    let text = other.with_points();
    let mut out = Vec::new();
    let mut at = 0;
    for sentence in sentences(&text) {
        let start = at + text[at..].find(&*sentence).expect("a sentence of it");
        let end = start + sentence.len();
        at = end;
        // “The `x` getter steps are to return …” is about each member that its introduction links to or defines.
        if let Some((before, step)) = outside(&sentence, &[" steps are to ", " steps are to, "], 0) {
            let introduction = sentence.slice(0, before);
            let mut ids: Vec<String> = Vec::new();
            for link in introduction.links() {
                let defines = link.target.strip_prefix(DEFINES);
                let id = defines.unwrap_or(link.target.trim_start_matches('#'));
                if defines.is_some() && !ids.iter().any(|known| known == id) {
                    ids.push(id.to_string());
                }
            }
            // One that only links to its member is a unit by its place: “The `x` setter steps are to …”.
            ids.extend(other.name.clone().filter(|_| ids.is_empty()));
            out.extend(ids.into_iter().map(|id| (id, step, end, None)));
            continue;
        }
        let Some(id) = defined(&sentence).filter(|id| other.ids.iter().any(|own| own == id)) else {
            continue;
        };
        let meaning = words.meaning(&format!("{}#{id}", web.name));
        match meaning {
            Some(Meaning::Operation(op)) if sentence.starts_with("To ") => {
                let step = step_of_to(&sentence).map(|step| start + step);
                out.extend(step.map(|step| (id.to_string(), step, end, Some(of_meaning(op)))));
            }
            Some(Meaning::Condition(op)) => {
                let step = outside(&sentence, CONDITION, 0).map(|(_, step)| start + step);
                out.extend(step.map(|step| (id.to_string(), step, end, Some(of_meaning(op)))));
            }
            _ => {}
        }
    }
    out
}

/// The algorithms that the sentences of a text say, without those that have an entry.
pub fn of_text(
    web: &Web,
    page: &Standard,
    words: &Vocabulary,
    members: &bulk::Members,
    known: &BTreeSet<String>,
) -> Vec<Said> {
    let definitions = definitions_of(page);
    let mut taken: BTreeSet<String> = known.clone();
    taken.extend(page.lists().iter().map(|listed| listed.id.clone()));
    let mut out = Vec::new();
    for other in
        page.said().iter().filter(|other| other.kind == OtherKind::Paragraph && other.aside.is_none())
    {
        let text = other.with_points();
        for (id, step, end, heading) in parts_of(web, words, other) {
            // The first words are those of the paragraph, so that the check finds them there, with `…` for what the step is.
            let intro = match end == text.len() {
                true => text.slice(0, step).trimmed(),
                false => continue,
            };
            if !taken.insert(id.clone()) {
                continue;
            }
            let listed = Listed {
                id: id.clone(),
                section: other
                    .under
                    .get(1)
                    .or(other.under.last())
                    .cloned()
                    .unwrap_or_else(|| other.heading.clone()),
                title: String::new(),
                heading: other.heading.clone(),
                under: other.under.clone(),
                algorithm: whatwg::Algorithm {
                    intro: intro.clone(),
                    steps: vec![only_step(&as_a_step(&text.slice(step, end), &intro), &[])],
                    after: vec![],
                },
                page: other.page.clone(),
                aside: None,
            };
            let heading = heading.unwrap_or_else(|| {
                bulk::heading(members, words, &web.name, &listed, definitions.get(id.as_str()))
            });
            out.push(Said { listed, heading });
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 020 FR1: the step of a sentence begins behind what the algorithm takes.
    #[test]
    fn a_sentence_has_its_step_behind_what_it_takes() {
        for (sentence, step) in [
            ("To unset a _flag_, set _flag_ to false.", "set _flag_ to false."),
            (
                "To set the name given a _url_ and _name_, set _url_'s name to _name_.",
                "set _url_'s name to _name_.",
            ),
            ("To do it with _x_, given _y_ and, optionally, _z_: return _x_.", "return _x_."),
            ("To do it with _x_, if _x_ is null, then return.", "if _x_ is null, then return."),
        ] {
            assert_eq!(step_of_to(sentence).map(|at| &sentence[at..]), Some(step), "{sentence}");
        }
        assert_eq!(step_of_to("To do it with _x_, a string."), None);
    }

    /// spec 020 FR1: what holds “if …” is an algorithm that returns whether it does.
    #[test]
    fn a_condition_returns_whether_it_holds() {
        let step = |rest: &str, introduced: &str| as_a_step(&Text::from(rest), introduced).to_string();
        let returns = "Return true if its parent is null; otherwise false.";
        assert_eq!(step("its parent is null.", "A node is alone if"), returns);
        assert_eq!(step("its parent is null.", "A node is alone if and only if"), returns);
        assert_eq!(step("return 1.", "The `x` getter steps are to"), "return 1.");
        assert_eq!(step("return 1.", "To do it if"), "return 1.");
    }

    /// spec 020 FR1: “it” is what the introduction names first, and nothing when that is no argument.
    #[test]
    fn it_is_what_is_named_first() {
        let header = file::header("operation IsNear(a, b)").expect("it reads");
        assert_eq!(it(&header, "A node _a_ is near a node _b_ if").as_deref(), Some("a"));
        assert_eq!(it(&header, "A node is near another if").as_deref(), Some("a"));
        assert_eq!(it(&header, "For a node _b_, a node _a_ is near if"), None);
    }
}
