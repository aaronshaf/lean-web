//! What the structs and the objects of a text have (spec 020 FR1): “A request has an associated ⟦method⟧ (a method). Unless stated otherwise it is
//! `GET`.”, and under the terms of a list, “Elements have an associated: ⟦namespace⟧ | Null or a non-empty string.”
//!
//! Each is an entry with one member, `[[method]]: byte sequence default …`: whose it is stands in what introduces it, and what the rest of the sentence
//! says is read with the phrases of `[holds]`, its type and its first value. As with steps, the check reads the words again and the round trip prints
//! them back. A sentence that says neither a type nor a first value has no entry: that something has it is what the definition means already.

use super::*;
use crate::file::Members;
use crate::vocabulary::Meaning;
use notation::whatwg::{DEFINES, Other};

/// A sentence about something that a struct or an object has.
#[derive(Clone, Debug)]
pub struct Held {
    pub id: String,
    pub section: String,
    /// What it is of, and what it is called there.
    pub of: String,
    pub field: String,
    /// The words that introduce it, and what the rest says about it.
    pub intro: Text,
    pub rest: Text,
}

impl Held {
    /// The entry, with what it holds.
    pub fn entry(&self, kind: &Term) -> Entry {
        let member = Term::node(
            "member",
            vec![Term::node("fieldname", vec![Term::word(&self.field)]), kind.clone(), Term::List(vec![])],
        );
        let members = Members { kind: "fields", of: self.of.clone(), all: vec![member], table: None };
        Entry {
            source: Source::Clause,
            clause: Clause { id: self.id.clone(), items: vec![Item::Members(members)], of: None },
            words: self.intro.to_string(),
            ignores: vec![],
            why: String::new(),
            chosen: String::new(),
        }
    }
}

/// What an entry says that something has: whose it is, its name and what it holds.
pub fn member_of(entry: &Entry) -> Option<(&str, &str, &Term)> {
    let [Item::Members(members)] = entry.clause.items.as_slice() else { return None };
    let [member] = members.all.as_slice() else { return None };
    let [name, kind, _] = member.parts() else { return None };
    Some((&members.of, name.parts().first()?.text(), kind))
}

/// The readings of what a sentence says that something holds, the one with the largest phrases first.
pub fn readings_of(language: Language, rest: &Text) -> Vec<Term> {
    let mut found = read::every(language, "holds", rest).unwrap_or_default();
    let least = found.first().map(|(_, cost)| *cost);
    found.retain(|(_, cost)| Some(*cost) == least);
    found.into_iter().map(|(term, _)| term).collect()
}

/// What the subject of a sentence is called: the interface or the struct that its first link leads to, or its words.
fn named(words: &Vocabulary, standard: &str, subject: &Text) -> Option<String> {
    let link = subject.links().iter().find(|link| {
        let target = link
            .target
            .strip_prefix(DEFINES)
            .map_or_else(|| vocabulary::target(standard, &link.target), |id| format!("{standard}#{id}"));
        matches!(words.meaning(&target), Some(Meaning::Interface(_) | Meaning::Thing(_) | Meaning::Kind(_)))
    });
    if let Some(link) = link {
        let target = link
            .target
            .strip_prefix(DEFINES)
            .map_or_else(|| vocabulary::target(standard, &link.target), |id| format!("{standard}#{id}"));
        let Some(Meaning::Interface(name) | Meaning::Thing(name) | Meaning::Kind(name)) =
            words.meaning(&target)
        else {
            return None;
        };
        return Some(name.clone());
    }
    let plain = subject.trim();
    let bare = ["A ", "An ", "Each ", "Every ", "The ", "All "]
        .iter()
        .find_map(|start| plain.strip_prefix(start))
        .unwrap_or(plain);
    let bare: String =
        bare.chars().map(|c| if c.is_ascii_alphanumeric() || c == '-' { c } else { ' ' }).collect();
    let bare = bare
        .split_whitespace()
        .filter(|word| !matches!(*word, "object" | "objects"))
        .collect::<Vec<_>>()
        .join(" ");
    (!bare.is_empty() && bare.split(' ').count() < 7).then_some(bare)
}

/// Whose something is that a sentence says at a place: what stands in front of “has”, or what the paragraph is about when that is “It”.
fn owner(words: &Vocabulary, standard: &str, paragraph: &Text, at: usize) -> Option<String> {
    let mut start = 0;
    for sentence in sentences(paragraph) {
        let from = start + paragraph[start..].find(&*sentence)?;
        let end = from + sentence.len();
        start = end;
        if end < at {
            continue;
        }
        let verb = [
            " has ",
            " have ",
            " is a ",
            " is an ",
            " are ",
            " consists of ",
            " consists of:",
            " have:",
            " has:",
            " represents ",
            " can have ",
            " also has ",
            " also have ",
        ]
        .iter()
        .filter_map(|verb| sentence.find(verb))
        .filter(|verb| from + verb < at)
        .min()?;
        let subject = sentence.slice(0, verb);
        let is_one = !matches!(subject.trim(), "It" | "They" | "These" | "These objects" | "Those" | "This");
        return match is_one {
            true => named(words, standard, &subject),
            false => named(words, standard, &paragraph.slice(0, from)),
        };
    }
    None
}

/// Where what is said of a definition ends that stands in the middle of a paragraph: behind its parentheses, or behind the sentence that says its first
/// value. Nothing when neither is said.
fn end_of_what_is_said(text: &str, from: usize) -> Option<usize> {
    const FIRST: &[&str] = &[
        "Unless stated otherwise",
        "Unless otherwise stated",
        "Unless specified otherwise",
        "It is initially",
        "Initially",
        "They are initially",
    ];
    let rest = &text[from..];
    let mut end = 0;
    if rest.starts_with(" (") {
        let mut depth = 0usize;
        end = rest.char_indices().find_map(|(at, c)| {
            match c {
                '(' => depth += 1,
                ')' => depth -= 1,
                _ => {}
            }
            (c == ')' && depth == 0).then_some(at + 1)
        })?;
    }
    let sentence_end = |from: usize| {
        let mut quoted = false;
        rest[from..].char_indices().find_map(|(at, c)| {
            quoted ^= c == '"' || c == '`';
            let end = from + at + c.len_utf8();
            let is_last = rest[end..].is_empty() || rest[end..].starts_with(' ');
            (c == '.' && !quoted && is_last).then_some(end)
        })
    };
    // “(a list), initially empty.”, “, which is initially null.”
    if [", initially ", ", which is initially ", ", which is ", ", that is initially "]
        .iter()
        .any(|start| rest[end..].starts_with(start))
    {
        let end = sentence_end(end)?;
        // “, which is *"follow"*, *"error"*, or *"manual"*. Unless stated otherwise, it is *"follow"*.”
        let goes_on =
            rest[end..].starts_with(' ') && FIRST.iter().any(|start| rest[end + 1..].starts_with(start));
        let end = if goes_on { sentence_end(end + 1)? } else { end };
        return Some(from + end);
    }
    if rest[end..].starts_with(". ") && FIRST.iter().any(|start| rest[end + 2..].starts_with(start)) {
        return sentence_end(end + 2).map(|end| from + end);
    }
    match end {
        0 => None,
        end if rest[end..] == *"." => Some(from + end + 1),
        end => Some(from + end),
    }
}

/// What the definition with an id says that something has: its field, whose it is, and what is said about it.
pub fn of_definition(page: &Standard, words: &Vocabulary, standard: &str, id: &str) -> Option<Held> {
    let Some(Meaning::Member(field)) = words.meaning(&format!("{standard}#{id}")) else { return None };
    let section = |other: &Other| {
        other.under.get(1).or(other.under.last()).cloned().unwrap_or_else(|| other.heading.clone())
    };
    if let Some((one, Some(before))) = page.described_as(id) {
        let of = owner(words, standard, &before.text, before.text.len())?;
        // “⟦task destination⟧ (default null) | Null, a global object, or a parallel queue.” (Fetch §2): the term says what it is at first.
        let first = page.paragraph(id).ok().and_then(|all| {
            let term = all.slice(0, all.find(" | ")?);
            Some(term.slice(term.find("(default ")?, term.len()))
        });
        let said = one.with_points();
        return Some(Held {
            id: id.to_string(),
            section: section(one),
            of,
            field: field.clone(),
            intro: before.text.clone(),
            rest: first.map_or_else(|| said.clone(), |first| Text::of(&[&said, &" ", &first])),
        });
    }
    let other = page
        .said()
        .iter()
        .find(|other| other.kind == OtherKind::Paragraph && other.ids.iter().any(|own| own == id))?;
    let text = &other.text;
    let link = text.links().iter().find(|link| link.target.strip_prefix(DEFINES) == Some(id))?;
    // A point of the list behind “A `URL` object has an associated:” begins with the term: “⟦query object⟧: a `URLSearchParams` object.”
    if let Some(before) = other.point_of.map(|at| &page.said()[at])
        && link.start == 0
        && let Some(rest) = text[link.end..].strip_prefix(": ")
    {
        return Some(Held {
            id: id.to_string(),
            section: section(other),
            of: owner(words, standard, &before.text, before.text.len())?,
            field: field.clone(),
            intro: before.text.clone(),
            rest: text.slice(text.len() - rest.len(), text.len()),
        });
    }
    // Or it says what one has: “A body consists of: • A ⟦source⟧ (null or a byte sequence), initially null.” (Fetch §2.2.4)
    if let Some(before) = other.point_of.map(|at| &page.said()[at])
        && matches!(&text[..link.start], "A " | "An " | "a " | "an ")
        && [" consists of:", " has:", " have:"].iter().any(|end| before.text.trim_end().ends_with(end))
    {
        return Some(Held {
            id: id.to_string(),
            section: section(other),
            of: owner(words, standard, &before.text, before.text.len())?,
            field: field.clone(),
            intro: before.text.clone(),
            rest: text.slice(link.end, text.len()).trimmed(),
        });
    }
    let (from, end) = match what_both_are(text, link.end) {
        Some(said) => said,
        None => (link.end, end_of_what_is_said(text, link.end)?),
    };
    Some(Held {
        id: id.to_string(),
        section: section(other),
        of: owner(words, standard, text, link.start)?,
        field: field.clone(),
        intro: text.slice(0, link.end),
        rest: text.slice(from, end).trimmed(),
    })
}

/// What is said of two things together: “… has a requested and a quota, both numbers or null. They are both initially null.”, from “both” on. `from` is
/// behind the first of them, or behind the second.
fn what_both_are(text: &Text, from: usize) -> Option<(usize, usize)> {
    let sentence = text[from..].find(". ").map_or(text.len(), |at| from + at + 1);
    let both = from + text[from..sentence].find(", both ")? + 2;
    // Nothing else stands in front of it than the other one, behind an “and”.
    let between = &text[from..both - 2];
    let second = between.is_empty() || {
        let other = text.links().iter().find(|link| link.start >= from && link.end <= both)?;
        matches!(&text[from..other.start], " and " | " and a " | " and an ")
            && text[other.end..both - 2].is_empty()
    };
    let also = text[sentence..].strip_prefix(" They are both initially ").and_then(|rest| rest.find('.'));
    let end = sentence + also.map_or(0, |at| " They are both initially ".len() + at + 1);
    second.then_some((both, end))
}

/// All that a text says that something has, without what has an entry.
pub fn of_text(web: &Web, page: &Standard, words: &Vocabulary, known: &BTreeSet<String>) -> Vec<Held> {
    let mut seen = known.clone();
    let mut out = Vec::new();
    for other in
        page.said().iter().filter(|other| other.aside.is_none() && other.kind == OtherKind::Paragraph)
    {
        for id in &other.ids {
            if seen.insert(id.clone()) {
                out.extend(of_definition(page, words, &web.name, id));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const BOOK: &str = "[atom]\nnull\n  null\nfalse\n  false\n[kind]\nString\n  a string\nBoolean\n  a boolean\n[onetype]\n$t\n  $t:kind\n@tvalue($v)\n  $v:atom {value}\n\
        [type]\n@teither($ts)\n  $ts:onetype{,or}\n[holds]\n$t\n  ($t:type).\n  $t:Type.\n$t default $v\n  ($t:type). Unless stated otherwise it is $v:single.\n  $t:Type, initially $v:single.\n";

    /// What the definitions of a page say that something has, each as it stands in an entry.
    fn found(page: &str) -> Vec<String> {
        let page = Standard::parse(page).expect("the page reads");
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let mut words = Vocabulary::default();
        words.add("a", &page.definitions());
        let one = |id: &str| {
            let held = of_definition(&page, &words, "a", id)?;
            let language = Language { book: &book, vocabulary: &words, standard: "a", own: None };
            let kinds: Vec<String> = readings_of(language, &held.rest).iter().map(print::ty).collect();
            Some(format!("{}.[[{}]]: {} | {}", held.of, held.field, kinds.join(" ∥ "), held.rest))
        };
        let ids = page.said().iter().flat_map(|other| &other.ids).filter(|id| id.starts_with("own-"));
        ids.filter_map(|id| one(id)).collect()
    }

    /// spec 020 FR1: what a sentence says that a struct has is a field of it, with its type and its first value; what follows about something else
    /// is not of it.
    #[test]
    fn a_struct_has_what_its_sentences_say() {
        let page = "<h2 id=h>1. H</h2><p>A <dfn id=thing>thing</dfn> is a struct.\
            <p>A <a href=#thing>thing</a> has an associated <dfn id=own-name>name</dfn> (null or a string). Unless stated otherwise it is null. It is shown.\
            <p>A <a href=#thing>thing</a> has an associated <dfn id=own-mark>mark</dfn> (a boolean).";
        assert_eq!(
            found(page),
            [
                "thing.[[name]]: (null | String) default null | (null or a string). Unless stated otherwise it is null.",
                "thing.[[mark]]: Boolean | (a boolean)."
            ]
        );
    }

    /// spec 020 FR1: under a list of terms, whose they are stands in what introduces the list.
    #[test]
    fn the_terms_of_a_list_are_fields_of_what_introduces_it() {
        let page = "<h2 id=h>1. H</h2><p>A <dfn id=thing>thing</dfn> is a struct.<p>A <a href=#thing>thing</a> has an associated:\
            <dl><dt><dfn id=own-name>name</dfn><dd>A string.<dt><dfn id=own-mark>mark</dfn><dd>A boolean, initially false.</dl>";
        assert_eq!(
            found(page),
            [
                "thing.[[name]]: String | A string.",
                "thing.[[mark]]: Boolean default false | A boolean, initially false."
            ]
        );
    }

    /// spec 020 FR1: so are the points of a list that begin with their term, and what a point says is without the term.
    #[test]
    fn the_points_of_a_list_are_fields_of_what_introduces_it() {
        let page = "<h2 id=h>1. H</h2><p>A <dfn id=thing>thing</dfn> is a struct.<p>A <a href=#thing>thing</a> has an associated:\
            <ul><li><dfn id=own-name>name</dfn>: a string.<li><dfn id=own-mark>mark</dfn>: a boolean, initially false.</ul>";
        assert_eq!(
            found(page),
            [
                "thing.[[name]]: String | a string.",
                "thing.[[mark]]: Boolean default false | a boolean, initially false."
            ]
        );
    }

    /// spec 020 FR1: a point can say what one has, too, with what it is in parentheses.
    #[test]
    fn the_points_of_a_list_can_say_what_one_has() {
        let page = "<h2 id=h>1. H</h2><p>A <dfn id=thing>thing</dfn> consists of:\
            <ul><li>A <dfn id=own-name>name</dfn> (a string).<li>A <dfn id=own-mark>mark</dfn> (null or a string), initially null.</ul>";
        assert_eq!(
            found(page),
            [
                "thing.[[name]]: String | (a string).",
                "thing.[[mark]]:  | (null or a string), initially null."
            ]
        );
    }

    /// spec 020 FR1: a sentence ends at a full stop, whatever letters and code are in front of it.
    #[test]
    fn what_is_said_ends_with_its_sentence() {
        for (rest, is) in [
            (
                " (a list). Unless stated otherwise it is « ». More.",
                " (a list). Unless stated otherwise it is « ».",
            ),
            (" (a string), initially `a. b`. More.", " (a string), initially `a. b`."),
            (" (a (small) set) of things.", " (a (small) set)"),
            (", which is a map, initially empty. More.", ", which is a map, initially empty."),
            (
                ", which is `a`, or `b. c`. Unless stated otherwise, it is `a`. More.",
                ", which is `a`, or `b. c`. Unless stated otherwise, it is `a`.",
            ),
        ] {
            assert_eq!(end_of_what_is_said(rest, 0).map(|end| &rest[..end]), Some(is));
        }
        assert_eq!(end_of_what_is_said(" is used below.", 0), None);
    }
}
