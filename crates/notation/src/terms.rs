//! What the words of a unit of ECMA-262 mean: which definitions of the text they use (spec 004 FR25).

use std::collections::{BTreeMap, BTreeSet};

use crate::spec;

/// The words that mean a definition of the text: the terms that it defines with `<dfn>`, in all their forms, the names of its operations
/// in front of their arguments, and what has an id.
#[derive(Default)]
pub struct Terms {
    /// The units that define a term, by the term. A small letter at its start can also be a capital one.
    words: BTreeMap<String, BTreeSet<String>>,
    /// The terms that start with a word, the longest first.
    by_start: BTreeMap<String, Vec<String>>,
    /// The operations, which stand in front of `(`.
    operations: BTreeMap<String, BTreeSet<String>>,
    /// The unit that has an id: `table-tobigint`, `step-arraysetlength-newlen`.
    ids: BTreeMap<String, String>,
}

/// What stands in the place of something in a text that is no prose. No term has it.
const GAP: char = '\u{1}';

impl Terms {
    /// The terms and ids that a unit defines.
    pub fn define(&mut self, text: &str, unit: &str) {
        for (at, _) in text.match_indices("<dfn") {
            let Some((tag, rest)) = text[at..].split_once('>') else { continue };
            let Some((term, _)) = rest.split_once("</dfn>") else { continue };
            let forms = spec::attribute(tag, "variants").into_iter().flat_map(|forms| forms.split(','));
            for form in forms.map(str::to_string).chain([without_tags(term)]) {
                let form = form.trim().to_string();
                let start = first_word(&form).to_lowercase();
                self.words.entry(form.clone()).or_default().insert(unit.to_string());
                let of_start = self.by_start.entry(start).or_default();
                if !of_start.contains(&form) {
                    of_start.push(form);
                    of_start.sort_by_key(|form| std::cmp::Reverse(form.len()));
                }
            }
        }
        for (at, _) in text.match_indices(" id=\"").chain(text.match_indices("[id=\"")) {
            if let Some((id, _)) = text[at + 5..].split_once('"') {
                self.ids.entry(id.to_string()).or_insert_with(|| unit.to_string());
            }
        }
        // A clause is its algorithm.
        self.ids.entry(unit.to_string()).or_insert_with(|| unit.to_string());
    }

    /// An operation, with the units that define it.
    pub fn define_operation(&mut self, name: &str, units: &BTreeSet<String>) {
        self.operations.entry(name.to_string()).or_default().extend(units.iter().cloned());
    }

    /// Some units define nothing: another text has what they say.
    pub fn forget(&mut self, units: &BTreeSet<&str>) {
        let is_kept = |unit: &String| !units.contains(unit.as_str());
        for units in self.words.values_mut().chain(self.operations.values_mut()) {
            units.retain(is_kept);
        }
        self.words.retain(|_, units| !units.is_empty());
        self.operations.retain(|_, units| !units.is_empty());
        self.ids.retain(|_, unit| is_kept(unit));
        for forms in self.by_start.values_mut() {
            forms.retain(|form| self.words.contains_key(form));
        }
    }

    /// Every id with the unit that has it.
    pub fn ids(&self) -> &BTreeMap<String, String> {
        &self.ids
    }

    /// The unit that has an id.
    pub fn with_id(&self, id: &str) -> Option<&String> {
        self.ids.get(id)
    }

    /// The units whose definitions the words of a text mean, and those that it refers to.
    pub fn used(&self, text: &str) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for (at, _) in text.match_indices("href=\"#") {
            let id = text[at + 7..].split_once('"').map_or("", |(id, _)| id);
            out.extend(self.ids.get(id).cloned());
        }
        let prose = prose(text);
        let mut before = ' ';
        let mut rest = prose.as_str();
        while let Some(first) = rest.chars().next() {
            let mut len = first.len_utf8();
            if !before.is_alphanumeric() && (first.is_alphanumeric() || first == '[') {
                let word = first_word(rest);
                let forms = self.by_start.get(&word.to_lowercase()).into_iter().flatten();
                let found = forms.into_iter().find(|form| is_at_start(rest, form));
                if let Some(form) = found {
                    out.extend(self.words[form].iter().cloned());
                    len = form.len();
                } else {
                    let is_call = rest[word.len()..].starts_with('(');
                    out.extend(self.operations.get(word).filter(|_| is_call).into_iter().flatten().cloned());
                    // A field is no term, whatever it is called.
                    len = word.len().max(1);
                }
            }
            before = rest[..len].chars().last().unwrap_or(' ');
            rest = &rest[len..];
        }
        out
    }
}

/// The first word of a text, `Number::add` as one, or its first field.
fn first_word(text: &str) -> &str {
    if let Some(end) = text.strip_prefix("[[").and_then(|rest| rest.find("]]")) {
        return &text[..end + 4];
    }
    let word = |text: &str| text.find(|c: char| !c.is_alphanumeric()).unwrap_or(text.len());
    let first = word(text);
    match text[first..].strip_prefix("::") {
        Some(rest) if word(rest) > 0 => &text[..first + 2 + word(rest)],
        _ => &text[..first],
    }
}

/// Whether a text starts with a term, as a whole word.
fn is_at_start(text: &str, term: &str) -> bool {
    let (Some(first), Some(other)) = (term.chars().next(), text.chars().next()) else { return false };
    let is_same = first == other || first.is_lowercase() && other.to_lowercase().eq([first]);
    is_same
        && text[other.len_utf8()..]
            .strip_prefix(&term[first.len_utf8()..])
            .is_some_and(|rest| !rest.starts_with(char::is_alphanumeric))
}

/// The prose of a part: without notes, tags and what the text says is no reference, and with a gap for each value and each name in marks.
fn prose(text: &str) -> String {
    let is_note = |line: &str| {
        let step = line.strip_prefix("1. ").unwrap_or(line);
        let step =
            step.strip_prefix("[id=\"").and_then(|rest| rest.split_once("] ")).map_or(step, |(_, step)| step);
        step.starts_with("NOTE: ")
    };
    let lines: Vec<&str> = text.lines().filter(|line| !is_note(line)).collect();
    let text = lines.join(" ");
    let mut out = String::new();
    let mut rest = text.as_str();
    while let Some(first) = rest.chars().next() {
        // How long the name or the value in marks is, when one starts here.
        let marked = |open: &str, close: &str| {
            let inner = rest.strip_prefix(open)?;
            let end = inner.find(close)?;
            let is_name = close == "`" || close == "\"*" || !inner[..end].contains(' ');
            (end > 0 && is_name).then_some(open.len() + end + close.len())
        };
        let element = |name: &str| {
            let inner = rest.strip_prefix('<')?.strip_prefix(name)?;
            let close = format!("</{name}>");
            Some(rest.len() - inner.len() + inner.find(&close)? + close.len())
        };
        let len = match first {
            '<' => element("emu-not-ref").or_else(|| element("emu-grammar")),
            '`' => marked("`", "`"),
            '*' => marked("*\"", "\"*").or_else(|| marked("*", "*")),
            '_' => marked("_", "_"),
            '|' => marked("|", "|"),
            '~' => marked("~", "~"),
            '%' => marked("%", "%"),
            _ => None,
        };
        let len = match (len, first) {
            (Some(len), _) => {
                out.push(GAP);
                len
            }
            (None, '<') if rest[1..].starts_with(|c: char| c.is_ascii_alphabetic() || c == '/') => {
                rest.find('>').map_or(1, |end| end + 1)
            }
            _ => {
                out.push(first);
                first.len_utf8()
            }
        };
        rest = &rest[len..];
    }
    // `a  b` over the end of a line.
    out.split(' ').filter(|word| !word.is_empty()).collect::<Vec<_>>().join(" ")
}

/// A text without its tags.
pub fn without_tags(text: &str) -> String {
    let mut out = String::new();
    let mut inside = false;
    for c in text.chars() {
        match c {
            '<' => inside = true,
            '>' => inside = false,
            _ if !inside => out.push(c),
            _ => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: a unit uses the definition of every term that it has, in any of its forms, the longest one that stands there, and
    /// every operation that is called in its words; not what stands in a value, a field or a note.
    #[test]
    fn coverage_says_which_terms_are_used() {
        let mut terms = Terms::default();
        let define = [
            ("<p>A <dfn variants=\"Lists\">List</dfn> is one.</p>", "list"),
            ("<p>A <dfn>List of Strings</dfn> is one.</p>", "strings"),
            ("<p>The <dfn variants=\"is an Object,is not an Object\">Object type</dfn>.</p>", "object"),
            ("<p><dfn>execution context</dfn></p>", "context"),
            ("<p><dfn>running execution context</dfn></p>", "running"),
            ("<p><dfn>Assert</dfn></p>", "assert"),
            ("<emu-table id=\"table-x\">", "table"),
        ];
        define.iter().for_each(|(text, unit)| terms.define(text, unit));
        terms.define_operation("Call", &["call".to_string()].into());
        let used = |text: &str| terms.used(text).into_iter().collect::<Vec<_>>().join(" ");
        assert_eq!(used("1. Let _x_ be a List of Strings.\n1. Return two Lists."), "list strings");
        assert_eq!(
            used("1. If _x_ is not an Object, use _y_.[[List]], ~List~, *\"a List\"* or |List|."),
            "object"
        );
        assert_eq!(used("1. Set the running\n  execution context to the ListOfThem."), "running");
        assert_eq!(
            used("1. Assert: Execution contexts are the execution context of *true* and *false*."),
            "assert context"
        );
        assert_eq!(
            used(
                "1. [id=\"step-x\"] NOTE: A List.\n1. Do as Call(_f_) does, see <emu-xref href=\"#table-x\"></emu-xref>."
            ),
            "call table"
        );
        assert_eq!(
            used(
                "1. Add the MV of <emu-grammar>List :: a</emu-grammar> × 10 to the <emu-not-ref>List</emu-not-ref>."
            ),
            ""
        );
    }
}
