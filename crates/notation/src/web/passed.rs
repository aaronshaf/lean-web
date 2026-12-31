//! Words that a phrase passes over (spec 020 FR1): “push a ⟦copy of⟧ _input_” that pushes _input_.
//!
//! A link in the words of a step leads to a definition. When that is an operation, the meaning of the words has to come to it, or whoever wrote the phrase has not seen the word: the
//! round trip prints the sentence back all the same, for the words are in the phrase. So every wording of a text's dictionary is held against the links that it has. A link to a condition
//! counts where the words ask, “_x_ is a ⟦slot⟧”, and not where they only say what something is, “the ⟦slot⟧'s name”. One to a section, a property or an element means that thing,
//! whatever operation the first sentence about it has: “If _node_ is a ⟦`textPath`⟧ node” calls nothing of the section of that element.
//!
//! Some meanings are right without the call: a boundary point is the List `« node, offset »`. `passed-over.txt` beside the transcription says why, once for all meanings that it is true of:
//!
//! ```text
//! ABoundaryPoint: a boundary point is the List of its node and its offset, and these steps write one
//!   set $a.[[start]] = « $b, $c »
//! ```
//!
//! `web passed` prints those without a reason in this form. A line that is about nothing any more is refused. A meaning that calls an operation which nobody has written yet waits for that
//! one, whose steps say whether it comes to what the link means.

use super::*;
use crate::calls::Sort;
use crate::clauses::names_in;
use crate::dictionary::{Dictionary, PassedOver};

/// The reasons of a text.
pub const FILE: &str = "passed-over.txt";

/// The definitions that words of the notation stand for: “contains” is `x contains i`, and “the first item for which” is `the i in x satisfying (…)`.
const IN_THE_NOTATION: &[(&str, &[&str])] = &[
    ("IsAnItemOf", &["contains", "some", "every", "oneof", "the", "all"]),
    ("HasNoItems", &["isempty", "listlength"]),
    ("SizeOf", &["listlength"]),
    ("StringLength", &["stringlength"]),
    ("CloneOf", &["copy"]),
    ("RemoveItemsThat", &["remove", "removefirst", "removelast"]),
    ("RemoveEntriesThat", &["remove"]),
    ("MapSet", &["set"]),
    ("MapHas", &["exists"]),
    ("AddToSet", &["append", "add"]),
    ("Emptied", &["set"]),
    ("ClearAMap", &["set"]),
    ("EnqueueIn", &["append"]),
    ("Concatenate", &["stringconcat"]),
    ("TheRange", &["integersfromto"]),
    ("TheExclusiveRange", &["integersfromto"]),
    ("Implements", &["isa"]),
];

/// Whether a word of the notation in a term stands for a definition.
fn is_in_the_notation(term: &Term, operation: &str) -> bool {
    fn has(term: &Term, words: &[&str]) -> bool {
        let is_one = match term {
            Term::Node("prim" | "pred" | "act", parts) => {
                words.contains(&parts[0].text().to_ascii_lowercase().as_str())
            }
            Term::Node(head, _) => words.contains(head),
            _ => false,
        };
        is_one || term.parts().iter().any(|part| has(part, words))
    }
    IN_THE_NOTATION.iter().any(|(name, words)| *name == operation && has(term, words))
}

/// The wordings of a text's dictionary that pass over what one of their links leads to.
pub fn all(
    name: &str,
    words: &Vocabulary,
    defined: &names::Names,
    dictionary: &Dictionary,
    is_a_thing: impl Fn(&str) -> bool,
) -> Vec<PassedOver> {
    let called = |target: &str, linked: &str| {
        // “an ⟦SVGNumber⟧ object”: the link means the interface, whatever steps stand in its section (SVG 2 §8.15).
        if words.interface_named(linked).is_some() {
            return None;
        }
        let target = match target.strip_prefix('#') {
            Some(id) => format!("{name}#{id}"),
            None => target.to_string(),
        };
        if is_a_thing(&target) {
            return None;
        }
        match words.meaning(&target) {
            Some(Meaning::Operation(op)) if defined.has(&op.name) => Some((op.name.clone(), false)),
            Some(Meaning::Condition(op)) if defined.has(&op.name) => Some((op.name.clone(), true)),
            _ => None,
        }
    };
    let calls = |meaning: &Term| {
        let mut called = BTreeSet::new();
        names_in(meaning, &mut called);
        called
    };
    let comes_to = |meaning: &Term, operation: &str| {
        defined.comes_to(&calls(meaning), operation) || is_in_the_notation(meaning, operation)
    };
    let waits = |meaning: &Term| {
        calls(meaning).iter().any(|name| name.0 == Sort::Operation && !defined.is_defined(name))
    };
    dictionary.passed_over(called, comes_to, waits)
}

/// The operations and meanings with a reason. A reason is a line, and the meanings stand under it.
fn reasons(text: &str) -> Result<BTreeMap<(String, String), String>> {
    let mut out = BTreeMap::new();
    let mut last: Option<(String, String)> = None;
    for line in text.lines().filter(|line| !line.is_empty() && !line.starts_with("# ")) {
        match line.strip_prefix("  ") {
            None => {
                let (operation, why) =
                    line.split_once(": ").with_context(|| format!("no operation with a reason: {line}"))?;
                last = Some((operation.to_string(), why.to_string()));
            }
            Some(meaning) => {
                let (operation, why) =
                    last.clone().with_context(|| format!("nothing gives a reason for {meaning}"))?;
                ensure!(
                    out.insert((operation, meaning.to_string()), why).is_none(),
                    "it is there twice: {meaning}"
                );
            }
        }
    }
    Ok(out)
}

/// What is wrong: a wording without a reason, and a reason without a wording. One that waits for an operation needs no reason until that is written, and may have one.
pub fn wrong(data: &Path, found: &[PassedOver]) -> Result<Vec<String>> {
    let path = data.join(FILE);
    let text = if path.is_file() { edition::read(&path)? } else { String::new() };
    let reasons = reasons(&text).with_context(|| format!("in {}", path.display()))?;
    let of = |one: &PassedOver| (one.operation.clone(), one.meaning.clone());
    let without = found.iter().filter(|one| !one.waits && !reasons.contains_key(&of(one))).map(|one| {
        format!(
            "the words link to {}, and nothing in what they mean here calls it: “{}” is `{}`. Call it, or say in {FILE} why not",
            one.operation, one.words, one.meaning
        )
    });
    let known: BTreeSet<(String, String)> = found.iter().map(of).collect();
    let stale = reasons.keys().filter(|key| !known.contains(key));
    let stale = stale.map(|(operation, meaning)| {
        format!(
            "{FILE} has a reason for `{meaning}`, which does not pass over {operation}: take the line out"
        )
    });
    Ok(without.chain(stale).collect())
}

/// Those without a reason in the form of the file, each operation once.
pub fn show(data: &Path, found: &[PassedOver]) -> Result<String> {
    let path = data.join(FILE);
    let known = if path.is_file() { reasons(&edition::read(&path)?)? } else { BTreeMap::new() };
    let mut of: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let has_one = |one: &PassedOver| known.contains_key(&(one.operation.clone(), one.meaning.clone()));
    for one in found.iter().filter(|one| !one.waits && !has_one(one)) {
        of.entry(&one.operation).or_default().insert(&one.meaning);
    }
    let show = |(operation, meanings): (&str, BTreeSet<&str>)| {
        let meanings: String = meanings.into_iter().map(|meaning| format!("  {meaning}\n")).collect();
        format!("{operation}: \n{meanings}")
    };
    Ok(of.into_iter().map(show).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn one(operation: &str, meaning: &str) -> PassedOver {
        let (operation, meaning) = (operation.to_string(), meaning.to_string());
        PassedOver { operation, meaning, words: "words".to_string(), waits: false }
    }

    /// spec 020 FR1: a wording that passes over a link needs a reason, a reason holds for the meanings under it, and one that is about nothing is refused.
    #[test]
    fn what_is_passed_over_has_a_reason() {
        let directory = std::env::temp_dir().join(format!("passed-over-{}", std::process::id()));
        std::fs::create_dir_all(&directory).expect("a directory");
        let mut found = vec![one("CopyOf", "perform Push($a, $b)"), one("Pair", "return « $a, $b »")];
        assert_eq!(wrong(&directory, &found).expect("no file is no reason").len(), 2);
        let write = |text: &str| std::fs::write(directory.join(FILE), text).expect("a file");
        write("# Why.\nPair: it is a List\n  return « $a, $b »\n  return $a\n");
        let messages = wrong(&directory, &found).expect("the file reads");
        assert_eq!(messages.len(), 2, "{messages:?}");
        assert!(messages[0].contains("CopyOf") && messages[1].contains("take the line out"), "{messages:?}");
        assert_eq!(show(&directory, &found).expect("the file reads"), "CopyOf: \n  perform Push($a, $b)\n");
        // One that calls what nobody has written yet waits for that, with a reason or without one.
        found.iter_mut().for_each(|one| one.waits = true);
        write("Pair: it is a List\n  return « $a, $b »\n");
        assert!(wrong(&directory, &found).expect("the file reads").is_empty());
        assert_eq!(show(&directory, &found).expect("the file reads"), "");
        write("  return $a\n");
        assert!(wrong(&directory, &found).is_err(), "a meaning without a reason");
        std::fs::remove_dir_all(&directory).expect("it goes");
    }
}
