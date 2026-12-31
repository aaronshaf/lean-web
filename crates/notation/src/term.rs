//! Terms: how the parts of an algorithm are held in memory.
//!
//! The notation, the phrasebook's patterns and the generated Lean all speak about the same trees, so
//! there is one simple type for them: a constructor with its arguments, a list, or a word (a name, a
//! number as it is written, a text). Which constructors exist, and what their arguments are, is said
//! by the notation's parser (`parse.rs`) and checked again when Lean is generated (`lean.rs`).

use std::collections::HashSet;
use std::sync::{LazyLock, Mutex};

/// A constructor's name. Interned, so that comparing two is cheap.
pub type Head = &'static str;

/// Intern a name.
pub fn head(name: &str) -> Head {
    static NAMES: LazyLock<Mutex<HashSet<&'static str>>> = LazyLock::new(Default::default);
    let mut names = NAMES.lock().expect("no panic while interning");
    match names.get(name) {
        Some(known) => known,
        None => {
            let name: &'static str = Box::leak(name.to_string().into_boxed_str());
            names.insert(name);
            name
        }
    }
}

/// A tree of the notation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    /// A constructor and its arguments.
    Node(Head, Vec<Term>),
    /// Zero or more terms of one kind.
    List(Vec<Term>),
    /// A name, a number as written, or a text.
    Word(String),
    /// `$x`, a place to fill, in the patterns of the phrasebook only.
    Meta(String),
}

impl Term {
    /// A constructor with its arguments.
    pub fn node(name: &str, args: impl Into<Vec<Term>>) -> Term {
        Term::Node(head(name), args.into())
    }

    /// A word.
    pub fn word(text: impl Into<String>) -> Term {
        Term::Word(text.into())
    }

    /// Whether this is the constructor `name`.
    pub fn is(&self, name: &str) -> bool {
        matches!(self, Term::Node(head, _) if *head == name)
    }

    /// The arguments of a constructor or the elements of a list.
    pub fn parts(&self) -> &[Term] {
        match self {
            Term::Node(_, parts) | Term::List(parts) => parts,
            Term::Word(_) | Term::Meta(_) => &[],
        }
    }

    /// The places that a pattern has more than once.
    pub fn twice(&self) -> Vec<String> {
        fn places(term: &Term, out: &mut Vec<String>) {
            match term {
                Term::Meta(name) => out.push(name.clone()),
                _ => term.parts().iter().for_each(|part| places(part, out)),
            }
        }
        let mut all = Vec::new();
        places(self, &mut all);
        all.sort();
        let mut twice: Vec<String> = all.windows(2).filter(|w| w[0] == w[1]).map(|w| w[0].clone()).collect();
        twice.dedup();
        twice
    }

    /// The text of a word; empty for anything else.
    pub fn text(&self) -> &str {
        match self {
            Term::Word(text) => text,
            _ => "",
        }
    }

    /// The term with every word changed.
    pub fn map_words(&self, change: &impl Fn(&str) -> String) -> Term {
        match self {
            Term::Node(head, parts) => Term::Node(head, parts.iter().map(|p| p.map_words(change)).collect()),
            Term::List(parts) => Term::List(parts.iter().map(|p| p.map_words(change)).collect()),
            Term::Word(text) => Term::Word(change(text)),
            Term::Meta(_) => self.clone(),
        }
    }

    /// How many nodes, lists and words the term has, itself included.
    pub fn size(&self) -> usize {
        1 + self.parts().iter().map(Term::size).sum::<usize>()
    }

    /// The steps that one line states: `a; b` is two.
    pub fn several(&self) -> &[Term] {
        match self {
            Term::Node("steps", parts) => parts[0].parts(),
            _ => std::slice::from_ref(self),
        }
    }
}

/// What stands for the steps of an algorithm, or for an early error, that is not transcribed yet.
/// The layout keeps its text, and the generated Lean says so (spec 002 FR13).
pub const UNTRANSCRIBED: &str = "untranscribed";

/// What holds the steps that a correction puts in the place of one, and those that a step of a standard says in several sentences:
/// `in one step`. They all have the number of that one.
pub const SEVERAL: &str = "several";

/// Whether a line is a branch that goes on with the “if” in front of it: also where a correction has put one there with others in one step.
pub fn is_else(line: &Line) -> bool {
    let is_one =
        matches!(line.step, Term::Node("elseif" | "elseifthen" | "elseifgoeson" | "else" | "elsedo", _));
    is_one || line.step.is(SEVERAL) && line.body.first().is_some_and(is_else)
}

/// Steps in the order in which they run, each with its place among them, from 0. Those that a correction has put into one step are here one after the other when an “if” in it goes on
/// behind it, or an “else” in it with what is in front: a branch between two of the text belongs to their chain.
pub fn in_chains<'a>(lines: impl IntoIterator<Item = &'a Line>) -> Vec<(usize, &'a Line)> {
    let lines: Vec<&Line> = lines.into_iter().collect();
    let mut out = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let goes_on =
            line.step.is(SEVERAL) && (is_else(line) || lines.get(i + 1).is_some_and(|next| is_else(next)));
        match goes_on {
            true => out.extend(in_chains(&line.body).into_iter().map(|(_, inner)| (i, inner))),
            false => out.push((i, line)),
        }
    }
    out
}

/// What holds the steps that the generated Lean has in front of an algorithm's: those that give a parameter its default value. It is
/// the last line, so that the others keep their numbers.
pub const BEFORE: &str = "before";

/// What stands for an optional argument that is not given, in front of one that is: `~not given~`.
pub const NOT_GIVEN: &str = "not given";

/// Whether the steps of an algorithm are not transcribed yet.
pub fn untranscribed(steps: &[Line]) -> bool {
    matches!(steps, [line] if line.step.is(UNTRANSCRIBED))
}

/// One line of an algorithm: a step, and the steps under it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Line {
    /// The id other text refers to the step by (`[id="step-…"]`), without markup.
    pub label: Option<String>,

    /// What the line states: a simple step, or the head of a block.
    pub step: Term,
    /// The steps under it, when the line opens a block.
    pub body: Vec<Line>,
}

impl Line {
    /// A step with nothing under it.
    pub fn of(step: Term) -> Line {
        Line { label: None, step, body: vec![] }
    }

    /// Whether it is only a step.
    pub fn is_plain(&self) -> bool {
        self.label.is_none() && self.body.is_empty()
    }

    /// The line with its step changed, and those under it.
    pub fn map_steps(&self, change: &impl Fn(&Term) -> Term) -> Line {
        Line {
            label: self.label.clone(),
            step: change(&self.step),
            body: self.body.iter().map(|line| line.map_steps(change)).collect(),
        }
    }

    /// The line with every word changed, and those under it.
    pub fn map_words(&self, change: &impl Fn(&str) -> String) -> Line {
        Line {
            label: self.label.clone(),
            step: self.step.map_words(change),
            body: self.body.iter().map(|line| line.map_words(change)).collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR1: names are shared, so equal constructors are the same pointer.
    #[test]
    fn heads_are_interned() {
        assert!(std::ptr::eq(head("listLength"), head(&String::from("listLength"))));
    }

    /// spec 010 FR3: the size counts every part, which is what words of a layout are keyed by.
    #[test]
    fn size_counts_every_part() {
        let t = Term::node("call", vec![Term::word("F"), Term::List(vec![Term::word("x"), Term::word("y")])]);
        assert_eq!(t.size(), 5);
    }
}
