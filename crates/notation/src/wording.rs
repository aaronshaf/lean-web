//! What each part of a sentence says, from what the reader kept while it read (`trace.rs`): the wordings that a dictionary has
//! (`dictionary.rs`), and with which of them a step is printed back.
//!
//! A reading is put together from others. The words around those are its wording, and what it means with a place for each of them is the
//! meaning. Two things make that less simple:
//!
//! - One thing that is said of several others is read with each of them: “either _a_ or _b_ is null” as “_a_ is null” and “_b_ is null”. The words
//!   of such a part do not stand beside each other, so its own parts are taken in its place: `$a is $c or $b is $c` is “either $a or $b is $c”.
//! - A sentence with “it” is read with the name in its place. That part has no words, and the wording says so: “its ⟦size⟧ {$a is not named}”.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};
use notation::prose::{Kind, LinkFrom, Mark, Token};

use crate::dictionary::{Said, Wording, letters, name};
use crate::phrase::ROWS;
use crate::print;
use crate::read::finished;
use crate::term::Term;
use crate::trace::{self, Cost, Part};
use crate::vocabulary::Vocabulary;

/// Where the words of a reading are in the sentence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    /// All of them, beside each other.
    Here(usize, usize),
    /// None: they were put there to read it.
    Nowhere,
    /// Some of them, or with others in between.
    Apart,
}

/// A part of a sentence that was read.
struct Read {
    /// The category of its phrases, by the row.
    row: usize,
    term: Term,
    cost: Cost,
    place: Place,
}

/// Reads off what a sentence says.
pub struct Sayer<'a> {
    /// The words of the sentence, as the text writes them.
    pub tokens: &'a [Token],
    /// Where each of the words that were read stands in the sentence, if it does.
    pub origin: &'a [Option<usize>],
    pub vocabulary: &'a Vocabulary,
}

/// A word of a wording, with the tokens of the sentence that it stands for.
struct Word {
    token: Token,
    from: usize,
    to: usize,
    /// Whether it is the place of a part that was read, which has its own links.
    is_read: bool,
}

fn occurs(part: &Term, term: &Term) -> bool {
    part == term || term.parts().iter().any(|inner| occurs(part, inner))
}

/// A term with a place for each of some parts, wherever it has them.
fn without(term: &Term, parts: &[(Term, String)]) -> Term {
    if let Some((_, letters)) = parts.iter().find(|(part, _)| part == term) {
        return Term::Meta(letters.clone());
    }
    match term {
        Term::Node(head, inner) => Term::Node(head, inner.iter().map(|part| without(part, parts)).collect()),
        Term::List(inner) => Term::List(inner.iter().map(|part| without(part, parts)).collect()),
        other => other.clone(),
    }
}

/// Whether the first parts of these terms are names that a step or a closure gives to something.
fn gives_a_name(head: &str) -> bool {
    matches!(head, "let" | "lets" | "param" | "letorjump" | "ifthrows" | "catch")
        || head.starts_with("foreach")
}

/// A term with a place where a name was. The name of an alias is one only where a step gives it: anywhere else the alias is a part.
fn with_a_place(term: &Term, name: &str, letters: &str, is_alias: bool) -> Term {
    let place = || Term::Meta(letters.to_string());
    let is_name = |term: &Term| matches!(term, Term::Word(text) if text == name);
    match term {
        Term::Word(_) if is_name(term) && !is_alias => place(),
        // What the notation shows as its name alone can only be a part: `0`, `vertical`.
        Term::Node("var" | "math", _) => term.clone(),
        // `#max(0, x)` for “`max`(0, _x_)” is one of the operations that the notation has: its name can be no other.
        Term::Node(head @ ("prim" | "pred"), inner) if is_name(&inner[0]) => {
            let rest = inner[1..].iter().map(|part| with_a_place(part, name, letters, is_alias));
            Term::Node(head, std::iter::once(inner[0].clone()).chain(rest).collect())
        }
        Term::Node(head, inner) => {
            let one = |part: &Term| match part {
                part if is_name(part) && (!is_alias || gives_a_name(head)) => place(),
                Term::List(names)
                    if is_alias && matches!(*head, "lets" | "foreachtuple") && names.iter().any(is_name) =>
                {
                    let all = names.iter().map(|one| if is_name(one) { place() } else { one.clone() });
                    Term::List(all.collect())
                }
                part => with_a_place(part, name, letters, is_alias),
            };
            Term::Node(head, inner.iter().map(one).collect())
        }
        Term::List(inner) => {
            Term::List(inner.iter().map(|part| with_a_place(part, name, letters, is_alias)).collect())
        }
        other => other.clone(),
    }
}

impl Sayer<'_> {
    /// How a sentence says a term, which is what a reading of it in this category with this cost gave.
    pub fn sentence(&self, category: &str, term: &Term, cost: Cost) -> Result<Said> {
        let row = ROWS.iter().position(|row| row[0] == category).expect("one of the categories");
        self.said(&Read { row, term: term.clone(), cost, place: Place::Here(0, self.tokens.len()) })
    }

    /// Where some tokens of a reader stand in the sentence.
    fn place(&self, reader: usize, at: usize, end: usize) -> Place {
        let mut places: Vec<Option<usize>> = (at..end).map(Some).collect();
        let mut asked = Some(reader);
        while let Some(reader) = asked {
            asked = trace::source(reader, |source| {
                let origin = if source.asked_by.is_none() { self.origin } else { &source.origin };
                places
                    .iter_mut()
                    .for_each(|place| *place = place.and_then(|at| origin.get(at).copied().flatten()));
                source.asked_by
            });
        }
        match places.first().copied().flatten() {
            _ if places.iter().all(Option::is_none) => Place::Nowhere,
            Some(from) if places.iter().enumerate().all(|(i, place)| *place == Some(from + i)) => {
                Place::Here(from, from + places.len())
            }
            _ => Place::Apart,
        }
    }

    fn read(&self, Part { reader, row, at, nth }: Part) -> Result<Read> {
        let read = trace::source(reader, |source| {
            source.known.get(&(row, at)).and_then(|known| known.get(nth).cloned())
        });
        let read = read.context("a part that nobody has read")?;
        Ok(Read {
            row,
            term: finished(self.vocabulary, &read.term),
            cost: read.cost,
            place: self.place(reader, at, read.end),
        })
    }

    /// The parts of a reading with the places of their words in it, and what it has without any words for it. A part whose words do not stand
    /// beside each other has its own parts in its place, and so has one that the term does not have: some words change what they are about.
    fn parts(&self, whole: &Read) -> Result<(Vec<Read>, Vec<Term>)> {
        let Place::Here(start, end) = whole.place else {
            bail!("a reading whose words are not in the sentence")
        };
        let (mut out, mut unnamed): (Vec<Read>, Vec<Term>) = (Vec::new(), Vec::new());
        let mut open = trace::parts(whole.cost);
        open.reverse();
        while let Some(part) = open.pop() {
            let mut read = self.read(part)?;
            // “⟦Remove⟧ _x_ and append the result to _y_”: what a step does is a value there.
            if let Term::Node("perform", call) = &read.term
                && !occurs(&read.term, &whole.term)
                && occurs(&call[0], &whole.term)
            {
                read.term = call[0].clone();
            }
            let is_there = occurs(&read.term, &whole.term) && read.term != whole.term;
            let is_free = |from: usize, to: usize| {
                start <= from
                    && to <= end
                    && out
                        .iter()
                        .all(|other: &Read| matches!(other.place, Place::Here(a, b) if to <= a || b <= from))
            };
            match read.place {
                // “_x_'s ⟦relevant global object's associated `Document`⟧”: with one link they are one thing.
                Place::Here(from, to) if self.has_part_of_a_link(from, to) => {
                    open.extend(trace::parts(read.cost).into_iter().rev())
                }
                Place::Here(from, to) if is_there && is_free(from, to) => out.push(read),
                // Another part has said it already.
                Place::Here(from, to)
                    if out.iter().any(|other| other.place == read.place) && (from, to) != (start, end) => {}
                Place::Nowhere if is_there => unnamed.push(read.term),
                _ => open.extend(trace::parts(read.cost).into_iter().rev()),
            }
        }
        out.sort_by_key(|part| if let Place::Here(from, _) = part.place { from } else { 0 });
        Ok((out, unnamed))
    }

    /// Whether a link has a part of these words and others besides them. One that has all of them and more is about what they are a part of.
    fn has_part_of_a_link(&self, from: usize, to: usize) -> bool {
        let links = self
            .tokens
            .iter()
            .enumerate()
            .filter_map(|(at, token)| Some((at, at + token.link.as_ref()?.len)));
        links.into_iter().any(|(start, end)| {
            from < start && start < to && to < end || start < from && from < end && end < to
        })
    }

    fn as_a_step(&self, read: &Read) -> Term {
        match ROWS[read.row][0] == "step"
            && matches!(
                read.term,
                Term::Node("call" | "try" | "bang" | "internal" | "method" | "apply" | "sdo", _)
            ) {
            true => Term::node("perform", vec![read.term.clone()]),
            false => read.term.clone(),
        }
    }

    fn said(&self, whole: &Read) -> Result<Said> {
        let Place::Here(from, to) = whole.place else {
            bail!("a reading whose words are not in the sentence")
        };
        if to == from + 1
            && name(&whole.term).is_some_and(|kind| kind == self.tokens[from].kind)
            && self.tokens[from].link.is_none()
        {
            return Ok(Said::Name);
        }
        // “⟦Remove⟧ _x_ and append the result to _y_”: a step does it, and another one takes what it gives.
        let whole = &Read { term: self.as_a_step(whole), ..*whole };
        let (read, missing) = self.parts(whole)?;
        let mut parts: Vec<(Term, String)> = Vec::new();
        let mut inner: BTreeMap<String, Said> = BTreeMap::new();
        let mut words: Vec<Word> = Vec::new();
        let own = |words: &mut Vec<Word>, from: usize, to: usize| {
            words.extend((from..to).map(|at| Word {
                token: Token { link: None, ..self.tokens[at].clone() },
                from: at,
                to: at + 1,
                is_read: false,
            }));
        };
        let mut give = |parts: &mut Vec<(Term, String)>, term: &Term, said: Said| -> Result<String> {
            let Some((_, letters)) = parts.iter().find(|(known, _)| known == term) else {
                let letters = letters(parts.len());
                parts.push((term.clone(), letters.clone()));
                inner.insert(letters.clone(), said);
                return Ok(letters);
            };
            ensure!(inner.get(letters) == Some(&said), "one thing in other words: {}", print::any(term));
            Ok(letters.clone())
        };
        let mut at = from;
        for part in &read {
            let Place::Here(start, end) = part.place else { continue };
            own(&mut words, at, start);
            let letters = give(&mut parts, &part.term, self.said(part)?)?;
            let token = Token {
                kind: Kind::Plain(format!("${letters}")),
                space: self.tokens[start].space,
                link: None,
            };
            words.push(Word { token, from: start, to: end, is_read: true });
            at = end;
        }
        own(&mut words, at, to);
        // With a link the words are about one thing, and have its name.
        let is_linked = |start: usize| {
            (from..to).any(|at| {
                self.tokens[at].link.as_ref().is_some_and(|link| at <= start && start < at + link.len)
            })
        };
        // An alias or a string that the words have themselves is a part too.
        for Word { token, from, .. } in &mut words {
            let term = match &token.kind {
                Kind::Marked(Mark::Alias, text) => Term::node("var", vec![Term::word(text.clone())]),
                Kind::Marked(Mark::Str, text) if !is_linked(*from) => {
                    Term::node("string", vec![Term::word(text.clone())])
                }
                _ => continue,
            };
            // “Let _constraints_ be the method's first argument.” (Media Capture “Methods”): a name that a step gives is no part.
            let is_given = matches!(&token.kind, Kind::Marked(Mark::Alias, text) if with_a_place(&whole.term, text, "a", true) != whole.term);
            let is_known = parts.iter().any(|(known, _)| *known == term);
            if (occurs(&term, &without(&whole.term, &parts)) || is_known && !is_given)
                && name(&term).as_ref() == Some(&token.kind)
            {
                let letters = give(&mut parts, &term, Said::Name)?;
                token.kind = Kind::Plain(format!("${letters}"));
            }
        }
        let mut unnamed = Vec::new();
        for term in missing {
            if !parts.iter().any(|(known, _)| *known == term) && occurs(&term, &without(&whole.term, &parts))
            {
                parts.push((term, letters(parts.len())));
                unnamed.push(parts.last().expect("just added").1.clone());
            }
        }
        let mut meaning = without(&whole.term, &parts);
        // The other names that stand in a mark: “Let _$a_ be $b”, “$a.[[$b]]”.
        let mut count = parts.len();
        for i in 0..words.len() {
            let (Kind::Marked(mark, text), start) = (words[i].token.kind.clone(), words[i].from) else {
                continue;
            };
            if text.starts_with('$')
                || is_linked(start)
                || !matches!(mark, Mark::Alias | Mark::Field | Mark::Str | Mark::Code | Mark::Enum)
            {
                continue;
            }
            let changed = with_a_place(&meaning, &text, &letters(count), mark == Mark::Alias);
            if changed == meaning {
                continue;
            }
            meaning = changed;
            for Word { token, from, .. } in &mut words {
                if token.kind == Kind::Marked(mark, text.clone()) && !is_linked(*from) {
                    token.kind = Kind::Marked(mark, format!("${}", letters(count)));
                }
            }
            count += 1;
        }
        let words = self.with_links(words, from, to)?;
        Ok(Said::Words(Wording { category: ROWS[whole.row][0], meaning, words, unnamed }, inner))
    }

    /// The words with the links that are whole in them. One that starts in a part and ends behind it is the wording's, and one that is whole in a
    /// part is the part's.
    fn with_links(&self, words: Vec<Word>, from: usize, to: usize) -> Result<Vec<Token>> {
        let mut out: Vec<Token> = words.iter().map(|word| word.token.clone()).collect();
        for at in from..to {
            let Some(link) = &self.tokens[at].link else { continue };
            let end = (at + link.len).min(self.tokens.len());
            let (i, word) = words
                .iter()
                .enumerate()
                .find(|(_, word)| word.from <= at && at < word.to)
                .expect("every token is in one");
            if end > to || word.is_read && end <= word.to {
                continue;
            }
            if word.from != at {
                bail!("a link starts in one part and ends in another");
            }
            let len = words[i..].iter().take_while(|word| word.from < end).count();
            out[i].link = Some(LinkFrom { target: link.target.clone(), len });
        }
        if let Some(first) = out.first_mut() {
            first.space = false;
        }
        Ok(out)
    }
}
