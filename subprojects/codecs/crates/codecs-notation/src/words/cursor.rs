//! Going through the signs of a sentence: phrases, expressions, parentheses, and where the sentence ends.

use crate::parse;
use crate::signs::Sign;
use crate::tree::Expr;
use crate::words::Words;
use crate::words::phrases::{NONE, Phrases};

/// Where a phrase ends that begins at this place among some words. The words of a phrase have a space between them; `a|b` is one of several,
/// and one with `?` behind it can be missing.
pub fn behind<'w>(at: usize, phrase: &str, word: impl Fn(usize) -> Option<&'w str>) -> Option<usize> {
    let mut at = at;
    for own in phrase.split(' ') {
        let (own, is_needed) = match own.strip_suffix('?') {
            Some(own) if !own.is_empty() => (own, false),
            _ => (own, true),
        };
        if word(at).is_some_and(|word| own.split('|').any(|own| own == word)) {
            at += 1;
        } else if is_needed {
            return None;
        }
    }
    Some(at)
}

pub struct Reader<'a> {
    pub signs: &'a [Sign],
    pub at: usize,
    pub phrases: &'a Phrases,
}

impl<'a> Reader<'a> {
    /// At the first sign, without phrases of the text.
    pub fn new(signs: &'a [Sign]) -> Reader<'a> {
        Reader { signs, at: 0, phrases: &NONE }
    }
}

impl Reader<'_> {
    pub fn next(&self) -> Option<&str> {
        self.signs.get(self.at).map(|sign| &*sign.text)
    }

    pub fn is(&self, text: &str) -> bool {
        self.next() == Some(text)
    }

    pub fn is_at(&self, at: usize, phrase: &str) -> bool {
        self.behind(at, phrase).is_some()
    }

    fn behind(&self, at: usize, phrase: &str) -> Option<usize> {
        behind(at, phrase, |at| self.signs.get(at).map(|sign| &*sign.text))
    }

    /// Take a phrase when it is next.
    pub fn takes(&mut self, phrase: &str) -> Option<Words> {
        let end = self.behind(self.at, phrase)?;
        Some(self.up_to(end))
    }

    /// Where a phrase of the text ends that has this name and begins at a place.
    pub fn behind_named(&self, at: usize, name: &str) -> Option<usize> {
        self.phrases.behind(name, at, |at| self.signs.get(at).map(|sign| &*sign.text))
    }

    /// Take a phrase of the text by its name when it is next.
    pub fn takes_named(&mut self, name: &str) -> Option<Words> {
        let end = self.behind_named(self.at, name)?;
        Some(self.up_to(end))
    }

    pub fn one_of(&mut self, all: &[&str]) -> Option<Words> {
        all.iter().find_map(|phrase| self.takes(phrase))
    }

    /// The signs from here up to a place.
    pub fn up_to(&mut self, end: usize) -> Words {
        let words = self.signs[self.at..end].iter().map(|sign| sign.text.clone()).collect();
        self.at = end;
        words
    }

    /// Try something, and be where one was before when it fails.
    pub fn attempt<T>(&mut self, read: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        let start = self.at;
        let own = read(self);
        if own.is_none() {
            self.at = start;
        }
        own
    }

    pub fn expression(&mut self) -> Option<Expr> {
        let (own, end) = parse::in_words(self.signs, self.at).ok()?;
        self.at = end;
        Some(own)
    }

    /// A variable, or a part of an array.
    pub fn place(&mut self) -> Option<Expr> {
        self.attempt(|own| own.expression().filter(|own| own.base().is_some()))
    }

    /// The names that the words begin with: `a`, `a[ i ] and b`, `a, b, c`. A letter that makes a family of names one array stands behind each as its index.
    pub fn names_first(&mut self) -> Option<Vec<String>> {
        let mut all = vec![self.place()?.base()?.to_string()];
        while let Some(more) = self.attempt(|own| {
            own.one_of(&[", and|or", ",", "and|or"])?;
            Some(own.place()?.base()?.to_string())
        }) {
            all.push(more);
        }
        Some(all)
    }

    /// Where the parenthesis that opens here closes.
    pub fn closes(&self) -> Option<usize> {
        let mut depth = 0;
        let closes = |sign: &Sign| {
            match &*sign.text {
                "(" => depth += 1,
                ")" => depth -= 1,
                _ => {}
            }
            depth == 0
        };
        Some(self.at + self.signs[self.at..].iter().position(closes)? + 1)
    }

    /// Remarks in parentheses.
    pub fn aside(&mut self) -> Words {
        let mut words = Vec::new();
        while self.is("(") {
            let Some(end) = self.closes() else { break };
            words.extend(self.up_to(end));
        }
        words
    }

    /// Where the sentence that begins at a place ends, without its last sign.
    pub fn end(&self, start: usize) -> usize {
        let mut depth = 0;
        for at in start..self.signs.len() {
            match &*self.signs[at].text {
                "(" => depth += 1,
                ")" => depth -= 1,
                "." if depth <= 0 => {
                    // `i.e.` has points inside of it.
                    let is_letter = |sign: &Sign| {
                        sign.joined && matches!(sign.text.as_bytes(), [c] if c.is_ascii_alphabetic())
                    };
                    let is_short = at > 0 && is_letter(&self.signs[at - 1]);
                    let next = self.signs.get(at + 1);
                    if !is_short && next.is_none_or(|sign| !sign.joined) {
                        return at;
                    }
                }
                _ => {}
            }
        }
        self.signs.len()
    }

    /// Where one of these phrases is next, before the sentence ends, and outside of parentheses.
    pub fn find(&self, all: &[&str]) -> Option<usize> {
        let mut depth = 0;
        for at in self.at..self.end(self.at) {
            match &*self.signs[at].text {
                "(" => depth += 1,
                ")" => depth -= 1,
                _ if depth == 0 && all.iter().any(|phrase| self.is_at(at, phrase)) => return Some(at),
                _ => {}
            }
        }
        None
    }

    /// `[section 1.2][]`: its number.
    pub fn section(&mut self) -> Option<String> {
        let number = section(self.next()?)?;
        self.at += 1;
        Some(number)
    }
}

/// The number in a link to a section.
pub fn section(sign: &str) -> Option<String> {
    let own = sign.strip_prefix('[')?.strip_suffix(']')?;
    Some(own.strip_prefix("section ").or_else(|| own.strip_prefix("Section "))?.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::signs::{Form, Piece};

    /// spec 068 FR21: a phrase has words that can be missing and words of which one is there.
    #[test]
    fn phrases_have_choices() {
        let ends = |text: &str, phrase: &str| {
            let words: Vec<&str> = text.split(' ').collect();
            behind(0, phrase, |at| words.get(at).copied())
        };
        for (text, phrase, end) in [
            ("is set equal to 3", "is|are both? set equal? to", Some(4)),
            ("are both set to 3", "is|are both? set equal? to", Some(4)),
            ("is equal to 3", "is|are both? set equal? to", None),
            ("then", "then ,?", Some(1)),
            ("", "then", None),
            // Only a word has a question mark behind it.
            ("? a", "? a", Some(2)),
        ] {
            assert_eq!(ends(text, phrase), end, "{text}");
        }
    }

    /// spec 068 FR21: a sentence ends at its point, not at that of a number or of an abbreviation, and not inside of parentheses.
    #[test]
    fn sentences_end_at_their_points() {
        for (text, end) in [
            ("a is 1. b is 2.", "a is 1"),
            ("a is b (that is so. always). c", "a is b ( that is so . always )"),
            ("a, i.e. b, is 1.5 now. c", "a , i . e . b , is 1 . 5 now"),
            ("a is so", "a is so"),
        ] {
            let piece = Piece::cut(text, Form::Words, 1).unwrap();
            let mut reader = Reader::new(&piece.signs);
            let at = reader.end(0);
            assert_eq!(reader.up_to(at).join(" "), end, "{text}");
        }
    }
}
