//! Reading the standard's prose with the phrasebook: words to terms.
//!
//! This is the phrasebook used backwards. It gives a first draft when a clause is transcribed; what
//! it gives is not trusted. The notation that is committed is, and it is checked by printing
//! (`check.rs`).
//!
//! The phrases are a grammar whose categories are levels of precedence (`phrase::ROWS`). A phrase
//! that ends in a place, such as “the substring of S from i to $b”, takes as much as that place can
//! hold: nothing of the same row can follow it unless it could not be a part of the place.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

use anyhow::{Result, ensure};

use crate::names::Names;
use crate::phrase::{Join, Part, Phrase, Phrasebook, Piece, ROWS, mark_of, same, schema_named};
use crate::prose::{self, Kind, Token};
use crate::term::Term;

/// What the places of a pattern were found to be.
type Found = Vec<(String, Term)>;

/// For each row of categories, the level of the widest place that is open at the end of a reading:
/// something of the row can only follow at a narrower one. `CLOSED` where nothing is open.
type Open = [u8; ROWS.len()];

const CLOSED: Open = [u8::MAX; ROWS.len()];

/// A term read from some tokens: where it ends, what it is, how narrow its category is, and what is
/// open at its end.
#[derive(Clone)]
struct Read {
    end: usize,
    term: Term,
    level: usize,
    open: Open,
}

/// More readings than this for one place mean the phrasebook is too loose. The line is refused then:
/// those that were not looked at could be others that fit.
const READINGS: usize = 400;

/// Reads one line of prose.
struct Reader<'a> {
    book: &'a Phrasebook,
    names: &'a Names,
    tokens: Vec<Token>,
    /// Readings by row of categories and place.
    known: RefCell<HashMap<(usize, usize), Readings>>,
    /// Whether a place had more than `READINGS`.
    too_many: Cell<bool>,
}

type Readings = Rc<Vec<Read>>;

/// The row of a category, and its level in it.
fn row_of(category: &str) -> Option<(usize, usize)> {
    ROWS.iter().enumerate().find_map(|(r, row)| row.iter().position(|c| *c == category).map(|at| (r, at)))
}

/// The readings of a text as a category. More than one means that the phrasebook is ambiguous there.
pub fn read(book: &Phrasebook, names: &Names, category: &str, text: &str) -> Result<Vec<Term>> {
    let (known, too_many) = Default::default();
    let reader = Reader { book, names, tokens: prose::tokens(text), known, too_many };
    let end = reader.tokens.len();
    let mut out: Vec<Term> = Vec::new();
    if category == "line"
        && let Some(claim) = text.strip_prefix("Assert: ").and_then(|t| t.strip_suffix('.'))
        && book.claims.iter().any(|known| known == claim)
    {
        return Ok(vec![Term::node("claim", vec![Term::word(claim)])]);
    }
    for read in reader.readings(category, 0, true).iter().filter(|r| r.end == end) {
        if !out.contains(&read.term) && sensible(&read.term) {
            out.push(read.term.clone());
        }
    }
    ensure!(!reader.too_many.get(), "more than {READINGS} readings of a part as {category}: {text}");
    Ok(out)
}

/// Whether a reading says something in the way the notation says it: a value is compared with `is`,
/// not with a type, and what a field holds is not applied.
fn sensible(term: &Term) -> bool {
    let is_value = |t: &Term| t.is("tvalue");
    let odd = match term {
        Term::Node("isa", parts) => {
            is_value(&parts[1])
                || (parts[1].is("teither") && parts[1].parts()[0].parts().iter().all(is_value))
        }
        Term::Node("apply", parts) => parts[0].is("field"),
        // “either a or b” has two sides.
        Term::Node("teither" | "and" | "or", parts) => parts[0].parts().len() < 2,
        Term::Node("isoneof", parts) => parts[1].parts().len() < 2,
        _ => false,
    };
    !odd && term.parts().iter().all(sensible)
}

/// What is open at the end of a phrase whose last part has the category and is open itself.
fn opened(category: &str, inner: Open) -> Open {
    let mut open = inner;
    if let Some((row, level)) = row_of(category) {
        open[row] = open[row].min(u8::try_from(level).expect("a row is short"));
    }
    open
}

impl Reader<'_> {
    /// The readings of a category at a token. Unless they are `last` in their phrase, something can
    /// follow them.
    fn readings(&self, category: &str, at: usize, last: bool) -> Vec<Read> {
        let Some((row, level)) = row_of(category) else { return vec![] };
        let all = self.row(row, at);
        all.iter()
            .filter(|r| r.level >= level && (last || usize::from(r.open[row]) >= level))
            .cloned()
            .collect()
    }

    /// The readings of a row of categories at a token: first the phrases that do not start with a
    /// part of the same row, then, again and again, those that start with one already read.
    fn row(&self, row: usize, at: usize) -> Readings {
        let key = (row, at);
        if let Some(known) = self.known.borrow().get(&key) {
            return known.clone();
        }
        // While the row is being read at this place, a phrase that comes back to it finds nothing.
        self.known.borrow_mut().insert(key, Rc::new(vec![]));
        let mut reads: Vec<Read> = Vec::new();
        let phrases: Vec<(&Phrase, usize)> = self
            .book
            .phrases
            .iter()
            .filter(|p| p.read)
            .filter_map(|p| ROWS[row].iter().position(|c| *c == p.category).map(|level| (p, level)))
            .collect();
        let starts_with_row = |p: &Phrase| match &p.template[0].part {
            Part::Hole(_, category, _) | Part::Items(_, category, _) => {
                ROWS[row].iter().position(|c| c == category)
            }
            _ => None,
        };
        let add = |reads: &mut Vec<Read>, read: Read| {
            let covers = |r: &Read| {
                r.end == read.end
                    && r.level >= read.level
                    && r.open.iter().zip(&read.open).all(|(a, b)| a >= b)
                    && r.term == read.term
            };
            // “the length of _s_” is not an operation called `length`.
            if reads.iter().any(covers) || !self.names.know(&read.term) {
                return;
            }
            if reads.len() < READINGS {
                reads.push(read);
            } else {
                self.too_many.set(true);
            }
        };
        for (phrase, level) in &phrases {
            if starts_with_row(phrase).is_some() {
                continue;
            }
            for (end, found, open) in self.pieces(&phrase.template, true, at, vec![]) {
                if let Some(term) = phrase.filled(&found) {
                    add(&mut reads, Read { end, term, level: *level, open });
                }
            }
        }
        let mut next = 0;
        while next < reads.len() {
            let first = reads[next].clone();
            next += 1;
            for (phrase, level) in &phrases {
                let Some(asked) = starts_with_row(phrase) else { continue };
                if first.level < asked || usize::from(first.open[row]) < asked {
                    continue;
                }
                // The start of the phrase is what was just read: a part, or the first item of a list.
                let starts: Vec<(usize, Found, Open)> = match &phrase.template[0].part {
                    Part::Hole(name, ..) if phrase.template.len() > 1 => {
                        vec![(first.end, vec![(name.clone(), first.term.clone())], first.open)]
                    }
                    Part::Items(name, category, join) => {
                        let mut lists = Vec::new();
                        let items = vec![first.term.clone()];
                        self.items_after(category, *join, first.end, items, first.open, &mut lists);
                        lists.retain(|(_, items, _)| items.len() > 1);
                        let list = |items| vec![(name.clone(), Term::List(items))];
                        lists.into_iter().map(|(end, l, open)| (end, list(l), open)).collect()
                    }
                    _ => continue,
                };
                // A place at the start is open to the left.
                let level = (*level).min(asked);
                for (end, found, open) in starts {
                    let whole = match phrase.template.len() {
                        1 => vec![(end, found, open)],
                        _ => self.pieces(&phrase.template[1..], false, end, found),
                    };
                    for (end, found, open) in whole {
                        if let Some(term) = phrase.filled(&found) {
                            add(&mut reads, Read { end, term, level, open });
                        }
                    }
                }
            }
        }
        let reads = Rc::new(reads);
        self.known.borrow_mut().insert(key, reads.clone());
        reads
    }

    /// The ways the pieces of a template can stand at a token, with what their places hold and what
    /// is open at the end.
    fn pieces(&self, pieces: &[Piece], first: bool, at: usize, found: Found) -> Vec<(usize, Found, Open)> {
        let Some((piece, rest)) = pieces.split_first() else { return vec![(at, found, CLOSED)] };
        let mut out = Vec::new();
        for (end, name, term, open) in self.piece(piece, first, at, rest.is_empty()) {
            let mut found = found.clone();
            if let Some(name) = name {
                match found.iter().find(|(n, _)| *n == name) {
                    Some((_, known)) if *known != term => continue,
                    Some(_) => {}
                    None => found.push((name, term)),
                }
            }
            if rest.is_empty() {
                out.push((end, found, open));
            } else {
                out.extend(self.pieces(rest, false, end, found));
            }
            if out.len() > READINGS {
                self.too_many.set(true);
                break;
            }
        }
        out
    }

    /// The ways one piece can stand at a token. `last` when nothing of its phrase follows.
    fn piece(
        &self,
        piece: &Piece,
        first: bool,
        at: usize,
        last: bool,
    ) -> Vec<(usize, Option<String>, Term, Open)> {
        let nothing = Term::List(vec![]);
        let closed = |end: usize, name: Option<&String>, term: Term| (end, name.cloned(), term, CLOSED);
        let Some(token) = self.tokens.get(at) else {
            return match &piece.part {
                Part::Items(name, _, Join::Commas) => vec![closed(at, Some(name), nothing)],
                _ => vec![],
            };
        };
        let spaced = first || token.space == piece.space;
        match &piece.part {
            Part::Fixed(kind) => {
                // A sentence starts with a capital letter, also after “Assert:”.
                let starts = at == 0 || self.tokens[at - 1].text() == ":";
                let equal = same(kind, &token.kind, false) || (starts && same(kind, &token.kind, true));
                if spaced && equal { vec![closed(at + 1, None, nothing)] } else { vec![] }
            }
            Part::Name(mark, name) => {
                let text = match (mark, &token.kind) {
                    (Some(m), Kind::Marked(n, text)) if m == n => text,
                    (None, Kind::Plain(text)) if is_name(text) => text,
                    _ => return vec![],
                };
                if spaced { vec![closed(at + 1, Some(name), Term::word(text))] } else { vec![] }
            }
            Part::Rest(name) => {
                let text = prose::untokenize(&self.tokens[at..]);
                if spaced { vec![closed(self.tokens.len(), Some(name), Term::word(text))] } else { vec![] }
            }
            Part::Number(name) => match &token.kind {
                Kind::Plain(text) if spaced && text.starts_with(|c: char| c.is_ascii_digit()) => {
                    vec![closed(at + 1, Some(name), Term::word(text))]
                }
                _ => vec![],
            },
            Part::Capitals(name) => {
                let capital = |c: char| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '-';
                let words = self.while_words(at, spaced, |text| text.chars().all(capital));
                words.map(|(end, text)| closed(end, Some(name), Term::word(text))).into_iter().collect()
            }
            Part::Schema(name) | Part::Title(name) => {
                let words = self.while_words(at, spaced, |text| {
                    text.starts_with(|c: char| c.is_ascii_uppercase())
                        && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '-')
                });
                let named = |text: String| match &piece.part {
                    Part::Title(_) => text,
                    _ => schema_named(&text).to_string(),
                };
                words
                    .map(|(end, text)| closed(end, Some(name), Term::word(named(text))))
                    .into_iter()
                    .collect()
            }
            Part::Article => {
                let article = matches!(&token.kind, Kind::Plain(text) if text == "a" || text == "an");
                if spaced && article { vec![closed(at + 1, None, nothing)] } else { vec![] }
            }
            Part::Hole(name, category, _) => match spaced {
                true => self
                    .readings(category, at, last)
                    .into_iter()
                    .map(|r| (r.end, Some(name.clone()), r.term, opened(category, r.open)))
                    .collect(),
                false => vec![],
            },
            Part::Items(name, category, join) => {
                let mut out = Vec::new();
                if *join == Join::Commas {
                    out.push(closed(at, Some(name), nothing));
                }
                if spaced {
                    let mut lists = Vec::new();
                    self.items(category, *join, at, vec![], &mut lists);
                    let lists = lists.into_iter();
                    out.extend(
                        lists.map(|(end, items, open)| (end, Some(name.clone()), Term::List(items), open)),
                    );
                }
                out
            }
        }
    }

    /// As many plain words as `fits` takes.
    fn while_words(&self, at: usize, spaced: bool, fits: impl Fn(&str) -> bool) -> Option<(usize, String)> {
        let len = self.tokens[at..]
            .iter()
            .enumerate()
            .take_while(|(i, t)| (*i == 0 || t.space) && matches!(&t.kind, Kind::Plain(text) if fits(text)))
            .count();
        let words: Vec<String> = self.tokens[at..at + len].iter().map(Token::text).collect();
        (len > 0 && spaced).then(|| (at + len, words.join(" ")))
    }

    /// The lists that can stand at a token, given the items before it.
    fn items(
        &self,
        category: &str,
        join: Join,
        at: usize,
        items: Vec<Term>,
        out: &mut Vec<(usize, Vec<Term>, Open)>,
    ) {
        if out.len() > READINGS {
            self.too_many.set(true);
            return;
        }
        for (end, item, open) in self.item(category, at) {
            let mut items = items.clone();
            items.push(item);
            self.items_after(category, join, end, items, open, out);
        }
    }

    /// The lists that start with some items, the last of which ended at `end`.
    fn items_after(
        &self,
        category: &str,
        join: Join,
        end: usize,
        items: Vec<Term>,
        open: Open,
        out: &mut Vec<(usize, Vec<Term>, Open)>,
    ) {
        let n = items.len();
        // Something of the row can follow an item only when no wider place is open at its end.
        let can_go_on = row_of(category).is_none_or(|(row, level)| usize::from(open[row]) >= level);
        let last = |word: &str| -> Option<usize> {
            // `a and b` for two, `a, b, and c` for more.
            let at = if n == 1 { end } else { self.follows(end, ",", false)? };
            self.follows(at, word, true)
        };
        let word = match join {
            Join::Commas | Join::Bullets | Join::Nor | Join::Rows => None,
            Join::And => Some("and"),
            Join::Or => Some("or"),
            Join::EachAnd | Join::EachOr => None,
        };
        if let Some(at) = word.and_then(last).filter(|_| can_go_on) {
            for (end, item, open) in self.item(category, at) {
                let mut items = items.clone();
                items.push(item);
                out.push((end, items, opened(category, open)));
            }
        }
        let next = match join {
            Join::Bullets => self.follows(end, "•", true),
            Join::Rows => self.follows(end, "¶", true),
            Join::Nor => self.follows(end, "nor", true),
            Join::EachAnd => self.follows(end, ",", false).and_then(|at| self.follows(at, "and", true)),
            Join::EachOr => self.follows(end, ",", false).and_then(|at| self.follows(at, "or", true)),
            _ => self.follows(end, ",", false),
        };
        if let Some(at) = next
            && can_go_on
            && self.tokens.get(at).is_some_and(|t| t.space)
        {
            self.items(category, join, at, items.clone(), out);
        }
        if word.is_none() || n == 1 {
            out.push((end, items, opened(category, open)));
        }
    }

    fn item(&self, category: &str, at: usize) -> Vec<(usize, Term, Open)> {
        if let Some(mark) = mark_of(category) {
            return match self.tokens.get(at).map(|t| &t.kind) {
                Some(Kind::Marked(m, name)) if *m == mark => vec![(at + 1, Term::word(name), CLOSED)],
                _ => vec![],
            };
        }
        self.readings(category, at, true).into_iter().map(|r| (r.end, r.term, r.open)).collect()
    }

    /// The place after `word`, when it is at `at`.
    fn follows(&self, at: usize, word: &str, space: bool) -> Option<usize> {
        let token = self.tokens.get(at)?;
        (token.space == space && token.kind == Kind::Plain(word.to_string())).then_some(at + 1)
    }
}

/// Whether a word can be the name of an algorithm.
fn is_name(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_alphabetic())
        && text.chars().all(|c| c.is_ascii_alphanumeric() || ":_/.".contains(c))
}

/// A pattern with its places filled.
pub fn fill(pattern: &Term, found: &[(String, Term)]) -> Term {
    match pattern {
        Term::Meta(name) => {
            found.iter().find(|(n, _)| n == name).map_or_else(|| pattern.clone(), |(_, t)| t.clone())
        }
        Term::Word(_) => pattern.clone(),
        Term::List(parts) => Term::List(parts.iter().map(|p| fill(p, found)).collect()),
        Term::Node(head, parts) => Term::Node(head, parts.iter().map(|p| fill(p, found)).collect()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const BOOK: &str = "\
[atom]
@var($x)
  _$x_
@enum($x)
  _$x_ {enum}

[single]
$f($xs...)
  $f($xs{,})
#length($x)
  the length of $x

[sum]
$a + $b
  $a:sum + $b:product
";

    fn sum(terms: usize) -> String {
        (0..terms).map(|i| format!("_x{i}_")).collect::<Vec<_>>().join(" + ")
    }

    /// spec 010 FR3, spec 002 FR13: a line with more readings than are looked at is refused. It is not
    /// taken for one of those that were, nor for one without a reading.
    #[test]
    fn too_many_readings_are_refused() {
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let readings = |text: &str| read(&book, &Names::default(), "sum", text);
        assert_eq!(readings(&sum(3)).expect("they are few").len(), 8);
        let error = readings(&sum(12)).expect_err("4096 are too many");
        assert!(error.to_string().starts_with("more than 400 readings"), "{error}");
    }

    /// spec 010 FR3: words that would call an operation nobody declares are not read so, however often
    /// they stand in a line.
    #[test]
    fn unknown_operations_are_no_readings() {
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let text = "length(_x_)";
        assert_eq!(read(&book, &Names::default(), "single", text).expect("it is short"), vec![]);
        let names = Names::of(&["length"]);
        assert_eq!(read(&book, &names, "single", text).expect("it is short").len(), 2);
    }
}
