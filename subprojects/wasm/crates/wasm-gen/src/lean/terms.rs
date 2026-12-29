//! Terms as words: how `conditions` writes what the source says and `constructors` what the generated text says, so that `complete` can
//! compare the two. A function and a case have their arguments in brackets behind them, and an operation is in brackets, so two terms
//! with the same words are the same term, but for two things: `a ++ b ++ c` has no brackets, `[a] ++ [b]` is `[a, b]`. What Lean's
//! types settle by themselves is left out: which type a number is computed in, the function from a type to a larger one, `decide`,
//! proofs, and the parameters of the semantics.

pub type Term = Vec<String>;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Kind {
    /// A relation, a grammar, a function that is a proposition, or the condition of a type's case holds.
    Holds,
    /// The operation with this sign holds.
    Sign(&'static str),
    /// The term is defined: `term = some v`.
    Defined,
    /// Only where the term is defined does what follows have to hold.
    Where,
    /// Something holds for each element of the term, a sequence.
    Each,
}

/// What has to hold.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Premise {
    pub kind: Kind,
    pub term: Term,
    /// What has to hold of each element, in its order.
    pub each: Vec<Premise>,
}

impl Premise {
    /// Whether these words are in it, one after the other.
    pub fn has(&self, words: &Term) -> bool {
        self.term.windows(words.len()).any(|w| w == words) || self.each.iter().any(|p| p.has(words))
    }

    /// The same with nothing in their places.
    pub fn without(&self, words: &Term) -> Premise {
        let mut term = self.term.clone();
        while let Some(at) = term.windows(words.len()).position(|w| w == words) {
            term.drain(at..at + words.len());
        }
        Premise { kind: self.kind, term, each: self.each.iter().map(|p| p.without(words)).collect() }
    }
}

impl std::fmt::Display for Premise {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let term = self.term.join(" ");
        match self.kind {
            Kind::Holds | Kind::Sign(_) => write!(f, "`{term}`"),
            Kind::Defined => write!(f, "`{term}` is defined"),
            Kind::Where => write!(f, "where `{term}` is defined"),
            Kind::Each => {
                let each: Vec<String> = self.each.iter().map(Premise::to_string).collect();
                write!(f, "for each of `{term}`: {}", each.join(", "))
            }
        }
    }
}

pub const OPEN: &str = "(";
pub const CLOSE: &str = ")";
/// Any of two values, as in `NULL?`.
pub const ANY: &str = "«any»";
/// How many values there are that are all the same, where the source does not say it.
pub const COUNT: &str = "«count»";
/// What follows phrases that are written as one, and the value of what an equation is about.
pub const REST: &str = "«rest»";
pub const VALUE: &str = "«value»";

pub fn word(w: &str) -> Term {
    vec![w.to_string()]
}

/// The letter number `n` of those that have no name in the source.
pub fn letter_of(n: usize) -> Term {
    word(&format!("«letter {n}»"))
}

/// How often the text number `n` is there, of those that the source says can be there again.
pub fn count_of(n: usize) -> Term {
    word(&format!("«count {n}»"))
}

/// The character with this number, if the term is a number and there is one.
pub fn character(n: &Term) -> Option<Term> {
    let n: u32 = n.concat().parse().ok()?;
    char::from_u32(n).map(|_| word(&format!("U+{n:04X}")))
}

/// A text of the source as a string of Lean.
pub fn quoted(text: &[u8]) -> Term {
    let mut out = String::from("\"");
    for c in String::from_utf8_lossy(text).chars() {
        if c == '"' || c == '\\' {
            out.push('\\');
        }
        out.push(c);
    }
    word(&(out + "\""))
}

/// What nothing in the source is.
pub fn unknown(what: &str) -> Term {
    word(&format!("«unknown {what}»"))
}

/// A function or a case with its arguments. Without a head it is a tuple.
pub fn call(head: Term, args: Vec<Term>) -> Term {
    let args: Vec<Term> = args.into_iter().filter(|a| !a.is_empty()).collect();
    if args.is_empty() {
        return head;
    }
    [head, word(OPEN), args.join(&",".to_string()), word(CLOSE)].concat()
}

/// `f(a, …)` for the function with this name.
pub fn apply(f: &str, args: &[&Term]) -> Term {
    call(word(f), args.iter().map(|a| a.to_vec()).collect())
}

/// The arguments of `f`, if the term is `f(a, …)`.
pub fn arguments_of(term: &Term, f: &str) -> Option<Vec<Term>> {
    if term.len() < 3 || term[0] != f || term[1] != OPEN {
        return None;
    }
    let mut out = vec![vec![]];
    let mut depth = 0;
    for (i, w) in term.iter().enumerate().skip(1) {
        match w.as_str() {
            "," if depth == 1 => {
                out.push(vec![]);
                continue;
            }
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return (i + 1 == term.len()).then_some(out);
        }
        if i > 1 {
            out.last_mut()?.push(w.clone());
        }
    }
    None
}

pub fn operation(a: Term, sign: &str, b: Term) -> Term {
    [word(OPEN), a, word(sign), b, word(CLOSE)].concat()
}

/// `¬ a` and `- a`.
pub fn sign_before(sign: &str, a: Term) -> Term {
    [word(OPEN), word(sign), a, word(CLOSE)].concat()
}

/// Which of `signs` the term is an operation with.
pub fn sign_of<'s>(term: &Term, signs: &[&'s str]) -> Option<&'s str> {
    let mut depth = 0;
    if term.first().is_none_or(|w| w != OPEN) {
        return None;
    }
    for w in term {
        match w.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            _ if depth == 1 => {
                if let Some(sign) = signs.iter().find(|sign| *sign == w) {
                    return Some(sign);
                }
            }
            _ => {}
        }
    }
    None
}

/// `[a, …]`
pub fn sequence(items: Vec<Term>) -> Term {
    [word("["), items.join(&",".to_string()), word("]")].concat()
}

/// `a ++ b`
pub fn joined(mut a: Term, mut b: Term) -> Term {
    let ends = a.last().is_some_and(|w| w == "]") && a[a.len() - 2] != "[";
    if ends && b.first().is_some_and(|w| w == "[") && b[1] != "]" {
        a.pop();
        b[0] = ",".into();
    }
    a.append(&mut b);
    a
}

/// `{ whole with A := a, … }`, or `{ type of A := a, … }` for a record that is written out.
pub fn record(whole: Term, sign: &str, fields: Vec<(String, Term)>) -> Term {
    let whole = [whole, word(sign)].concat();
    let fields: Vec<Term> = fields.into_iter().map(|(a, e)| [word(&format!(".{a}")), e].concat()).collect();
    [word("{"), whole, fields.join(&",".to_string()), word("}")].concat()
}

/// The number as a value of the type, which it has to fit.
pub fn fitted(number: &Term, typ: &Term) -> Term {
    apply("fitted", &[number, typ])
}

/// The rest of the number that the type has room for.
pub fn wrapped(number: &Term, typ: &Term) -> Term {
    apply("wrapped", &[number, typ])
}

/// Several sequences as one, each element of which has one of each: `zip(xs, zip(ys, zs))`.
pub fn zipped(mut sequences: Vec<Term>) -> Term {
    let last = sequences.pop().unwrap_or_default();
    sequences.iter().rev().fold(last, |all, xs| apply("zip", &[xs, &all]))
}

/// The sequence that has this for each element.
pub fn all_of(element: &Term) -> Term {
    apply("all", &[element])
}

/// An element of the sequence.
pub fn element_of(sequence: &Term) -> Term {
    match arguments_of(sequence, "all") {
        Some(mut all) if all.len() == 1 => all.remove(0),
        _ => apply("element", &[sequence]),
    }
}

/// A place in the sequence, or a number below this one.
pub fn place_in(sequence: &Term) -> Term {
    apply("place", &[sequence])
}

/// What the parts of an element of the sequence are: of several sequences as one it is an element of each, and with `zipIdx` its place
/// too.
pub fn parts_of(sequence: &Term) -> Vec<Term> {
    if let Some(two) = arguments_of(sequence, "zip")
        && let [first, rest] = two.as_slice()
    {
        return [vec![element_of(first)], parts_of(rest)].concat();
    }
    if let Some(one) = arguments_of(sequence, "zipIdx") {
        return vec![element_of(&one[0]), place_in(&one[0])];
    }
    if let Some(one) = arguments_of(sequence, "range") {
        return vec![place_in(&one[0])];
    }
    vec![element_of(sequence)]
}

/// `each` for every element of the sequence. Every element as it is, up to its type, is the sequence.
pub fn mapped(sequence: Term, each: Term) -> Term {
    if each == element_of(&sequence) { sequence } else { apply("map", &[&sequence, &each]) }
}

/// The string that the use number `k` of a grammar in a production derives.
pub fn string_of(grammar: &str, k: usize) -> Term {
    apply("string", &[&word(grammar), &word(&k.to_string())])
}

/// The value of that use, where the source has no name for it.
pub fn value_of(k: usize) -> Term {
    apply("value", &[&word(&k.to_string())])
}
