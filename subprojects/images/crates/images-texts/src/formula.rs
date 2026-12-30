//! Formulas as texts write them, `floor((Orig(a) + Orig(b)) / 2)`: read into their parts, and printed again.

use std::fmt;

use anyhow::{Context as _, Result, bail, ensure};

use crate::lean::argument;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    /// `p`
    Name(String),
    /// `2`, `1.0`
    Number(String),
    /// `Orig(a)`, `floor(…)`, `max(…, …)`
    Call(String, Vec<Term>),
    /// `a + b`, `a - b`, `a * b` or `a / b`, by its sign.
    Two(Box<Term>, char, Box<Term>),
    /// What stands in parentheses.
    Inside(Box<Term>),
    /// `2^{sampledepth}`
    Power(Box<Term>, Box<Term>),
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Name(text) | Term::Number(text) => write!(f, "{text}"),
            Term::Call(name, terms) => {
                let terms: Vec<String> = terms.iter().map(Term::to_string).collect();
                write!(f, "{name}({})", terms.join(", "))
            }
            Term::Two(a, sign, b) => write!(f, "{a} {sign} {b}"),
            Term::Inside(term) => write!(f, "({term})"),
            Term::Power(base, exponent) => write!(f, "{base}^{{{exponent}}}"),
        }
    }
}

/// Words, numbers and signs.
pub fn tokens(text: &str) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    let is_of_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut before = ' ';
    for c in text.chars() {
        let is_in_number = |last: &String| c == '.' && last.bytes().all(|b| b.is_ascii_digit());
        match found.last_mut() {
            Some(last)
                if before != ' '
                    && (is_of_word(before) && (is_of_word(c) || is_in_number(last))
                        || before == '.' && c.is_ascii_digit()) =>
            {
                last.push(c);
            }
            _ if c != ' ' => found.push(c.to_string()),
            _ => {}
        }
        before = c;
    }
    found
}

/// `gamma = 1/display_exponent`: a name, and what it is. A line can go on: `x = a = b` says two things of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Equation {
    pub name: String,
    pub terms: Vec<Term>,
    /// The terms as the text has them.
    pub written: Vec<String>,
}

impl Equation {
    pub fn read(line: &str) -> Result<Equation> {
        let mut parts = line.split(" = ");
        let name = parts.next().unwrap_or_default().trim().to_string();
        let is_name = !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
        ensure!(is_name, "`{line}` does not begin with a name");
        let written: Vec<String> = parts.map(|part| part.trim().to_string()).collect();
        let terms: Vec<Term> = written.iter().map(|part| Term::read(part)).collect::<Result<_>>()?;
        ensure!(!terms.is_empty(), "`{line}` does not say what {name} is");
        Ok(Equation { name, terms, written })
    }
}

/// A decimal number as a fraction without a common divisor: `0.00002` is 1/50000.
pub fn decimal(text: &str) -> Result<(u64, u64)> {
    let (whole, part) = text.split_once('.').unwrap_or((text, ""));
    let is_number = |digits: &str| digits.bytes().all(|b| b.is_ascii_digit());
    ensure!(
        !whole.is_empty() && is_number(whole) && is_number(part) && !text.ends_with('.'),
        "`{text}` is no number"
    );
    let denominator = 10_u64.checked_pow(u32::try_from(part.len())?).context("too many digits")?;
    let numerator: u64 = format!("{whole}{part}").parse()?;
    let (mut a, mut b) = (numerator, denominator);
    while b > 0 {
        (a, b) = (b, a % b);
    }
    ensure!(a > 0, "`{text}` is nothing");
    Ok((numerator / a, denominator / a))
}

/// What the names of formulas are that are no rational numbers.
pub struct Scope<'a> {
    /// Natural numbers, which numbers of bits are.
    pub naturals: &'a [&'a str],
    /// Functions that the text names and does not define.
    pub functions: &'a [&'a str],
}

impl Scope<'_> {
    /// A term as Lean: its arguments, ` (a b : Rat)`, its type, and the term itself. What is rounded is an integer.
    pub fn lean(&self, term: &Term) -> Result<(String, String, String)> {
        let lean = self.rational(term)?;
        let names = term.names();
        let functions: Vec<&str> = self.functions.iter().copied().filter(|name| term.calls(name)).collect();
        let (naturals, others): (Vec<&str>, Vec<&str>) =
            names.iter().partition(|name| self.naturals.contains(name));
        let mut given = String::new();
        let powers: Vec<&str> = if term.has_power(self) { vec!["pow"] } else { vec![] };
        for (names, of) in
            [(powers, "Rat → Rat → Rat"), (functions, "Rat → Rat"), (naturals, "Nat"), (others, "Rat")]
        {
            if !names.is_empty() {
                let names: Vec<String> = names.iter().map(|name| escaped(name)).collect();
                given += &format!(" ({} : {of})", names.join(" "));
            }
        }
        let is_whole = matches!(term, Term::Call(name, _) if name == "floor");
        Ok((given, if is_whole { "Int" } else { "Rat" }.to_string(), lean))
    }

    fn rational(&self, term: &Term) -> Result<String> {
        Ok(match term {
            Term::Name(name) if self.naturals.contains(&name.as_str()) => format!("({name} : Rat)"),
            Term::Name(name) => escaped(name),
            Term::Number(number) => {
                let (numerator, denominator) = decimal(number)?;
                if denominator == 1 {
                    numerator.to_string()
                } else {
                    format!("({numerator} / {denominator})")
                }
            }
            Term::Two(a, sign, b) => format!("{} {sign} {}", self.rational(a)?, self.rational(b)?),
            Term::Inside(term) => format!("({})", self.rational(term)?),
            Term::Power(base, exponent) => match &**exponent {
                Term::Name(name) if self.naturals.contains(&name.as_str()) => {
                    format!("({} : Rat) ^ {name}", self.rational(base)?)
                }
                _ => {
                    format!("pow {} {}", argument(&self.rational(base)?), argument(&self.rational(exponent)?))
                }
            },
            Term::Call(name, terms) => {
                let terms: Vec<String> =
                    terms.iter().map(|term| self.rational(term)).collect::<Result<_>>()?;
                match (name.as_str(), &terms[..]) {
                    ("floor", [a]) => format!("({a}).floor"),
                    ("abs", [a]) => format!("({a}).abs"),
                    ("sign", [a]) => format!("(({a}).num.sign : Rat)"),
                    ("max", [a, b]) => format!("max {} {}", argument(a), argument(b)),
                    (name, [a]) if self.functions.contains(&name) => format!("{name} {}", argument(a)),
                    _ => bail!("nobody knows what {name} is"),
                }
            }
        })
    }
}

/// A name that Lean has another use for, in its own signs.
fn escaped(name: &str) -> String {
    if name == "in" { format!("«{name}»") } else { name.to_string() }
}

/// What is left of a list of tokens, which has them from the last one to the first.
struct Rest(Vec<String>);

impl Term {
    /// The term that all of a text is. How many spaces stand between the signs is not compared.
    pub fn read(text: &str) -> Result<Term> {
        let mut rest = Rest(tokens(text));
        rest.0.reverse();
        let term = rest.sum()?;
        let is_same = tokens(&term.to_string()) == tokens(text);
        ensure!(rest.0.is_empty() && is_same, "`{text}` is read as `{term}`");
        Ok(term)
    }

    /// The terms in it, itself first.
    fn all(&self) -> Vec<&Term> {
        let inside: Vec<&Term> = match self {
            Term::Name(_) | Term::Number(_) => vec![],
            Term::Call(_, terms) => terms.iter().collect(),
            Term::Two(a, _, b) | Term::Power(a, b) => vec![a, b],
            Term::Inside(term) => vec![term],
        };
        std::iter::once(self).chain(inside.into_iter().flat_map(Term::all)).collect()
    }

    /// Whether it uses a function.
    fn calls(&self, name: &str) -> bool {
        self.all().iter().any(|term| matches!(term, Term::Call(own, _) if own == name))
    }

    /// Whether it has a power whose exponent is no natural number.
    fn has_power(&self, scope: &Scope<'_>) -> bool {
        let is_whole =
            |term: &Term| matches!(term, Term::Name(name) if scope.naturals.contains(&name.as_str()));
        self.all().iter().any(|term| matches!(term, Term::Power(_, exponent) if !is_whole(exponent)))
    }

    /// The names in it, each once and in their order.
    pub fn names(&self) -> Vec<&str> {
        let all = self.all().into_iter();
        let mut found: Vec<&str> = all
            .filter_map(|term| match term {
                Term::Name(name) => Some(name.as_str()),
                _ => None,
            })
            .collect();
        let mut seen = Vec::new();
        found.retain(|name| {
            let is_new = !seen.contains(name);
            seen.push(*name);
            is_new
        });
        found
    }
}

impl Rest {
    fn eat(&mut self, sign: &str) -> bool {
        self.0.pop_if(|next| next == sign).is_some()
    }

    /// Parts with one of these signs between them, the first two first.
    fn parts(&mut self, signs: &str, part: fn(&mut Rest) -> Result<Term>) -> Result<Term> {
        let mut term = part(self)?;
        while let Some(sign) = self.0.pop_if(|next| next.len() == 1 && signs.contains(next.as_str())) {
            let sign = sign.chars().next().context("a sign")?;
            term = Term::Two(Box::new(term), sign, Box::new(part(self)?));
        }
        Ok(term)
    }

    fn sum(&mut self) -> Result<Term> {
        self.parts("+-", |rest| rest.parts("*/", Rest::part))
    }

    fn part(&mut self) -> Result<Term> {
        let base = self.base()?;
        if !self.eat("^") {
            return Ok(base);
        }
        ensure!(self.eat("{"), "nobody knows what `{base}` is raised to");
        let exponent = self.sum()?;
        ensure!(self.eat("}"), "an exponent is open");
        Ok(Term::Power(Box::new(base), Box::new(exponent)))
    }

    fn base(&mut self) -> Result<Term> {
        let token = self.0.pop().context("a term is missing")?;
        if token == "(" {
            let inside = self.sum()?;
            ensure!(self.eat(")"), "a parenthesis is open");
            return Ok(Term::Inside(Box::new(inside)));
        }
        if token.starts_with(|c: char| c.is_ascii_digit()) {
            ensure!(token.parse::<f64>().is_ok() && !token.ends_with('.'), "`{token}` is no number");
            return Ok(Term::Number(token));
        }
        ensure!(token.starts_with(|c: char| c.is_ascii_alphabetic()), "`{token}` is no name");
        if !self.eat("(") {
            return Ok(Term::Name(token));
        }
        let mut terms = vec![self.sum()?];
        while self.eat(",") {
            terms.push(self.sum()?);
        }
        ensure!(self.eat(")"), "a parenthesis is open");
        Ok(Term::Call(token, terms))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR18: a formula is read into its parts and printed as it is, and `*` and `/` go before `+` and `-`.
    #[test]
    fn formulas_are_printed_back() {
        for text in [
            "Orig(x) - floor((Orig(a) + Orig(b)) / 2)",
            "PaethPredictor(Orig(a), Orig(b), Orig(c))",
            "1.0 / (decoding_exponent * display_exponent)",
            "a - b - c",
            "(2^{sampledepth} - 1) * intensity^{1.0 / exponent}",
        ] {
            assert_eq!(Term::read(text).unwrap().to_string(), text);
        }
        let Term::Two(_, '-', b) = Term::read("a - b/c*2").unwrap() else { panic!() };
        assert_eq!(b.to_string(), "b / c * 2");
        assert_eq!(Term::read("max(a, b * (a + 1.5))").unwrap().names(), ["a", "b"]);
        for text in [
            "a -", "a b", "a - (b", "f(a", "f()", "1.", "1.0.0", "a = b", "a^2", "a^{2", "a^{}", "- a",
            "a) - b", "ä",
        ] {
            assert!(Term::read(text).is_err(), "{text}");
        }
        let two = Equation::read("x = a^{1/b} = c").unwrap();
        assert_eq!((two.name.as_str(), two.terms.len(), two.terms[0].names()), ("x", 2, vec!["a", "b"]));
        assert!(["x", "= a", "x y = a", "x = "].iter().all(|line| Equation::read(line).is_err()));
    }

    /// spec 066 FR18: a formula becomes one of rational numbers, with a power for exponents that are not whole, and what nobody defined is refused.
    #[test]
    fn formulas_are_lean() {
        let scope = Scope { naturals: &["depth"], functions: &["Transfer"] };
        for (text, given, of, lean) in [
            ("0.5 * a / b", " (a b : Rat)", "Rat", "(1 / 2) * a / b"),
            ("floor(in * (2^{depth} - 1) + 0.5)", " (depth : Nat) (in : Rat)", "Int", ""),
            ("a^{1.0 / b}", " (pow : Rat → Rat → Rat) (a b : Rat)", "Rat", "pow a (1 / b)"),
            (
                "max(Transfer(a), depth)",
                " (Transfer : Rat → Rat) (depth : Nat) (a : Rat)",
                "Rat",
                "max (Transfer a) (depth : Rat)",
            ),
        ] {
            let (own, type_of, term) = scope.lean(&Term::read(text).unwrap()).unwrap();
            assert_eq!((own.replace(['«', '»'], "").as_str(), type_of.as_str()), (given, of), "{text}");
            assert!(lean.is_empty() || term == lean, "{term}");
        }
        assert!(
            ["Other(a)", "max(a)", "floor(a, b)"]
                .iter()
                .all(|text| scope.lean(&Term::read(text).unwrap()).is_err())
        );
    }
}
