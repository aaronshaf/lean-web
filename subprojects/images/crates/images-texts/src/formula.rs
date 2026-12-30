//! Formulas as texts write them, `floor((Orig(a) + Orig(b)) / 2)`: read into their parts, and printed again.

use std::fmt;

use anyhow::{Context as _, Result, ensure};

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

    /// The names in it, each once and in their order.
    pub fn names(&self) -> Vec<&str> {
        let mut found: Vec<&str> = match self {
            Term::Name(name) => vec![name],
            Term::Number(_) => vec![],
            Term::Call(_, terms) => terms.iter().flat_map(Term::names).collect(),
            Term::Two(a, _, b) => a.names().into_iter().chain(b.names()).collect(),
            Term::Inside(term) => term.names(),
        };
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
        ] {
            assert_eq!(Term::read(text).unwrap().to_string(), text);
        }
        let Term::Two(_, '-', b) = Term::read("a - b/c*2").unwrap() else { panic!() };
        assert_eq!(b.to_string(), "b / c * 2");
        assert_eq!(Term::read("max(a, b * (a + 1.5))").unwrap().names(), ["a", "b"]);
        for text in
            ["a -", "a b", "a - (b", "f(a", "f()", "1.", "1.0.0", "a = b", "a^2", "- a", "a) - b", "ä"]
        {
            assert!(Term::read(text).is_err(), "{text}");
        }
    }
}
