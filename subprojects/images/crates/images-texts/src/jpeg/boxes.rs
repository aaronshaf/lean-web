//! What stands in the boxes of T.81's flow charts: formulas, `K = K + 1` and `J > BITS(I)`, and calls of other charts, `Renorm_e`. Each is read into
//! its parts and printed as it is. What is said in words is no part of this notation.

use std::fmt;

use anyhow::{Context as _, Result, bail, ensure};

/// A sign between two terms. The later ones bind more.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Sign {
    Less,
    Greater,
    AtLeast,
    Equal,
    Or,
    And,
    Plus,
    Minus,
    Times,
    Modulo,
}

impl Sign {
    /// How the text writes it, and how strong it binds.
    const ALL: [(Sign, &str, u8); 10] = [
        (Sign::Less, "<", 0),
        (Sign::Greater, ">", 0),
        (Sign::AtLeast, "≥", 0),
        (Sign::Equal, "=", 0),
        (Sign::Or, "OR", 1),
        (Sign::And, "AND", 1),
        (Sign::Plus, "+", 2),
        (Sign::Minus, "–", 2),
        (Sign::Times, "×", 3),
        (Sign::Modulo, "modulo", 3),
    ];

    fn of(token: &str) -> Option<(Sign, u8)> {
        Sign::ALL.iter().find(|(_, own, _)| *own == token).map(|(sign, _, strength)| (*sign, *strength))
    }

    fn text(self) -> &'static str {
        Sign::ALL.iter().find(|(sign, ..)| *sign == self).map_or("", |(_, text, _)| text)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    /// `CODE`, `V_t`
    Name(String),
    /// `16`
    Number(u64),
    /// `X’7FFFF’`
    Hex(String),
    /// `BITS(I)`: an element of a list, or what a procedure gives. In a name with something behind its terms, `Estimate_Qe(S)_after_MPS`, `()` is where they
    /// stand.
    Of(String, Vec<Term>),
    /// `ZZ(1,...,63)`: the elements from one to another one.
    Range(Box<Term>, Box<Term>),
    Two(Box<Term>, Sign, Box<Term>),
    /// `SLL V 1`, `SRL B 7`: whether to the left, what is shifted, and how far.
    Shift(bool, Box<Term>, Box<Term>),
    /// `–V`
    Minus(Box<Term>),
    /// `(16 × R)`
    Inside(Box<Term>),
    /// `| V |`
    Size(Box<Term>),
    /// `2^{T –1}`
    Power(Box<Term>, Box<Term>),
    /// `LSB ZZ(K)`
    LowestBit(Box<Term>),
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Name(name) => write!(f, "{name}"),
            Term::Number(number) => write!(f, "{number}"),
            Term::Hex(digits) => write!(f, "X’{digits}’"),
            Term::Of(name, terms) => {
                let terms: Vec<String> = terms.iter().map(Term::to_string).collect();
                let terms = format!("({})", terms.join(","));
                match name.contains(OPEN) {
                    true => write!(f, "{}", name.replacen(OPEN, &terms, 1)),
                    false => write!(f, "{name}{terms}"),
                }
            }
            Term::Range(a, b) => write!(f, "{a},...,{b}"),
            Term::Two(a, sign, b) => write!(f, "{a} {} {b}", sign.text()),
            Term::Shift(is_left, what, far) => {
                write!(f, "{} {what} {far}", if *is_left { "SLL" } else { "SRL" })
            }
            Term::Minus(term) => write!(f, "–{term}"),
            Term::Inside(term) => write!(f, "({term})"),
            Term::Size(term) => write!(f, "|{term}|"),
            Term::Power(base, exponent) => write!(f, "{base}^{{{exponent}}}"),
            Term::LowestBit(term) => write!(f, "LSB {term}"),
        }
    }
}

/// A step of a box.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// `K = K + 1`, `HUFFSIZE(K) = I`
    Set(Term, Term),
    /// `Renorm_e`, `Encode_V(S0)`: another chart.
    Do(Term),
}

impl fmt::Display for Step {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Step::Set(name, term) => write!(f, "{name} = {term}"),
            Step::Do(term) => write!(f, "{term}"),
        }
    }
}

/// Where the terms stand in the middle of a name.
const OPEN: &str = "()";

/// Words, numbers and signs. A number in hexadecimal digits is one, also within a word: `Output_stacked_X’FF’s`.
fn tokens(text: &str) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    let mut rest = text;
    while let Some(first) = rest.chars().next() {
        let is_of_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let hex = rest
            .strip_prefix("X’")
            .and_then(|inside| inside.find('’'))
            .map(|end| "X’".len() + end + '’'.len_utf8());
        let length = match hex {
            Some(length) => length,
            None if is_of_word(first) => {
                let end = rest.find(|c: char| !is_of_word(c)).unwrap_or(rest.len());
                let inside = rest[end..].strip_prefix('’').filter(|_| rest[..end].ends_with("_X"));
                match inside.and_then(|inside| inside.find(|c: char| !is_of_word(c) && c != '’')) {
                    Some(more) => end + '’'.len_utf8() + more,
                    None if inside.is_some() => rest.len(),
                    None => end,
                }
            }
            None => first.len_utf8(),
        };
        if !first.is_whitespace() {
            found.push(rest[..length].to_string());
        }
        rest = &rest[length..];
    }
    found
}

/// What is left of a line, from its last token to its first.
struct Rest(Vec<String>);

impl Rest {
    fn of(line: &str) -> Rest {
        let mut tokens = tokens(line);
        tokens.reverse();
        Rest(tokens)
    }

    fn eat(&mut self, sign: &str) -> bool {
        self.0.pop_if(|next| next == sign).is_some()
    }

    /// Terms with signs between them that bind at least as strong, the first two first.
    fn term(&mut self, least: u8) -> Result<Term> {
        let mut term = self.part()?;
        while let Some((sign, strength)) =
            self.0.last().and_then(|next| Sign::of(next)).filter(|(_, own)| *own >= least)
        {
            self.0.pop();
            term = Term::Two(Box::new(term), sign, Box::new(self.term(strength + 1)?));
        }
        Ok(term)
    }

    fn part(&mut self) -> Result<Term> {
        let base = self.base()?;
        if !self.eat("^") {
            return Ok(base);
        }
        ensure!(self.eat("{"), "nobody knows what `{base}` is raised to");
        let exponent = self.term(1)?;
        ensure!(self.eat("}"), "an exponent is open");
        Ok(Term::Power(Box::new(base), Box::new(exponent)))
    }

    fn base(&mut self) -> Result<Term> {
        let token = self.0.pop().context("a term is missing")?;
        let own = |term: Term| Box::new(term);
        match token.as_str() {
            "(" => {
                let inside = self.term(1)?;
                ensure!(self.eat(")"), "a parenthesis is open");
                return Ok(Term::Inside(own(inside)));
            }
            "|" => {
                let inside = self.term(1)?;
                ensure!(self.eat("|"), "a bar is open");
                return Ok(Term::Size(own(inside)));
            }
            "–" => return Ok(Term::Minus(own(self.base()?))),
            "LSB" => return Ok(Term::LowestBit(own(self.base()?))),
            "SLL" | "SRL" => return Ok(Term::Shift(token == "SLL", own(self.base()?), own(self.base()?))),
            _ => {}
        }
        if let Some(digits) = token.strip_prefix("X’").and_then(|rest| rest.strip_suffix('’')) {
            ensure!(
                !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_hexdigit()),
                "`{token}` is no number"
            );
            return Ok(Term::Hex(digits.to_string()));
        }
        if token.starts_with(|c: char| c.is_ascii_digit()) {
            return Ok(Term::Number(token.parse().with_context(|| format!("`{token}` is no number"))?));
        }
        let is_name = token.starts_with(|c: char| c.is_ascii_alphabetic()) && Sign::of(&token).is_none();
        ensure!(is_name, "`{token}` is no name");
        if !self.eat("(") {
            return Ok(Term::Name(token));
        }
        let mut terms = vec![self.term(1)?];
        while self.eat(",") {
            if self.eat(".") {
                ensure!(
                    self.eat(".") && self.eat(".") && self.eat(","),
                    "nobody knows how far `{token}` goes"
                );
                let last = own(self.term(1)?);
                let first = terms.pop().context("a first one")?;
                terms.push(Term::Range(own(first), last));
            } else {
                terms.push(self.term(1)?);
            }
        }
        ensure!(self.eat(")"), "a parenthesis is open");
        // `_after_MPS`
        let name = match self.0.pop_if(|next| next.starts_with('_')) {
            Some(end) => format!("{token}{OPEN}{end}"),
            None => token,
        };
        Ok(Term::Of(name, terms))
    }

    /// Everything that is left has been read, and gives the line back. How many spaces stand between signs is not compared.
    fn ends(&self, line: &str, read: &str) -> Result<()> {
        ensure!(self.0.is_empty() && tokens(read) == tokens(line), "`{line}` is read as `{read}`");
        Ok(())
    }
}

impl Term {
    /// The term that a line is.
    pub fn read(line: &str) -> Result<Term> {
        let mut rest = Rest::of(line);
        let term = rest.term(1)?;
        rest.ends(line, &term.to_string())?;
        Ok(term)
    }

    /// The question of a box, `J > BITS(I)`: two terms and how they compare.
    pub fn question(line: &str) -> Result<Term> {
        let mut rest = Rest::of(line);
        let term = rest.term(0)?;
        rest.ends(line, &term.to_string())?;
        let is_one = matches!(&term, Term::Two(_, sign, _) if *sign <= Sign::Equal);
        ensure!(is_one, "`{line}` asks nothing");
        Ok(term)
    }
}

impl Step {
    pub fn read(line: &str) -> Result<Step> {
        let mut rest = Rest::of(line);
        let first = rest.term(1)?;
        let step = match first {
            // `Encode_R,ZZ(K)`
            Term::Name(name) if rest.eat(",") => match rest.base()? {
                Term::Of(more, terms) => Step::Do(Term::Of(format!("{name},{more}"), terms)),
                other => bail!("`{name},{other}` is no name"),
            },
            first if rest.eat("=") => Step::Set(first, rest.term(1)?),
            first => Step::Do(first),
        };
        rest.ends(line, &step.to_string())?;
        match &step {
            Step::Set(Term::Name(_) | Term::Of(..), _) | Step::Do(Term::Of(..)) => Ok(step),
            // A word alone is a chart when its name has several parts, and else it is a word.
            Step::Do(Term::Name(name)) if name.contains('_') => Ok(step),
            _ => bail!("`{line}` is no step"),
        }
    }
}

/// The lines of a box as whole ones: one that ends with a sign or within a name goes on in the next.
pub fn whole(lines: &[String]) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    for line in lines {
        let line = line.trim();
        match found.last_mut() {
            Some(last) if last.ends_with('_') => last.push_str(line),
            Some(last) if last.rsplit(' ').next().is_some_and(|sign| Sign::of(sign).is_some()) => {
                last.push(' ');
                last.push_str(line);
            }
            _ => found.push(line.to_string()),
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR3, FR18: what boxes say is read into its parts and printed as it is; `×` binds more than `+`, and that more than `AND` and a question.
    #[test]
    fn boxes_are_printed_back() {
        for line in [
            "K = K + 1",
            "L(K) = X’F0’",
            "T = SRL C 19",
            "A = (SLL –1 T) + 1",
            "B = |V| – 1",
            "Next_one",
            "Do(A)",
            "V_t = 2^{T – 1}",
            "Do_it(S)_after_A",
            "Do_X’00’s",
            "Do_R,L(K)",
            "L(1,...,7) = 0",
        ] {
            assert_eq!(Step::read(line).unwrap().to_string(), line);
        }
        let Term::Two(a, Sign::Greater, b) = Term::question("J + 2 × K > L(I) AND 7").unwrap() else {
            panic!()
        };
        assert_eq!((a.to_string(), b.to_string()), ("J + 2 × K".into(), "L(I) AND 7".into()));
        let Term::Two(_, Sign::Plus, two) = *a else { panic!() };
        assert!(matches!(*two, Term::Two(_, Sign::Times, _)));
        assert_eq!(Term::read("a – b – c").unwrap(), {
            let own = |name: &str| Box::new(Term::Name(name.into()));
            Term::Two(Box::new(Term::Two(own("a"), Sign::Minus, own("b"))), Sign::Minus, own("c"))
        });
    }

    /// spec 066 FR18: words are no notation, and nothing of them is passed over.
    #[test]
    fn words_are_not_read() {
        for line in [
            "Find a marker",
            "Done",
            "K = ",
            "K = K +",
            "K = (K",
            "A(",
            "K = X’G’",
            "1 = K",
            "",
            "K = K 1",
            "| V = 1",
        ] {
            assert!(Step::read(line).is_err(), "{line}");
        }
        assert!(Term::question("K + 1").is_err() && Term::question("More of it").is_err());
        let lines = ["Do_", "it", "K = K +", "1", "T = T AND", "2", "Done"].map(str::to_string);
        assert_eq!(whole(&lines), ["Do_it", "K = K + 1", "T = T AND 2", "Done"]);
    }
}
