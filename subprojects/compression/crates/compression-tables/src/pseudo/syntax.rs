//! How the code is written.

use anyhow::{Context as _, Result, bail, ensure};

use super::lean::Ty;

#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    /// A number with how it is written.
    Number(u128, String),
    Name(String),
    Index(String, Box<Expr>),
    /// The bytes from one place to another.
    Slice(String, Box<Expr>, Box<Expr>),
    Call(String, Vec<Expr>),
    Cast(Ty, Box<Expr>),
    Not(Box<Expr>),
    Binary(&'static str, Box<Expr>, Box<Expr>),
    /// `{low, high}`
    List(Vec<Expr>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Statement {
    Comment(String),
    /// `u64 words[2] = …;` has how many there are.
    Declare(Option<Ty>, String, Option<Expr>, Expr),
    Assign(Expr, Expr),
    Call(Expr),
    /// `for (i = a; i < b; i++)` with `true`, and `for (i = a; i >= 0; i--)` with `false` and no end.
    For(String, Expr, Option<Expr>, Vec<Statement>),
    While(Expr, Vec<Statement>),
    If(Expr, Vec<Statement>),
    /// With what the comment behind it says of it.
    Return(Expr, String),
}

/// A function, or statements that are none.
#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub name: Option<String>,
    /// What stands above its first line.
    pub above: Vec<String>,
    /// Those without a type are words, and of an array the text says how many items it has: `data[16]`.
    pub parameters: Vec<(String, Option<Ty>)>,
    pub counts: Vec<(String, String)>,
    pub body: Vec<Statement>,
}

#[derive(Clone, Debug, PartialEq)]
enum Token {
    Number(u128, String),
    Name(String),
    Sign(&'static str),
}

/// Where a comment stands: above what it is about in a line of its own, behind it in its line, or below it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    Above,
    Behind,
    /// Far to the right of the statement before it.
    Below,
}

/// Tokens, and the comments by the number of the token that follows, each with its place.
#[derive(Default)]
struct Tokens {
    all: Vec<Token>,
    comments: Vec<(usize, String, Place)>,
    at: usize,
}

const SIGNS: [&str; 28] = [
    "<<<", "<<", ">>", ">=", "<=", "+=", "-=", "++", "--", "=", "<", ">", "+", "-", "*", "/", "|", "~", "(",
    ")", "[", "]", "{", "}", ",", ";", ":", "&",
];

fn number(text: &str) -> Result<u128> {
    let digits = text.trim_end_matches(['U', 'L']);
    let value = match digits.strip_prefix("0x") {
        Some(hex) => u128::from_str_radix(hex, 16),
        None => digits.parse(),
    };
    value.with_context(|| format!("`{text}` is no number"))
}

impl Tokens {
    fn read(lines: &[String]) -> Result<Tokens> {
        let mut found = Tokens::default();
        for line in lines {
            let (code, comment) =
                line.split_once("//").map_or((line.as_str(), None), |(code, own)| (code, Some(own.trim())));
            let place = match (code.trim().is_empty(), code.len() - code.trim_start().len()) {
                (true, left) if left > 6 => Place::Below,
                (true, _) => Place::Above,
                (false, _) => Place::Behind,
            };
            let mut rest = code.trim();
            while !rest.is_empty() {
                let len = rest.bytes().take_while(|b| b.is_ascii_alphanumeric() || *b == b'_').count();
                let token = if len > 0 {
                    let word = &rest[..len];
                    if word.starts_with(|c: char| c.is_ascii_digit()) {
                        Token::Number(number(word)?, word.trim_end_matches(['U', 'L']).to_string())
                    } else if word == "xor" {
                        Token::Sign("xor")
                    } else {
                        Token::Name(word.to_string())
                    }
                } else {
                    let sign = SIGNS.iter().find(|sign| rest.starts_with(**sign));
                    Token::Sign(sign.with_context(|| format!("`{rest}` begins with no sign"))?)
                };
                let len = if let Token::Sign(sign) = token
                    && len == 0
                {
                    sign.len()
                } else {
                    len
                };
                found.all.push(token);
                rest = rest[len..].trim_start();
            }
            if let Some(comment) = comment {
                // Between the words of a statement a comment in its own line says nothing about either part of it.
                let is_open =
                    found.all.last().is_some_and(|last| !matches!(last, Token::Sign(";" | "{" | "}")));
                ensure!(place == Place::Behind || !is_open, "`{comment}` stands inside of a statement");
                ensure!(
                    place != Place::Below || !is_open && !found.all.is_empty(),
                    "`{comment}` is below nothing"
                );
                found.comments.push((found.all.len(), comment.to_string(), place));
            }
        }
        Ok(found)
    }

    fn is(&self, sign: &str) -> bool {
        matches!(self.all.get(self.at), Some(Token::Sign(own)) if *own == sign)
    }

    fn eat(&mut self, sign: &str) -> bool {
        let is_here = self.is(sign);
        self.at += usize::from(is_here);
        is_here
    }

    fn expect(&mut self, sign: &str) -> Result<()> {
        ensure!(self.eat(sign), "`{sign}` is missing before {:?}", self.all.get(self.at..self.at + 4));
        Ok(())
    }

    fn word(&self, more: usize) -> Option<&str> {
        match self.all.get(self.at + more) {
            Some(Token::Name(name)) => Some(name),
            _ => None,
        }
    }

    fn name(&mut self) -> Result<String> {
        let name =
            self.word(0).with_context(|| format!("no name at {:?}", self.all.get(self.at)))?.to_string();
        self.at += 1;
        Ok(name)
    }

    fn eat_word(&mut self, word: &str) -> bool {
        let is_here = self.word(0) == Some(word);
        self.at += usize::from(is_here);
        is_here
    }

    fn ty(&mut self) -> Option<Ty> {
        let ty = Ty::named(self.word(0)?)?;
        self.at += 1;
        Some(ty)
    }

    /// The binary signs from those that bind least to those that bind most, as in C.
    fn expression(&mut self) -> Result<Expr> {
        self.binary(0)
    }

    fn binary(&mut self, level: usize) -> Result<Expr> {
        const LEVELS: [&[&str]; 6] =
            [&["|"], &["xor"], &["<=", ">=", "<", ">"], &["<<<", "<<", ">>"], &["+", "-"], &["*", "/"]];
        let Some(own) = LEVELS.get(level) else { return self.unary() };
        let mut left = self.binary(level + 1)?;
        while let Some(sign) = own.iter().find(|sign| self.is(sign)) {
            self.at += 1;
            left = Expr::Binary(sign, Box::new(left), Box::new(self.binary(level + 1)?));
        }
        Ok(left)
    }

    fn unary(&mut self) -> Result<Expr> {
        if self.eat("~") {
            return Ok(Expr::Not(Box::new(self.unary()?)));
        }
        if self.is("(") {
            self.at += 1;
            if let Some(ty) = self.ty() {
                self.expect(")")?;
                return Ok(Expr::Cast(ty, Box::new(self.unary()?)));
            }
            let inside = self.expression()?;
            self.expect(")")?;
            return Ok(inside);
        }
        if let Some(Token::Number(value, text)) = self.all.get(self.at).cloned() {
            self.at += 1;
            return Ok(Expr::Number(value, text));
        }
        let name = self.name()?;
        if self.eat("(") {
            return Ok(Expr::Call(name, self.list(")")?));
        }
        if self.eat("[") {
            let first = self.expression()?;
            if self.eat(":") {
                let last = self.expression()?;
                self.expect("]")?;
                return Ok(Expr::Slice(name, Box::new(first), Box::new(last)));
            }
            self.expect("]")?;
            return Ok(Expr::Index(name, Box::new(first)));
        }
        Ok(Expr::Name(name))
    }

    /// Expressions with commas between them, up to this sign.
    fn list(&mut self, end: &str) -> Result<Vec<Expr>> {
        let mut found = Vec::new();
        while !self.eat(end) {
            found.push(self.expression()?);
            if !self.is(end) {
                self.expect(",")?;
            }
        }
        Ok(found)
    }

    fn value(&mut self) -> Result<Expr> {
        if self.eat("{") { Ok(Expr::List(self.list("}")?)) } else { self.expression() }
    }

    fn block(&mut self) -> Result<Vec<Statement>> {
        self.expect("{")?;
        let body = self.statements("}")?;
        self.expect("}")?;
        Ok(body)
    }

    /// Statements up to this sign or to the end, each with the comments that stand before it and in it.
    fn statements(&mut self, end: &str) -> Result<Vec<Statement>> {
        let mut found = Vec::new();
        while self.at < self.all.len() && !self.is(end) {
            let start = self.at;
            let statement = self.statement()?;
            let is_block = matches!(statement, Statement::For(..) | Statement::While(..) | Statement::If(..));
            let last = if is_block { start } else { self.at };
            let is_own = |(at, _, place): &(usize, String, Place)| {
                *at == start && *place == Place::Above
                    || *at > start && *at < last
                    || *at == last && last > start && *place != Place::Above
                    || is_block && *at == start + 1 && *place == Place::Behind
            };
            let (own, rest): (Vec<_>, Vec<_>) =
                std::mem::take(&mut self.comments).into_iter().partition(is_own);
            self.comments = rest;
            let above: Vec<&str> = own
                .iter()
                .filter(|(.., place)| *place == Place::Above)
                .map(|(_, text, _)| text.as_str())
                .collect();
            let behind: Vec<&str> = own
                .iter()
                .filter(|(.., place)| *place != Place::Above)
                .map(|(_, text, _)| text.as_str())
                .collect();
            if !above.is_empty() {
                found.push(Statement::Comment(above.join("; ")));
            }
            if !behind.is_empty() {
                found.push(Statement::Comment(behind.join("; ")));
            }
            let told = behind.join("; ");
            found.push(match statement {
                Statement::Return(value, _) => Statement::Return(value, told),
                other => other,
            });
        }
        // At the end of some statements that are no function a drawing can explain the last one.
        let left = std::mem::take(&mut self.comments);
        let (own, rest): (Vec<_>, Vec<_>) = left.into_iter().partition(|(at, ..)| *at <= self.at);
        self.comments = rest;
        if !own.is_empty() {
            ensure!(end == "}" && self.at == self.all.len() && !found.is_empty(), "{own:?} is about nothing");
            let told: Vec<String> = own.into_iter().map(|(_, text, _)| text).collect();
            found.push(Statement::Comment(told.join("; ")));
        }
        Ok(found)
    }

    fn statement(&mut self) -> Result<Statement> {
        if self.eat_word("return") {
            let value = self.value()?;
            self.expect(";")?;
            return Ok(Statement::Return(value, String::new()));
        }
        if self.eat_word("while") || self.word(0) == Some("if") {
            let is_loop = self.word(0) != Some("if");
            self.at += usize::from(!is_loop);
            self.expect("(")?;
            let holds = self.expression()?;
            self.expect(")")?;
            let body = self.block()?;
            return Ok(if is_loop { Statement::While(holds, body) } else { Statement::If(holds, body) });
        }
        if self.eat_word("for") {
            self.expect("(")?;
            let name = self.name()?;
            self.expect("=")?;
            let first = self.expression()?;
            self.expect(";")?;
            let holds = self.expression()?;
            self.expect(";")?;
            ensure!(self.name()? == name, "another variable goes on than `{name}`");
            let is_up = self.eat("++");
            if !is_up {
                self.expect("--")?;
            }
            self.expect(")")?;
            let end = match holds {
                Expr::Binary("<", left, end) if is_up && *left == Expr::Name(name.clone()) => Some(*end),
                Expr::Binary(">=", left, end) if !is_up && *left == Expr::Name(name.clone()) => {
                    ensure!(matches!(*end, Expr::Number(0, _)), "a loop goes down to something else than 0");
                    None
                }
                other => bail!("a loop goes on while {other:?}"),
            };
            return Ok(Statement::For(name, first, end, self.block()?));
        }
        let ty = self.ty();
        if ty.is_some() {
            let name = self.name()?;
            let count = if self.eat("[") {
                let count = self.expression()?;
                self.expect("]")?;
                Some(count)
            } else {
                None
            };
            self.expect("=")?;
            let value = self.value()?;
            self.expect(";")?;
            return Ok(Statement::Declare(ty, name, count, value));
        }
        let left = self.unary()?;
        if matches!(left, Expr::Call(..)) {
            self.expect(";")?;
            return Ok(Statement::Call(left));
        }
        let more = [("+=", "+"), ("-=", "-")].into_iter().find(|(sign, _)| self.is(sign));
        let value = if let Some((_, sign)) = more {
            self.at += 1;
            Expr::Binary(sign, Box::new(left.clone()), Box::new(self.expression()?))
        } else {
            self.expect("=")?;
            self.expression()?
        };
        self.expect(";")?;
        Ok(Statement::Assign(left, value))
    }
}

/// The functions of a block of code, or its statements when it has none: a line that begins at the edge and ends with a colon begins one.
pub fn blocks(code: &str) -> Result<Vec<Block>> {
    let mut found: Vec<(Option<String>, Vec<String>)> = Vec::new();
    let mut told: Vec<Vec<String>> = Vec::new();
    let lines: Vec<&str> = code.lines().collect();
    // At the edge a comment between two statements stands behind an empty line.
    for (i, pair) in lines.windows(2).enumerate() {
        let is_told = pair[1].starts_with("//") && lines[i + 2..].iter().any(|line| !line.starts_with("//"));
        ensure!(
            !is_told || pair[0].is_empty() || pair[0].starts_with("//"),
            "no line is before `{}`",
            pair[1]
        );
    }
    for line in lines {
        let is_head = !line.starts_with([' ', '/']) && line.ends_with(':');
        if is_head {
            // The comments that stand above it are its own.
            let above = found.last_mut().map_or(Vec::new(), |(_, lines)| {
                let from = lines.iter().rposition(|own| !own.starts_with("//")).map_or(0, |i| i + 1);
                lines.split_off(from)
            });
            found.push((Some(line.trim_end_matches(':').to_string()), Vec::new()));
            told.resize(found.len(), Vec::new());
            told[found.len() - 1] = above;
        } else {
            if found.is_empty() {
                found.push((None, Vec::new()));
            }
            found.last_mut().expect("there is one").1.push(line.to_string());
        }
    }
    told.resize(found.len(), Vec::new());
    let mut told = told.into_iter();
    let found: Vec<_> = found
        .into_iter()
        .map(|own| (own, told.next().unwrap_or_default()))
        .filter(|((head, lines), _)| head.is_some() || !lines.is_empty())
        .collect();
    let (found, told): (Vec<_>, Vec<_>) = found.into_iter().unzip();
    // Each line but one between two functions, or between statements, says something.
    for (i, (_, lines)) in found.iter().enumerate() {
        let is_last = i + 1 == found.len();
        // An empty line stands before a loop or a condition that follows another one.
        let is_loop =
            |line: &str| line.trim_start().starts_with("while") || line.trim_start().starts_with("if");
        let needs_gap = |at: usize| at > 0 && is_loop(&lines[at]) && !lines[at - 1].is_empty();
        ensure!(!(0..lines.len()).any(needs_gap), "no line is between two loops");
        let gaps: Vec<usize> = (0..lines.len()).filter(|i| lines[*i].is_empty()).collect();
        let is_gap = |at: &usize| {
            let ends = at.checked_sub(1).is_some_and(|before| {
                lines[before].ends_with([';', '}']) && !lines[before].starts_with("//")
            });
            ends && (*at + 1 < lines.len() || !is_last)
                && lines.get(at + 1).is_none_or(|next| next.trim() != "}")
        };
        ensure!(gaps.iter().all(is_gap), "an empty line stands in another place than between two parts");
        ensure!(
            is_last
                || gaps.last().is_some_and(|at| lines[at + 1..].iter().all(|line| line.starts_with("//"))),
            "no line is between two functions"
        );
    }
    let mut out: Vec<Block> = Vec::new();
    for ((head, lines), above) in found.into_iter().zip(told) {
        let mut tokens = Tokens::read(&lines).with_context(|| head.clone().unwrap_or_default())?;
        let body = tokens.statements("}").with_context(|| head.clone().unwrap_or_default())?;
        ensure!(tokens.at == tokens.all.len(), "{head:?} has something behind its last statement");
        if body.is_empty() {
            ensure!(head.is_none(), "{head:?} does nothing");
            continue;
        }
        let (mut name, mut parameters, mut counts) = (None, Vec::new(), Vec::new());
        if let Some(head) = head {
            let mut tokens = Tokens::read(&[head])?;
            let own = tokens.name()?;
            ensure!(out.iter().all(|block| block.name.as_ref() != Some(&own)), "{own} is there twice");
            name = Some(own);
            tokens.expect("(")?;
            while !tokens.eat(")") {
                let ty = tokens.ty();
                let own = tokens.name()?;
                let mut is_array = false;
                if tokens.eat("[") {
                    is_array = true;
                    if !tokens.is("]") {
                        counts.push((
                            own.clone(),
                            match tokens.expression()? {
                                Expr::Number(_, count) => count,
                                Expr::Name(count) => count,
                                other => bail!("`{own}` has {other:?} items"),
                            },
                        ));
                    }
                    tokens.expect("]")?;
                }
                parameters.push((own, ty.map(|ty| if is_array { ty.many() } else { ty })));
                tokens.eat(",");
            }
        }
        let above = above.iter().map(|line| line.trim_start_matches('/').trim().to_string()).collect();
        out.push(Block { name, above, parameters, counts, body });
    }
    Ok(out)
}

/// `static const u32 PRIME32_1 = 0x9E3779B1U;  // 0b1001…`: the name, the type and how the value is written, which the comment has to say with
/// binary digits.
pub fn constants(code: &str) -> Result<Vec<(String, Ty, String)>> {
    let mut found = Vec::new();
    for line in code.lines() {
        let own =
            line.trim().strip_prefix("static const ").with_context(|| format!("`{line}` is no constant"))?;
        let (code, digits) =
            own.split_once("//").with_context(|| format!("`{line}` has no binary digits"))?;
        let mut tokens = Tokens::read(&[code.to_string()])?;
        let (ty, name) = (tokens.ty().context("no type")?, tokens.name()?);
        tokens.expect("=")?;
        let Expr::Number(value, text) = tokens.expression()? else { bail!("`{line}` has no number") };
        tokens.expect(";")?;
        let bits = digits.trim().strip_prefix("0b").context("no binary digits")?;
        ensure!(u128::from_str_radix(bits, 2)? == value, "`{line}` has another value in binary digits");
        found.push((name, ty, text));
    }
    Ok(found)
}
