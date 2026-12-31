//! The C in which a text writes its steps, as Lean: statements on integers and colors, each printed back and compared with the text.
//!
//! `int` is `Int32`, `uint32_t` is `UInt32` and `uint8_t` is `UInt8`, with C's conversions between them; a name that no line declares is an `int`. A name that is read
//! before anything is assigned to it is an argument. A procedure that changes its arguments gives them back.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Type {
    Int,
    Word,
    Byte,
    /// Four integers, `r`, `g`, `b` and `a`.
    Color,
    /// What a comparison gives, which is no number in Lean.
    Truth,
    /// A list of integers.
    List,
    /// A function that the steps get: `decode_weight(n)`.
    Function,
}

impl Type {
    fn lean(self) -> &'static str {
        match self {
            Type::Int => "Int32",
            Type::Word => "UInt32",
            Type::Byte => "UInt8",
            Type::Color => "Color",
            Type::Truth => "Bool",
            Type::List => "List Int32",
            Type::Function => "Int32 → Int32",
        }
    }

    fn of(word: &str) -> Option<Type> {
        Some(match word {
            "int" => Type::Int,
            "uint32_t" => Type::Word,
            "uint8_t" => Type::Byte,
            "color" => Type::Color,
            _ => return None,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expression {
    /// As it is written, `0x3F`.
    Number(String),
    Name(String),
    /// `( … )`, with several for a color or two results.
    Group(Vec<Expression>),
    Index(String, Box<Expression>),
    Field(String, String),
    Call(String, Vec<Expression>),
    Unary(String, Box<Expression>),
    Binary(String, Box<Expression>, Box<Expression>),
    Choice(Box<Expression>, Box<Expression>, Box<Expression>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Statement {
    /// `int a = 1, b;`, with the words before the names, and a list with how many items it has.
    Declare(Vec<String>, Vec<(String, Option<Expression>)>),
    List(Vec<String>, String, String, Vec<Expression>),
    /// `a = b`, `a |= b` or `a = b = c`, with the operator.
    Assign(Expression, String, Expression),
    If(Expression, Vec<Statement>, Option<Vec<Statement>>, [bool; 2]),
    Return(Option<Expression>),
    Do(Expression),
}

/// The signs of C that are longer than one letter, the longest first.
const SIGNS: [&str; 21] = [
    "<<=", ">>=", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "|=", "&=", "^=", "+=", "-=", "*=", "/=",
    "++", "--", "->", "::",
];

/// The words and signs of a piece of code, without comments.
fn tokens(code: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in code.lines() {
        let mut rest = line.split("//").next().unwrap_or_default().trim_start();
        while let Some(c) = rest.chars().next() {
            let length = if c.is_alphanumeric() || c == '_' {
                rest.find(|c: char| !c.is_alphanumeric() && c != '_').unwrap_or(rest.len())
            } else {
                SIGNS.iter().find(|sign| rest.starts_with(**sign)).map_or(c.len_utf8(), |sign| sign.len())
            };
            out.push(rest[..length].to_string());
            rest = rest[length..].trim_start();
        }
    }
    out
}

struct Parser<'a> {
    tokens: &'a [String],
    at: usize,
}

/// The operators of C by how strong they bind, the weakest first.
const STRENGTHS: [&[&str]; 10] = [
    &["||"],
    &["&&"],
    &["|"],
    &["^"],
    &["&"],
    &["==", "!="],
    &["<=", ">=", "<", ">"],
    &["<<", ">>"],
    &["+", "-"],
    &["*", "/"],
];

impl Parser<'_> {
    fn peek(&self) -> &str {
        self.tokens.get(self.at).map_or("", String::as_str)
    }

    fn next(&mut self) -> String {
        self.at += 1;
        self.tokens.get(self.at - 1).cloned().unwrap_or_default()
    }

    fn eat(&mut self, token: &str) -> bool {
        let is_there = self.peek() == token;
        self.at += usize::from(is_there);
        is_there
    }

    fn expect(&mut self, token: &str) -> Result<()> {
        let near = self.tokens[self.at.saturating_sub(4)..(self.at + 4).min(self.tokens.len())].join(" ");
        ensure!(self.eat(token), "`{token}` is not there, near `{near}`");
        Ok(())
    }

    /// `a, b)` or `a, b }` up to the sign that ends them.
    fn list(&mut self, end: &str) -> Result<Vec<Expression>> {
        let mut all = Vec::new();
        while !self.eat(end) {
            if !all.is_empty() {
                self.expect(",")?;
            }
            all.push(self.expression()?);
        }
        Ok(all)
    }

    fn expression(&mut self) -> Result<Expression> {
        let condition = self.binary(0)?;
        if !self.eat("?") {
            return Ok(condition);
        }
        let yes = self.expression()?;
        self.expect(":")?;
        Ok(Expression::Choice(Box::new(condition), Box::new(yes), Box::new(self.expression()?)))
    }

    fn binary(&mut self, strength: usize) -> Result<Expression> {
        let Some(operators) = STRENGTHS.get(strength) else { return self.unary() };
        let mut left = self.binary(strength + 1)?;
        while operators.contains(&self.peek()) {
            let operator = self.next();
            left = Expression::Binary(operator, Box::new(left), Box::new(self.binary(strength + 1)?));
        }
        Ok(left)
    }

    fn unary(&mut self) -> Result<Expression> {
        if matches!(self.peek(), "-" | "~" | "!") {
            return Ok(Expression::Unary(self.next(), Box::new(self.unary()?)));
        }
        if self.eat("(") {
            return Ok(Expression::Group(self.list(")")?));
        }
        let name = self.next();
        if name.starts_with(|c: char| c.is_ascii_digit()) {
            return Ok(Expression::Number(name));
        }
        ensure!(name.starts_with(|c: char| c.is_alphabetic()), "no expression begins with `{name}`");
        Ok(if self.eat("(") {
            Expression::Call(name, self.list(")")?)
        } else if self.eat("[") {
            let place = self.expression()?;
            self.expect("]")?;
            Expression::Index(name, Box::new(place))
        } else if self.eat(".") {
            Expression::Field(name, self.next())
        } else {
            Expression::Name(name)
        })
    }

    /// A statement, or what stands between `{` and `}`, and whether it has these signs.
    fn body(&mut self) -> Result<(Vec<Statement>, bool)> {
        if !self.eat("{") {
            return Ok((vec![self.statement()?], false));
        }
        let mut all = Vec::new();
        while !self.eat("}") {
            all.push(self.statement()?);
        }
        Ok((all, true))
    }

    /// The end of a statement, whose sign can be left out behind the last one.
    fn end(&mut self) -> Result<()> {
        if self.at == self.tokens.len() { Ok(()) } else { self.expect(";") }
    }

    fn statement(&mut self) -> Result<Statement> {
        if self.eat("if") {
            self.expect("(")?;
            let condition = self.expression()?;
            self.expect(")")?;
            let (yes, one) = self.body()?;
            let (no, two) = if self.eat("else") {
                let (no, has_signs) = self.body()?;
                (Some(no), has_signs)
            } else {
                (None, false)
            };
            return Ok(Statement::If(condition, yes, no, [one, two]));
        }
        if self.eat("return") {
            let value = if self.peek() == ";" { None } else { Some(self.expression()?) };
            self.end()?;
            return Ok(Statement::Return(value));
        }
        let mut words = Vec::new();
        while matches!(self.peek(), "static" | "const") || Type::of(self.peek()).is_some() {
            words.push(self.next());
        }
        if !words.is_empty() {
            let mut all = Vec::new();
            loop {
                let name = self.next();
                if self.eat("[") {
                    let count = self.next();
                    self.expect("]")?;
                    self.expect("=")?;
                    self.expect("{")?;
                    let items = self.list("}")?;
                    self.end()?;
                    return Ok(Statement::List(words, name, count, items));
                }
                all.push((name, if self.eat("=") { Some(self.expression()?) } else { None }));
                if !self.eat(",") {
                    break;
                }
            }
            self.end()?;
            return Ok(Statement::Declare(words, all));
        }
        let left = self.expression()?;
        let operator = self.peek().to_string();
        let is_assignment = operator.ends_with('=') && !matches!(&*operator, "==" | "!=" | "<=" | ">=");
        if !is_assignment {
            self.end()?;
            return Ok(Statement::Do(left));
        }
        self.at += 1;
        let right = self.expression()?;
        self.end()?;
        Ok(Statement::Assign(left, operator, right))
    }
}

/// The tokens of what was read, to compare them with those of the text.
#[derive(Default)]
struct Printer(Vec<String>);

impl Printer {
    fn put(&mut self, token: &str) {
        self.0.push(token.to_string());
    }

    fn all(&mut self, tokens: &[&str]) {
        tokens.iter().for_each(|own| self.put(own));
    }

    fn list(&mut self, all: &[Expression]) {
        for (i, one) in all.iter().enumerate() {
            if i > 0 {
                self.put(",");
            }
            self.expression(one);
        }
    }

    fn expression(&mut self, of: &Expression) {
        match of {
            Expression::Number(own) | Expression::Name(own) => self.put(own),
            Expression::Group(all) => {
                self.put("(");
                self.list(all);
                self.put(")");
            }
            Expression::Index(name, place) => {
                self.all(&[name, "["]);
                self.expression(place);
                self.put("]");
            }
            Expression::Field(name, field) => self.all(&[name, ".", field]),
            Expression::Call(name, all) => {
                self.all(&[name, "("]);
                self.list(all);
                self.put(")");
            }
            Expression::Unary(operator, own) => {
                self.put(operator);
                self.expression(own);
            }
            Expression::Binary(operator, left, right) => {
                self.expression(left);
                self.put(operator);
                self.expression(right);
            }
            Expression::Choice(condition, yes, no) => {
                self.expression(condition);
                self.put("?");
                self.expression(yes);
                self.put(":");
                self.expression(no);
            }
        }
    }

    fn body(&mut self, all: &[Statement], has_signs: bool) {
        if has_signs {
            self.put("{");
        }
        all.iter().for_each(|own| self.statement(own));
        if has_signs {
            self.put("}");
        }
    }

    fn statement(&mut self, of: &Statement) {
        match of {
            Statement::Declare(words, all) => {
                words.iter().for_each(|own| self.put(own));
                for (i, (name, value)) in all.iter().enumerate() {
                    if i > 0 {
                        self.put(",");
                    }
                    self.put(name);
                    if let Some(value) = value {
                        self.put("=");
                        self.expression(value);
                    }
                }
                self.put(";");
            }
            Statement::List(words, name, count, items) => {
                words.iter().for_each(|own| self.put(own));
                self.all(&[name, "[", count, "]", "=", "{"]);
                self.list(items);
                self.all(&["}", ";"]);
            }
            Statement::Assign(left, operator, right) => {
                self.expression(left);
                self.put(operator);
                self.expression(right);
                self.put(";");
            }
            Statement::If(condition, yes, no, [one, two]) => {
                self.all(&["if", "("]);
                self.expression(condition);
                self.put(")");
                self.body(yes, *one);
                if let Some(no) = no {
                    self.put("else");
                    self.body(no, *two);
                }
            }
            Statement::Return(value) => {
                self.put("return");
                if let Some(value) = value {
                    self.expression(value);
                }
                self.put(";");
            }
            Statement::Do(own) => {
                self.expression(own);
                self.put(";");
            }
        }
    }
}

/// A piece of code that was read: its statements, and what it takes where it is a function: the names with their types, and whether it changes them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Code {
    pub statements: Vec<Statement>,
    pub takes: Option<Vec<(String, Type, bool)>>,
    pub gives: Option<Type>,
}

/// Reads a piece of code, or one function with its name, and compares what was read with the text.
pub fn read(code: &str) -> Result<Code> {
    let tokens = tokens(code);
    let mut parser = Parser { tokens: &tokens, at: 0 };
    // `uint32_t hash52( uint32_t p ) {`, `bit_transfer_signed( int& a, int& b ) {`, `void clamp_unorm8( color c ) {`
    let head = tokens.iter().take_while(|own| *own != "{").collect::<Vec<_>>();
    let has_own = |token: &str| head.iter().any(|own| *own == token);
    let is_function = head.len() < tokens.len()
        && head.last().is_some_and(|own| *own == ")")
        && !has_own("if")
        && !has_own(";");
    let mut out = Code { statements: vec![], takes: None, gives: None };
    if is_function {
        out.gives = Type::of(parser.peek());
        if out.gives.is_some() || parser.peek() == "void" {
            parser.at += 1;
        }
        parser.at += 1;
        parser.expect("(")?;
        let mut takes = Vec::new();
        while !parser.eat(")") {
            if !takes.is_empty() {
                parser.expect(",")?;
            }
            let own = Type::of(&parser.next()).context("the type of an argument")?;
            // A color goes to a procedure to be changed, though C would copy it.
            let is_changed = parser.eat("&") || own == Type::Color && out.gives.is_none();
            takes.push((parser.next(), own, is_changed));
        }
        out.takes = Some(takes);
        let begin = parser.at;
        (out.statements, _) = parser.body()?;
        ensure!(parser.at == tokens.len(), "something stands behind the function");
        compare(&out.statements, &tokens[begin + 1..tokens.len() - 1])?;
        return Ok(out);
    }
    while parser.at < tokens.len() {
        out.statements.push(parser.statement()?);
    }
    compare(&out.statements, &tokens)?;
    Ok(out)
}

fn compare(statements: &[Statement], tokens: &[String]) -> Result<()> {
    let mut printer = Printer::default();
    statements.iter().for_each(|own| printer.statement(own));
    let same = printer.0.iter().zip(tokens).take_while(|(one, two)| one == two).count();
    // The last sign can be left out.
    let is_all = same == tokens.len() && printer.0[same..].iter().all(|own| own == ";");
    ensure!(is_all, "it is not printed back as it is, from {:?}", &tokens[same..tokens.len().min(same + 6)]);
    Ok(())
}

/// What the writer of Lean knows of a function: what it takes, and what it gives, or nothing if it changes its arguments.
#[derive(Clone, Debug)]
pub struct Function {
    pub takes: Vec<Type>,
    pub gives: Option<Type>,
}

/// The functions of the text and of the library, by their names.
pub type Functions = BTreeMap<String, Function>;

struct Writer<'a> {
    functions: &'a Functions,
    types: BTreeMap<String, Type>,
    /// The names that have a value already.
    known: BTreeSet<String>,
    /// Those that are assigned to again.
    changed: BTreeSet<String>,
    /// What stands behind a `return` that says nothing, and the type of what it gives.
    gives: String,
    of: Type,
    out: String,
}

/// The name of a field of a color.
fn field(name: &str) -> &str {
    if name == "alpha" { "a" } else { name }
}

/// The name in Lean, where `prime`-like or upper names are as they are.
fn converted(text: String, from: Type, to: Type) -> String {
    match (from, to) {
        (one, two) if one == two => text,
        (Type::Byte, Type::Int) => format!("{text}.toUInt32.toInt32"),
        (Type::Byte, Type::Word) | (Type::Int, Type::Word) => format!("{text}.toUInt32"),
        (Type::Word, Type::Int) => format!("{text}.toInt32"),
        (Type::Word, Type::Byte) => format!("{text}.toUInt8"),
        (Type::Int, Type::Byte) => format!("{text}.toUInt32.toUInt8"),
        (Type::Truth, _) => format!("(if {text} then 1 else 0)"),
        (_, Type::Truth) => format!("({text} != 0)"),
        _ => text,
    }
}

impl Writer<'_> {
    fn type_of(&self, name: &str) -> Type {
        self.types.get(name).copied().unwrap_or(Type::Int)
    }

    fn as_(&self, of: &Expression, to: Type) -> Result<String> {
        let (text, own) = self.expression(of)?;
        // A number is one of the type that is needed.
        Ok(if matches!(of, Expression::Number(_)) && to != Type::Truth {
            text
        } else {
            converted(text, own, to)
        })
    }

    /// The Lean of an expression, which stands in parentheses unless it's one word, and its type.
    fn expression(&self, of: &Expression) -> Result<(String, Type)> {
        Ok(match of {
            Expression::Number(own) => (own.clone(), Type::Int),
            Expression::Name(name) => (name.clone(), self.type_of(name)),
            Expression::Group(all) => match &all[..] {
                [one] => self.expression(one)?,
                [_, _] => {
                    let both =
                        all.iter().map(|own| Ok(self.expression(own)?.0)).collect::<Result<Vec<_>>>()?;
                    (format!("({})", both.join(", ")), Type::Color)
                }
                _ => {
                    let all = all.iter().map(|own| self.as_(own, Type::Int)).collect::<Result<Vec<_>>>()?;
                    (format!("(⟨{}⟩ : Color)", all.join(", ")), Type::Color)
                }
            },
            Expression::Index(name, place) => {
                (format!("({name}.getD {}.toNatClampNeg 0)", self.as_(place, Type::Int)?), Type::Int)
            }
            Expression::Field(name, own) => (format!("{name}.{}", field(own)), Type::Int),
            // The quotient within is no integer.
            Expression::Call(name, all) if name == "ceil" => match &all[..] {
                [Expression::Binary(operator, one, two)] if operator == "/" => (
                    format!("(ceiling {} {})", self.as_(one, Type::Int)?, self.as_(two, Type::Int)?),
                    Type::Int,
                ),
                _ => bail!("`ceil` of something else than a quotient"),
            },
            Expression::Call(name, all) => {
                let known = self.functions.get(name).with_context(|| format!("no function `{name}`"))?;
                ensure!(known.takes.len() == all.len(), "`{name}` has {} arguments", all.len());
                let all = all.iter().zip(&known.takes).map(|(own, of)| self.as_(own, *of));
                let all = all.collect::<Result<Vec<_>>>()?;
                (format!("({name} {})", all.join(" ")), known.gives.unwrap_or(Type::Int))
            }
            Expression::Unary(operator, own) => match &**operator {
                "!" => (format!("(!{})", self.as_(own, Type::Truth)?), Type::Truth),
                _ => {
                    let (_, of) = self.expression(own)?;
                    let of = if of == Type::Word { of } else { Type::Int };
                    let sign = if operator == "~" { "~~~" } else { "-" };
                    (format!("({sign}{})", self.as_(own, of)?), of)
                }
            },
            Expression::Binary(operator, left, right) => {
                if matches!(&**operator, "&&" | "||") {
                    let (left, right) = (self.as_(left, Type::Truth)?, self.as_(right, Type::Truth)?);
                    return Ok((format!("({left} {operator} {right})"), Type::Truth));
                }
                // The type of a shift is that of what is shifted, and otherwise both sides have the same.
                let (own, other) = (self.expression(left)?.1, self.expression(right)?.1);
                let is_shift = matches!(&**operator, "<<" | ">>");
                let is_word = own == Type::Word || other == Type::Word && !is_shift;
                let of = if is_word { Type::Word } else { Type::Int };
                let (left, right) = (self.as_(left, of)?, self.as_(right, of)?);
                // A number alone does not say what it is.
                let is_of_bits = is_shift || matches!(&**operator, "&" | "|" | "^");
                let typed = |own: String, is_needed: bool| {
                    let is_number = is_needed && own.starts_with(|c: char| c.is_ascii_digit());
                    if is_number { format!("({own} : {})", of.lean()) } else { own }
                };
                let (left, right) = (typed(left, true), typed(right, is_of_bits));
                let (sign, gives) = match &**operator {
                    "<<" => ("<<<", of),
                    ">>" => (">>>", of),
                    "|" => ("|||", of),
                    "&" => ("&&&", of),
                    "^" => ("^^^", of),
                    "==" | "!=" => (&**operator, Type::Truth),
                    "<" | ">" | "<=" | ">=" => (&**operator, Type::Truth),
                    _ => (&**operator, of),
                };
                let text = format!("({left} {sign} {right})");
                (
                    if matches!(sign, "<" | ">" | "<=" | ">=") { format!("(decide {text})") } else { text },
                    gives,
                )
            }
            Expression::Choice(condition, yes, no) => {
                let (yes, no) = (self.as_(yes, Type::Int)?, self.as_(no, Type::Int)?);
                (format!("(if {} then {yes} else {no})", self.as_(condition, Type::Truth)?), Type::Int)
            }
        })
    }

    fn line(&mut self, depth: usize, text: &str) {
        let _ = writeln!(self.out, "{}{text}", "  ".repeat(depth));
    }

    /// Give a name a value.
    fn set(&mut self, depth: usize, name: &str, value: &str) {
        if self.known.insert(name.to_string()) {
            let word = if self.changed.contains(name) { "let mut" } else { "let" };
            let of = self.type_of(name).lean();
            self.line(depth, &format!("{word} {name} : {of} := {value}"));
        } else {
            self.line(depth, &format!("{name} := {value}"));
        }
    }

    fn put(&mut self, depth: usize, left: &Expression, value: &str) -> Result<()> {
        match left {
            Expression::Name(name) => self.set(depth, name, value),
            Expression::Field(name, own) => {
                self.line(depth, &format!("{name} := {{ {name} with {} := {value} }}", field(own)));
            }
            Expression::Group(all) => {
                let names = all.iter().map(|own| Ok(self.expression(own)?.0)).collect::<Result<Vec<_>>>()?;
                self.line(depth, &format!("({}) := {value}", names.join(", ")));
            }
            _ => bail!("nothing can be assigned to {left:?}"),
        }
        Ok(())
    }

    fn statement(&mut self, depth: usize, of: &Statement) -> Result<()> {
        match of {
            Statement::Declare(_, all) => {
                for (name, value) in all {
                    // One without a value gets it later, and has been declared at the top if that is in a branch.
                    if let Some(value) = value {
                        let value = self.as_(value, self.type_of(name))?;
                        self.set(depth, name, &value);
                    }
                }
            }
            Statement::List(_, name, _, items) => {
                let items = items.iter().map(|own| self.as_(own, Type::Int)).collect::<Result<Vec<_>>>()?;
                self.line(depth, &format!("let {name} : List Int32 := [{}]", items.join(", ")));
            }
            Statement::Assign(left, operator, right) => {
                let own = match left {
                    Expression::Name(name) => self.type_of(name),
                    Expression::Group(_) => Type::Color,
                    _ => Type::Int,
                };
                let value = if operator == "=" {
                    if let Expression::Name(name) = left
                        && !self.types.contains_key(name)
                    {
                        let of = self.expression(right)?.1;
                        self.types.insert(name.clone(), if of == Type::Truth { Type::Int } else { of });
                    }
                    let own = if let Expression::Name(name) = left { self.type_of(name) } else { own };
                    self.as_(right, own)?
                } else {
                    let whole = operator.trim_end_matches('=').to_string();
                    let whole = Expression::Binary(whole, Box::new(left.clone()), Box::new(right.clone()));
                    self.as_(&whole, own)?
                };
                self.put(depth, left, &value)?;
            }
            Statement::If(condition, yes, no, _) => {
                let condition = self.as_(condition, Type::Truth)?;
                self.line(depth, &format!("if {condition} then"));
                yes.iter().try_for_each(|own| self.statement(depth + 1, own))?;
                if let Some(no) = no {
                    self.line(depth, "else");
                    no.iter().try_for_each(|own| self.statement(depth + 1, own))?;
                }
            }
            Statement::Return(value) => {
                let value = match value {
                    Some(value) => self.as_(value, self.of)?,
                    None => self.gives.clone(),
                };
                self.line(depth, &format!("return {value}"));
            }
            Statement::Do(Expression::Call(name, all)) => {
                let values = all.iter().map(|own| Ok(self.expression(own)?.0)).collect::<Result<Vec<_>>>()?;
                match (&**name, &all[..], &values[..]) {
                    ("swap", [Expression::Name(_), _], [one, two]) => {
                        self.line(depth, &format!("({one}, {two}) := ({two}, {one})"));
                    }
                    ("swap", [Expression::Field(name, a), Expression::Field(_, b)], [one, two]) => {
                        self.line(
                            depth,
                            &format!(
                                "{name} := {{ {name} with {} := {two}, {} := {one} }}",
                                field(a),
                                field(b)
                            ),
                        );
                    }
                    (_, _, values) => {
                        ensure!(self.functions.contains_key(name), "no procedure `{name}`");
                        let [left, right] = [", ", " "].map(|apart| values.join(apart));
                        let left = if values.len() == 1 { left } else { format!("({left})") };
                        self.line(depth, &format!("{left} := {name} {right}"));
                    }
                }
            }
            Statement::Do(own) => bail!("a statement that does nothing: {own:?}"),
        }
        Ok(())
    }
}

/// How often something is assigned to each name, and those that get their first value in a branch or a field at a time.
#[derive(Default)]
struct Uses {
    count: BTreeMap<String, usize>,
    first_in_a_branch: Vec<String>,
    declared: BTreeMap<String, Type>,
}

impl Uses {
    fn assign(&mut self, left: &Expression, is_in_a_branch: bool) {
        match left {
            Expression::Name(name) | Expression::Field(name, _) => {
                let count = self.count.entry(name.clone()).or_default();
                *count += 1;
                if *count == 1 && (is_in_a_branch || matches!(left, Expression::Field(..))) {
                    self.first_in_a_branch.push(name.clone());
                }
            }
            // Several get their values at once: they have to be there before.
            Expression::Group(all) => all.iter().for_each(|own| self.assign(own, true)),
            _ => {}
        }
    }

    fn of(&mut self, all: &[Statement], is_in_a_branch: bool) {
        for own in all {
            match own {
                Statement::Declare(words, all) => {
                    let of = words.last().and_then(|own| Type::of(own)).unwrap_or(Type::Int);
                    for (name, value) in all {
                        self.declared.insert(name.clone(), of);
                        if value.is_some() {
                            self.assign(&Expression::Name(name.clone()), is_in_a_branch);
                        }
                    }
                }
                Statement::List(_, name, ..) => drop(self.declared.insert(name.clone(), Type::List)),
                Statement::Assign(left, ..) => self.assign(left, is_in_a_branch),
                Statement::If(_, yes, no, _) => {
                    self.of(yes, true);
                    self.of(no.as_deref().unwrap_or_default(), true);
                }
                Statement::Do(Expression::Call(_, all)) => all.iter().for_each(|own| {
                    // A procedure changes them, so that they aren't new behind it.
                    self.assign(own, false);
                    self.assign(own, false);
                }),
                _ => {}
            }
        }
    }
}

/// The Lean function of a piece of code: its name, what it takes where the text doesn't say so, and what it gives: a type and the names.
pub fn lean(
    name: &str,
    takes: &[(&str, Type)],
    gives: (&str, &str),
    code: &Code,
    functions: &Functions,
) -> Result<String> {
    let mut takes: Vec<(String, Type)> = takes.iter().map(|(name, of)| (name.to_string(), *of)).collect();
    let (mut of, mut result) = (gives.0.to_string(), gives.1.to_string());
    if let Some(own) = &code.takes {
        takes = own.iter().map(|(name, of, _)| (name.clone(), *of)).collect();
        let changed: Vec<_> = own.iter().filter(|(_, _, is_changed)| *is_changed).collect();
        if !changed.is_empty() {
            of = changed.iter().map(|(_, of, _)| of.lean()).collect::<Vec<_>>().join(" × ");
            result = changed.iter().map(|(name, _, _)| name.as_str()).collect::<Vec<_>>().join(", ");
            if changed.len() > 1 {
                result = format!("({result})");
            }
        } else if let Some(own) = code.gives {
            of = own.lean().to_string();
        }
    }
    let mut uses = Uses::default();
    uses.of(&code.statements, false);
    let mut writer = Writer {
        functions,
        types: uses.declared.clone(),
        known: BTreeSet::new(),
        changed: BTreeSet::new(),
        gives: result.clone(),
        of: code.gives.unwrap_or(Type::Int),
        out: String::new(),
    };
    writer.types.extend(takes.iter().cloned());
    for (name, own) in &takes {
        writer.known.insert(name.clone());
        if uses.count.contains_key(name) {
            writer.line(1, &format!("let mut {name} : {} := {name}", own.lean()));
        }
    }
    writer.changed.extend(uses.count.iter().filter(|(_, count)| **count > 1).map(|(name, _)| name.clone()));
    for name in uses.first_in_a_branch {
        if writer.known.insert(name.clone()) {
            let own = writer.types.get(&name).copied();
            let own = own.unwrap_or(if matches!(&*name, "e0" | "e1") { Type::Color } else { Type::Int });
            writer.types.insert(name.clone(), own);
            let zero = if own == Type::Color { "⟨0, 0, 0, 0⟩" } else { "0" };
            writer.line(1, &format!("let mut {name} : {} := {zero}", own.lean()));
        }
    }
    code.statements.iter().try_for_each(|own| writer.statement(1, own))?;
    let ends_with_a_value = |all: &[Statement]| matches!(all.last(), Some(Statement::Return(Some(_))));
    let is_ended = match code.statements.last() {
        Some(Statement::If(_, yes, Some(no), _)) => {
            // `if … { return 0; } else if … else { return 3; }`
            let mut no = no;
            while let [Statement::If(_, _, Some(next), _)] = &no[..] {
                no = next;
            }
            ends_with_a_value(yes) && ends_with_a_value(no)
        }
        _ => ends_with_a_value(&code.statements),
    };
    if !is_ended {
        writer.line(1, &format!("return {result}"));
    }
    let mut out = format!("def {name}");
    for own in takes.chunk_by(|one, two| one.1 == two.1) {
        let all: Vec<&str> = own.iter().map(|(name, _)| name.as_str()).collect();
        let _ = write!(out, " ({} : {})", all.join(" "), own[0].1.lean());
    }
    let _ = write!(out, " : {of} := Id.run do\n{}", writer.out);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR8: C's statements become Lean with the types of C, a name that gets its value in a branch is there before it, and a procedure gives back what it changes.
    #[test]
    fn code_is_lean() -> Result<()> {
        let names =
            Functions::from([("move".to_string(), Function { takes: vec![Type::Int; 2], gives: None })]);
        let code =
            read("move( v1, v0 );\nif (v1 >= 0x10) {\n  y = v0 << 4; // more\n} else y = ~v0;\ny |= 1;")?;
        let takes = [("v0", Type::Int), ("v1", Type::Int)];
        assert_eq!(
            lean("f", &takes, ("Int32", "y"), &code, &names)?,
            "def f (v0 v1 : Int32) : Int32 := Id.run do\n  let mut v0 : Int32 := v0\n  let mut v1 : Int32 := v1\n  let mut y : Int32 := 0\n  (v1, v0) := move v1 v0\n  if (decide (v1 >= 0x10)) then\n    y := (v0 <<< (4 : Int32))\n  else\n    y := (~~~v0)\n  y := (y ||| (1 : Int32))\n  return y\n"
        );
        let code = read("uint32_t h( uint32_t p )\n{\n  p ^= p >> 15;\n  return p;\n}")?;
        assert_eq!(
            lean("h", &[], ("", ""), &code, &names)?,
            "def h (p : UInt32) : UInt32 := Id.run do\n  let mut p : UInt32 := p\n  p := (p ^^^ (p >>> (15 : UInt32)))\n  return p\n"
        );
        assert!(read("a = (b;").is_err());
        Ok(())
    }
}
