//! The short functions and formulas in C that RFCs have (spec 003 FR8): read, printed again and held to the text token by token, and
//! written as Lean (`crate::c::lean`). It reads what these functions use and refuses everything else.

use anyhow::{Context as _, Result, bail, ensure};

mod lean;

pub use lean::{Bound, function_of, function_of_bytes};

/// An expression, with the parentheses of the text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Name(String),
    /// `0xedb88320UL`, as the text has it.
    Number(String),
    Unary(String, Box<Expr>),
    /// `(uint8_t)i`
    Cast(Vec<String>, Box<Expr>),
    Binary(String, Box<Expr>, Box<Expr>),
    /// `a ? b : c`
    Choice(Box<Expr>, Box<Expr>, Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    Member(Box<Expr>, String),
    Call(Box<Expr>, Vec<Expr>),
    Parentheses(Box<Expr>),
}

/// The statements after `if (…)` and the like: in braces, or one without them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub statements: Vec<Statement>,
    has_braces: bool,
}

/// A variable that is declared: `mtf[256]`, `s1 = adler & 0xffff`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Variable {
    pub name: String,
    pub size: Option<Expr>,
    pub value: Option<Expr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Statement {
    Declare(Vec<String>, Vec<Variable>),
    /// `a[i] = b`, `c += d`
    Assign(Expr, String, Expr),
    /// `n++`, `--index`
    Step {
        target: Expr,
        sign: String,
        is_before: bool,
    },
    If(Expr, Block, Option<Block>),
    For {
        first: Option<Box<Statement>>,
        test: Option<Expr>,
        step: Option<Box<Statement>>,
        body: Block,
    },
    While(Expr, Block),
    Return(Option<Expr>),
    /// A call.
    Do(Expr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub result: Vec<String>,
    pub name: String,
    /// Each with its type.
    pub parameters: Vec<(Vec<String>, String)>,
    /// `(void)`
    has_void: bool,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    /// `#define BASE 65521`
    Define(String, Expr),
    Global(Vec<String>, Vec<Variable>),
    Function(Function),
}

/// Some C, each item with the comment before it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Source {
    pub items: Vec<(Item, Option<String>)>,
}

const TYPES: [&str; 13] = [
    "const", "unsigned", "signed", "int", "long", "short", "char", "void", "struct", "uint8_t", "uint32_t",
    "uint64_t", "string",
];
const SIGNS: [&str; 45] = [
    "<<=", ">>=", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "++", "--", "+=", "-=", "*=", "/=", "%=",
    "&=", "|=", "^=", "+", "-", "*", "/", "%", "<", ">", "=", "!", "~", "&", "|", "^", "?", ":", ";", ",",
    ".", "(", ")", "[", "]", "{", "}", "#",
];
/// The signs with two sides, those that bind least first.
const LEVELS: [&[&str]; 10] = [
    &["||", "or"],
    &["&&", "and"],
    &["|"],
    &["^"],
    &["&"],
    &["==", "!="],
    &["<", "<=", ">", ">="],
    &["<<", ">>"],
    &["+", "-"],
    &["*", "/", "%"],
];

/// A comment of the code.
struct Comment {
    /// How many words and signs stand before it.
    at: usize,
    text: String,
    /// Whether it stands in the line of the last of them, and so is about that.
    is_behind: bool,
}

/// The words and signs of some C, and its comments.
fn tokens(text: &str) -> Result<(Vec<String>, Vec<Comment>)> {
    let (mut found, mut comments, mut rest) = (Vec::new(), Vec::new(), text.trim_start());
    let mut is_new_line = true;
    while !rest.is_empty() {
        if let Some(inside) = rest.strip_prefix("/*") {
            let (comment, after) = inside.split_once("*/").context("a comment without an end")?;
            let text = comment.split_whitespace().collect::<Vec<_>>().join(" ");
            comments.push(Comment { at: found.len(), text, is_behind: !is_new_line });
            rest = after.trim_start();
            is_new_line |= after[..after.len() - rest.len()].contains('\n');
            continue;
        }
        let is_of_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let end = rest.find(|c| !is_of_word(c)).unwrap_or(rest.len());
        let end = if end > 0 {
            end
        } else {
            let sign = SIGNS.iter().find(|sign| rest.starts_with(**sign));
            sign.with_context(|| format!("`{}` is not of C", rest.chars().take(20).collect::<String>()))?
                .len()
        };
        found.push(rest[..end].to_string());
        let after = &rest[end..];
        rest = after.trim_start();
        is_new_line = after[..after.len() - rest.len()].contains('\n');
    }
    Ok((found, comments))
}

struct Parser {
    tokens: Vec<String>,
    comments: Vec<Comment>,
    at: usize,
}

impl Parser {
    fn new(text: &str) -> Result<Parser> {
        let (tokens, comments) = tokens(text)?;
        Ok(Parser { tokens, comments, at: 0 })
    }

    fn peek(&self) -> &str {
        self.tokens.get(self.at).map_or("", String::as_str)
    }

    fn next(&mut self) -> Result<String> {
        let token = self.tokens.get(self.at).context("it ends too early")?;
        self.at += 1;
        Ok(token.clone())
    }

    fn is_next(&mut self, token: &str) -> bool {
        let is_it = self.peek() == token;
        self.at += usize::from(is_it);
        is_it
    }

    fn take(&mut self, token: &str) -> Result<()> {
        ensure!(self.is_next(token), "`{token}` is not where `{}` is", self.tokens[self.at..].join(" "));
        Ok(())
    }

    fn name(&mut self) -> Result<String> {
        let name = self.next()?;
        ensure!(name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_'), "`{name}` is no name");
        Ok(name)
    }

    fn is_type(&self) -> bool {
        TYPES.contains(&self.peek())
    }

    /// `const uint8_t*`, `struct entry*`, `const string&`
    fn of_type(&mut self) -> Result<Vec<String>> {
        let mut words = Vec::new();
        while self.is_type() {
            words.push(self.next()?);
            if words.last().is_some_and(|word| word == "struct") {
                words.push(self.name()?);
            }
        }
        ensure!(!words.is_empty(), "`{}` is no type", self.peek());
        while matches!(self.peek(), "*" | "&") {
            words.push(self.next()?);
        }
        Ok(words)
    }

    /// The items, each with the comments that are about it: those before it, and those behind it in its last line. A comment that stands
    /// anywhere else is refused, for nothing would tell what it says.
    fn items(&mut self) -> Result<Vec<(Item, Option<String>)>> {
        let mut items = Vec::new();
        let mut comments = std::mem::take(&mut self.comments).into_iter().peekable();
        while self.at < self.tokens.len() {
            let start = self.at;
            let mut about = Vec::new();
            while let Some(comment) = comments.next_if(|comment| comment.at <= start) {
                about.push(comment.text);
            }
            let item = self.item()?;
            while let Some(comment) =
                comments.next_if(|comment| comment.at < self.at || comment.at == self.at && comment.is_behind)
            {
                ensure!(comment.at == self.at, "a comment inside of the code: `{}`", comment.text);
                about.push(comment.text);
            }
            items.push((item, (!about.is_empty()).then(|| about.join(" "))));
        }
        if let Some(comment) = comments.next() {
            bail!("a comment about nothing: `{}`", comment.text);
        }
        Ok(items)
    }

    fn item(&mut self) -> Result<Item> {
        if self.is_next("#") {
            self.take("define")?;
            return Ok(Item::Define(self.name()?, self.expression()?));
        }
        let start = self.at;
        let result = self.of_type()?;
        let name = self.name()?;
        if !self.is_next("(") {
            self.at = start;
            let Statement::Declare(of, variables) = self.declaration()? else { unreachable!() };
            return Ok(Item::Global(of, variables));
        }
        let has_void = self.peek() == "void" && self.tokens.get(self.at + 1).is_some_and(|next| next == ")");
        self.at += usize::from(has_void);
        let mut parameters = Vec::new();
        while !self.is_next(")") {
            ensure!(parameters.is_empty() || self.is_next(","), "a parameter without a comma");
            parameters.push((self.of_type()?, self.name()?));
        }
        ensure!(self.peek() == "{", "the function `{name}` has no body");
        let body = self.block()?;
        Ok(Item::Function(Function { result, name, parameters, has_void, body }))
    }

    fn block(&mut self) -> Result<Block> {
        if !self.is_next("{") {
            return Ok(Block { statements: vec![self.statement()?], has_braces: false });
        }
        let mut statements = Vec::new();
        while !self.is_next("}") {
            statements.push(self.statement()?);
        }
        Ok(Block { statements, has_braces: true })
    }

    fn declaration(&mut self) -> Result<Statement> {
        let of = self.of_type()?;
        let mut variables = Vec::new();
        loop {
            let name = self.name()?;
            let size = if self.is_next("[") { Some(self.expression()?) } else { None };
            ensure!(size.is_none() || self.is_next("]"), "a size without its bracket");
            let value = if self.is_next("=") { Some(self.expression()?) } else { None };
            variables.push(Variable { name, size, value });
            if self.is_next(";") {
                return Ok(Statement::Declare(of, variables));
            }
            self.take(",")?;
        }
    }

    fn statement(&mut self) -> Result<Statement> {
        if self.is_type() {
            return self.declaration();
        }
        let keyword = self.peek().to_string();
        if matches!(&keyword[..], "if" | "while" | "for" | "return") {
            self.at += 1;
        }
        match &keyword[..] {
            "if" | "while" => {
                self.take("(")?;
                let test = self.expression()?;
                self.take(")")?;
                let body = self.block()?;
                if keyword == "while" {
                    return Ok(Statement::While(test, body));
                }
                let other = if self.is_next("else") { Some(self.block()?) } else { None };
                Ok(Statement::If(test, body, other))
            }
            "for" => {
                self.take("(")?;
                let first = if self.peek() == ";" { None } else { Some(Box::new(self.simple()?)) };
                self.take(";")?;
                let test = if self.peek() == ";" { None } else { Some(self.expression()?) };
                self.take(";")?;
                let step = if self.peek() == ")" { None } else { Some(Box::new(self.simple()?)) };
                self.take(")")?;
                Ok(Statement::For { first, test, step, body: self.block()? })
            }
            "return" => {
                let value = if self.peek() == ";" { None } else { Some(self.expression()?) };
                self.take(";")?;
                Ok(Statement::Return(value))
            }
            _ => {
                let statement = self.simple()?;
                self.take(";")?;
                Ok(statement)
            }
        }
    }

    /// An assignment, a step or a call.
    fn simple(&mut self) -> Result<Statement> {
        for sign in ["++", "--"] {
            if self.is_next(sign) {
                return Ok(Statement::Step {
                    target: self.unary()?,
                    sign: sign.to_string(),
                    is_before: true,
                });
            }
        }
        let target = self.expression()?;
        let sign = self.peek().to_string();
        if matches!(&sign[..], "++" | "--") {
            self.at += 1;
            return Ok(Statement::Step { target, sign, is_before: false });
        }
        let is_assignment = sign.ends_with('=') && !matches!(&sign[..], "==" | "!=" | "<=" | ">=");
        if is_assignment {
            self.at += 1;
            return Ok(Statement::Assign(target, sign, self.expression()?));
        }
        ensure!(matches!(target, Expr::Call(..)), "a statement that does nothing");
        Ok(Statement::Do(target))
    }

    fn expression(&mut self) -> Result<Expr> {
        let test = self.binary(0)?;
        if !self.is_next("?") {
            return Ok(test);
        }
        let yes = self.expression()?;
        self.take(":")?;
        Ok(Expr::Choice(Box::new(test), Box::new(yes), Box::new(self.expression()?)))
    }

    fn binary(&mut self, level: usize) -> Result<Expr> {
        let Some(signs) = LEVELS.get(level) else { return self.unary() };
        let mut left = self.binary(level + 1)?;
        while signs.contains(&self.peek()) {
            let sign = self.next()?;
            left = Expr::Binary(sign, Box::new(left), Box::new(self.binary(level + 1)?));
        }
        Ok(left)
    }

    fn unary(&mut self) -> Result<Expr> {
        if matches!(self.peek(), "!" | "~" | "-" | "&") {
            let sign = self.next()?;
            return Ok(Expr::Unary(sign, Box::new(self.unary()?)));
        }
        if self.peek() == "("
            && self.tokens.get(self.at + 1).is_some_and(|next| TYPES.contains(&next.as_str()))
        {
            self.at += 1;
            let of = self.of_type()?;
            self.take(")")?;
            return Ok(Expr::Cast(of, Box::new(self.unary()?)));
        }
        let mut expr = if self.is_next("(") {
            let inside = self.expression()?;
            self.take(")")?;
            Expr::Parentheses(Box::new(inside))
        } else if self.peek().starts_with(|c: char| c.is_ascii_digit()) {
            Expr::Number(self.next()?)
        } else {
            Expr::Name(self.name()?)
        };
        loop {
            expr = if self.is_next("[") {
                let index = self.expression()?;
                self.take("]")?;
                Expr::Index(Box::new(expr), Box::new(index))
            } else if self.is_next(".") {
                Expr::Member(Box::new(expr), self.name()?)
            } else if self.is_next("(") {
                let mut arguments = Vec::new();
                while !self.is_next(")") {
                    ensure!(arguments.is_empty() || self.is_next(","), "an argument without a comma");
                    arguments.push(self.expression()?);
                }
                Expr::Call(Box::new(expr), arguments)
            } else {
                return Ok(expr);
            };
        }
    }
}

/// The words and signs of what was read, in their order.
struct Printer(Vec<String>);

impl Printer {
    fn put(&mut self, token: &str) {
        self.0.push(token.to_string());
    }

    fn all(&mut self, tokens: &[String]) {
        self.0.extend_from_slice(tokens);
    }

    fn list<T>(&mut self, of: &[T], print: impl Fn(&mut Self, &T)) {
        for (i, one) in of.iter().enumerate() {
            if i > 0 {
                self.put(",");
            }
            print(self, one);
        }
    }

    fn expression(&mut self, expr: &Expr) {
        match expr {
            Expr::Name(text) | Expr::Number(text) => self.put(text),
            Expr::Unary(sign, inside) => {
                self.put(sign);
                self.expression(inside);
            }
            Expr::Cast(of, inside) => {
                self.put("(");
                self.all(of);
                self.put(")");
                self.expression(inside);
            }
            Expr::Binary(sign, left, right) => {
                self.expression(left);
                self.put(sign);
                self.expression(right);
            }
            Expr::Choice(test, yes, no) => {
                self.expression(test);
                self.put("?");
                self.expression(yes);
                self.put(":");
                self.expression(no);
            }
            Expr::Index(of, index) => {
                self.expression(of);
                self.put("[");
                self.expression(index);
                self.put("]");
            }
            Expr::Member(of, name) => {
                self.expression(of);
                self.put(".");
                self.put(name);
            }
            Expr::Call(of, arguments) => {
                self.expression(of);
                self.put("(");
                self.list(arguments, Self::expression);
                self.put(")");
            }
            Expr::Parentheses(inside) => {
                self.put("(");
                self.expression(inside);
                self.put(")");
            }
        }
    }

    fn block(&mut self, block: &Block) {
        if block.has_braces {
            self.put("{");
        }
        block.statements.iter().for_each(|one| self.statement(one));
        if block.has_braces {
            self.put("}");
        }
    }

    fn declaration(&mut self, of: &[String], variables: &[Variable]) {
        self.all(of);
        self.list(variables, |out, variable| {
            out.put(&variable.name);
            if let Some(size) = &variable.size {
                out.put("[");
                out.expression(size);
                out.put("]");
            }
            if let Some(value) = &variable.value {
                out.put("=");
                out.expression(value);
            }
        });
        self.put(";");
    }

    /// A statement without its `;`.
    fn simple(&mut self, statement: &Statement) {
        match statement {
            Statement::Assign(target, sign, value) => {
                self.expression(target);
                self.put(sign);
                self.expression(value);
            }
            Statement::Step { target, sign, is_before } => {
                if *is_before {
                    self.put(sign);
                }
                self.expression(target);
                if !is_before {
                    self.put(sign);
                }
            }
            Statement::Do(call) => self.expression(call),
            other => self.statement(other),
        }
    }

    fn statement(&mut self, statement: &Statement) {
        match statement {
            Statement::Declare(of, variables) => self.declaration(of, variables),
            Statement::If(test, body, other) => {
                self.put("if");
                self.put("(");
                self.expression(test);
                self.put(")");
                self.block(body);
                if let Some(other) = other {
                    self.put("else");
                    self.block(other);
                }
            }
            Statement::For { first, test, step, body } => {
                self.put("for");
                self.put("(");
                first.iter().for_each(|one| self.simple(one));
                self.put(";");
                test.iter().for_each(|one| self.expression(one));
                self.put(";");
                step.iter().for_each(|one| self.simple(one));
                self.put(")");
                self.block(body);
            }
            Statement::While(test, body) => {
                self.put("while");
                self.put("(");
                self.expression(test);
                self.put(")");
                self.block(body);
            }
            Statement::Return(value) => {
                self.put("return");
                value.iter().for_each(|one| self.expression(one));
                self.put(";");
            }
            simple => {
                self.simple(simple);
                self.put(";");
            }
        }
    }

    fn item(&mut self, item: &Item) {
        match item {
            Item::Define(name, value) => {
                self.put("#");
                self.put("define");
                self.put(name);
                self.expression(value);
            }
            Item::Global(of, variables) => self.declaration(of, variables),
            Item::Function(function) => {
                self.all(&function.result);
                self.put(&function.name);
                self.put("(");
                if function.has_void {
                    self.put("void");
                }
                self.list(&function.parameters, |out, (of, name)| {
                    out.all(of);
                    out.put(name);
                });
                self.put(")");
                self.block(&function.body);
            }
        }
    }
}

/// Holds the words that are printed to those of the text.
fn hold(printed: &[String], text: &[String]) -> Result<()> {
    if let Some(i) = (0..printed.len().max(text.len())).find(|i| printed.get(*i) != text.get(*i)) {
        let shown = |of: &[String]| {
            of.get(i..).unwrap_or_default().iter().take(8).cloned().collect::<Vec<_>>().join(" ")
        };
        bail!("`{}` was read as `{}`", shown(text), shown(printed));
    }
    Ok(())
}

impl Source {
    /// Reads some C, which is held to what it says when it is printed.
    pub fn read(text: &str) -> Result<Source> {
        let mut parser = Parser::new(text)?;
        let source = Source { items: parser.items()? };
        let mut printer = Printer(Vec::new());
        source.items.iter().for_each(|(item, _)| printer.item(item));
        hold(&printer.0, &parser.tokens)?;
        Ok(source)
    }

    /// Reads statements that stand alone in the text, as the body of a function that is said here: `void step_2(int* next_code)`.
    pub fn read_statements(head: &str, text: &str) -> Result<Source> {
        Source::read(&format!("{head} {{ {text} }}"))
    }
}

/// Equations such as `hcode = (dcode - NDIRECT - 16) >> NPOSTFIX`, one or several. `names` are those of more than one word, which are
/// written with `_` between the words here.
pub fn equations(text: &str, names: &[&str]) -> Result<Vec<(String, Expr)>> {
    let mut line = text.split_whitespace().collect::<Vec<_>>().join(" ");
    for name in names {
        ensure!(line.contains(name), "the equation has no `{name}`");
        line = line.replace(name, &name.replace([' ', '-'], "_"));
    }
    let mut parser = Parser::new(&line)?;
    let mut found = Vec::new();
    let mut printer = Printer(Vec::new());
    while parser.at < parser.tokens.len() {
        let name = parser.name()?;
        parser.take("=")?;
        let value = parser.expression()?;
        // C has a semicolon after each, and formulas have none.
        let has_end = parser.is_next(";");
        printer.put(&name);
        printer.put("=");
        printer.expression(&value);
        if has_end {
            printer.put(";");
        }
        found.push((name, value));
    }
    ensure!(!found.is_empty(), "no equation");
    hold(&printer.0, &parser.tokens)?;
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    const CODE: &str = "#define BASE 65521 /* a prime */
      /* Both sums. */
      unsigned long update(unsigned long adler, const uint8_t* buf, int len)
      {
        unsigned long s1 = adler & 0xffff, s2;
        int n;
        for (n = 0; n < len; n++) {
          s1 = (s1 + buf[n]) % BASE;
          if (s1 == 0 and n > 2) { ++n; } else s2 ^= s1 << 1 | 3;
        }
        while (n) --n;
        return n ? (uint8_t)s1 : -s2;
      }";

    /// spec 003 FR8: C is read by its grammar, with its comments, and gives its own words when it is printed.
    #[test]
    fn code_is_read_by_its_grammar() {
        let source = Source::read(CODE).unwrap();
        let comments: Vec<Option<&str>> =
            source.items.iter().map(|(_, comment)| comment.as_deref()).collect();
        assert_eq!(comments, [Some("a prime"), Some("Both sums.")]);
        let Item::Function(update) = &source.items[1].0 else { panic!("no function") };
        assert_eq!(
            (update.name.as_str(), update.parameters.len(), update.body.statements.len()),
            ("update", 3, 5)
        );
        for wrong in [
            "int f() { goto x; }",
            "int f() { return 1 }",
            "int f() { a = 1; ",
            "int f();",
            "f(1);",
            "int f() { a; }",
            "int x = 'c';",
            "int f() { return 1; /* inside */ }",
            "int f() { return 1; }\n/* after all of it */",
        ] {
            assert!(Source::read(wrong).is_err(), "{wrong}");
        }
        let source =
            Source::read("/* One. */\n/* Two. */ int a;\n /* Three. */\n int b; /* Four. */ /* Five. */")
                .unwrap();
        let comments: Vec<_> = source.items.iter().map(|(_, comment)| comment.as_deref().unwrap()).collect();
        assert_eq!(comments, ["One. Two.", "Three. Four. Five."]);
    }

    /// spec 003 FR8: what binds more is read first, as in C.
    #[test]
    fn signs_bind_as_in_c() {
        let read = |text: &str| equations(&format!("x = {text}"), &[]).unwrap().remove(0).1;
        let sign = |expr: &Expr| match expr {
            Expr::Binary(sign, ..) => sign.clone(),
            other => panic!("{other:?}"),
        };
        for (text, least) in [
            ("a + b << c", "<<"),
            ("a << b < c", "<"),
            ("a & b == c", "&"),
            ("a ^ b & c", "^"),
            ("a | b ^ c", "|"),
            ("a + b * c", "+"),
            ("a - b - c", "-"),
            ("a && b || c", "||"),
        ] {
            assert_eq!(sign(&read(text)), least, "{text}");
        }
        let Expr::Binary(_, left, _) = read("a - b - c") else { panic!() };
        assert_eq!(sign(&left), "-");
    }

    /// spec 003 FR8: equations follow one another, and a name can have several words.
    #[test]
    fn equations_have_names() {
        let read = equations(
            "h = (d - 1) >> P\n   word id = d - (max allowed distance + 1)",
            &["word id", "max allowed distance"],
        );
        let read = read.unwrap();
        assert_eq!(read.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>(), ["h", "word_id"]);
        assert!(
            equations("a = b c", &[]).is_err()
                && equations("a = 1", &["b c"]).is_err()
                && equations("", &[]).is_err()
        );
        assert_eq!(equations("a = 1; b = 2;", &[]).unwrap().len(), 2);
    }
}
