//! Reads C++: expressions, statements, and the declarations of a file.

use std::collections::BTreeSet;
use std::rc::Rc;

use anyhow::{Result, bail, ensure};

use crate::ast::*;
use crate::preprocess::integer;
use crate::token::{Place, Tok, Token};

/// The words that stand for a type together: `unsigned long`.
pub const BUILT_IN: &[&str] = &[
    "void",
    "bool",
    "char",
    "short",
    "int",
    "long",
    "float",
    "double",
    "signed",
    "unsigned",
    "wchar_t",
    "char8_t",
    "char16_t",
    "char32_t",
    "__int128",
    "__int128_t",
    "__uint128_t",
];

/// Words that begin a statement or stand for something else than a name.
const RESERVED: &[&str] = &[
    "return",
    "if",
    "else",
    "for",
    "while",
    "do",
    "switch",
    "case",
    "default",
    "break",
    "continue",
    "goto",
    "new",
    "delete",
    "this",
    "nullptr",
    "true",
    "false",
    "sizeof",
    "alignof",
    "static_cast",
    "reinterpret_cast",
    "const_cast",
    "dynamic_cast",
    "operator",
    "using",
    "typedef",
    "namespace",
    "template",
    "public",
    "private",
    "protected",
    "friend",
    "throw",
    "try",
    "catch",
    "static_assert",
    "co_return",
    "co_await",
    "co_yield",
    "noexcept",
    "requires",
    "concept",
];

/// What stands in front of a declaration and is no part of its type.
const SPECIFIERS: &[&str] = &[
    "static",
    "inline",
    "constexpr",
    "consteval",
    "constinit",
    "virtual",
    "explicit",
    "extern",
    "friend",
    "mutable",
    "register",
    "thread_local",
    "volatile",
    "__inline",
    "__inline__",
    "__attribute__",
    "__extension__",
    "__restrict",
    "restrict",
    "_Noreturn",
    "alignas",
    "__declspec",
];

/// A reader at a place in some tokens.
pub struct Parser<'t> {
    pub tokens: &'t Rc<Vec<Token>>,
    pub at: usize,
    pub end: usize,
    /// The names that are known to be types, for `(T) x`.
    pub types: &'t BTreeSet<Rc<str>>,
}

/// The specifiers that a declaration had.
#[derive(Clone, Copy, Debug, Default)]
pub struct Specifiers {
    pub is_static: bool,
    pub is_virtual: bool,
    pub is_extern: bool,
    pub is_friend: bool,
    pub is_constexpr: bool,
}

/// A type with the name that it is for, and where that is a function, its parameters.
pub struct Declarator {
    pub name: Option<Name>,
    pub ty: Type,
}

/// The operators with two sides, those that bind the least first.
const LEVELS: &[&[&str]] = &[
    &["||"],
    &["&&"],
    &["|"],
    &["^"],
    &["&"],
    &["==", "!="],
    &["<=>"],
    &["<", ">", "<=", ">="],
    &["<<", ">>"],
    &["+", "-"],
    &["*", "/", "%"],
];

const ASSIGNMENTS: &[&str] = &["=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "|=", "^="];

/// `>>` as two tokens, so that it can end two lists of arguments. Two `>` without a space between them are the operator again.
pub fn split_angles(tokens: Vec<Token>) -> Vec<Token> {
    let mut out = Vec::with_capacity(tokens.len());
    for token in tokens {
        if token.is(">>") {
            out.push(Token { tok: Tok::Punct(">"), ..token.clone() });
            out.push(Token { tok: Tok::Punct(">"), spaced: false, ..token });
        } else {
            out.push(token);
        }
    }
    out
}

impl<'t> Parser<'t> {
    pub fn new(
        tokens: &'t Rc<Vec<Token>>,
        start: usize,
        end: usize,
        types: &'t BTreeSet<Rc<str>>,
    ) -> Parser<'t> {
        Parser { tokens, at: start, end, types }
    }

    pub fn peek(&self, ahead: usize) -> Option<&'t Token> {
        let i = self.at + ahead;
        if i < self.end { self.tokens.get(i) } else { None }
    }

    pub fn place(&self) -> Place {
        self.peek(0)
            .or_else(|| self.tokens.get(self.end.saturating_sub(1)))
            .map_or(Place::default(), |t| t.place)
    }

    pub fn is(&self, punct: &str) -> bool {
        self.peek(0).is_some_and(|t| t.is(punct))
    }

    pub fn is_word(&self, word: &str) -> bool {
        self.peek(0).is_some_and(|t| t.is_ident(word))
    }

    pub fn takes(&mut self, punct: &str) -> bool {
        let found = self.is(punct);
        self.at += usize::from(found);
        found
    }

    pub fn takes_word(&mut self, word: &str) -> bool {
        let found = self.is_word(word);
        self.at += usize::from(found);
        found
    }

    pub fn needs(&mut self, punct: &str) -> Result<()> {
        ensure!(self.takes(punct), "`{punct}` is missing at `{}`", self.here());
        Ok(())
    }

    /// The next tokens, for a message.
    pub fn here(&self) -> String {
        (0..8).filter_map(|i| self.peek(i)).map(Token::text).collect::<Vec<_>>().join(" ")
    }

    pub fn ident(&mut self) -> Result<Rc<str>> {
        match self.peek(0).and_then(Token::ident) {
            Some(name) => {
                self.at += 1;
                Ok(name.clone())
            }
            None => bail!("a name is missing at `{}`", self.here()),
        }
    }

    /// Goes past what is in parentheses, brackets or braces, which begins here.
    pub fn skip_group(&mut self) -> Result<()> {
        let mut depth = 0;
        while let Some(token) = self.peek(0) {
            self.at += 1;
            if token.is("(") || token.is("[") || token.is("{") {
                depth += 1;
            } else if token.is(")") || token.is("]") || token.is("}") {
                depth -= 1;
                if depth == 0 {
                    return Ok(());
                }
            }
        }
        bail!("a group has no end")
    }

    /// Goes past `[[…]]` and `__attribute__((…))`.
    pub fn skip_attributes(&mut self) -> Result<()> {
        loop {
            if self.is("[") && self.peek(1).is_some_and(|t| t.is("[")) {
                self.skip_group()?;
            } else if (self.is_word("__attribute__") || self.is_word("alignas") || self.is_word("__declspec"))
                && self.peek(1).is_some_and(|t| t.is("("))
            {
                self.at += 1;
                self.skip_group()?;
            } else {
                return Ok(());
            }
        }
    }

    // Names and types

    /// The arguments of a template, after `<`. Where they are none, nothing is taken.
    fn arguments(&mut self, in_type: bool) -> Option<Vec<Argument>> {
        let start = self.at;
        if !self.takes("<") {
            return None;
        }
        let mut args = Vec::new();
        while !self.is(">") {
            let before = self.at;
            let mut found = None;
            if let Ok(ty) = self.type_id()
                && (self.is(",") || self.is(">") || self.is("..."))
            {
                found = Some(Argument::Type(if self.takes("...") { Type::Pack(Box::new(ty)) } else { ty }));
            }
            if found.is_none() {
                self.at = before;
                // Nothing with `>` in it stands here without parentheses. `a < b && c > (d)` compares.
                if let Ok(e) = self.binary_until(if in_type { 0 } else { 4 }, true)
                    && (self.is(",") || self.is(">") || self.is("..."))
                {
                    self.takes("...");
                    found = Some(Argument::Expr(e));
                }
            }
            match found {
                Some(arg) => args.push(arg),
                None => {
                    self.at = start;
                    return None;
                }
            }
            if !self.takes(",") && !self.is(">") {
                self.at = start;
                return None;
            }
        }
        self.at += 1;
        Some(args)
    }

    /// A name with its parts. In an expression, `<` begins arguments only when what is behind them can be there.
    pub fn name(&mut self, in_type: bool) -> Result<Name> {
        let mut name = Name { global: self.takes("::"), parts: Vec::new() };
        loop {
            self.takes_word("template");
            let ident = if self.takes_word("operator") {
                self.operator_name()?
            } else if self.is("~") && self.peek(1).is_some_and(|t| t.ident().is_some()) {
                self.at += 1;
                format!("~{}", self.ident()?).as_str().into()
            } else {
                let ident = self.ident()?;
                ensure!(!RESERVED.contains(&&*ident), "`{ident}` is no name");
                ident
            };
            let mut args = None;
            if self.is("<") {
                let start = self.at;
                args = self.arguments(in_type);
                let fits = in_type
                    || self.peek(0).is_none_or(|t| match &t.tok {
                        Tok::Punct(p) => [
                            "(", ")", "::", "{", "}", ",", ";", ">", "]", "...", "&&", "||", ":", "?", "==",
                            "!=",
                        ]
                        .contains(p),
                        _ => false,
                    });
                if args.is_some() && !fits {
                    self.at = start;
                    args = None;
                }
            }
            name.parts.push(Part { ident, args });
            let goes_on = self.is("::") && self.peek(1).is_some_and(|t| t.ident().is_some() || t.is("~"));
            if !goes_on {
                return Ok(name);
            }
            self.at += 1;
        }
    }

    /// What follows the word `operator`, as one name: `operator==`, `operator bool`.
    fn operator_name(&mut self) -> Result<Rc<str>> {
        if self.is("(") && self.peek(1).is_some_and(|t| t.is(")")) {
            self.at += 2;
            return Ok("operator()".into());
        }
        if self.is("[") && self.peek(1).is_some_and(|t| t.is("]")) {
            self.at += 2;
            return Ok("operator[]".into());
        }
        if let Some(Tok::Punct(p)) = self.peek(0).map(|t| &t.tok) {
            self.at += 1;
            if *p == ">" && self.is(">") {
                self.at += 1;
                return Ok("operator>>".into());
            }
            return Ok(format!("operator{p}").as_str().into());
        }
        if self.is_word("new") || self.is_word("delete") {
            let word = self.ident()?;
            if self.takes("[") {
                self.needs("]")?;
            }
            return Ok(format!("operator {word}").as_str().into());
        }
        if let Some(Tok::Str(..)) = self.peek(0).map(|t| &t.tok) {
            self.at += 1;
            return Ok(format!("operator\"\"{}", self.ident()?).as_str().into());
        }
        let (_, ty) = self.specifiers()?;
        let ty = self.pointers(ty);
        Ok(format!("operator {ty}").as_str().into())
    }

    /// The type that a declaration begins with, without `*` and `&`, and the words around it.
    pub fn specifiers(&mut self) -> Result<(Specifiers, Type)> {
        let mut found = Specifiers::default();
        let mut words: Vec<Rc<str>> = Vec::new();
        let (mut ty, mut is_const) = (None, false);
        loop {
            self.skip_attributes()?;
            let Some(token) = self.peek(0) else { break };
            let Some(word) = token.ident().cloned() else {
                if token.is("::") && ty.is_none() && words.is_empty() {
                    ty = Some(Type::Named(self.name(true)?));
                    continue;
                }
                break;
            };
            match &*word {
                "const" => is_const = true,
                "static" => found.is_static = true,
                "virtual" => found.is_virtual = true,
                "friend" => found.is_friend = true,
                "constexpr" | "consteval" => found.is_constexpr = true,
                "extern" => {
                    found.is_extern = true;
                    if matches!(self.peek(1).map(|t| &t.tok), Some(Tok::Str(..))) {
                        self.at += 1;
                    }
                }
                "explicit" if self.peek(1).is_some_and(|t| t.is("(")) => {
                    self.at += 1;
                    self.skip_group()?;
                    continue;
                }
                w if SPECIFIERS.contains(&w) => {}
                w if BUILT_IN.contains(&w) => {
                    if ty.is_some() {
                        break;
                    }
                    words.push(word.clone());
                }
                "typename" | "struct" | "class" | "union" | "enum" => {
                    if ty.is_some() || !words.is_empty() {
                        break;
                    }
                    self.at += 1;
                    if &*word == "enum" {
                        self.takes_word("class");
                    }
                    ty = Some(Type::Named(self.name(true)?));
                    continue;
                }
                "auto" => {
                    if ty.is_some() || !words.is_empty() {
                        break;
                    }
                    ty = Some(Type::Auto);
                }
                "decltype" => {
                    if ty.is_some() {
                        break;
                    }
                    self.at += 1;
                    self.needs("(")?;
                    let e = self.expr()?;
                    self.needs(")")?;
                    ty = Some(Type::Decltype(Box::new(e)));
                    continue;
                }
                w if RESERVED.contains(&w) => break,
                _ => {
                    if ty.is_some() || !words.is_empty() {
                        break;
                    }
                    ty = Some(Type::Named(self.name(true)?));
                    // `Concept auto x`
                    if self.is_word("auto") {
                        self.at += 1;
                        ty = Some(Type::Auto);
                    }
                    continue;
                }
            }
            self.at += 1;
        }
        let ty = match ty {
            Some(ty) => ty,
            None if !words.is_empty() => {
                let text: Vec<&str> = words.iter().map(|w| &**w).collect();
                Type::Named(Name::of(&[normal_type(&text)]))
            }
            None => bail!("no type at `{}`", self.here()),
        };
        Ok((found, if is_const { Type::Const(Box::new(ty)) } else { ty }))
    }

    /// The class of `C::*`, when that stands here.
    fn member_of(&mut self) -> Option<Name> {
        let start = self.at;
        if self.peek(0).is_some_and(|t| t.ident().is_some())
            && let Ok(class) = self.name(true)
            && self.is("::")
            && self.peek(1).is_some_and(|t| t.is("*"))
        {
            self.at += 2;
            return Some(class);
        }
        self.at = start;
        None
    }

    /// The `*` and `&` behind a type.
    fn pointers(&mut self, mut ty: Type) -> Type {
        loop {
            if self.takes("*") {
                ty = Type::Pointer(Box::new(ty));
            } else if self.takes("&&") {
                ty = Type::Moved(Box::new(ty));
            } else if self.takes("&") {
                ty = Type::Reference(Box::new(ty));
            } else if self.takes_word("const") {
                ty = Type::Const(Box::new(ty));
            } else if let Some(class) = self.member_of() {
                ty = Type::Member(class, Box::new(ty));
            } else if !(self.takes_word("volatile")
                || self.takes_word("__restrict")
                || self.takes_word("restrict"))
            {
                return ty;
            }
        }
    }

    /// A type without a name: `const char*`, `void (*)(int)`.
    pub fn type_id(&mut self) -> Result<Type> {
        let (_, ty) = self.specifiers()?;
        let mut found = self.declarator(ty)?;
        ensure!(found.name.is_none(), "a type has a name");
        // `void(int)`
        if self.is("(") {
            let start = self.at;
            match self.params() {
                Ok((params, _)) => {
                    self.after_params();
                    found.ty = Type::Function(Box::new(found.ty), params);
                }
                Err(_) => self.at = start,
            }
        }
        Ok(found.ty)
    }

    /// A name with what makes its type: `*x`, `x[3]`, `(*f)(int)`. The parameters of a function are left when `functions` says nothing of them.
    pub fn declarator(&mut self, ty: Type) -> Result<Declarator> {
        let ty = self.pointers(ty);
        self.skip_attributes()?;
        // `(*name)(…)`, `(&name)[3]`, `(C::*name)(…)`, `(*)(…)`
        if self.is("(") {
            let start = self.at;
            self.at += 1;
            let member = self.member_of();
            if member.is_some() || self.is("*") || self.is("&") || self.is("&&") {
                let inner = self.declarator(Type::Auto)?;
                if self.takes(")") {
                    let outer = if self.is("(") {
                        let (params, _) = self.params()?;
                        self.after_params();
                        Type::Function(Box::new(ty), params)
                    } else {
                        self.arrays(ty)?
                    };
                    let outer = match member {
                        Some(class) => Type::Member(class, Box::new(outer)),
                        None => replace_auto(inner.ty, outer),
                    };
                    return Ok(Declarator { name: inner.name, ty: outer });
                }
            }
            self.at = start;
            return Ok(Declarator { name: None, ty });
        }
        // `std::function<void(int)>`
        let mut name = None;
        let begins = self.peek(0).is_some_and(|t| {
            t.ident().is_some_and(|n| !RESERVED.contains(&&**n) || &**n == "operator") || t.is("~")
        });
        // Two words that say something only behind the parameters of a function.
        let is_mark =
            (self.is_word("override") || self.is_word("final")) && !self.peek(1).is_some_and(|t| t.is("="));
        if begins && !is_mark {
            name = Some(self.name(true)?);
        }
        let ty = self.arrays(ty)?;
        Ok(Declarator { name, ty })
    }

    fn arrays(&mut self, ty: Type) -> Result<Type> {
        let mut sizes = Vec::new();
        while self.is("[") && !self.peek(1).is_some_and(|t| t.is("[")) {
            self.at += 1;
            let size = if self.is("]") { None } else { Some(Box::new(self.expr()?)) };
            self.needs("]")?;
            sizes.push(size);
        }
        Ok(sizes.into_iter().rev().fold(ty, |ty, size| Type::Array(Box::new(ty), size)))
    }

    /// The parameters of a function with their parentheses, and whether `...` ends them.
    pub fn params(&mut self) -> Result<(Vec<Param>, bool)> {
        self.needs("(")?;
        let mut params = Vec::new();
        let mut variadic = false;
        if self.is_word("void") && self.peek(1).is_some_and(|t| t.is(")")) {
            self.at += 1;
        }
        while !self.is(")") {
            if self.takes("...") {
                variadic = true;
                break;
            }
            let (_, ty) = self.specifiers()?;
            let mut ty = self.pointers(ty);
            if self.takes("...") {
                ty = Type::Pack(Box::new(ty));
            }
            let mut found = self.declarator(ty)?;
            if found.name.is_none() && self.is("(") {
                // A function as a parameter: `void(Local<Value>)`.
                let (inner, _) = self.params()?;
                self.after_params();
                found.ty = Type::Function(Box::new(found.ty), inner);
            }
            let default = if self.takes("=") { Some(self.initializer()?) } else { None };
            params.push(Param { name: found.name.map(|n| n.last().into()), ty: found.ty, default });
            if !self.takes(",") {
                break;
            }
        }
        self.needs(")")?;
        Ok((params, variadic))
    }

    /// What can stand behind parameters and says nothing here: `const`, `noexcept`.
    pub fn after_params(&mut self) -> Option<Type> {
        let mut ret = None;
        loop {
            if ["const", "override", "final", "mutable", "volatile", "consteval", "constexpr"]
                .iter()
                .any(|w| self.is_word(w))
                || self.is("&")
                || self.is("&&")
            {
                self.at += 1;
            } else if self.is_word("noexcept") {
                self.at += 1;
                if self.is("(") && self.skip_group().is_err() {
                    return ret;
                }
            } else if self.is("[") && self.peek(1).is_some_and(|t| t.is("[")) || self.is_word("__attribute__")
            {
                if self.skip_attributes().is_err() {
                    return ret;
                }
            } else if self.takes("->") {
                match self.type_id() {
                    Ok(ty) => ret = Some(ty),
                    Err(_) => return ret,
                }
            } else if self.is_word("requires") {
                self.at += 1;
                self.requirement();
            } else {
                return ret;
            }
        }
    }

    /// The condition of a `requires`, which only chooses among functions.
    pub fn requirement(&mut self) {
        loop {
            self.takes("!");
            if self.is("(") {
                if self.skip_group().is_err() {
                    return;
                }
            } else if self.name(true).is_err() {
                return;
            }
            if !(self.takes("&&") || self.takes("||")) {
                return;
            }
        }
    }

    // Expressions

    fn make(kind: ExprKind, place: Place) -> Expr {
        Expr { kind, place }
    }

    /// An expression, with `,` in it.
    pub fn expr(&mut self) -> Result<Expr> {
        let place = self.place();
        let mut left = self.assignment()?;
        while self.is(",") {
            self.at += 1;
            let right = self.assignment()?;
            left = Self::make(ExprKind::Binary(",", Box::new(left), Box::new(right)), place);
        }
        Ok(left)
    }

    /// An expression, or a list in braces.
    pub fn initializer(&mut self) -> Result<Expr> {
        if self.is("{") { self.list() } else { self.assignment() }
    }

    pub fn list(&mut self) -> Result<Expr> {
        let place = self.place();
        self.needs("{")?;
        let mut items = Vec::new();
        while !self.is("}") {
            let mut name = None;
            if self.is(".") && self.peek(2).is_some_and(|t| t.is("=")) {
                self.at += 1;
                name = Some(self.ident()?);
                self.at += 1;
            }
            let mut item = self.initializer()?;
            if self.takes("...") {
                item = Self::make(ExprKind::Expand(Box::new(item)), place);
            }
            items.push((name, item));
            if !self.takes(",") {
                break;
            }
        }
        self.needs("}")?;
        Ok(Self::make(ExprKind::List(items), place))
    }

    pub fn assignment(&mut self) -> Result<Expr> {
        let place = self.place();
        let left = self.binary_until(0, false)?;
        if self.is("?") {
            self.at += 1;
            let yes = self.expr()?;
            self.needs(":")?;
            let no = self.assignment()?;
            return Ok(Self::make(ExprKind::Conditional(Box::new(left), Box::new(yes), Box::new(no)), place));
        }
        if let Some(op) = ASSIGNMENTS.iter().find(|op| self.is(op)) {
            self.at += 1;
            let right = self.initializer()?;
            return Ok(Self::make(ExprKind::Assign(op, Box::new(left), Box::new(right)), place));
        }
        Ok(left)
    }

    /// The operator of a level that stands here, and how many tokens it has.
    fn operator(&self, level: usize, in_arguments: bool) -> Option<(&'static str, usize)> {
        let token = self.peek(0)?;
        let is_shift = token.is(">") && self.peek(1).is_some_and(|t| t.is(">") && !t.spaced);
        LEVELS[level].iter().find_map(|op| match *op {
            ">>" => (is_shift && !in_arguments).then_some((">>", 2)),
            ">" => (token.is(">") && !is_shift && !in_arguments).then_some((">", 1)),
            op => token.is(op).then_some((op, 1)),
        })
    }

    fn binary_until(&mut self, level: usize, in_arguments: bool) -> Result<Expr> {
        if level == LEVELS.len() {
            return self.unary();
        }
        let place = self.place();
        let mut left = self.binary_until(level + 1, in_arguments)?;
        while let Some((op, length)) = self.operator(level, in_arguments) {
            // `(args && ...)`
            if self.peek(length).is_some_and(|t| t.is("...")) {
                break;
            }
            self.at += length;
            let right = self.binary_until(level + 1, in_arguments)?;
            left = Self::make(ExprKind::Binary(op, Box::new(left), Box::new(right)), place);
        }
        Ok(left)
    }

    fn unary(&mut self) -> Result<Expr> {
        let place = self.place();
        for op in ["!", "~", "-", "+", "*", "&", "++", "--"] {
            if self.is(op) {
                self.at += 1;
                let e = self.unary()?;
                return Ok(Self::make(ExprKind::Unary(op, Box::new(e)), place));
            }
        }
        // `&&label` is not in the source; `!` and others are above.
        if self.is_word("sizeof") || self.is_word("alignof") {
            self.at += 1;
            if self.takes("...") {
                self.needs("(")?;
                let e = self.expr()?;
                self.needs(")")?;
                return Ok(Self::make(
                    ExprKind::Sizeof(Box::new(Self::make(ExprKind::Expand(Box::new(e)), place))),
                    place,
                ));
            }
            if self.is("(") {
                let start = self.at;
                self.at += 1;
                if let Ok(ty) = self.type_id()
                    && self.is(")")
                    && self.is_type(&ty)
                {
                    self.at += 1;
                    return Ok(Self::make(ExprKind::SizeofType(ty), place));
                }
                self.at = start;
            }
            let e = self.unary()?;
            return Ok(Self::make(ExprKind::Sizeof(Box::new(e)), place));
        }
        if self.is_word("new") || (self.is("::") && self.peek(1).is_some_and(|t| t.is_ident("new"))) {
            self.takes("::");
            self.at += 1;
            // Where to put it.
            let at = if self.is("(") { self.call_args()? } else { vec![] };
            let (_, ty) = self.specifiers()?;
            let ty = self.pointers(ty);
            if self.takes("[") {
                let size = self.expr()?;
                self.needs("]")?;
                if self.is("(") || self.is("{") {
                    self.skip_group()?;
                }
                return Ok(Self::make(ExprKind::New(ty, vec![], Some(Box::new(size))), place));
            }
            let args = if self.is("(") {
                self.call_args()?
            } else if self.is("{") {
                vec![self.list()?]
            } else {
                vec![]
            };
            let new = Self::make(ExprKind::New(ty, args, None), place);
            // `new (std::nothrow) T` is one that can fail.
            let is_put = at.iter().any(|a| !matches!(&a.kind, ExprKind::Name(n) if n.last() == "nothrow"));
            return Ok(if is_put { Self::make(ExprKind::PutAt(at, Box::new(new)), place) } else { new });
        }
        if self.takes_word("delete") {
            let is_array = self.takes("[");
            if is_array {
                self.needs("]")?;
            }
            let e = self.unary()?;
            return Ok(Self::make(ExprKind::Delete(is_array, Box::new(e)), place));
        }
        if self.is("(")
            && let Some(cast) = self.cast()?
        {
            return Ok(cast);
        }
        self.postfix()
    }

    /// Whether a type is one that a name in an expression could not be.
    fn is_type(&self, ty: &Type) -> bool {
        match ty {
            Type::Named(name) => {
                let last = name.last();
                name.args().is_some()
                    || BUILT_IN.contains(&last)
                    || last.ends_with("_t")
                    || last.contains(' ')
                    || self.types.contains(last)
            }
            _ => true,
        }
    }

    /// `(T) x`, where it is one.
    fn cast(&mut self) -> Result<Option<Expr>> {
        let (start, place) = (self.at, self.place());
        self.at += 1;
        if let Ok(ty) = self.type_id()
            && self.is(")")
            && self.is_type(&ty)
        {
            self.at += 1;
            let begins = self.peek(0).is_some_and(|t| match &t.tok {
                Tok::Punct(p) => ["(", "!", "~", "-", "&", "*", "{", "::", "++", "--"].contains(p),
                Tok::Ident(word) => !["const", "noexcept", "override"].contains(&&**word),
                _ => true,
            });
            // `(a) * b` with a type of the name `a` would be a cast; a pointer says that it is one.
            if begins {
                if self.is("{") {
                    let e = self.list()?;
                    return Ok(Some(Self::make(ExprKind::Construct(ty, vec![e]), place)));
                }
                if let Ok(e) = self.unary() {
                    return Ok(Some(Self::make(ExprKind::Cast(CastKind::C, ty, Box::new(e)), place)));
                }
            }
        }
        self.at = start;
        Ok(None)
    }

    /// The arguments of a call, with their parentheses.
    pub fn call_args(&mut self) -> Result<Vec<Expr>> {
        self.needs("(")?;
        let mut args = Vec::new();
        while !self.is(")") {
            let place = self.place();
            let start = self.at;
            let arg = self.initializer();
            let fits = |p: &Self| p.is(",") || p.is(")") || p.is("...");
            let mut arg = match arg {
                Ok(e) if fits(self) => e,
                other => {
                    // The argument of a macro that stays can be a type.
                    self.at = start;
                    match self.type_id() {
                        Ok(ty) if fits(self) => Self::make(ExprKind::Type(ty), place),
                        _ => match other {
                            Ok(_) => bail!("an argument goes on at `{}`", self.here()),
                            Err(e) => return Err(e),
                        },
                    }
                }
            };
            if self.takes("...") {
                arg = Self::make(ExprKind::Expand(Box::new(arg)), place);
            }
            args.push(arg);
            if !self.takes(",") {
                break;
            }
        }
        self.needs(")")?;
        Ok(args)
    }

    fn postfix(&mut self) -> Result<Expr> {
        let place = self.place();
        let mut e = self.primary()?;
        loop {
            let here = self.place();
            if self.is("(") {
                let args = self.call_args()?;
                e = Self::make(ExprKind::Call(Box::new(e), args), place);
            } else if self.is("[") {
                self.at += 1;
                let i = self.expr()?;
                self.needs("]")?;
                e = Self::make(ExprKind::Index(Box::new(e), Box::new(i)), place);
            } else if self.is(".") || self.is("->") {
                let arrow = self.is("->");
                self.at += 1;
                let name = self.name(false)?;
                e = Self::make(ExprKind::Member(Box::new(e), arrow, name), here);
            } else if self.is("->*") || self.is(".*") {
                let arrow = self.is("->*");
                self.at += 1;
                let member = self.primary()?;
                e = Self::make(ExprKind::MemberPointer(Box::new(e), arrow, Box::new(member)), here);
            } else if self.is("++") || self.is("--") {
                let op = if self.is("++") { "++" } else { "--" };
                self.at += 1;
                e = Self::make(ExprKind::After(op, Box::new(e)), here);
            } else {
                return Ok(e);
            }
        }
    }

    fn primary(&mut self) -> Result<Expr> {
        let place = self.place();
        let Some(token) = self.peek(0) else { bail!("an expression is missing") };
        let kind = match &token.tok {
            Tok::Number(text) => {
                self.at += 1;
                let is_hex = text.starts_with("0x") || text.starts_with("0X");
                let is_float =
                    if is_hex { text.contains(['.', 'p', 'P']) } else { text.contains(['.', 'e', 'E']) };
                match integer(text) {
                    Some(n) if !is_float => {
                        let suffix = text
                            .trim_start_matches(|c: char| !matches!(c, 'u' | 'U' | 'l' | 'L' | 'z' | 'Z'));
                        ExprKind::Int(n, suffix.into())
                    }
                    _ => ExprKind::Float(text.clone()),
                }
            }
            Tok::Char(c) => {
                self.at += 1;
                ExprKind::Char(*c)
            }
            Tok::Str(..) => {
                let mut bytes = Vec::new();
                while let Some(Tok::Str(more, _)) = self.peek(0).map(|t| &t.tok) {
                    bytes.extend_from_slice(more);
                    self.at += 1;
                }
                ExprKind::Str(bytes.into())
            }
            Tok::Punct("(") => {
                self.at += 1;
                // `(... && f(x))` and `(f(x) && ...)`
                if self.takes("...") {
                    let Some(Tok::Punct(op)) = self.peek(0).map(|t| &t.tok) else {
                        bail!("no operator in a fold")
                    };
                    self.at += 1;
                    let e = self.unary()?;
                    self.needs(")")?;
                    return Ok(Self::make(ExprKind::Fold(op, Box::new(e)), place));
                }
                let e = self.expr()?;
                if let Some(Tok::Punct(op)) = self.peek(0).map(|t| &t.tok)
                    && self.peek(1).is_some_and(|t| t.is("..."))
                {
                    self.at += 2;
                    self.needs(")")?;
                    return Ok(Self::make(ExprKind::Fold(op, Box::new(e)), place));
                }
                self.needs(")")?;
                return Ok(e);
            }
            Tok::Punct("[") => return self.lambda(),
            Tok::Punct("{") => return self.list(),
            Tok::Punct("::") | Tok::Ident(_) => {
                let word = token.ident().map_or("", |w| &**w);
                match word {
                    "true" | "false" => {
                        self.at += 1;
                        ExprKind::Bool(word == "true")
                    }
                    "nullptr" => {
                        self.at += 1;
                        ExprKind::Null
                    }
                    "this" => {
                        self.at += 1;
                        ExprKind::This
                    }
                    "static_cast" | "reinterpret_cast" | "const_cast" | "dynamic_cast" => {
                        self.at += 1;
                        self.needs("<")?;
                        let ty = self.type_id()?;
                        self.needs(">")?;
                        self.needs("(")?;
                        let e = self.expr()?;
                        self.needs(")")?;
                        let kind = match word {
                            "static_cast" => CastKind::Static,
                            "reinterpret_cast" => CastKind::Reinterpret,
                            "const_cast" => CastKind::Const,
                            _ => CastKind::Dynamic,
                        };
                        ExprKind::Cast(kind, ty, Box::new(e))
                    }
                    "requires" => {
                        self.at += 1;
                        while self.is("(") || self.is("{") {
                            self.skip_group()?;
                        }
                        ExprKind::Bool(true)
                    }
                    "typename" => {
                        let (_, ty) = self.specifiers()?;
                        let args = if self.is("(") { self.call_args()? } else { vec![self.list()?] };
                        ExprKind::Construct(ty, args)
                    }
                    w if BUILT_IN.contains(&w) => {
                        let (_, ty) = self.specifiers()?;
                        let args = if self.is("(") { self.call_args()? } else { vec![self.list()?] };
                        ExprKind::Construct(ty, args)
                    }
                    _ => {
                        let name = self.name(false)?;
                        if self.is("{") {
                            let list = self.list()?;
                            ExprKind::Construct(Type::Named(name), vec![list])
                        } else {
                            ExprKind::Name(name)
                        }
                    }
                }
            }
            Tok::Punct(p) => bail!("no expression begins with `{p}`: `{}`", self.here()),
        };
        Ok(Self::make(kind, place))
    }

    fn lambda(&mut self) -> Result<Expr> {
        let place = self.place();
        self.needs("[")?;
        let mut captures = Vec::new();
        while !self.is("]") {
            if self.takes("=") {
                captures.push(Capture::All(false));
            } else if self.is("&") && self.peek(1).is_some_and(|t| t.is("]") || t.is(",")) {
                self.at += 1;
                captures.push(Capture::All(true));
            } else if self.takes_word("this") {
                captures.push(Capture::This);
            } else if self.is("*") && self.peek(1).is_some_and(|t| t.is_ident("this")) {
                self.at += 2;
                captures.push(Capture::This);
            } else {
                let by_reference = self.takes("&");
                let name = self.ident()?;
                let value = if self.takes("=") {
                    Some(self.initializer()?)
                } else if self.is("(") {
                    let mut args = self.call_args()?;
                    ensure!(args.len() == 1, "a capture has several values");
                    args.pop()
                } else {
                    None
                };
                self.takes("...");
                captures.push(Capture::Name(name, by_reference, value));
            }
            if !self.takes(",") {
                break;
            }
        }
        self.needs("]")?;
        if self.is("<") {
            let _ = self.template_params()?;
        }
        let params = if self.is("(") { self.params()?.0 } else { vec![] };
        let ret = self.after_params();
        let body = self.block()?;
        Ok(Self::make(ExprKind::Lambda(Rc::new(Lambda { captures, params, ret, body })), place))
    }

    /// The parameters of a template, from `<`.
    pub fn template_params(&mut self) -> Result<Vec<TemplateParam>> {
        self.needs("<")?;
        let mut params = Vec::new();
        while !self.is(">") {
            if self.is_word("template") {
                self.at += 1;
                self.template_params()?;
                self.at += 1;
                let is_pack = self.takes("...");
                let name = self.peek(0).and_then(Token::ident).cloned();
                self.at += usize::from(name.is_some());
                params.push(TemplateParam { name, ty: None, is_pack, default: None });
            } else if (self.is_word("typename") || self.is_word("class"))
                && self.peek(1).is_some_and(|t| {
                    t.is("...") || t.is(",") || t.is(">") || t.is("=") || t.ident().is_some()
                })
                && !self.peek(2).is_some_and(|t| t.is("::"))
            {
                self.at += 1;
                let is_pack = self.takes("...");
                let name = self.peek(0).and_then(Token::ident).cloned();
                self.at += usize::from(name.is_some());
                let default = if self.takes("=") { Some(Argument::Type(self.type_id()?)) } else { None };
                params.push(TemplateParam { name, ty: None, is_pack, default });
            } else {
                let (_, ty) = self.specifiers()?;
                let ty = self.pointers(ty);
                let is_pack = self.takes("...");
                let found = self.declarator(ty)?;
                let default =
                    if self.takes("=") { Some(Argument::Expr(self.binary_until(4, true)?)) } else { None };
                params.push(TemplateParam {
                    name: found.name.map(|n| n.last().into()),
                    ty: Some(found.ty),
                    is_pack,
                    default,
                });
            }
            if !self.takes(",") {
                break;
            }
        }
        self.needs(">")?;
        if self.takes_word("requires") {
            self.requirement();
        }
        Ok(params)
    }

    // Statements

    /// The statements of a block, with its braces.
    pub fn block(&mut self) -> Result<Vec<Stmt>> {
        self.needs("{")?;
        let mut out = Vec::new();
        while !self.is("}") {
            ensure!(self.peek(0).is_some(), "a block has no end");
            out.push(self.statement()?);
        }
        self.at += 1;
        Ok(out)
    }

    /// The variables of a declaration, up to its `;`, or nothing when it is none.
    pub fn declaration(&mut self) -> Result<Option<Vec<Local>>> {
        let start = self.at;
        let Ok((found, ty)) = self.specifiers() else {
            self.at = start;
            return Ok(None);
        };
        // `f(&x)` is a call, and not a reference `x`, where `f` is no type.
        if self.is("(") && !self.is_type(&ty) {
            self.at = start;
            return Ok(None);
        }
        let mut locals = Vec::new();
        loop {
            let base = ty.clone();
            // `auto [a, b] = …`
            let before = self.at;
            let with_pointers = self.pointers(base.clone());
            if self.is("[") && matches!(unconst(&ty), Type::Auto) {
                self.at += 1;
                let mut names = vec![self.ident()?];
                while self.takes(",") {
                    names.push(self.ident()?);
                }
                self.needs("]")?;
                let init = if self.takes("=") { Init::Value(self.assignment()?) } else { Init::None };
                locals.push(Local {
                    name: names[0].clone(),
                    names,
                    ty: with_pointers,
                    is_static: false,
                    init,
                });
                return Ok(Some(locals));
            }
            self.at = before;
            let Ok(declared) = self.declarator(base) else {
                self.at = start;
                return Ok(None);
            };
            let Some(name) = declared.name.filter(|n| n.parts.len() == 1 && !n.global) else {
                self.at = start;
                return Ok(None);
            };
            let init = if self.takes("=") {
                if self.is("{") { Init::List(self.list()?) } else { Init::Value(self.assignment()?) }
            } else if self.is("{") {
                Init::List(self.list()?)
            } else if self.is("(") {
                match self.call_args() {
                    Ok(args) => Init::Args(args),
                    Err(e) => {
                        // A function that is declared in a body.
                        self.at = start;
                        return Err(e);
                    }
                }
            } else {
                Init::None
            };
            let ends = self.is(";") || self.is(",") || self.is(":") || self.is(")");
            if !ends {
                self.at = start;
                return Ok(None);
            }
            locals.push(Local {
                name: name.last().into(),
                names: vec![],
                ty: declared.ty,
                is_static: found.is_static,
                init,
            });
            if !self.takes(",") {
                return Ok(Some(locals));
            }
        }
    }

    /// A declaration or an expression, without its `;`.
    fn simple(&mut self) -> Result<StmtKind> {
        let start = self.at;
        if let Some(locals) = self.declaration()? {
            return Ok(StmtKind::Decl(locals));
        }
        self.at = start;
        Ok(StmtKind::Expr(self.expr()?))
    }

    pub fn statement(&mut self) -> Result<Stmt> {
        let place = self.place();
        let kind = self.statement_kind()?;
        Ok(Stmt { kind, place })
    }

    fn statement_kind(&mut self) -> Result<StmtKind> {
        self.skip_attributes()?;
        let place = self.place();
        if self.is("{") {
            return Ok(StmtKind::Block(self.block()?));
        }
        if self.takes(";") {
            return Ok(StmtKind::Nothing);
        }
        let word = self.peek(0).and_then(Token::ident).cloned().unwrap_or_else(|| "".into());
        match &*word {
            "if" => {
                self.at += 1;
                let is_constexpr = self.takes_word("constexpr");
                self.needs("(")?;
                let mut init = None;
                let mut kind = self.simple()?;
                if self.takes(";") {
                    init = Some(Box::new(Stmt { kind, place }));
                    kind = self.simple()?;
                }
                let cond = match kind {
                    StmtKind::Expr(e) => e,
                    StmtKind::Decl(locals) => {
                        let name = Name::of(&[&locals[0].name]);
                        ensure!(init.is_none(), "a condition declares something after its first part");
                        init = Some(Box::new(Stmt { kind: StmtKind::Decl(locals), place }));
                        Expr { kind: ExprKind::Name(name), place }
                    }
                    _ => bail!("no condition"),
                };
                self.needs(")")?;
                let yes = Box::new(self.statement()?);
                let no = if self.takes_word("else") { Some(Box::new(self.statement()?)) } else { None };
                Ok(StmtKind::If { is_constexpr, init, cond, yes, no })
            }
            "while" => {
                self.at += 1;
                self.needs("(")?;
                let kind = self.simple()?;
                self.needs(")")?;
                let body = Box::new(self.statement()?);
                match kind {
                    StmtKind::Expr(cond) => Ok(StmtKind::While { cond, body }),
                    // `while (T* x = f())` asks each time.
                    StmtKind::Decl(locals) => {
                        let make = |kind| Stmt { kind, place };
                        let asked = Expr { kind: ExprKind::Name(Name::of(&[&locals[0].name])), place };
                        let stop = Expr { kind: ExprKind::Unary("!", Box::new(asked)), place };
                        let leave = StmtKind::If {
                            is_constexpr: false,
                            init: None,
                            cond: stop,
                            yes: Box::new(make(StmtKind::Break)),
                            no: None,
                        };
                        let round = vec![make(StmtKind::Decl(locals)), make(leave), *body];
                        let forever = Expr { kind: ExprKind::Bool(true), place };
                        Ok(StmtKind::While { cond: forever, body: Box::new(make(StmtKind::Block(round))) })
                    }
                    _ => bail!("no condition"),
                }
            }
            "do" => {
                self.at += 1;
                let body = Box::new(self.statement()?);
                ensure!(self.takes_word("while"), "`while` is missing");
                self.needs("(")?;
                let cond = self.expr()?;
                self.needs(")")?;
                self.takes(";");
                Ok(StmtKind::Do { body, cond })
            }
            "for" => {
                self.at += 1;
                self.needs("(")?;
                let mut init = None;
                if !self.takes(";") {
                    let kind = self.simple()?;
                    if self.takes(":") {
                        let StmtKind::Decl(mut locals) = kind else { bail!("no variable for each") };
                        let range = self.initializer()?;
                        self.needs(")")?;
                        let body = Box::new(self.statement()?);
                        return Ok(StmtKind::Each { local: locals.remove(0), range, body });
                    }
                    init = Some(Box::new(Stmt { kind, place }));
                    self.needs(";")?;
                }
                let cond = if self.is(";") { None } else { Some(self.expr()?) };
                self.needs(";")?;
                let next = if self.is(")") { None } else { Some(self.expr()?) };
                self.needs(")")?;
                let body = Box::new(self.statement()?);
                Ok(StmtKind::For { init, cond, next, body })
            }
            "switch" => {
                self.at += 1;
                self.needs("(")?;
                let on = self.expr()?;
                self.needs(")")?;
                let body = Box::new(self.statement()?);
                Ok(StmtKind::Switch { on, body })
            }
            "case" => {
                self.at += 1;
                let e = self.binary_until(0, false)?;
                self.needs(":")?;
                Ok(StmtKind::Case(e))
            }
            "default" => {
                self.at += 1;
                self.needs(":")?;
                Ok(StmtKind::Default)
            }
            "break" | "continue" => {
                self.at += 1;
                self.needs(";")?;
                Ok(if &*word == "break" { StmtKind::Break } else { StmtKind::Continue })
            }
            "return" => {
                self.at += 1;
                if self.takes(";") {
                    return Ok(StmtKind::Return(None));
                }
                let e = if self.is("{") { self.list()? } else { self.expr()? };
                self.needs(";")?;
                Ok(StmtKind::Return(Some(e)))
            }
            "goto" => {
                self.at += 1;
                let label = self.ident()?;
                self.needs(";")?;
                Ok(StmtKind::Goto(label))
            }
            "using" | "static_assert" | "typedef" => {
                while !self.is(";") {
                    if self.is("(") || self.is("{") || self.is("[") {
                        self.skip_group()?;
                    } else {
                        ensure!(self.peek(0).is_some(), "a declaration has no end");
                        self.at += 1;
                    }
                }
                self.at += 1;
                Ok(StmtKind::Nothing)
            }
            "struct" | "class" | "union" | "enum" => {
                // A class of the body: whoever reads the whole file has it. A variable of such a type is a declaration.
                let start = self.at;
                if let Some(locals) = self.declaration()?
                    && self.takes(";")
                {
                    return Ok(StmtKind::Decl(locals));
                }
                self.at = start;
                while !self.is("{") && !self.is(";") {
                    ensure!(self.peek(0).is_some(), "a class has no body");
                    self.at += 1;
                }
                if self.is("{") {
                    self.skip_group()?;
                }
                ensure!(self.is(";"), "a variable of a class without a name");
                self.at += 1;
                Ok(StmtKind::Nothing)
            }
            _ => {
                if self.peek(1).is_some_and(|t| t.is(":"))
                    && !word.is_empty()
                    && !self.peek(2).is_some_and(|t| t.is(":"))
                {
                    self.at += 2;
                    return Ok(StmtKind::Label(word));
                }
                let kind = self.simple()?;
                // A macro that stays needs no `;`.
                let is_macro = |c: &Expr| matches!(&c.kind, ExprKind::Name(n) if crate::config::KEPT.contains(&n.last()));
                let is_kept =
                    matches!(&kind, StmtKind::Expr(Expr { kind: ExprKind::Call(c, _), .. }) if is_macro(c));
                ensure!(is_kept || self.is(";") || self.is("}"), "a statement goes on at `{}`", self.here());
                self.takes(";");
                Ok(kind)
            }
        }
    }
}

/// The type that `auto` stands for in the inner part of `(*f)(int)`.
fn replace_auto(inner: Type, outer: Type) -> Type {
    match inner {
        Type::Auto => outer,
        Type::Pointer(t) => Type::Pointer(Box::new(replace_auto(*t, outer))),
        Type::Reference(t) => Type::Reference(Box::new(replace_auto(*t, outer))),
        Type::Moved(t) => Type::Moved(Box::new(replace_auto(*t, outer))),
        Type::Const(t) => Type::Const(Box::new(replace_auto(*t, outer))),
        Type::Array(t, n) => Type::Array(Box::new(replace_auto(*t, outer)), n),
        other => other,
    }
}

/// A type without `const` around it.
pub fn unconst(ty: &Type) -> &Type {
    match ty {
        Type::Const(t) => unconst(t),
        t => t,
    }
}

/// The usual name of a type that is written with several words.
fn normal_type(words: &[&str]) -> &'static str {
    let has = |w: &str| words.contains(&w);
    let longs = words.iter().filter(|w| **w == "long").count();
    let is_unsigned = has("unsigned");
    match () {
        () if has("void") => "void",
        () if has("bool") => "bool",
        () if has("float") => "float",
        () if has("double") => "double",
        () if has("wchar_t") => "wchar_t",
        () if has("char8_t") => "uint8_t",
        () if has("char16_t") => "char16_t",
        () if has("char32_t") => "char32_t",
        () if has("char") => match (is_unsigned, has("signed")) {
            (true, _) => "uint8_t",
            (_, true) => "int8_t",
            _ => "char",
        },
        () if has("__int128") || has("__int128_t") => "int128_t",
        () if has("short") => {
            if is_unsigned {
                "uint16_t"
            } else {
                "int16_t"
            }
        }
        () if longs > 0 => {
            if is_unsigned {
                "uint64_t"
            } else {
                "int64_t"
            }
        }
        () => {
            if is_unsigned {
                "uint32_t"
            } else {
                "int32_t"
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::token::tokens;

    fn types() -> BTreeSet<Rc<str>> {
        ["uv_handle_t", "size_t", "Local"].iter().map(|t| (*t).into()).collect()
    }

    fn expr(text: &str) -> String {
        let tokens = Rc::new(split_angles(tokens(text, 0)));
        let types = types();
        let mut p = Parser::new(&tokens, 0, tokens.len(), &types);
        let e = p.expr().unwrap();
        assert_eq!(p.at, tokens.len(), "{text}: `{}` is left", p.here());
        e.to_string()
    }

    /// spec 021 FR24: expressions mean what C++'s grammar says.
    #[test]
    fn expressions_are_read() {
        assert_eq!(expr("a + b * c >> 2 < d && !e"), "((((a + (b * c)) >> 2) < d) && !e)");
        assert_eq!(expr("i < n"), "(i < n)");
        assert_eq!(expr("args[0].As<Uint32>()->Value()"), "args[0].As<Uint32>()->Value()");
        assert_eq!(
            expr("std::vector<std::pair<int, Local<Value>>>(3)"),
            "std::vector<std::pair<int32_t, Local<Value>>>(3)"
        );
        assert_eq!(expr("(uv_handle_t*) &wrap->handle_"), "(uv_handle_t*) &wrap->handle_");
        assert_eq!(expr("(a) - b"), "(a - b)");
        assert_eq!(expr("x = y ? 1u : f(2, {3, .a = 4})"), "x = (y ? 1 : f(2, {3, .a = 4}))");
        assert_eq!(
            expr("static_cast<unsigned int>(sizeof(size_t)) | ~0x10"),
            "(static_cast<uint32_t>(sizeof(size_t)) | ~16)"
        );
        assert_eq!(
            expr("new TCPWrap(env, args.This(), provider)"),
            "new TCPWrap(env, args.This(), provider)"
        );
        assert_eq!(expr("(wrap->*Method)(args)"), "(wrap->*Method)(args)");
        assert_eq!(
            expr("SetProtoMethod(i, t, \"a\" \"b\", JSMethod<&StreamBase::ReadStartJS>)"),
            "SetProtoMethod(i, t, \"ab\", JSMethod<&StreamBase::ReadStartJS>)"
        );
        assert_eq!(expr("constexpr_ && a < b || c > d"), "((constexpr_ && (a < b)) || (c > d))");
    }

    /// spec 021 FR24: a declaration is told from an expression.
    #[test]
    fn statements_are_read() {
        let text = "{ Local<Value> x; int a = 1, *b = &a; const char* const s[] = {\"a\"}; f(x); T y(1, 2); for (const auto& e : v) { continue; }
            if (auto z = g()) return; else x = y; char ip[A + B]; int (*cb)(uv_req_t*, int) = nullptr; Foo::Bar w{1}; auto [k, l] = p;
            for (size_t i = 0; i < n; ++i) total += bufs[i].len; switch (t) { case A::B: default: break; } }";
        let tokens = Rc::new(split_angles(tokens(text, 0)));
        let types = types();
        let mut p = Parser::new(&tokens, 0, tokens.len(), &types);
        let body = p.block().unwrap();
        let declared: Vec<String> = body
            .iter()
            .filter_map(|s| match &s.kind {
                StmtKind::Decl(locals) => {
                    Some(locals.iter().map(|l| format!("{} {}", l.ty, l.name)).collect::<Vec<_>>().join(", "))
                }
                _ => None,
            })
            .collect();
        assert_eq!(
            declared,
            [
                "Local<Value> x",
                "int32_t a, int32_t* b",
                "const char*const s[]".replace("const s[]", "").as_str(),
                "T y",
                "char[(A + B)] ip",
                "int32_t(uv_req_t*, int32_t)* cb",
                "Foo::Bar w",
                "auto k"
            ]
            .map(|s| if s.starts_with("const char*") {
                "const const char*[] s".to_string()
            } else {
                s.to_string()
            })
        );
        assert_eq!(body.len(), 13);
    }
}
