//! C as Lean: each function a `do` block with the statements of the text in their order, so that both can be read side by side.
//!
//! - `uint8_t` and `unsigned char` are `UInt8`, `uint32_t` and `unsigned long` `UInt32`: a `long` has 32 bits at least, and these
//!   functions have no larger values. An `int` is a `Nat`: none of theirs is meant to be negative, and one that gets there is no silent
//!   0, for `minus` of the library panics. What C converts is converted here.
//! - An array that a function changes, or a variable outside of it, is an argument and a part of the result. What a variable outside is at
//!   first is a definition, `<name>_at_first`. Bytes are changed by `setByte` and taken by `cut`, which the library that has the code
//!   defines, because `ByteArray.set!` and `extract` go on silently outside of the bounds (spec 005 FR15).
//! - A loop that counts is one of Lean's. Any other loop has a bound on how often it runs, which whoever reads the text gives; when the
//!   loop would go on beyond it, the function gives a panic.
//! - What would mean something else in Lean is refused, and nobody has to look for it:
//!   - in a loop that counts: a variable that is no `int` of the function's own or that is used after the loop, and an end that changes in it;
//!   - in a statement with a call that changes something: another call, a use of what it changes, and a place where C may not get to the
//!     call or where Lean would make it twice;
//!   - two names for one variable: an array that a function is given twice, or that it knows from outside as well, and a pointer that is
//!     declared or set;
//!   - a name that stands for two things, or that the Lean here has for something of its own;
//!   - a number whose type decides what comes out: one that is unsigned by its `U` or its size, but where a value of 32 bits has only its
//!     bits changed by it; and an unsigned value in an `int`.
//! - What only who reads the text can tell: that no `long` has more than 32 bits, and that no `int` gets too large, which C leaves open.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

use super::{Block, Expr, Function, Item, Source, Statement, Variable};

/// The names that the Lean here has for something of its own.
const TAKEN: [&str; 4] = ["called", "cut", "minus", "setByte"];

/// How often a loop of a function runs at most that does not count: an expression of Lean. A function has them in their order.
#[derive(Clone, Copy, Debug)]
pub struct Bound<'a> {
    pub function: &'a str,
    pub most: &'a str,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Type {
    /// A number that is written out, and takes the type of what it is with.
    Literal,
    /// One that is no `int` in C, by its `U` or because it is too large.
    Unsigned,
    U8,
    U32,
    U64,
    Int,
    Bytes,
    Array(Box<Type>),
}

impl Type {
    /// None for `void`.
    fn of(words: &[String]) -> Result<Option<Type>> {
        let own: Vec<&str> = words.iter().map(String::as_str).filter(|word| *word != "const").collect();
        let (own, is_array) = match own.split_last() {
            Some((&"*", own)) => (own, true),
            Some((&"&", own)) => (own, false),
            _ => (&own[..], false),
        };
        let one = match own {
            ["uint8_t"] | ["unsigned", "char"] => Type::U8,
            ["uint32_t"] | ["unsigned", "long"] => Type::U32,
            ["uint64_t"] => Type::U64,
            ["int"] => Type::Int,
            ["string"] => Type::Bytes,
            ["void"] => return Ok(None),
            _ => bail!("the type `{}`", words.join(" ")),
        };
        Ok(Some(if is_array { one.array() } else { one }))
    }

    fn array(self) -> Type {
        if self == Type::U8 { Type::Bytes } else { Type::Array(Box::new(self)) }
    }

    fn element(&self) -> Result<Type> {
        match self {
            Type::Bytes => Ok(Type::U8),
            Type::Array(of) => Ok((**of).clone()),
            _ => bail!("{} is no array", self.lean()),
        }
    }

    fn lean(&self) -> String {
        match self {
            Type::Literal | Type::Unsigned | Type::Int => "Nat".to_string(),
            Type::U8 => "UInt8".to_string(),
            Type::U32 => "UInt32".to_string(),
            Type::U64 => "UInt64".to_string(),
            Type::Bytes => "ByteArray".to_string(),
            Type::Array(of) => format!("Array {}", of.lean()),
        }
    }

    /// What two numbers are when they are with one another: "the usual arithmetic conversions" of C.
    fn with(&self, other: &Type) -> Result<Type> {
        let has = |one: &Type| self == one || other == one;
        Ok(match () {
            () if has(&Type::Bytes) || matches!((self, other), (Type::Array(_), _) | (_, Type::Array(_))) => {
                bail!("an array is no number")
            }
            () if has(&Type::Unsigned) => bail!("a number that is unsigned, with another one"),
            () if has(&Type::U64) => Type::U64,
            () if has(&Type::U32) => Type::U32,
            () if *self == Type::Literal && *other == Type::Literal => Type::Literal,
            () => Type::Int,
        })
    }
}

/// An expression of Lean.
struct Value {
    text: String,
    of: Type,
    /// Whether it stands alone, without parentheses.
    is_one: bool,
}

impl Value {
    fn one(text: impl Into<String>, of: Type) -> Value {
        Value { text: text.into(), of, is_one: true }
    }

    /// As an argument or an operand. There a choice says its type, by which Lean reads the numbers in it.
    fn apart(&self) -> String {
        match self.is_one {
            true => self.text.clone(),
            false if self.text.starts_with("if ") => format!("({} : {})", self.text, self.of.lean()),
            false => format!("({})", self.text),
        }
    }

    /// As a value of another type.
    fn to(self, of: &Type) -> Result<Value> {
        let is_unsigned = matches!(self.of, Type::Unsigned | Type::U32 | Type::U64);
        ensure!(
            !(is_unsigned && matches!(of, Type::Int | Type::Literal)),
            "`{}` can be too large for an `int`",
            self.text
        );
        // A number that is written out is one of any type, and both of these are `Nat`.
        if self.of == *of
            || matches!(self.of, Type::Literal | Type::Unsigned)
            || self.of == Type::Int && *of == Type::Literal
        {
            return Ok(Value { of: of.clone(), ..self });
        }
        let name = match of {
            Type::U8 => "toUInt8",
            Type::U32 => "toUInt32",
            Type::U64 => "toUInt64",
            Type::Int | Type::Literal => "toNat",
            _ => bail!("`{}` is no {}", self.text, of.lean()),
        };
        Ok(Value::one(format!("{}.{name}", self.apart()), of.clone()))
    }

    /// The same number as a natural one, where it is no `int` in C either: an index, and what a loop counts up to.
    fn counted_by(self) -> Result<Value> {
        match self.of {
            Type::U32 | Type::U64 => Ok(Value::one(format!("{}.toNat", self.apart()), Type::Int)),
            _ => self.to(&Type::Int),
        }
    }
}

/// What a function takes and gives.
#[derive(Clone, Debug)]
struct Signature {
    /// Those that it has in C, and after them the variables outside that it uses.
    parameters: Vec<(String, Type)>,
    declared: usize,
    /// Those that are the caller's own variables, by `*` or `&`, and the ones outside.
    by_place: BTreeSet<String>,
    result: Option<Type>,
    /// What it changes of its parameters and of the variables outside.
    changes: Vec<String>,
}

impl Signature {
    /// The part of the result with this number, of what a call gives.
    fn part(&self, call: &str, i: usize) -> String {
        let count = usize::from(self.result.is_some()) + self.changes.len();
        match i {
            _ if count == 1 => call.to_string(),
            _ if i + 1 == count => call.to_string() + &".2".repeat(i),
            _ => call.to_string() + &".2".repeat(i) + ".1",
        }
    }
}

const KEYWORDS: [&str; 8] = ["at", "end", "from", "in", "open", "section", "where", "with"];

fn name(name: &str) -> String {
    if KEYWORDS.contains(&name) { format!("«{name}»") } else { name.to_string() }
}

/// The variable that an expression is a part of: `tree[n].Len` is one of an array that is called `tree_Len` here.
fn base(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Name(name) => Some(name.clone()),
        Expr::Index(of, _) => base(of),
        Expr::Member(of, member) if matches!(&**of, Expr::Index(..)) => {
            Some(format!("{}_{member}", base(of)?))
        }
        Expr::Parentheses(inside) => base(inside),
        _ => None,
    }
}

/// An expression with those in it.
fn inside<'a>(expr: &'a Expr, see: &mut dyn FnMut(&'a Expr)) {
    see(expr);
    match expr {
        Expr::Name(_) | Expr::Number(_) => {}
        Expr::Unary(_, one) | Expr::Cast(_, one) | Expr::Member(one, _) | Expr::Parentheses(one) => {
            inside(one, see)
        }
        Expr::Binary(_, left, right) | Expr::Index(left, right) => {
            inside(left, see);
            inside(right, see);
        }
        Expr::Choice(test, yes, no) => [test, yes, no].into_iter().for_each(|one| inside(one, see)),
        Expr::Call(of, arguments) => {
            inside(of, see);
            arguments.iter().for_each(|one| inside(one, see));
        }
    }
}

/// Every expression in some statements, each with those in it.
fn expressions<'a>(statements: &'a [Statement], see: &mut dyn FnMut(&'a Expr)) {
    for statement in statements {
        match statement {
            Statement::Declare(_, variables) => {
                let all = variables.iter().flat_map(|variable| variable.size.iter().chain(&variable.value));
                all.for_each(|one| inside(one, see));
            }
            Statement::Assign(target, _, value) => {
                inside(target, see);
                inside(value, see);
            }
            Statement::Step { target, .. } => inside(target, see),
            Statement::If(test, body, other) => {
                inside(test, see);
                expressions(&body.statements, see);
                other.iter().for_each(|other| expressions(&other.statements, see));
            }
            Statement::For { first, test, step, body } => {
                first.iter().for_each(|one| expressions(std::slice::from_ref(one), see));
                test.iter().for_each(|one| inside(one, see));
                step.iter().for_each(|one| expressions(std::slice::from_ref(one), see));
                expressions(&body.statements, see);
            }
            Statement::While(test, body) => {
                inside(test, see);
                expressions(&body.statements, see);
            }
            Statement::Return(value) => value.iter().for_each(|one| inside(one, see)),
            Statement::Do(call) => inside(call, see),
        }
    }
}

/// The statements that some statements have, and those in them.
fn all<'a>(statements: &'a [Statement], see: &mut dyn FnMut(&'a Statement)) {
    for statement in statements {
        see(statement);
        match statement {
            Statement::If(_, body, other) => {
                all(&body.statements, see);
                other.iter().for_each(|other| all(&other.statements, see));
            }
            Statement::For { first, step, body, .. } => {
                first.iter().chain(step).for_each(|one| all(std::slice::from_ref(one), see));
                all(&body.statements, see);
            }
            Statement::While(_, body) => all(&body.statements, see),
            _ => {}
        }
    }
}

/// Whether the only calls of an expression ask a string for its size.
fn is_size(expr: &Expr) -> bool {
    let mut is_it = true;
    inside(expr, &mut |one| {
        if let Expr::Call(of, arguments) = one {
            is_it &= arguments.is_empty()
                && matches!(&**of, Expr::Member(_, member) if member == "size" || member == "empty");
        }
    });
    is_it
}

/// Whether some statements end with a value, whichever way they go.
fn returns(statements: &[Statement]) -> bool {
    match statements.last() {
        Some(Statement::Return(_)) => true,
        Some(Statement::If(_, body, Some(other))) => returns(&body.statements) && returns(&other.statements),
        _ => false,
    }
}

/// The variables that an expression has, by the names that they have here.
fn names(expr: &Expr) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    inside(expr, &mut |one| found.extend(base(one)));
    found
}

fn has_call(expr: &Expr) -> bool {
    let mut has = false;
    inside(expr, &mut |one| has |= matches!(one, Expr::Call(..)));
    has
}

/// The expressions that a statement has itself, and not in the statements inside of it.
fn own(statement: &Statement) -> Vec<&Expr> {
    match statement {
        Statement::Declare(_, variables) => {
            variables.iter().flat_map(|variable| variable.size.iter().chain(&variable.value)).collect()
        }
        Statement::Assign(target, _, value) => vec![target, value],
        Statement::Step { target, .. } => vec![target],
        Statement::If(test, ..) | Statement::While(test, _) => vec![test],
        Statement::For { test, .. } => test.iter().collect(),
        Statement::Return(value) => value.iter().collect(),
        Statement::Do(call) => vec![call],
    }
}

fn uses(statements: &[Statement], name: &str) -> usize {
    let mut count = 0;
    expressions(statements, &mut |expr| count += usize::from(matches!(expr, Expr::Name(own) if own == name)));
    count
}

/// `for (n = a; n < b; n++)`, where nothing else changes `n` or anything of `b`: the variable, and from where to where.
fn count<'a>(
    statement: &'a Statement,
    changed: &dyn Fn(&'a [Statement]) -> BTreeSet<String>,
) -> Option<(&'a str, &'a Expr, &'a Expr, bool)> {
    let Statement::For { first: Some(first), test: Some(test), step: Some(step), body } = statement else {
        return None;
    };
    let Statement::Assign(Expr::Name(name), sign, from) = &**first else { return None };
    let Expr::Binary(less, left, to) = test else { return None };
    let Statement::Step { target: Expr::Name(stepped), sign: plus, .. } = &**step else { return None };
    let is_it = sign == "=" && plus == "++" && stepped == name && **left == Expr::Name(name.clone());
    let changed = changed(&body.statements);
    let is_fixed = !changed.contains(name)
        && !names(to).contains(name)
        && names(to).is_disjoint(&changed)
        && !has_call(to);
    (is_it && is_fixed && matches!(&less[..], "<" | "<=")).then_some((name, from, to, less == "<="))
}

struct Writer<'a> {
    /// The functions so far, and the types of the variables outside.
    signatures: BTreeMap<String, Signature>,
    globals: BTreeMap<String, Type>,
    constants: BTreeSet<String>,
    bounds: Vec<Bound<'a>>,
    /// Of the function that is being written.
    types: BTreeMap<String, Type>,
    /// Its variables that are only there for loops that count, which Lean's loops declare themselves.
    counted: BTreeSet<String>,
    /// What it changes anywhere.
    changed: BTreeSet<String>,
    own: Option<Signature>,
    function: String,
    lines: Vec<String>,
    depth: usize,
}

impl<'a> Writer<'a> {
    fn put(&mut self, line: impl AsRef<str>) {
        self.lines.push(format!("{}{}", "  ".repeat(self.depth + 1), line.as_ref()));
    }

    fn type_of(&self, name: &str) -> Result<Type> {
        let known = self.types.get(name).or_else(|| self.globals.get(name));
        known.cloned().with_context(|| format!("`{name}` is not declared"))
    }

    /// What some statements change.
    fn changes(&self, statements: &[Statement]) -> BTreeSet<String> {
        let mut found = BTreeSet::new();
        all(statements, &mut |statement| {
            if let Statement::Assign(target, ..) | Statement::Step { target, .. } = statement {
                found.extend(base(target));
            }
        });
        expressions(statements, &mut |expr| {
            let Expr::Call(of, arguments) = expr else { return };
            if let Expr::Member(of, member) = &**of {
                found.extend(base(of).filter(|_| member == "append"));
            }
            let Some(own) = base(of).and_then(|name| self.signatures.get(&name)) else { return };
            for changed in &own.changes {
                let place = own.parameters.iter().position(|(name, _)| name == changed);
                found.extend(place.and_then(|i| arguments.get(i)).map_or(Some(changed.clone()), base));
            }
        });
        found
    }

    fn value(&mut self, expr: &Expr) -> Result<Value> {
        Ok(match expr {
            Expr::Parentheses(inside) => self.value(inside)?,
            Expr::Number(own) => {
                let digits = own.trim_end_matches(['U', 'L']);
                let value = match digits.strip_prefix("0x") {
                    Some(digits) => u64::from_str_radix(digits, 16).ok(),
                    None => digits.parse().ok().filter(|_| !digits.starts_with('0') || digits == "0"),
                };
                let value =
                    value.with_context(|| format!("`{own}` is no decimal and no hexadecimal number"))?;
                let is_int = !own.contains('U') && i32::try_from(value).is_ok();
                Value::one(digits, if is_int { Type::Literal } else { Type::Unsigned })
            }
            Expr::Name(own) if self.constants.contains(own) => Value::one(name(own), Type::Int),
            Expr::Name(own) => Value::one(name(own), self.type_of(own)?),
            Expr::Index(..) | Expr::Member(..) => {
                let (array, of, index) = self.element(expr)?;
                Value::one(format!("{array}[{index}]!"), of)
            }
            Expr::Cast(of, inside) => {
                let of = Type::of(of)?.context("a value that is `void`")?;
                let own = self.value(inside)?;
                // As an operand it has to say its type.
                match own.of {
                    Type::Literal | Type::Unsigned if of != Type::Int => {
                        Value::one(format!("({} : {})", own.text, of.lean()), of)
                    }
                    _ => own.to(&of)?,
                }
            }
            Expr::Choice(test, yes, no) => {
                let test = self.test(test)?;
                let (yes, no) = (self.value(yes)?, self.value(no)?);
                let of = yes.of.with(&no.of)?;
                let text = format!("if {test} then {} else {}", yes.to(&of)?.text, no.to(&of)?.text);
                Value { text, of, is_one: false }
            }
            Expr::Binary(sign, left, right) => {
                let sign = match &sign[..] {
                    "&" => "&&&",
                    "|" => "|||",
                    "^" => "^^^",
                    "<<" => "<<<",
                    ">>" => ">>>",
                    "+" | "-" | "*" | "/" | "%" => sign,
                    _ => bail!("`{sign}` gives no number"),
                };
                let (left, right) = (self.value(left)?, self.value(right)?);
                // C computes with these as `int`, whatever the result is for, and Lean would with the type of that.
                if left.of == Type::Literal && right.of == Type::Literal && sign != "-" {
                    let text = format!("({} {sign} {} : Nat)", left.apart(), right.apart());
                    return Ok(Value::one(text, Type::Int));
                }
                let is_shift = matches!(sign, "<<<" | ">>>");
                let changes_bits = matches!(sign, "&&&" | "|||" | "^^^");
                let of = match (&left.of, &right.of) {
                    // Both have 32 bits, whatever else a `long` has.
                    (Type::U32, Type::Unsigned) | (Type::Unsigned, Type::U32) if changes_bits => Type::U32,
                    (Type::Literal, _) if is_shift => Type::Int,
                    (of, _) if is_shift => of.with(&Type::Literal)?,
                    (left, right) => left.with(right)?,
                };
                // Lean takes a number on the left for a natural one, unless it says what it is.
                let is_number = matches!(left.of, Type::Literal | Type::Unsigned)
                    && !matches!(of, Type::Literal | Type::Int);
                let (left, right) = (left.to(&of)?, right.to(&of)?);
                if sign == "-" && matches!(of, Type::Int | Type::Literal) {
                    let text = format!("minus {} {}", left.apart(), right.apart());
                    return Ok(Value { text, of: Type::Int, is_one: false });
                }
                let left = if is_number { format!("({} : {})", left.text, of.lean()) } else { left.apart() };
                Value { text: format!("{left} {sign} {}", right.apart()), of, is_one: false }
            }
            Expr::Call(of, arguments) => match &**of {
                Expr::Member(of, member) if member == "size" && arguments.is_empty() => {
                    Value::one(format!("{}.size", self.value(of)?.apart()), Type::Int)
                }
                Expr::Name(own) if own == "string" => {
                    let [count, byte] = &arguments[..] else {
                        bail!("a string of {} arguments", arguments.len())
                    };
                    let (count, byte) = (self.value(count)?.apart(), self.value(byte)?.to(&Type::U8)?.text);
                    Value::one(format!("(⟨Array.replicate {count} {byte}⟩ : ByteArray)"), Type::Bytes)
                }
                Expr::Name(own) => {
                    self.call(own, arguments)?.context("the value of a function that has none")?
                }
                _ => bail!("a call of {of:?}"),
            },
            Expr::Unary(sign, _) => bail!("`{sign}` before a value"),
        })
    }

    /// A call. What the function changes is taken from its result, in lines of their own before the statement that has the call.
    fn call(&mut self, function: &str, arguments: &[Expr]) -> Result<Option<Value>> {
        let own = self
            .signatures
            .get(function)
            .cloned()
            .with_context(|| format!("no function `{function}` before"))?;
        ensure!(own.declared == arguments.len(), "`{function}` has not {} parameters", arguments.len());
        let mut places = BTreeSet::new();
        for (i, (parameter, _)) in own.parameters.iter().enumerate() {
            if own.by_place.contains(parameter) {
                let place = match arguments.get(i) {
                    Some(Expr::Name(own)) => own,
                    Some(_) => bail!("`{function}` is given the place of what has no name"),
                    None => parameter,
                };
                ensure!(
                    places.insert(place) || own.changes.is_empty(),
                    "`{function}` has two names for `{place}`, and changes something"
                );
            }
        }
        let mut call = function.to_string();
        for (i, (parameter, of)) in own.parameters.iter().enumerate() {
            let outside = Expr::Name(parameter.clone());
            let value = self.value(arguments.get(i).unwrap_or(&outside))?.to(of)?;
            call += &format!(" {}", value.apart());
        }
        let Some(result) = own.result.clone().filter(|_| own.changes.is_empty()) else {
            self.put(format!("let called := {call}"));
            let first = usize::from(own.result.is_some());
            for (i, changed) in own.changes.iter().enumerate() {
                let place = own.parameters.iter().position(|(name, _)| name == changed);
                let target = place.and_then(|i| arguments.get(i)).map_or(Some(changed.clone()), base);
                let target = target.with_context(|| format!("`{function}` changes what has no name"))?;
                self.put(format!("{} := {}", name(&target), own.part("called", first + i)));
            }
            return Ok(own.result.clone().map(|of| Value::one(own.part("called", 0), of)));
        };
        Ok(Some(Value { text: call, of: result, is_one: false }))
    }

    /// The array of an element, the type of the element, and its index.
    fn element(&mut self, expr: &Expr) -> Result<(String, Type, String)> {
        let (index, array) = match expr {
            Expr::Index(_, index) => (index, base(expr)),
            Expr::Member(of, _) => match &**of {
                Expr::Index(_, index) => (index, base(expr)),
                _ => bail!("`{expr:?}` is no element"),
            },
            _ => bail!("`{expr:?}` is no element"),
        };
        let array = array.context("an element of what has no name")?;
        let of = self.type_of(&array)?.element()?;
        Ok((name(&array), of, self.value(index)?.counted_by()?.text))
    }

    /// What is asked of an expression: whether it holds, or is not 0.
    fn test(&mut self, expr: &Expr) -> Result<String> {
        Ok(match expr {
            Expr::Parentheses(inside) => self.test(inside)?,
            Expr::Unary(sign, inside) if sign == "!" => format!("{} = 0", self.value(inside)?.apart()),
            Expr::Binary(sign, left, right) if matches!(&sign[..], "and" | "&&" | "or" | "||") => {
                let sign = if matches!(&sign[..], "and" | "&&") { "∧" } else { "∨" };
                format!("({}) {sign} ({})", self.test(left)?, self.test(right)?)
            }
            Expr::Binary(sign, left, right) if matches!(&sign[..], "<" | "<=" | ">" | ">=" | "==" | "!=") => {
                let (left, right) = (self.value(left)?, self.value(right)?);
                let of = left.of.with(&right.of)?;
                let sign = match &sign[..] {
                    "<=" => "≤",
                    ">=" => "≥",
                    "==" => "=",
                    "!=" => "≠",
                    other => other,
                };
                let (left, right) = (left.to(&of)?, right.to(&of)?);
                // Lean reads the numbers on the left by the type of the right side, and that of a conversion it learns too late.
                let left = match &of {
                    Type::U32 | Type::U64 if !left.is_one && right.text.contains(".to") => {
                        format!("({} : {})", left.text, of.lean())
                    }
                    _ => left.apart(),
                };
                format!("{left} {sign} {}", right.apart())
            }
            Expr::Call(of, arguments) if arguments.is_empty() => match &**of {
                Expr::Member(of, member) if member == "empty" => {
                    format!("{}.size = 0", self.value(of)?.apart())
                }
                _ => format!("{} ≠ 0", self.value(expr)?.apart()),
            },
            _ => format!("{} ≠ 0", self.value(expr)?.apart()),
        })
    }

    fn assign(&mut self, target: &Expr, value: Value) -> Result<()> {
        if let Expr::Name(own) = target {
            let of = self.type_of(own)?;
            ensure!(!matches!(of, Type::Bytes | Type::Array(_)), "`{own}` is set as a whole");
            let value = value.to(&of)?;
            self.put(format!("{} := {}", name(own), value.text));
        } else {
            let (array, of, index) = self.element(target)?;
            let index = if index.contains(' ') { format!("({index})") } else { index };
            let value = value.to(&of)?.apart();
            let set = if of == Type::U8 { format!("setByte {array}") } else { format!("{array}.set!") };
            self.put(format!("{array} := {set} {index} {value}"));
        }
        Ok(())
    }

    fn block(&mut self, block: &Block) -> Result<()> {
        self.depth += 1;
        if block.statements.is_empty() {
            self.put("pure ()");
        }
        self.statements(&block.statements)?;
        self.depth -= 1;
        Ok(())
    }

    fn statements(&mut self, statements: &[Statement]) -> Result<()> {
        statements.iter().try_for_each(|one| self.statement(one))
    }

    /// What a call changes, by the names that it has where the call is; nothing for what is no call of a function that is known here.
    fn changes_of_call(&self, expr: &Expr) -> BTreeSet<String> {
        let Expr::Call(..) = expr else { return BTreeSet::new() };
        self.changes(&[Statement::Do(expr.clone())])
    }

    /// Refuses calls that Lean would make at another time than C. A call that changes something is made before the statement that it is
    /// in, so it is the only one there, C always gets to it, and once, and nothing else of the statement has what it changes.
    fn check_calls(&self, statement: &Statement) -> Result<()> {
        let all = own(statement);
        let mut calls = Vec::new();
        for one in &all {
            inside(one, &mut |expr| {
                let is_known = matches!(expr, Expr::Call(of, _) if base(of).is_some_and(|own| self.signatures.contains_key(&own)));
                if is_known || !self.changes_of_call(expr).is_empty() {
                    calls.push(expr);
                }
            });
        }
        let Some(call) = calls.iter().find(|call| !self.changes_of_call(call).is_empty()) else {
            return Ok(());
        };
        ensure!(
            calls.len() == 1,
            "a statement of `{}` has {} calls, and one of them changes something",
            self.function,
            calls.len()
        );
        let has = |expr: &Expr| {
            let mut has = false;
            inside(expr, &mut |one| has |= std::ptr::eq(one, *call));
            has
        };
        let is_twice = match statement {
            Statement::Assign(target, sign, _) => sign != "=" && has(target),
            Statement::Step { target, .. } => has(target),
            _ => false,
        };
        ensure!(!is_twice, "a call of `{}` that changes something would be made twice", self.function);
        for one in &all {
            let mut is_behind = false;
            inside(one, &mut |expr| {
                let later: Vec<&Expr> = match expr {
                    Expr::Binary(sign, _, right) if matches!(&sign[..], "and" | "&&" | "or" | "||") => {
                        vec![right]
                    }
                    Expr::Choice(_, yes, no) => vec![yes, no],
                    _ => vec![],
                };
                is_behind |= later.into_iter().any(has);
            });
            ensure!(!is_behind, "C may not get to a call of `{}` that changes something", self.function);
        }
        for changed in self.changes_of_call(call) {
            let count = |expr: &Expr| {
                let mut count = 0;
                inside(expr, &mut |one| count += usize::from(base(one).as_ref() == Some(&changed)));
                count
            };
            let everywhere: usize = all.iter().map(|one| count(one)).sum();
            ensure!(
                everywhere == count(call),
                "`{changed}` is used next to a call that changes it, in `{}`",
                self.function
            );
        }
        Ok(())
    }

    /// A loop that does not count.
    fn repeat(&mut self, test: Option<&Expr>, body: &Block, step: Option<&Statement>) -> Result<()> {
        let at = self.bounds.iter().position(|bound| bound.function == self.function);
        let at = at.with_context(|| format!("a loop of `{}` has no bound", self.function))?;
        let bound = self.bounds.remove(at);
        let test = test.context("a loop without a test")?;
        // A call would be made in the loop, and once more after it.
        ensure!(!has_call(test) || is_size(test), "the test of a loop of `{}` has a call", self.function);
        self.put(format!("for _ in [0:{}] do", bound.most));
        self.depth += 1;
        let test = self.test(test)?;
        self.put(format!("if ¬ ({test}) then break"));
        self.statements(&body.statements)?;
        step.map_or(Ok(()), |step| self.statement(step))?;
        self.depth -= 1;
        // As the result: Lean leaves out of its compiled code a panic whose value nobody uses.
        self.put(format!(
            "if {test} then return panic! \"a loop of {} goes on beyond its bound\"",
            self.function
        ));
        Ok(())
    }

    fn statement(&mut self, statement: &Statement) -> Result<()> {
        self.check_calls(statement)?;
        match statement {
            Statement::Declare(of, variables) => {
                variables.iter().try_for_each(|one| self.declare(of, one))?
            }
            Statement::Assign(target, sign, value) => {
                let value = match sign.strip_suffix('=') {
                    Some("") | None => self.value(value)?,
                    Some(sign) => {
                        let (left, right) =
                            (Box::new(target.clone()), Box::new(Expr::Parentheses(Box::new(value.clone()))));
                        self.value(&Expr::Binary(sign.to_string(), left, right))?
                    }
                };
                self.assign(target, value)?;
            }
            Statement::Step { target, sign, .. } => {
                let one = Box::new(Expr::Number("1".to_string()));
                let value =
                    self.value(&Expr::Binary(sign[1..].to_string(), Box::new(target.clone()), one))?;
                self.assign(target, value)?;
            }
            Statement::If(test, body, other) => {
                let test = self.test(test)?;
                self.put(format!("if {test} then"));
                self.block(body)?;
                if let Some(other) = other {
                    self.put("else");
                    self.block(other)?;
                }
            }
            Statement::For { first, test, step, body } => {
                let changed = |statements: &[Statement]| self.changes(statements);
                if let Some((variable, from, to, is_last)) = count(statement, &changed) {
                    ensure!(
                        self.types.get(variable) == Some(&Type::Int),
                        "`{variable}` is not declared before its loop, or is no `int`"
                    );
                    first.as_ref().map_or(Ok(()), |first| self.check_calls(first))?;
                    // In Lean it is another one than what has its name outside.
                    ensure!(
                        self.counted.contains(variable),
                        "`{variable}` of `{}` is not only there for the loop that counts with it",
                        self.function
                    );
                    let (from, to) = (self.value(from)?.to(&Type::Int)?, self.value(to)?.counted_by()?);
                    let to = if is_last { format!("{} + 1", to.apart()) } else { to.text };
                    let variable =
                        if uses(&body.statements, variable) == 0 { "_".to_string() } else { name(variable) };
                    self.put(format!("for {variable} in [{}:{to}] do", from.text));
                    self.block(body)?;
                } else {
                    first.as_ref().map_or(Ok(()), |first| self.statement(first))?;
                    self.repeat(test.as_ref(), body, step.as_deref())?;
                }
            }
            Statement::While(test, body) => self.repeat(Some(test), body, None)?,
            Statement::Return(value) => {
                let own = self.own.clone().context("no function")?;
                let value = match (value, &own.result) {
                    (Some(value), Some(of)) => Some(self.value(value)?.to(of)?.text),
                    (None, None) => None,
                    _ => bail!("`{}` returns another number of values", self.function),
                };
                self.put(result(value, &own.changes));
            }
            Statement::Do(Expr::Call(of, arguments)) => match &**of {
                Expr::Member(of, member) if member == "append" => self.append(of, arguments)?,
                Expr::Name(own) => {
                    self.call(own, arguments)?;
                }
                _ => bail!("a call of {of:?}"),
            },
            Statement::Do(other) => bail!("{other:?} does nothing"),
        }
        Ok(())
    }

    /// `c.append(1, 12)` and `c.append(&u[i], 65536)` of C++.
    fn append(&mut self, of: &Expr, arguments: &[Expr]) -> Result<()> {
        let [first, second] = arguments else { bail!("`append` with {} arguments", arguments.len()) };
        let own = self.value(of)?.text;
        let more = if let Expr::Unary(sign, from) = first {
            ensure!(sign == "&", "`{sign}` before an argument");
            let (array, _, index) = self.element(from)?;
            let index = if index.contains(' ') { format!("({index})") } else { index };
            format!("cut {array} {index} {}", self.value(second)?.counted_by()?.apart())
        } else {
            let (count, byte) = (self.value(first)?, self.value(second)?.to(&Type::U8)?);
            ensure!(count.text == "1", "`append` of {} equal bytes", count.text);
            self.put(format!("{own} := {own}.push {}", byte.apart()));
            return Ok(());
        };
        self.put(format!("{own} := {own} ++ {more}"));
        Ok(())
    }

    /// The type of a variable, and what it is before anything is assigned to it: 0, or as many zeros as an array has places. For one
    /// outside of the functions that is what C says; for one inside, no program may depend on it.
    fn first_value(&mut self, of: &[String], variable: &Variable) -> Result<(Type, String)> {
        ensure!(!is_place(of), "`{}` is another name for something", variable.name);
        let of = Type::of(of)?.context("a variable that is `void`")?;
        Ok(match (&variable.size, &variable.value) {
            (Some(size), None) => {
                let size = self.value(size)?.apart();
                let array = format!("Array.replicate {size} 0");
                let array = if of == Type::U8 { format!("⟨{array}⟩") } else { array };
                (of.array(), array)
            }
            (None, Some(value)) => {
                let value = self.value(value)?.to(&of)?.text;
                (of, value)
            }
            (None, None) if of == Type::Bytes => (of, ".empty".to_string()),
            (None, None) => (of, "0".to_string()),
            (Some(_), Some(_)) => bail!("`{}` has a list of values", variable.name),
        })
    }

    /// Refuses a name that stands for something else already.
    fn check_name(&self, own: &str) -> Result<()> {
        let is_known = TAKEN.contains(&own)
            || own == self.function
            || self.globals.contains_key(own)
            || self.constants.contains(own)
            || self.signatures.contains_key(own);
        ensure!(!is_known, "`{own}` stands for two things");
        Ok(())
    }

    fn declare(&mut self, of: &[String], variable: &Variable) -> Result<()> {
        self.check_name(&variable.name)?;
        let (of, value) = self.first_value(of, variable)?;
        let before = self.types.insert(variable.name.clone(), of.clone());
        ensure!(before.is_none(), "`{}` is declared twice in `{}`", variable.name, self.function);
        if !self.counted.contains(&variable.name) {
            let is_changed = if self.changed.contains(&variable.name) { "mut " } else { "" };
            self.put(format!("let {is_changed}{} : {} := {value}", name(&variable.name), of.lean()));
        }
        Ok(())
    }

    fn function(&mut self, function: &Function) -> Result<String> {
        self.function.clear();
        self.check_name(&function.name)?;
        self.function.clone_from(&function.name);
        self.types.clear();
        let mut parameters: Vec<(String, Type)> = Vec::new();
        for (of, name) in &function.parameters {
            self.check_name(name)?;
            parameters.push((name.clone(), Type::of(of)?.with_context(|| format!("`{name}` is `void`"))?));
        }
        let body = &function.body.statements;
        // The variables outside that it uses, by itself or by what it calls.
        let mut outside: BTreeSet<String> =
            self.globals.keys().filter(|name| uses(body, name) > 0).cloned().collect();
        expressions(body, &mut |expr| {
            let Expr::Name(called) = expr else { return };
            let of_called = self.signatures.get(called).into_iter().flat_map(|own| &own.parameters);
            outside.extend(
                of_called.map(|(name, _)| name).filter(|name| self.globals.contains_key(*name)).cloned(),
            );
        });
        for name in outside {
            let of = self.globals[&name].clone();
            parameters.push((name, of));
        }
        self.types.extend(parameters.iter().cloned());
        // A variable of loops that nothing outside of them uses.
        let mut counted: BTreeMap<String, usize> = BTreeMap::new();
        let changed = |statements: &[Statement]| self.changes(statements);
        all(body, &mut |statement| {
            if let Some((name, ..)) = count(statement, &changed) {
                *counted.entry(name.to_string()).or_default() += uses(std::slice::from_ref(statement), name);
            }
        });
        let is_given = |own: &str| parameters.iter().any(|(name, _)| name == own);
        self.counted = counted
            .into_iter()
            .filter(|(name, inside)| uses(body, name) == *inside && !is_given(name))
            .map(|(name, _)| name)
            .collect();
        let changes = self.changes(body);
        self.changed.clone_from(&changes);
        // What is given by `*` or `&` is the caller's, and a string without them is a copy.
        let is_given_by_place =
            |own: &String| function.parameters.iter().any(|(of, name)| name == own && is_place(of));
        let is_outside = |name: &String| is_given_by_place(name) || self.globals.contains_key(name);
        let by_place = parameters.iter().map(|(name, _)| name).filter(|name| is_outside(name));
        let by_place: BTreeSet<String> = by_place.cloned().collect();
        let given = parameters.iter().map(|(name, _)| name).filter(|name| changes.contains(*name));
        let own = Signature {
            changes: given.filter(|name| by_place.contains(*name)).cloned().collect(),
            by_place,
            result: Type::of(&function.result)?,
            parameters: parameters.clone(),
            declared: function.parameters.len(),
        };
        let results =
            own.result.iter().cloned().chain(own.changes.iter().map(|name| self.types[name].clone()));
        let results: Vec<String> = results.map(|of| of.lean()).collect();
        ensure!(!results.is_empty(), "`{}` gives nothing", function.name);
        self.own = Some(own.clone());
        self.lines.clear();
        for (parameter, _) in parameters.iter().filter(|(name, _)| changes.contains(name)) {
            let own = name(parameter);
            self.put(format!("let mut {own} := {own}"));
        }
        self.statements(body)?;
        if !returns(body) {
            ensure!(own.result.is_none(), "`{}` ends without a value", function.name);
            self.put(result(None, &own.changes));
        }
        let taken = parameters.iter().map(|(own, of)| format!(" ({} : {})", name(own), of.lean()));
        self.signatures.insert(function.name.clone(), own);
        let mut head = format!("def {}", name(&function.name));
        let mut length = head.chars().count();
        for part in taken.chain([format!(" : {} := Id.run do", results.join(" × "))]) {
            length += part.chars().count();
            if length > 120 {
                head += "\n   ";
                length = part.chars().count() + 3;
            }
            head += &part;
        }
        Ok(format!("{head}\n{}\n", self.lines.join("\n")))
    }
}

/// Whether a type is the place of a variable, and no value.
fn is_place(of: &[String]) -> bool {
    of.iter().any(|word| word == "*" || word == "&")
}

/// What a function gives: its value, and what it changed.
fn result(value: Option<String>, changes: &[String]) -> String {
    let all: Vec<String> = value.into_iter().chain(changes.iter().map(|own| name(own))).collect();
    if let [one] = &all[..] { format!("return {one}") } else { format!("return ({})", all.join(", ")) }
}

impl Source {
    /// The definitions in Lean, one after the other. A function has the text's own comment, or else what `about` says of its name.
    pub fn lean(&self, bounds: &[Bound], about: impl Fn(&str) -> Option<String>) -> Result<String> {
        let mut writer = Writer {
            signatures: BTreeMap::new(),
            globals: BTreeMap::new(),
            constants: BTreeSet::new(),
            bounds: bounds.to_vec(),
            types: BTreeMap::new(),
            counted: BTreeSet::new(),
            changed: BTreeSet::new(),
            own: None,
            function: String::new(),
            lines: Vec::new(),
            depth: 0,
        };
        let mut out = String::new();
        for (item, comment) in &self.items {
            let (own, lean) = match item {
                Item::Define(own, value) => {
                    // C puts the words of a macro where its name is, and so `1 + 1` would be no number of its own.
                    ensure!(
                        matches!(value, Expr::Number(_) | Expr::Name(_) | Expr::Parentheses(_)),
                        "the value of `{own}` has no parentheses"
                    );
                    let value = writer.value(value)?.to(&Type::Int)?;
                    writer.check_name(own)?;
                    writer.constants.insert(own.clone());
                    (own, format!("def {} : {} := {}\n", name(own), value.of.lean(), value.text))
                }
                Item::Global(of, variables) => {
                    let [variable] = &variables[..] else {
                        bail!("several variables outside of the functions in one line")
                    };
                    writer.function.clear();
                    writer.check_name(&variable.name)?;
                    let (of, value) = writer.first_value(of, variable)?;
                    writer.globals.insert(variable.name.clone(), of.clone());
                    let own = format!("{}_at_first", variable.name);
                    (&variable.name, format!("def {own} : {} := {value}\n", of.lean()))
                }
                Item::Function(function) => (
                    &function.name,
                    writer.function(function).with_context(|| format!("`{}`", function.name))?,
                ),
            };
            let comment = comment.as_ref().map(|comment| format!("\"{comment}\""));
            let comment = about(own).or(comment).with_context(|| format!("nothing says what `{own}` is"))?;
            out += &format!("\n/-- {} -/\n{lean}", wrapped(&comment));
        }
        ensure!(writer.bounds.is_empty(), "{:?} is not used", writer.bounds);
        Ok(out)
    }
}

/// Equations as one function of these parameters, all of which are natural numbers: the last one, whose name in the text is `of`, is its
/// value.
pub fn function_of(
    name: &str,
    of: &str,
    parameters: &[&str],
    equations: &[(String, Expr)],
) -> Result<String> {
    let parameters: Vec<(&str, Type)> = parameters.iter().map(|name| (*name, Type::Int)).collect();
    function((name, of), &parameters, &[], equations)
}

/// Equations as one function of these bytes, which can use tables of bytes that are defined before it. It gives a natural number.
pub fn function_of_bytes(
    name: (&str, &str),
    bytes: &[&str],
    tables: &[&str],
    equations: &[(String, Expr)],
) -> Result<String> {
    let parameters: Vec<(&str, Type)> = bytes.iter().map(|name| (*name, Type::U8)).collect();
    function(name, &parameters, tables, equations)
}

fn function(
    (own, of): (&str, &str),
    parameters: &[(&str, Type)],
    tables: &[&str],
    equations: &[(String, Expr)],
) -> Result<String> {
    let mut writer = Writer {
        signatures: BTreeMap::new(),
        globals: BTreeMap::new(),
        constants: BTreeSet::new(),
        bounds: Vec::new(),
        types: tables
            .iter()
            .map(|table| (*table, Type::Bytes))
            .chain(parameters.iter().cloned())
            .map(|(name, of)| (name.to_string(), of))
            .collect(),
        counted: BTreeSet::new(),
        changed: BTreeSet::new(),
        own: None,
        function: own.to_string(),
        lines: Vec::new(),
        depth: 0,
    };
    let (last, before) = equations.split_last().context("no equation")?;
    ensure!(last.0 == of, "the last equation says what `{}` is, and not `{of}`", last.0);
    for (part, value) in before {
        let value = writer.value(value)?.to(&Type::Int)?;
        writer.put(format!("let {} := {}", name(part), value.text));
        writer.types.insert(part.clone(), Type::Int);
    }
    let value = writer.value(&last.1)?.to(&Type::Int)?;
    writer.put(value.text);
    let (_, of) = parameters.first().context("a function of nothing")?;
    ensure!(parameters.iter().all(|(_, other)| other == of), "the parameters have several types");
    // One that no equation has is there for those that call several of these functions in the same way.
    let mut used = BTreeSet::new();
    for (_, value) in equations {
        inside(value, &mut |expr| used.extend(base(expr)));
    }
    let shown = |one: &str| if used.contains(one) { name(one) } else { format!("_{one}") };
    let taken = parameters.iter().map(|(one, _)| shown(one)).collect::<Vec<_>>().join(" ");
    Ok(format!("def {own} ({taken} : {}) : Nat :=\n{}\n", of.lean(), writer.lines.join("\n")))
}

/// A comment in lines of at most 120 characters.
fn wrapped(text: &str) -> String {
    let mut lines = vec![String::new()];
    for word in text.split_whitespace() {
        let last = lines.last_mut().expect("there is one");
        if last.len() + word.len() > 115 && !last.is_empty() {
            lines.push(word.to_string());
        } else {
            *last += if last.is_empty() { "" } else { " " };
            *last += word;
        }
    }
    lines.join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::c::equations;

    fn lean(text: &str, bounds: &[Bound]) -> Result<String> {
        Source::read(text)?.lean(bounds, |name| Some(name.to_string()))
    }

    /// spec 003 FR8: a function in Lean has the statements of the one in C, with C's conversions.
    #[test]
    fn functions_are_do_blocks() {
        let text = "#define BASE 65521
            unsigned long sum(unsigned long s, unsigned char *buf, int len) {
              int n;
              for (n = 0; n < len; n++) { s = (s + buf[n]) % BASE; }
              return (s << 16) + 1;
            }";
        assert_eq!(
            lean(text, &[]).unwrap(),
            "\n/-- BASE -/\ndef BASE : Nat := 65521\n\n/-- sum -/\n\
             def sum (s : UInt32) (buf : ByteArray) (len : Nat) : UInt32 := Id.run do\n  let mut s := s\n  \
             for n in [0:len] do\n    s := (s + buf[n]!.toUInt32) % BASE.toUInt32\n  return (s <<< 16) + 1\n"
        );
    }

    /// spec 003 FR8: what a function changes is in its result, also what is outside of it, and who calls it takes it from there.
    #[test]
    fn what_is_changed_is_given_back() {
        let text = "int done = 0;
            int step(uint8_t* word, int pos) { word[pos] = word[pos] ^ 32; return 1; }
            void all(uint8_t* word, int len) { int i = 0; while (i < len) { i += step(word, i); } done = 1; }";
        let bound = Bound { function: "all", most: "len" };
        assert_eq!(
            lean(text, &[bound]).unwrap(),
            "\n/-- done -/\ndef done_at_first : Nat := 0\n\n/-- step -/\n\
             def step (word : ByteArray) (pos : Nat) : Nat × ByteArray := Id.run do\n  let mut word := word\n  \
             word := setByte word pos (word[pos]!.toNat ^^^ 32).toUInt8\n  return (1, word)\n\n/-- all -/\n\
             def all (word : ByteArray) (len : Nat) (done : Nat) : ByteArray × Nat := Id.run do\n  let mut word := word\n  \
             let mut done := done\n  let mut i : Nat := 0\n  for _ in [0:len] do\n    if ¬ (i < len) then break\n    \
             let called := step word i\n    word := called.2\n    i := i + called.1\n  \
             if i < len then return panic! \"a loop of all goes on beyond its bound\"\n  done := 1\n  return (word, done)\n"
        );
        // What is outside has a comment and its value, and stands in a line of its own.
        let table = "/* The table. */ unsigned long t[4]; int f(int n) { return n; }";
        assert!(
            Source::read(table)
                .unwrap()
                .lean(&[], |name| (name == "f").then(String::new))
                .unwrap()
                .starts_with(
                    "\n/-- \"The table.\" -/\ndef t_at_first : Array UInt32 := Array.replicate 4 0\n"
                )
        );
        assert!(lean("int a, b; int f(int n) { return n; }", &[]).is_err());
        assert!(lean("int a; int a; int f(int n) { return n; }", &[]).is_err());
        // A loop without a bound, and a bound without a loop.
        assert!(lean(text, &[]).is_err() && lean(text, &[bound, bound]).is_err());
    }

    /// spec 003 FR8: C that would mean something else in Lean is refused: a loop whose end changes in it, a variable that is used after the
    /// loop that counts with it, calls that C makes in another order or not at all, and a macro without parentheses.
    #[test]
    fn what_would_mean_something_else_is_refused() {
        let step = "int step(uint8_t* word) { word[0] = 1; return 1; }\n int two(int a) { return a + 2; }\n";
        let bound = Bound { function: "f", most: "9" };
        for (text, bounds) in [
            (
                "int f(int len) { int n; int s = 0; for (n = 0; n < len - 1; n++) { len = len - 1; s = s + n; } return s; }",
                0,
            ),
            ("int f(uint8_t* w, int len) { int n; for (n = 0; n < w[0]; n++) { w[0] = 1; } return len; }", 0),
            ("int f(int len) { int n; for (n = 0; n < len; n++) { len = len + 0; } return n; }", 0),
            ("int f(int len) { int n; int s = 0; for (n = 0; n < len; n++) { s = s + 1; } return n; }", 0),
            (
                "int f(int s) { int n; for (n = 0; n < 5; n++) { s = s + n; } for (; n < 9; n++) { s = s + n; } return s; }",
                1,
            ),
            ("int f(uint8_t* w) { return step(w) * 10 + step(w); }", 0),
            ("int f(uint8_t* w) { return step(w) + w[0]; }", 0),
            ("int f(uint8_t* w) { w[0] = step(w); return 1; }", 0),
            ("int f(uint8_t* w, int n) { if (n > 0 and step(w)) { return 1; } return 2; }", 0),
            ("int f(uint8_t* w, int n) { return n ? step(w) : 0; }", 0),
            ("void f(uint8_t* w) { int i = 0; while (i < step(w)) { i = i + 1; } }", 1),
            ("int f(int a) { int i = 0; for (; i < two(a); i++) { a = a + 0; } return i; }", 1),
            ("int f(uint8_t* w) { return step(); }", 0),
            ("#define TWO 1 + 1\n int f(int a) { return TWO * a; }", 0),
            ("int f(int a) { int n; int n; for (n = 0; n < a; n++) { a = a + 1; } return a; }", 0),
            ("int f(int a) { int s = 0; for (n = 0; n < a; n++) { s = s + 1; } int n; return s; }", 0),
            // A call that Lean would make twice, or after another one that changes what it reads.
            ("int f(uint8_t* w, int* a) { a[step(w)] += 1; return 1; }", 0),
            ("int f(uint8_t* w, int* a) { a[step(w)]++; return 1; }", 0),
            (
                "int f(uint8_t* w) { int n; int s = 0; for (n = step(w) * 10 + step(w); n < 9; n++) { s = s + 1; } return s; }",
                0,
            ),
            (
                "int t[1]; int g(int m) { return t[0] + m; } int h(int m) { t[0] = 3; return m; } int f(int k) { return g(k) + h(k); }",
                0,
            ),
            (
                "int t[1]; int g(int m) { return t[0] + m; } int h(int m) { t[0] = 3; return m; } int f(int k) { return g(h(k)); }",
                0,
            ),
            // A loop that counts with what somebody else has, too, and one with a number that is too small for it.
            ("int n = 0; int f(int k) { int s = 0; for (n = 0; n < 5; n++) { s = s + k; } return s; }", 0),
            ("int f(int& n) { int s = 0; for (n = 0; n < 5; n++) { s = s + 1; } return s; }", 0),
            ("int f(int k) { uint8_t n; int s = 0; for (n = 0; n < 300; n++) { s = s + 1; } return s; }", 0),
            // Two names for one variable.
            (
                "void g(int* a, int* b) { a[0] = 1; b[0] = b[0] + 1; } int f(int* x) { g(x, x); return x[0]; }",
                0,
            ),
            (
                "int g(int* a, const int* b) { a[0] = 1; return b[0]; } int f(int* x) { int r = 0; r = g(x, x); return r; }",
                0,
            ),
            ("int t[1]; int g(int* a) { a[0] = 1; t[0] = 2; return 0; } int f(int k) { return g(t); }", 0),
            ("int f(int k) { uint8_t a[4]; uint8_t* p = a; p[0] = 9; return a[0]; }", 0),
            ("void f(uint8_t* a, uint8_t* b) { a = b; a[0] = 7; }", 0),
            // One name for two variables, or for something of Lean's own.
            ("int t = 7; int f(int t) { return t + 1; }", 0),
            ("int f(int k) { int two = 1; return two + k; }", 0),
            ("#define N 5\n int f(int k) { int N = 1; return N + k; }", 0),
            ("int f(uint8_t* w) { int called = 20; called = called + step(w); return called; }", 0),
            // Numbers that are unsigned in C: what they are with is so too, and starts again at 0.
            ("int f(int k) { if (0xffffffffU + 1 > 0) { return 1; } return 0; }", 0),
            ("int f(int k) { if (0xffffffff + 1 > 0) { return 1; } return 0; }", 0),
            ("int f(int k) { if (k - 5U > 0) { return 1; } return 0; }", 0),
            ("int f(uint32_t c) { if (c + 0x100000000 > 0) { return 1; } return 0; }", 0),
            ("int f(uint32_t c) { int x = c; if (x < 1) { return 1; } return 0; }", 0),
            ("int f(uint32_t c) { return c; }", 0),
            ("int f(int k) { return k + 010; }", 0),
            // One variable for two loops, one inside of the other: C goes on in the outer one with what the inner one left.
            (
                "int f(int a) { int n; int s = 0; for (n = 0; n < a; n++) { for (n = 0; n < 3; n++) { s = s + 1; } } return s; }",
                0,
            ),
        ] {
            let bounds = vec![bound; bounds];
            let error = lean(&format!("{step}{text}"), &bounds);
            assert!(error.is_err(), "{text}: {error:?}");
        }
        // What changes nothing can be called more than once, wherever it stands.
        let text = format!("{step}int f(int n) {{ return n ? two(n) + two(1) : 0; }}");
        assert!(lean(&text, &[]).unwrap().ends_with("  return if n ≠ 0 then (two n) + (two 1) else 0\n"));
    }

    /// spec 003 FR8: a string that is given by its value is a copy, and what is done to it is the function's own.
    #[test]
    fn values_are_copies() {
        let text = "int g(string s) { s.append(1, 65); return s.size(); } int h(string& s) { s.append(1, 65); return s.size(); }";
        assert_eq!(
            lean(text, &[]).unwrap(),
            "\n/-- g -/\ndef g (s : ByteArray) : Nat := Id.run do\n  let mut s := s\n  s := s.push 65\n  return s.size\n\
             \n/-- h -/\ndef h (s : ByteArray) : Nat × ByteArray := Id.run do\n  let mut s := s\n  s := s.push 65\n  return (s.size, s)\n"
        );
    }

    /// spec 003 FR8: tests, choices, and members of elements, which are arrays of their own.
    #[test]
    fn tests_ask_for_zero() {
        let text = "void f(const int* tree_Len, int* next, int max) {
              int n;
              for (n = 1; n <= max; n++) { if (tree[n].Len != 0 and !next[0]) next[n] = n & 1 ? 2 : n; else { } }
            }";
        assert_eq!(
            lean(text, &[]).unwrap(),
            "\n/-- f -/\ndef f (tree_Len : Array Nat) (next : Array Nat) (max : Nat) : Array Nat := Id.run do\n  \
             let mut next := next\n  for n in [1:max + 1] do\n    if (tree_Len[n]! ≠ 0) ∧ (next[0]! = 0) then\n      \
             next := next.set! n (if (n &&& 1) ≠ 0 then 2 else n : Nat)\n    else\n      pure ()\n  return next\n"
        );
        for wrong in [
            "void f(int n) { n = 1; }",
            "int f(int n) { return m; }",
            "int f(int n) { return -n; }",
            "int f(float x) { return 1; }",
        ] {
            assert!(lean(wrong, &[]).is_err(), "{wrong}");
        }
    }

    /// spec 003 FR8: numbers that are written out are an `int` with one another, also where the result is one of 8 or 32 bits, and one of 32
    /// bits keeps its bits. An unsigned value is an index, and what a loop counts up to.
    #[test]
    fn numbers_have_the_types_of_c() {
        let text =
            "uint8_t f(uint32_t c, uint8_t* w) { int n; uint8_t x = 300 / 2; c = c ^ 0xffffffff; c = 1 << x;
            for (n = 0; n < c; n++) { x = w[c & 3] + (uint8_t)300; } return 256 - 3; }";
        let lean = lean(text, &[]).unwrap();
        for line in [
            "let mut x : UInt8 := (300 / 2 : Nat).toUInt8",
            "c := c ^^^ 0xffffffff",
            "c := (1 <<< x.toNat).toUInt32",
            "for _ in [0:c.toNat] do",
            "x := (w[(c &&& 3).toNat]!.toNat + (300 : UInt8).toNat).toUInt8",
            "return (minus 256 3).toUInt8",
        ] {
            assert!(lean.contains(line), "{line}: {lean}");
        }
    }

    /// spec 003 FR8: strings of C++, as RFC 7932 uses them.
    #[test]
    fn strings_are_bytes() {
        let text = "string f(const string& u) { if (u.empty()) { return string(1, 6); } string c; c.append(1, u.size() >> 5);
            c.append(&u[2], 3); return c; }";
        assert_eq!(
            lean(text, &[]).unwrap(),
            "\n/-- f -/\ndef f (u : ByteArray) : ByteArray := Id.run do\n  if u.size = 0 then\n    \
             return (⟨Array.replicate 1 6⟩ : ByteArray)\n  let mut c : ByteArray := .empty\n  \
             c := c.push (u.size >>> 5).toUInt8\n  c := c ++ cut u 2 3\n  return c\n"
        );
    }

    /// spec 003 FR8: a function can end in any of its branches, and one that has a way without a value is refused.
    #[test]
    fn every_way_has_a_value() {
        let text = "int f(int n) { const int m = 3; if (n < 2) { return 1; } else if (n < m) { return 2; } else { return 3; } }";
        assert_eq!(
            lean(text, &[]).unwrap(),
            "\n/-- f -/\ndef f (n : Nat) : Nat := Id.run do\n  let m : Nat := 3\n  if n < 2 then\n    return 1\n  else\n    \
             if n < m then\n      return 2\n    else\n      return 3\n"
        );
        assert!(lean("int f(int n) { if (n < 2) { return 1; } }", &[]).is_err());
        let counts = "int f(int n) { int k; for (k = 0; k < 8; k++) { n = n * 2; } return n; }";
        assert!(lean(counts, &[]).unwrap().contains("for _ in [0:8] do"));
    }

    /// spec 003 FR8: a number says its type where Lean would take it for another one.
    #[test]
    fn numbers_on_the_left_have_a_type() {
        let text = "uint32_t f(uint32_t c, int n) { c = 0xedb88320L ^ (c >> 1); n = 2 + n; return 1 + c; }";
        let lean = lean(text, &[]).unwrap();
        for line in ["c := (0xedb88320 : UInt32) ^^^ (c >>> 1)", "n := 2 + n", "return (1 : UInt32) + c"] {
            assert!(lean.contains(line), "{lean}");
        }
    }

    /// spec 003 FR8: equations are a function whose value is the last of them.
    #[test]
    fn equations_are_a_function() {
        let read = equations("h = (d - N) >> P\n x = ((2 + (h & 1)) << b) - 4", &[]).unwrap();
        assert_eq!(
            function_of("f", "x", &["d", "N", "P", "b"], &read).unwrap(),
            "def f (d N P b : Nat) : Nat :=\n  let h := (minus d N) >>> P\n  minus ((2 + (h &&& 1)) <<< b) 4\n"
        );
        assert!(
            function_of("f", "x", &["d"], &read).is_err()
                && function_of("f", "h", &["d", "N", "P", "b"], &read).is_err()
        );
        let read = equations("x = 16 + (48 << N)", &[]).unwrap();
        assert_eq!(
            function_of("f", "x", &["N"], &read).unwrap(),
            "def f (N : Nat) : Nat :=\n  16 + (48 <<< N)\n"
        );
        let read = equations("ID = (T[p] << 3) | T[q]", &[]).unwrap();
        assert_eq!(
            function_of_bytes(("f", "ID"), &["p", "q"], &["T"], &read).unwrap(),
            "def f (p q : UInt8) : Nat :=\n  (T[p.toNat]!.toNat <<< 3) ||| T[q.toNat]!.toNat\n"
        );
        let read = equations("ID = p >> 2", &[]).unwrap();
        assert_eq!(
            function_of_bytes(("f", "ID"), &["p", "q"], &[], &read).unwrap(),
            "def f (p _q : UInt8) : Nat :=\n  p.toNat >>> 2\n"
        );
    }
}
