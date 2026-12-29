//! Reads the terms of Lean that the generated text has into those of `terms`. What it does not know becomes a word that nothing in the
//! source is, so that `complete` stops at it.

use std::collections::BTreeMap;

use super::terms::{
    Term, apply, arguments_of, call, character, fitted, joined, mapped, operation, parts_of, record,
    sequence, sign_before, sign_of, unknown, word, wrapped,
};

/// What the names stand for.
pub type Names = BTreeMap<String, Term>;

/// The types that Lean computes with, from the smaller ones on.
pub const NUMBERS: &[&str] = &["Nat", "Int", "Rat"];

/// The operators with how strongly each binds, and whether it takes what is on its right first.
pub const OPERATORS: &[(&str, u32, bool)] = &[
    ("↔", 20, false),
    ("→", 25, true),
    ("∨", 30, true),
    ("∧", 35, true),
    ("=", 50, false),
    ("≠", 50, false),
    ("<", 50, false),
    (">", 50, false),
    ("≤", 50, false),
    ("≥", 50, false),
    ("∈", 50, false),
    ("∣", 50, false),
    ("×", 35, true),
    ("++", 65, false),
    ("+", 65, false),
    ("-", 65, false),
    ("*", 70, false),
    ("/", 70, false),
    ("%", 70, false),
    ("^", 75, true),
];

/// Functions that take arguments after a dot.
const METHODS: &[&str] = &["map", "mapM", "drop", "take", "set", "getD"];

// Text with brackets.

/// How a character changes the depth of brackets.
pub fn change(c: char) -> i32 {
    i32::from("([{⟨«".contains(c)) - i32::from(")]}⟩»".contains(c))
}

/// The characters with their places, without what is inside of strings: these begin and end with a quotation mark.
pub fn code(text: &str) -> impl Iterator<Item = (usize, char)> + '_ {
    let (mut is_inside, mut is_escaped) = (false, false);
    text.char_indices().filter(move |(_, c)| {
        if !is_inside {
            is_inside = *c == '"';
            return true;
        }
        if is_escaped {
            is_escaped = false;
            return false;
        }
        is_escaped = *c == '\\';
        is_inside = *c != '"';
        !is_inside
    })
}

/// The string at the start of the text, with its quotation marks, and what follows.
pub fn string(text: &str) -> Option<(&str, &str)> {
    text.strip_prefix('"')?;
    let end = code(text).nth(1)?.0 + 1;
    Some(text.split_at(end))
}

/// The text with nothing in its strings, whose words are no names.
pub fn without_strings(text: &str) -> String {
    code(text).map(|(_, c)| c).collect()
}

/// What is before and after the first `sign` that is in no brackets.
pub fn split<'t>(text: &'t str, sign: &str) -> Option<(&'t str, &'t str)> {
    let mut depth = 0;
    let at = code(text).find_map(|(i, c)| {
        depth += change(c);
        (depth == 0 && text[i..].starts_with(sign)).then_some(i)
    })?;
    Some((&text[..at], &text[at + sign.len()..]))
}

/// The text up to the bracket that closes the one at its start, and what follows.
pub fn closed(text: &str) -> (&str, &str) {
    let mut depth = 0;
    let end = code(text).find_map(|(i, c)| {
        depth += change(c);
        (depth == 0).then_some(i + c.len_utf8())
    });
    text.split_at(end.unwrap_or(text.len()))
}

/// The text without brackets around all of it.
pub fn open(text: &str) -> &str {
    if text.starts_with('(') && closed(text).1.is_empty() { &text[1..text.len() - 1] } else { text }
}

/// The term at the start of the text, a name or something in brackets with its fields, and what follows it.
pub fn argument(text: &str) -> (&str, &str) {
    let mut depth = 0;
    let text = text.trim_start();
    let end = code(text).find_map(|(i, c)| {
        depth += change(c);
        (depth < 0 || depth == 0 && (c.is_whitespace() || c == ',')).then_some(i)
    });
    text.split_at(end.unwrap_or(text.len()))
}

/// Whether a name can have the character in it.
pub fn in_name(c: char) -> bool {
    c.is_alphanumeric() || "_'?!.".contains(c)
}

fn is_upper(x: &str) -> bool {
    x.starts_with(|c: char| c.is_ascii_uppercase())
}

/// A function from a type to a larger one, as `toInstr`.
fn is_coercion(x: &str) -> bool {
    x.strip_prefix("to").is_some_and(is_upper)
}

// Terms.

/// A term, and which of `NUMBERS` it is if the text says so; `NO_OPERAND` for what no operation takes without brackets.
#[derive(Clone, Default)]
struct Read {
    term: Term,
    number: Option<usize>,
}

const NO_OPERAND: usize = 9;

impl From<Term> for Read {
    fn from(term: Term) -> Read {
        Read { term, number: None }
    }
}

/// What stands at the start of an application.
enum Head<'t> {
    Value(Read),
    Name(&'t str),
    /// A function of what is before its dot.
    Method(Read, &'t str),
}

/// Reads one text. `numbers` says which of `NUMBERS` the names are.
pub struct Parser<'t> {
    rest: &'t str,
    names: Names,
    numbers: BTreeMap<String, usize>,
    /// What has to hold so that nothing is cut off: Lean's `a - b` of natural numbers is 0 where b is larger, and `a / b` is the
    /// quotient without its rest.
    pub needs: Vec<Term>,
}

impl<'t> Parser<'t> {
    pub fn new(names: Names, numbers: BTreeMap<String, usize>) -> Parser<'t> {
        Parser { rest: "", names, numbers, needs: vec![] }
    }

    /// The whole text as a term.
    pub fn term(&mut self, text: &'t str) -> Term {
        self.rest = text;
        let out = self.expression(0).term;
        if self.rest.trim().is_empty() { out } else { unknown(text) }
    }

    fn skip(&mut self, sign: &str) -> bool {
        let rest = self.rest.trim_start();
        let is_there = rest.starts_with(sign);
        if is_there {
            self.rest = &rest[sign.len()..];
        }
        is_there
    }

    fn operator(&self) -> Option<(&'static str, u32, bool)> {
        let rest = self.rest.trim_start();
        // `=>` is no operator.
        let is = |sign: &str| rest.strip_prefix(sign).is_some_and(|r| r.starts_with(char::is_whitespace));
        OPERATORS.iter().find(|(sign, ..)| is(sign)).copied()
    }

    /// A term whose operators bind at least this strongly.
    fn expression(&mut self, level: u32) -> Read {
        let mut out = if self.skip("¬") {
            sign_before("¬", self.expression(40).term).into()
        } else if self.skip("-") {
            let of = self.expression(75);
            Read { term: sign_before("-", of.term), number: of.number.max(Some(1)) }
        } else {
            self.application()
        };
        while let Some((sign, strength, is_right)) =
            self.operator().filter(|(_, strength, _)| *strength >= level)
        {
            self.skip(sign);
            let right = self.expression(if is_right { strength } else { strength + 1 });
            // Lean computes in the larger type of the two, and in natural numbers if none says anything.
            let number = if strength >= 65 { out.number.max(right.number) } else { None };
            match (sign, number.unwrap_or(0)) {
                ("-", 0) => self.needs.push(operation(right.term.clone(), "≤", out.term.clone())),
                ("/", 0 | 1) => self.needs.push(operation(right.term.clone(), "∣", out.term.clone())),
                _ => {}
            }
            let is_operand = |of: &Read| of.number != Some(NO_OPERAND) || matches!(sign, "=" | "≠" | "∈");
            let term = match sign {
                _ if !is_operand(&out) || !is_operand(&right) => unknown("an operand"),
                "++" => joined(out.term, right.term),
                _ => operation(out.term, sign, right.term),
            };
            out = Read { term, number };
        }
        out
    }

    fn has_argument(&self) -> bool {
        let rest = self.rest.trim_start();
        let ends = |c: char| ")]},;:".contains(c);
        !rest.is_empty() && !rest.starts_with(ends) && !rest.starts_with("=>") && self.operator().is_none()
    }

    /// A function with its arguments, or a value.
    fn application(&mut self) -> Read {
        match self.primary() {
            Head::Value(value) if !self.has_argument() => value,
            Head::Value(_) => self.all_unknown("a value with arguments"),
            Head::Name(name) => {
                let args = self.arguments();
                named(name, args)
            }
            Head::Method(of, "map" | "mapM") => mapped(of.term.clone(), self.function(&of.term)).into(),
            Head::Method(of, name) => {
                let args: Vec<Term> = self.arguments().into_iter().map(|a| a.term).collect();
                match (name, args.as_slice()) {
                    ("drop" | "take", [n]) => apply(name, &[&of.term, n]).into(),
                    ("set", [i, value]) => apply(name, &[&of.term, i, value]).into(),
                    ("getD", [none]) if *none == sequence(vec![]) => apply(name, &[&of.term]).into(),
                    _ => unknown(name).into(),
                }
            }
        }
    }

    fn arguments(&mut self) -> Vec<Read> {
        let mut out = Vec::new();
        while self.has_argument() {
            out.push(match self.primary() {
                Head::Value(value) => value,
                Head::Name(name) => named(name, vec![]),
                // `f xs.map g` gives `f` two arguments.
                Head::Method(_, name) => unknown(name).into(),
            });
        }
        out
    }

    /// Goes to the end, since something is not known.
    fn all_unknown(&mut self, what: &str) -> Read {
        self.rest = "";
        unknown(what).into()
    }

    /// What `xs.map f` has for each element: `f` is a name, or `fun x => …`, or `fun (x, y) => …` for several sequences as one.
    fn function(&mut self, sequence: &Term) -> Term {
        let parts = parts_of(sequence);
        let Some(function) = self.rest.trim_start().strip_prefix("fun ") else {
            return match self.primary() {
                Head::Name(f) => named(f, parts.into_iter().map(Read::from).collect()).term,
                _ => unknown("a function"),
            };
        };
        let Some((pattern, body)) = function.split_once(" => ") else { return self.all_unknown("fun").term };
        let new: Vec<&str> = open(pattern).split(", ").collect();
        // No name is bound twice.
        if new.len() != parts.len() || new.iter().any(|x| self.names.contains_key(*x)) {
            return self.all_unknown(pattern).term;
        }
        let names = self.names.clone();
        self.names.extend(new.into_iter().map(str::to_string).zip(parts));
        self.rest = body;
        // `do let x ← term; …; some result`
        let is_partial = self.skip("do ");
        if is_partial {
            while self.skip("let ") {
                let Some((x, rest)) = self.rest.split_once(" ← ") else {
                    return self.all_unknown("let").term;
                };
                self.rest = rest;
                let term = self.expression(0).term;
                self.names.insert(x.trim().to_string(), value(&term));
                self.skip(";");
            }
        }
        let mut out = self.expression(0).term;
        // The result of a block, and of a function that is partial for each element.
        if let Some(mut some) = arguments_of(&out, "some")
            && is_partial
        {
            out = some.remove(0);
        }
        self.names = names;
        out
    }

    /// A name, a number or something in brackets, with what is read of it.
    fn primary(&mut self) -> Head<'t> {
        self.rest = self.rest.trim_start();
        let mut out = match self.rest.chars().next() {
            Some('(' | '[' | '{') => Some(self.group()),
            Some('"') => {
                let Some((text, after)) = string(self.rest) else {
                    return Head::Value(self.all_unknown("a string"));
                };
                self.rest = after;
                Some(word(text).into())
            }
            _ => None,
        };
        loop {
            if let Some(of) = &out
                && self.rest.starts_with('[')
            {
                // A place in a sequence, `xs[i]?`.
                let of = of.term.clone();
                let (group, after) = closed(self.rest);
                let i = self.inside(&group[1..group.len() - 1], |p| p.expression(0));
                let Some(after) = after.strip_prefix('?') else {
                    return Head::Value(self.all_unknown("a place"));
                };
                self.rest = after;
                out = Some(apply("at", &[&of, &i.term]).into());
                continue;
            }
            let end = self.rest.find(|c| !in_name(c)).unwrap_or(self.rest.len());
            if end == 0 || out.is_some() && !self.rest.starts_with('.') {
                return Head::Value(out.unwrap_or_else(|| self.all_unknown("a sign")));
            }
            let (all, after) = self.rest.split_at(end);
            self.rest = after;
            let (mut value, fields) = match out {
                Some(value) => (value, &all[1..]),
                None => {
                    let number = match all.strip_prefix("0x") {
                        Some(hex) => u128::from_str_radix(hex, 16).ok(),
                        None => all.parse().ok(),
                    };
                    if let Some(n) = number {
                        return Head::Value(word(&n.to_string()).into());
                    }
                    let (head, fields) = all.split_once('.').unwrap_or((all, ""));
                    let Some(term) = self.names.get(head) else { return Head::Name(all) };
                    (Read { term: term.clone(), number: self.numbers.get(head).copied() }, fields)
                }
            };
            let mut fields = fields.split('.').filter(|x| !x.is_empty()).peekable();
            while let Some(x) = fields.next() {
                if METHODS.contains(&x) && fields.peek().is_none() {
                    return Head::Method(value, x);
                }
                value = field(value, x);
            }
            out = Some(value);
        }
    }

    /// What is read of a part of the text by itself.
    fn inside(&mut self, text: &'t str, read: impl FnOnce(&mut Parser<'t>) -> Read) -> Read {
        let rest = std::mem::replace(&mut self.rest, text);
        let out = read(self);
        let is_all = self.rest.trim().is_empty();
        self.rest = rest;
        if is_all { out } else { unknown(text).into() }
    }

    /// What is in the brackets at the start.
    fn group(&mut self) -> Read {
        let (group, after) = closed(self.rest);
        let (kind, text) = (&group[..1], &group[1..group.len() - 1]);
        let out = self.inside(text, |p| match kind {
            "{" => p.record(),
            _ => p.items(kind == "["),
        });
        self.rest = after;
        out
    }

    fn items(&mut self, is_sequence: bool) -> Read {
        let mut items = Vec::new();
        while !self.rest.trim().is_empty() {
            let item = self.expression(0);
            // `(x : T)` says which type a number has.
            if self.skip(":") && items.is_empty() && !is_sequence {
                let typ = std::mem::take(&mut self.rest).trim();
                let number = NUMBERS.iter().position(|t| *t == typ);
                return if number.is_some() { Read { number, ..item } } else { unknown(typ).into() };
            }
            items.push(item);
            if !self.skip(",") {
                break;
            }
        }
        match items.as_slice() {
            [one] if !is_sequence => one.clone(),
            _ => {
                let items = items.into_iter().map(|i| i.term).collect();
                if is_sequence { sequence(items) } else { call(vec![], items) }.into()
            }
        }
    }

    /// `{ whole with A := a, … }` or `{ A := a, … : T }`
    fn record(&mut self) -> Read {
        let whole = split(self.rest, " with ").map(|(whole, fields)| {
            let whole = self.inside(whole, |p| p.expression(0)).term;
            self.rest = fields;
            whole
        });
        let mut fields = Vec::new();
        while let Some((name, value)) = self.rest.split_once(" := ") {
            self.rest = value;
            fields.push((name.trim().to_string(), self.expression(0).term));
            if !self.skip(",") {
                break;
            }
        }
        match whole {
            Some(whole) => record(whole, "with", fields).into(),
            None if self.skip(":") => record(self.expression(0).term, "of", fields).into(),
            None => self.all_unknown("a record"),
        }
    }
}

/// What a term that gives a number of a smaller type is, where it is defined.
pub fn value(term: &Term) -> Term {
    match arguments_of(term, "fitted").as_deref() {
        Some([number, typ]) if NUMBERS.iter().any(|t| *typ == word(t)) => number.clone(),
        _ => term.clone(),
    }
}

/// What a field of the value is.
fn field(of: Read, x: &str) -> Read {
    let arithmetic = ["+", "-", "*", "/", "%", "^"];
    let is_number = of.number.is_some() || sign_of(&of.term, &arithmetic).is_some();
    match x {
        "length" => Read { term: apply(".length", &[&of.term]), number: Some(0) },
        "isSome" => apply(".isSome", &[&of.term]).into(),
        "flatten" | "zipIdx" | "toList" => apply(x, &[&of.term]).into(),
        // Of a number below 0 it would be 0.
        "toNat" | "toInt" if is_number => unknown(x).into(),
        "toNat" => Read { term: apply(x, &[&of.term]), number: Some(0) },
        "toInt" => Read { term: apply(x, &[&of.term]), number: Some(1) },
        _ if x.contains('?') => unknown(x).into(),
        _ if is_coercion(x) => of.term.into(),
        _ => apply(&format!(".{x}"), &[&of.term]).into(),
    }
}

/// The function or the case with this name and these arguments. What only makes a value of another type is left out.
fn named(name: &str, args: Vec<Read>) -> Read {
    let is_number = args.last().is_some_and(|a| a.number.is_some());
    let args: Vec<Term> = args.into_iter().map(|a| a.term).collect();
    let last = name.rsplit('.').next().unwrap_or_default();
    let head = name.split('.').next().unwrap_or_default();
    match (name, args.as_slice()) {
        // The parameters of the semantics are no part of what the source says.
        ("P" | "H", []) => vec![].into(),
        ("none" | "true" | "false", []) => word(name).into(),
        ("some", [of]) => Read { term: apply("some", &[of]), number: Some(NO_OPERAND) },
        ("decide", [of]) => Read { term: of.clone(), number: Some(NO_OPERAND) },
        // Equal types, by an equation that Lean checks.
        ("cast", [_, of]) if !is_number => of.clone().into(),
        ("uN.mk?" | "sN.mk?", [width, of]) => fitted(of, &apply(head, &[width])).into(),
        ("BitVec.ofNat", [width, of]) => wrapped(of, &apply("uN", &[width])).into(),
        ("UInt8.ofNat", [of]) => wrapped(of, &word("Byte")).into(),
        // A letter that is written as its number, which Lean would make another one if it is none.
        ("Char.ofNat", [n]) if character(n).is_some() => character(n).unwrap_or_default().into(),
        ("Byte.mk?" | "Bit.mk?" | "Char.mk?", [of]) => fitted(of, &word(head)).into(),
        ("Int.toNat?" | "Rat.toNat?", [of]) => fitted(of, &word("Nat")).into(),
        ("Rat.toInt?", [of]) => fitted(of, &word("Int")).into(),
        ("List.append", [a, b]) => joined(a.clone(), b.clone()).into(),
        ("List.zip" | "zip?", [a, b]) => apply("zip", &[a, b]).into(),
        ("List.replicate", [n, of]) => apply("replicate", &[n, of]).into(),
        // A token that a grammar of characters derives.
        ("Lexeme", [grammar, rest @ ..]) => {
            call(word("Lexeme"), [vec![grammar.clone()], rest.to_vec()].concat()).into()
        }
        ("List.range", [n]) => apply("range", &[n]).into(),
        _ if ["Spec", "P", "H"].contains(&head) && head != name || last.ends_with("_ok") => {
            call(word(name), args).into()
        }
        // Types.
        ("uN" | "sN" | "iN" | "fN" | "vN", _) => call(word(name), args).into(),
        _ if !is_upper(head) && head != "fN"
            || name.contains('?')
            || NUMBERS.contains(&head) && head != name =>
        {
            unknown(name).into()
        }
        _ if head == name => call(word(name), args).into(),
        // Cases.
        _ if last == "mk" || is_upper(last) => call(word(name), args).into(),
        (_, [of]) if is_coercion(last) => of.clone().into(),
        _ => unknown(name).into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR2: what is in a string is no bracket, no sign and no name.
    #[test]
    fn strings_are_no_brackets() {
        let text = r#"["(", "a b", "\""] ++ x = y ++ [")"]"#;
        assert_eq!(split(text, " = "), Some((r#"["(", "a b", "\""] ++ x"#, r#"y ++ [")"]"#)));
        assert_eq!(argument(text).0, r#"["(", "a b", "\""]"#);
        assert_eq!(string(r#""a \" b" ++ x"#), Some((r#""a \" b""#, " ++ x")));
        let mut parser = Parser::new([("x".to_string(), word("x"))].into(), BTreeMap::new());
        let shown = |term: Term| term.join(" ");
        assert_eq!(shown(parser.term(r#"["("] ++ x ++ ["y", ")"]"#)), r#"[ "(" ] x [ "y" , ")" ]"#);
        assert_eq!(shown(parser.term(r#""x".toList"#)), r#"toList ( "x" )"#);
    }
}
