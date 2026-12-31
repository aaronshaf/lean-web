//! Constructors with one change each, to measure what `complete` notices.

use std::collections::BTreeSet;

use super::constructors::{binders, is_proof, premises};
use super::parse::{OPERATORS, argument, closed, in_name, open, split, string, without_strings};

/// What a change is of.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Of {
    /// A premise or a proof, which is not there.
    Condition,
    /// A variable, a sign, a number, a text, a case, a field or a function, which is another one.
    Word,
    /// An element of a sequence that is written out, or one of two sequences that are joined, which is not there.
    Element,
    /// The brackets around an operation, which are not there, where this gives another term.
    Brackets,
    /// Two arguments that follow each other, which have changed places.
    Order,
    /// The type of a variable, which is another one.
    Binder,
    /// A variable that is another one everywhere, and is not bound any more.
    Merged,
    /// The same of what only Lean's types ask for: the type that a number is computed in, the equation of a `cast`, the place of a proof
    /// or of a parameter of the semantics, and the type of what the source has no name for. Lean refuses these, or they say the same.
    Type,
}

impl Of {
    pub fn name(self) -> &'static str {
        match self {
            Of::Condition => "conditions left out",
            Of::Word => "words that are another one",
            Of::Element => "parts of sequences left out",
            Of::Brackets => "brackets left out",
            Of::Order => "arguments in the other order",
            Of::Binder => "variables of another type",
            Of::Merged => "variables that are one with another",
            Of::Type => "of these where only Lean's types see them",
        }
    }
}

pub struct Change {
    pub what: String,
    pub of: Of,
    pub text: String,
}

pub struct Changes {
    pub all: Vec<Change>,
    /// How many words none of them is about.
    pub untouched: usize,
}

/// A sign or a function, and what it becomes.
const OTHERS: &[(&str, &str)] = &[
    ("=", "≠"),
    ("≠", "="),
    ("<", "≤"),
    ("≤", "<"),
    (">", "≥"),
    ("≥", ">"),
    ("∈", "="),
    ("∣", "≤"),
    ("∧", "∨"),
    ("∨", "∧"),
    ("↔", "→"),
    ("+", "-"),
    ("-", "+"),
    ("*", "+"),
    ("/", "*"),
    ("%", "/"),
    ("^", "*"),
    ("∃", "∀"),
    ("∀", "∃"),
    ("¬", "-"),
    ("none", "true"),
    ("true", "false"),
    ("false", "true"),
    ("some", "decide"),
    ("Nat", "Int"),
    ("Int", "Rat"),
    ("Rat", "Int"),
    ("uN.mk?", "sN.mk?"),
    ("sN.mk?", "uN.mk?"),
    ("Byte.mk?", "Bit.mk?"),
    ("Int.toNat?", "Rat.toNat?"),
    ("Rat.toNat?", "Int.toNat?"),
    ("BitVec.ofNat", "uN.mk?"),
    ("List.replicate", "List.range"),
    ("List.range", "List.replicate"),
    ("List.append", "List.zip"),
    ("List.zip", "List.append"),
    ("←", "="),
    ("++", "+"),
    ("×", "→"),
    ("=>", "="),
    (":=", "="),
    ("fun", "some"),
    ("do", "some"),
    ("let", "some"),
    ("with", "of"),
];

/// A part of a name after a dot, and what it becomes.
const OTHER_PARTS: &[(&str, &str)] = &[
    ("drop", "take"),
    ("take", "drop"),
    ("toNat", "toInt"),
    ("toInt", "toNat"),
    ("length", "toNat"),
    ("flatten", "length"),
    ("isSome", "toList"),
    ("zipIdx", "toList"),
    ("set", "take"),
];

/// What only makes a value of another type, or says of which type one is.
const FOR_TYPES: &[&str] = &["Nat", "Int", "Rat", "Int.toNat?", "Rat.toNat?", "some", "P", "H"];

/// Every change of one place. `is_same` says whether two names stand for the same, and `variables` are those of the source.
pub fn changes(
    constructor: &str,
    is_same: &dyn Fn(&str, &str) -> bool,
    variables: &BTreeSet<String>,
) -> Changes {
    let mut out = Vec::new();
    let mut untouched = 0;
    for p in premises(constructor) {
        let text = constructor.replacen(&format!("      {p} →\n"), "", 1);
        out.push(Change { what: format!("without `{p}`"), of: Of::Condition, text });
    }
    let all = binders(constructor);
    for (h, typ) in all.iter().filter(|(_, typ)| is_proof(typ)) {
        let text = constructor.replacen(&format!("({h} : {typ})"), "", 1);
        out.push(Change { what: format!("without a proof of `{typ}`"), of: Of::Condition, text });
    }
    let start = constructor.find(" :\n").map_or(constructor.len(), |i| i + " :\n".len());
    for (x, typ) in all.iter().filter(|(_, typ)| !is_proof(typ)) {
        let Some((_, other)) = all.iter().find(|(_, t)| t != typ && !is_proof(t)) else { continue };
        // Variables of one type are written together.
        let Some((before, after)) = constructor.split_once(&format!(" : {typ}}}")) else { continue };
        let Some((head, names)) = before.rsplit_once('{') else { continue };
        let left: Vec<&str> = names.split_whitespace().filter(|y| y != x).collect();
        let left = if left.is_empty() { String::new() } else { format!("{{{} : {typ}}} ", left.join(" ")) };
        if names.split_whitespace().any(|y| y == *x) {
            let text = format!("{head}{left}{{{x} : {other}}}{after}");
            // What the source has no name for has the type of the term that gives it.
            let of = if variables.contains(*x) { Of::Binder } else { Of::Type };
            out.push(Change { what: format!("`{x}` of the type `{other}` and not `{typ}`"), of, text });
        }
    }
    for (x, typ) in all.iter().filter(|(x, _)| variables.contains(*x)) {
        let Some((y, _)) = all.iter().find(|(y, t)| y != x && t == typ && !is_same(x, y)) else { continue };
        let text = without_binder(constructor, x);
        out.push(Change {
            what: format!("`{y}` for `{x}` everywhere"),
            of: Of::Merged,
            text: with_name(&text, x, y),
        });
    }
    let mut at = start;
    // Where the equation of a `cast` ends.
    let mut equation = start;
    // What the last argument was, and where it began.
    let mut last: Option<(usize, usize)> = None;
    while let Some(c) = constructor[at..].chars().next() {
        let (before, rest) = constructor.split_at(at);
        let sign = ["++", "=>", ":="].iter().find(|sign| rest.starts_with(**sign)).map(|sign| sign.len());
        let name = in_name(c).then(|| rest.find(|c| !in_name(c)).unwrap_or(rest.len()));
        let text = string(rest).map(|(text, _)| text.len());
        let end = text.or(name).or(sign).unwrap_or(c.len_utf8());
        let word = &rest[..end];
        if word == "cast" {
            equation = constructor.len() - argument(&rest[end..]).1.len();
        }
        let line = before.rfind('\n').map_or(0, |i| i + 1);
        let line = constructor[line..].lines().next().unwrap_or_default().trim();
        let mut push = |of: Of, what: String, new: String| {
            out.push(Change { what: format!("{what} in `{line}`"), of, text: new });
        };
        if c == '('
            && let Some(inside) = operation(before, rest)
        {
            let after = &rest[inside.len() + 2..];
            push(Of::Brackets, format!("no brackets around `{inside}`"), format!("{before}{inside}{after}"));
        }
        if c == '[' && !before.ends_with(in_name) {
            let (group, after) = closed(rest);
            let items = items(&group[1..group.len() - 1]);
            for i in 0..items.len() {
                let left: Vec<&str> =
                    items.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, x)| *x).collect();
                push(
                    Of::Element,
                    format!("without `{}` in `{group}`", items[i]),
                    format!("{before}[{}]{after}", left.join(", ")),
                );
            }
        }
        if let Some(second) = rest.strip_prefix("++ ")
            && let first = before.trim_end()
            && let (term, after) = argument(second)
            && !term.is_empty()
        {
            push(Of::Element, format!("without `++ {term}`"), format!("{first}{after}"));
        }
        // Two arguments of one function, of which the second begins here.
        if before.ends_with(' ') && (in_name(c) || "([{\"".contains(c)) {
            let whole = if in_name(c) || c == '"' { end } else { closed(rest).0.len() };
            let whole = whole + rest[whole..].find(|c| !in_name(c)).unwrap_or(rest.len() - whole);
            let is_argument = |text: &str| !matches!(text, "fun" | "do" | "let" | "with");
            if let Some((i, j)) = last.filter(|(_, j)| j + 1 == at)
                && is_argument(&constructor[i..j])
                && constructor[..i].ends_with(' ')
                && constructor[..i].trim_end().ends_with(in_name)
                && constructor[i..j] != rest[..whole]
            {
                let (a, b) = (&constructor[i..j], &rest[..whole]);
                // Proofs, the parameters of the semantics and equations have types of their own.
                let is_typed =
                    |x: &str| matches!(x, "P" | "H") || all.iter().any(|(y, typ)| *y == x && is_proof(typ));
                let is_type =
                    is_typed(a) || is_typed(b) || at < equation || constructor[..i].ends_with("cast ");
                push(
                    if is_type { Of::Type } else { Of::Order },
                    format!("`{b} {a}` for `{a} {b}`"),
                    format!("{}{b} {a}{}", &constructor[..i], &rest[whole..]),
                );
            }
            last = Some((at, at + whole));
        }
        if let Some(new) = changed(word, &all, is_same).filter(|_| !is_free(before, word, &rest[end..])) {
            let of = if at < equation || FOR_TYPES.contains(&word) { Of::Type } else { Of::Word };
            push(of, format!("`{new}` for `{word}`"), format!("{before}{new}{}", &rest[end..]));
        } else if !c.is_whitespace() && !"()[]{},;:→?".contains(c) && !is_free(before, word, &rest[end..]) {
            untouched += 1;
        }
        at += end;
    }
    Changes { all: out, untouched }
}

/// Whether a name is bound here and nothing uses it. With another name this is the same premise.
fn is_free(before: &str, word: &str, after: &str) -> bool {
    let is_bound = ["∃ ", "∀ ", "fun ", "let "].iter().any(|sign| before.ends_with(sign));
    let line = without_strings(after.lines().next().unwrap_or_default());
    is_bound && !line.split(|c| !in_name(c)).any(|w| w.split('.').next() == Some(word))
}

/// What is between the commas that are in no brackets.
fn items(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some((first, after)) = split(rest, ", ") {
        out.push(first);
        rest = after;
    }
    out.extend((!rest.is_empty()).then_some(rest));
    out
}

/// The constructor without the binder of a variable.
fn without_binder(constructor: &str, x: &str) -> String {
    let (head, body) = constructor.split_once(" :\n").unwrap_or((constructor, ""));
    let mut out = String::new();
    let mut rest = head;
    while let Some(at) = rest.find('{') {
        let (group, after) = closed(&rest[at..]);
        out.push_str(&rest[..at]);
        let inside = &group[1..group.len() - 1];
        if let Some((names, typ)) = inside.split_once(" : ") {
            let left: Vec<&str> = names.split_whitespace().filter(|y| *y != x).collect();
            if !left.is_empty() {
                out.push_str(&format!("{{{} : {typ}}}", left.join(" ")));
            }
        }
        rest = after;
    }
    format!("{out}{rest} :\n{body}")
}

/// The text with another name in every place of this one.
fn with_name(text: &str, x: &str, y: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if let Some((text, after)) = string(rest) {
            out.push_str(text);
            rest = after;
            continue;
        }
        let end = if in_name(c) { rest.find(|c| !in_name(c)).unwrap_or(rest.len()) } else { c.len_utf8() };
        let (word, after) = rest.split_at(end);
        let (head, fields) = word.split_at(word.find('.').unwrap_or(word.len()));
        out.push_str(if head == x { y } else { head });
        out.push_str(fields);
        rest = after;
    }
    out
}

/// What is in the brackets at the start of `text`, if it is an operation, or for each element, and another term without them.
fn operation<'t>(before: &str, text: &'t str) -> Option<&'t str> {
    let (group, after) = closed(text);
    let inside = open(group);
    if split(inside, " : ").is_some() {
        return None;
    }
    if inside.starts_with(['∀', '∃']) {
        // It goes on as far as it can, so at the end of another one it is the same term without its brackets: `(∀ x, p x → (∀ y, q x y))`.
        let is_same = before.trim_end().ends_with('→') && after.starts_with(')');
        return (!is_same).then_some(inside);
    }
    // The operation that is done last.
    let is_in = |(sign, ..): &&(&str, u32, bool)| split(inside, &format!(" {sign} ")).is_some();
    let (_, strength, _) = OPERATORS.iter().filter(is_in).min_by_key(|(_, strength, _)| *strength)?;
    let before = before.trim_end();
    let on_the_left = OPERATORS.iter().find(|(sign, ..)| before.ends_with(&format!(" {sign}")));
    let on_the_right = OPERATORS.iter().find(|(sign, ..)| after.starts_with(&format!(" {sign} ")));
    let is_first = before.ends_with(['(', '[', '{', ',', '\n']) || before.ends_with("=>");
    let is_last = after.starts_with([')', ']', '}', ',', '\n']) || after.is_empty();
    let holds_left =
        is_first || on_the_left.is_some_and(|(_, s, is_right)| strength > s || strength == s && *is_right);
    let holds_right =
        is_last || on_the_right.is_some_and(|(_, s, is_right)| strength > s || strength == s && !is_right);
    // `a ++ (b ++ c)` is `a ++ b ++ c`.
    let is_same = |of: Option<&(&str, u32, bool)>| of.is_none_or(|(sign, ..)| *sign == "++");
    let joins =
        split(inside, " ++ ").is_some() && *strength == 65 && is_same(on_the_left) && is_same(on_the_right);
    let is_alone = is_first || on_the_left.is_some();
    let is_free = joins && is_alone && (is_last || on_the_right.is_some());
    (!(holds_left && holds_right) && !is_free).then_some(inside)
}

/// Another word for this one: of the same kind and type, if there is one. `names` has the names with their types.
fn changed(word: &str, names: &[(&str, &str)], is_same: &dyn Fn(&str, &str) -> bool) -> Option<String> {
    if let Some((_, new)) = OTHERS.iter().find(|(old, _)| *old == word) {
        return Some(new.to_string());
    }
    if let Some(text) = word.strip_prefix('"') {
        return Some(format!("\"x{text}"));
    }
    if let Some(hex) = word.strip_prefix("0x") {
        return u32::from_str_radix(hex, 16).ok().map(|n| format!("0x{:02X}", n ^ 1));
    }
    if let Ok(n) = word.parse::<u128>() {
        return Some((n + 1).to_string());
    }
    let (head, parts) = word.split_at(word.find('.').unwrap_or(word.len()));
    if let Some((x, typ)) = names.iter().find(|(x, _)| *x == head) {
        let mut others = names.iter().filter(|(y, _)| !is_same(x, y) && y != x);
        let same = others.clone().find(|(_, t)| t == typ);
        let other = same.or_else(|| others.next()).map_or("other", |(y, _)| y);
        return Some(format!("{other}{parts}"));
    }
    // A name that is bound for each element, a case, a field or a function, whatever Lean would say of the other one.
    let last = parts.rsplit('.').next().filter(|last| !last.is_empty()).unwrap_or(head);
    let front = word.strip_suffix(last)?;
    if let Some((_, new)) = OTHER_PARTS.iter().find(|(old, _)| *old == last) {
        return Some(format!("{front}{new}"));
    }
    in_name(last.chars().next()?)
        .then(|| format!("{front}{}", if last.starts_with(char::is_uppercase) { "OTHER" } else { "other" }))
}
