//! What the constructors in the generated text say, read from the text alone: each premise, the conclusion, and the types of the
//! variables. `conditions` has the same of the source.

use std::collections::{BTreeMap, BTreeSet};

use super::parse::{NUMBERS, Names, Parser, argument, closed, in_name, open, split, value, without_strings};
use super::terms::{
    ANY, COUNT, Kind, Premise, REST, Term, VALUE, all_of, apply, count_of, letter_of, operation, parts_of,
    place_in, sign_of, string_of, unknown, value_of, word,
};

/// What a constructor says.
pub struct Said {
    /// The premises, each with its text.
    pub premises: Vec<(Premise, String)>,
    pub conclusion: Term,
    /// What its names stand for, and the types of those that the source has too.
    pub names: Names,
    pub types: Names,
    /// What is wrong with it, whatever the source says.
    pub wrong: Vec<String>,
}

/// The name of a constructor.
pub fn name_of(constructor: &str) -> &str {
    constructor.trim_start_matches([' ', '|']).split([' ', '\n']).next().unwrap_or_default()
}

/// The premises of a constructor: each has a line of its own.
pub fn premises(constructor: &str) -> impl Iterator<Item = &str> {
    constructor.lines().filter_map(|line| line.strip_prefix("      ")?.strip_suffix(" →"))
}

/// What of a constructor is neither its name, a binder, a premise nor the conclusion.
fn left_over(constructor: &str) -> Vec<String> {
    let Some((head, body)) = constructor.split_once(" :\n") else { return vec!["no colon".to_string()] };
    let head = head.trim_start_matches([' ', '|']);
    let mut rest = &head[name_of(constructor).len()..];
    let mut out = Vec::new();
    while !rest.trim().is_empty() {
        rest = rest.trim_start();
        let (group, after) = if rest.starts_with(['{', '(']) { closed(rest) } else { (rest, "") };
        let is_binder = group != rest || after.is_empty() && group.starts_with(['{', '(']);
        if !is_binder || !group.contains(" : ") {
            out.push(format!("`{group}`, which is no binder"));
        }
        rest = after;
    }
    let lines: Vec<&str> = body.trim_end().lines().collect();
    let Some((_, before)) = lines.split_last() else { return out };
    let is_premise = |line: &&&str| line.starts_with("      ") && line.ends_with(" →");
    out.extend(
        before.iter().filter(|l| !is_premise(l)).map(|l| format!("`{}`, which is no premise", l.trim())),
    );
    out
}

/// The names that a constructor binds, with their types.
pub fn binders(constructor: &str) -> Vec<(&str, &str)> {
    let mut rest = constructor.split(" :\n").next().unwrap_or_default();
    let mut out = Vec::new();
    while let Some(at) = rest.find(['{', '(']) {
        let (group, after) = closed(&rest[at..]);
        if let Some((names, typ)) = group[1..group.len() - 1].split_once(" : ") {
            out.extend(names.split_whitespace().map(|x| (x, typ)));
        }
        rest = after;
    }
    out
}

/// What a proposition is over, from its text `(BX : List Byte → El → Prop) : (n : Nat) → List Byte → T n → Prop`: the types of its
/// arguments, after those of the parameters that are propositions. `parameters` are the types that it is for every one of.
pub fn arguments(head: &str, parameters: &[String]) -> Vec<Term> {
    let Some((given, typ)) = split(head, " : ") else { return vec![unknown(head)] };
    let mut names: Names = parameters.iter().map(|x| (x.clone(), word(x))).collect();
    let mut out = Vec::new();
    let mut read = |typ: &str| {
        let mut rest = typ;
        while let Some((first, after)) = split(rest, " → ") {
            let (name, typ) = open(first).split_once(" : ").unwrap_or(("", first));
            out.push(Parser::new(names.clone(), BTreeMap::new()).term(typ));
            if !name.is_empty() {
                names.insert(name.to_string(), word(name));
            }
            rest = after;
        }
        if rest != "Prop" {
            out.push(unknown(rest));
        }
    };
    // The parameters of the semantics, and those that are types, are no values.
    let given = binders(given).into_iter().filter(|(_, typ)| !matches!(*typ, "Host" | "Choices" | "Type"));
    given.for_each(|(_, typ)| read(typ));
    read(typ);
    out
}

/// Whether the type is that of a string of a grammar, or of a sequence of these.
fn is_string(typ: &str) -> bool {
    let of = |typ: &'_ str| -> Option<String> {
        let inner = typ.strip_prefix("List ").or_else(|| typ.strip_prefix("Option "))?;
        Some(open(inner).to_string())
    };
    if ["List Byte", "List Char", "List String"].contains(&typ) {
        return true;
    }
    of(typ).is_some_and(|inner| is_string(&inner))
}

/// Whether the variable says how often a text is there: `(List.replicate k "_".toList).flatten`.
fn is_count(constructor: &str, x: &str) -> bool {
    let start = format!("(List.replicate {x} ");
    constructor.match_indices(&start).any(|(at, _)| closed(&constructor[at..]).1.starts_with(".flatten"))
}

/// What a variable is that no premise says anything of. A number is a count only where something is there so many times.
fn unsaid(constructor: &str, x: &str, typ: &str) -> &'static str {
    match typ {
        "Nat" if constructor.contains(&format!("List.replicate {x} ")) => COUNT,
        _ if is_string(typ) => REST,
        _ if typ.starts_with("Option ") => ANY,
        _ => VALUE,
    }
}

/// Whether the type is that of a proof, which is what it says.
pub fn is_proof(typ: &str) -> bool {
    typ.split(' ').next().is_some_and(|f| f.ends_with("_ok"))
}

/// `term = some v`, with the term and the name.
fn definition(premise: &str) -> Option<(&str, &str)> {
    let (term, v) = split(premise, " = some ")?;
    (!v.contains([' ', '.']) && v != "none").then_some((term, v))
}

/// What a premise says of each element: the names that it binds, what they are elements of, and what holds of them.
struct Each<'t> {
    names: Vec<&'t str>,
    /// `x < n` is about every number below n.
    is_below: bool,
    source: &'t str,
    body: &'t str,
}

fn each(premise: &str) -> Option<Each<'_>> {
    let (head, body) = split(open(premise).strip_prefix("∀ ")?, ", ")?;
    for (sign, is_below) in [(" ∈ ", false), (" < ", true)] {
        if let Some((x, source)) = head.split_once(sign) {
            return Some(Each { names: vec![x], is_below, source, body });
        }
    }
    // `∀ x y, (x, y) ∈ … → …`
    let (pattern, body) = split(body, " → ")?;
    let (pattern, source) = split(pattern, " ∈ ")?;
    let names: Vec<&str> = head.split(' ').collect();
    (open(pattern) == names.join(", ")).then_some(Each { names, is_below: false, source, body })
}

impl<'t> Each<'t> {
    /// The sequence that a name is an element of, in `List.zip xs (List.zip ys zs)`.
    fn list(&self, x: &str) -> Option<&'t str> {
        let mut lists = Vec::new();
        let mut rest = open(self.source);
        while let Some(two) = rest.strip_prefix("List.zip ").or_else(|| rest.strip_prefix("zip? ")) {
            let (first, second) = argument(two);
            lists.push(first);
            rest = open(second.trim_start());
        }
        lists.push(rest);
        lists.get(self.names.iter().position(|y| *y == x)?).copied()
    }
}

struct Reader<'t> {
    /// Of which propositions the last argument is a result.
    is_graph: &'t dyn Fn(&str) -> bool,
    names: Names,
    /// Which of `NUMBERS` the names are.
    numbers: BTreeMap<String, usize>,
    /// The names that the source does not have, and those among them that are strings, or sequences of them.
    new: BTreeSet<&'t str>,
    strings: BTreeSet<&'t str>,
    /// How many uses of grammars were there so far.
    uses: usize,
    /// What Lean needs so that it cuts nothing off.
    needs: BTreeSet<Term>,
}

impl<'t> Reader<'t> {
    fn term(&mut self, text: &str, names: &Names) -> Term {
        let mut p = Parser::new(names.clone(), self.numbers.clone());
        let out = p.term(text);
        self.needs.extend(p.needs);
        out
    }

    /// These names, with those that are bound for each element.
    fn bound(&mut self, e: &Each, names: &Names) -> Names {
        let mut names = names.clone();
        let of = self.term(e.source, &names);
        let parts = if e.is_below { vec![place_in(&of)] } else { parts_of(&of) };
        // No name is bound twice, and each is a part of the element.
        let is_right = parts.len() == e.names.len() && !e.names.iter().any(|x| names.contains_key(*x));
        for (i, x) in e.names.iter().enumerate() {
            names.insert(x.to_string(), if is_right { parts[i].clone() } else { unknown(x) });
        }
        names
    }

    /// Finds what the names stand for that a premise says it of.
    fn learn(&mut self, text: &'t str) {
        // What is said of each element can be said of each element of that one.
        let (mut body, mut names) = (open(text), self.names.clone());
        let mut all: Vec<Each> = Vec::new();
        while let Some(e) = each(body) {
            names = self.bound(&e, &names);
            body = open(e.body);
            all.push(e);
        }
        // The name outside of the premise.
        let outside = |x: &'t str| all.iter().rev().try_fold(x, |x, e| e.list(x));
        let is_unknown = |r: &Reader, x: &str| r.new.contains(x) && !r.names.contains_key(x);
        if let Some((term, v)) = definition(body) {
            if let Some(v) = outside(v).filter(|v| is_unknown(self, v)) {
                let term = value(&self.term(term, &names));
                self.names.insert(v.to_string(), if all.is_empty() { term } else { all_of(&term) });
            }
            return;
        }
        let mut args = Vec::new();
        let (f, mut rest) = argument(body);
        loop {
            let (first, after) = argument(rest);
            // It ends, or something other than an argument comes, as in `∃ x ∈ xs, …`.
            if first.is_empty() {
                break;
            }
            args.push(outside(first).unwrap_or(first));
            rest = after;
        }
        if (self.is_graph)(f) {
            if let Some((call, v)) = body.rsplit_once(' ').filter(|(_, v)| is_unknown(self, v)) {
                let term = self.term(call, &names);
                self.names.insert(v.to_string(), term);
            }
        } else if let Some(i) = args.iter().position(|x| self.strings.contains(x))
            && is_unknown(self, args[i])
        {
            // A string is known by the grammar that derives it, and the value by the string.
            self.uses += 1;
            let grammar = if f == "Lexeme" { argument(open(args[0])).0 } else { f };
            self.names.insert(args[i].to_string(), string_of(grammar, self.uses));
            if let Some(v) = args.get(i + 1).filter(|v| is_unknown(self, v)) {
                self.names.insert(v.to_string(), value_of(self.uses));
            }
        }
    }

    fn premise(&mut self, text: &'t str) -> Premise {
        let (names, new) = (self.names.clone(), self.new.clone());
        self.premise_in(text, &names, &new)
    }

    /// The same where these names are known, of which `new` are those that only the text has.
    fn premise_in(&mut self, text: &'t str, names: &Names, new: &BTreeSet<&'t str>) -> Premise {
        match each(text) {
            Some(e) => {
                let inner = self.bound(&e, names);
                let of_new = |x: &&&str| e.list(x).is_some_and(|list| new.contains(list));
                let all = new.iter().chain(e.names.iter().filter(of_new)).copied().collect();
                let each = self.conditions(e.body, inner, all);
                let of = self.term(e.source, names);
                let term = if e.is_below { apply("range", &[&of]) } else { of };
                Premise { kind: Kind::Each, term, each }
            }
            None => self.simple(open(text), names, new),
        }
    }

    /// A premise that is not for each element. `new` are the names that only the text has.
    fn simple(&mut self, text: &str, names: &Names, new: &BTreeSet<&str>) -> Premise {
        if let Some(term) = text.strip_suffix(".isSome = true") {
            return Premise { kind: Kind::Defined, term: self.term(term, names), each: vec![] };
        }
        // That a term is defined gives it a name. A second term that gives the same is an equation.
        if let Some((term, v)) = definition(text).filter(|(_, v)| new.contains(v)) {
            let term = self.term(term, names);
            if names.get(v).is_none_or(|of| *of == value(&term)) {
                return Premise { kind: Kind::Defined, term, each: vec![] };
            }
        }
        // What a function that is a proposition gives has a name here too.
        let call = text.rsplit_once(' ').filter(|(_, v)| new.contains(v));
        let call = call.filter(|_| (self.is_graph)(argument(text).0)).map(|(call, _)| call);
        let term = self.term(call.unwrap_or(text), names);
        const SIGNS: &[&str] = &["¬", "→", "↔", "∨", "∧", "=", "≠", "<", ">", "≤", "≥", "∈", "∣"];
        let kind = sign_of(&term, SIGNS).map_or(Kind::Holds, Kind::Sign);
        Premise { kind, term, each: vec![] }
    }

    /// The conditions in the body of a premise for each element.
    fn conditions(&mut self, body: &'t str, mut names: Names, mut new: BTreeSet<&'t str>) -> Vec<Premise> {
        let mut out = Vec::new();
        let mut rest = body;
        loop {
            rest = open(rest);
            // `∃ x ∈ term, …`, or `∀ v, term = some v → …`
            let some = rest.strip_prefix("∃ ").and_then(|s| split(s, ", ")).and_then(|(head, body)| {
                let (x, term) = head.split_once(" ∈ ")?;
                Some((Kind::Defined, x, term, body))
            });
            let all = || {
                let (bound, body) = split(rest.strip_prefix("∀ ")?, ", ")?;
                let (first, body) = split(body, " → ")?;
                let (term, x) = definition(first).filter(|(_, x)| *x == bound)?;
                Some((Kind::Where, x, term, body))
            };
            if let Some((kind, x, term, body)) = some.or_else(all) {
                let term = self.term(term, &names);
                names.insert(x.to_string(), value(&term));
                new.insert(x);
                out.push(Premise { kind, term, each: vec![] });
                rest = body;
                continue;
            }
            if each(rest).is_some() {
                out.push(self.premise_in(rest, &names, &new));
                return out;
            }
            let is_loose = [" ∨ ", " → ", " ↔ "].iter().any(|sign| split(rest, sign).is_some());
            if let Some((first, body)) = split(rest, " ∧ ").filter(|_| !is_loose) {
                out.push(self.simple(first, &names, &new));
                rest = body;
                continue;
            }
            if rest != "True" {
                out.push(self.simple(rest, &names, &new));
            }
            return out;
        }
    }
}

/// Reads a constructor. `variables` are those of the source, and `parameters` the ones that are types; `is_graph` says of which
/// propositions the last argument is a result.
pub fn read(
    constructor: &str,
    variables: &BTreeSet<String>,
    parameters: &[String],
    is_graph: &dyn Fn(&str) -> bool,
) -> Said {
    let binders = binders(constructor);
    let number = |typ: &str| NUMBERS.iter().position(|t| *t == typ);
    let mut r = Reader {
        is_graph,
        names: variables.iter().map(|x| (x.clone(), word(x))).collect(),
        numbers: binders.iter().filter_map(|(x, typ)| Some((x.to_string(), number(typ)?))).collect(),
        new: binders.iter().map(|(x, _)| *x).filter(|x| !variables.contains(*x)).collect(),
        strings: BTreeSet::new(),
        uses: 0,
        needs: BTreeSet::new(),
    };
    let defined: BTreeSet<&str> = premises(constructor).filter_map(|p| Some(definition(p)?.1)).collect();
    for (x, typ) in binders.iter().filter(|(x, _)| r.new.contains(x) && !defined.contains(x)) {
        let term = match *typ {
            _ if is_string(typ) => {
                r.strings.insert(x);
                continue;
            }
            _ if is_proof(typ) => vec![],
            _ => continue,
        };
        r.names.insert(x.to_string(), term);
    }
    premises(constructor).for_each(|p| r.learn(p));
    r.needs.clear();
    // What no premise says anything of. Of each kind but one there can be only one, or the two could stand for each other.
    let left = |(x, typ): &&(&str, &str)| r.new.contains(x) && !r.names.contains_key(*x) && !is_proof(typ);
    let left: Vec<(&str, &str)> = binders.iter().filter(left).copied().collect();
    let is_letter = |typ: &str| matches!(typ, "Byte" | "Char");
    for (i, (x, _)) in left.iter().filter(|(_, typ)| is_letter(typ)).enumerate() {
        r.names.insert(x.to_string(), letter_of(i + 1));
    }
    let left: Vec<(&str, &str)> = left.into_iter().filter(|(_, typ)| !is_letter(typ)).collect();
    let (counts, left): (Vec<_>, Vec<_>) =
        left.into_iter().partition(|(x, typ)| *typ == "Nat" && is_count(constructor, x));
    for (i, (x, _)) in counts.iter().enumerate() {
        r.names.insert(x.to_string(), count_of(i + 1));
    }
    for (x, typ) in &left {
        let kind = unsaid(constructor, x, typ);
        if kind == ANY || left.iter().filter(|(y, t)| unsaid(constructor, y, t) == kind).count() == 1 {
            r.names.insert(x.to_string(), word(kind));
        }
    }
    let any: Vec<&str> =
        left.iter().filter(|(x, typ)| unsaid(constructor, x, typ) == ANY).map(|(x, _)| *x).collect();
    // What is said twice, under two names, is one condition.
    let mut before = BTreeSet::new();
    let mut out = Vec::new();
    let proofs = binders.iter().map(|(_, typ)| *typ).filter(|typ| is_proof(typ));
    for p in premises(constructor).chain(proofs) {
        let premise = r.premise(p);
        if before.insert(premise.clone()) {
            out.push((premise, p.to_string()));
        }
    }
    // `term = some v` and `x = cast (…) v` say together that the term gives `x`, where Lean has to be told that the two types are the
    // same. That is one condition of the source, if `v` is nowhere else.
    let body = constructor.split_once(" :\n").map_or("", |(_, body)| body);
    let uses = |v: &str| body.split(|c| !in_name(c)).filter(|w| w.split('.').next() == Some(v)).count();
    for p in premises(constructor) {
        let Some((x, of)) = split(p, " = cast ") else { continue };
        let v = argument(of).1.trim();
        if !r.new.contains(v) || uses(v) != 2 {
            continue;
        }
        let gives_it = |(_, text): &(Premise, String)| definition(text).is_some_and(|(_, y)| y == v);
        if let (Some(at), Some(equation)) =
            (out.iter().position(gives_it), out.iter().position(|(_, text)| text == p))
        {
            let x = r.term(x, &r.names.clone());
            let term = operation(out[at].0.term.clone(), "=", apply("some", &[&x]));
            out[at] =
                (Premise { kind: Kind::Sign("="), term, each: vec![] }, format!("{}` and `{p}", out[at].1));
            out.remove(equation);
        }
    }
    let names = r.names.clone();
    let last = constructor.trim_end().lines().last().unwrap_or_default().trim();
    let conclusion = r.term(last, &names);
    // The parameters that are types have names of their own.
    let names: Names = names.into_iter().chain(parameters.iter().map(|x| (x.clone(), word(x)))).collect();
    let typed = binders.iter().filter(|(x, _)| variables.contains(*x));
    let types = typed.map(|(x, typ)| (x.to_string(), r.term(typ, &names))).collect();
    // Lean computes without a remainder only where a premise says so.
    let is_said = |need: &Term| {
        let mut all = out.iter().flat_map(|(p, _)| std::iter::once(p).chain(&p.each));
        all.any(|p| p.term == *need)
    };
    let needs = r.needs.iter().filter(|need| !is_said(need));
    let mut wrong = left_over(constructor);
    let is_twice = |i: &usize| binders[..*i].iter().any(|(x, _)| *x == binders[*i].0);
    wrong.extend((0..binders.len()).filter(is_twice).map(|i| format!("`{}` bound twice", binders[i].0)));
    wrong.extend(needs.map(|n| format!("nothing that says `{}`, which Lean needs", n.join(" "))));
    // A premise like these takes what follows it.
    let takes =
        |p: &&str| p.starts_with(['∀', '∃']) || [" → ", " ↔ "].iter().any(|sign| split(p, sign).is_some());
    wrong.extend(premises(constructor).filter(takes).map(|p| format!("`{p}` without brackets")));
    // Any value is another one wherever the source has one.
    let body = without_strings(constructor.split_once(" :\n").map_or("", |(_, body)| body));
    let of = |w: &str, x: &str| w.split('.').next() == Some(x);
    let times = |x: &str| body.split(|c| !in_name(c)).filter(|w| of(w, x)).count();
    // Nothing would hold for a variable more, if its type has no value.
    let unused = binders.iter().filter(|(x, typ)| r.new.contains(x) && !is_proof(typ) && times(x) == 0);
    wrong.extend(unused.map(|(x, _)| format!("`{x}`, which it does not use")));
    wrong.extend(
        any.iter().filter(|x| times(x) != 1).map(|x| format!("`{x}`, any value, {} times", times(x))),
    );
    Said { premises: out, conclusion, names: r.names, types, wrong }
}
