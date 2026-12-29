//! The kinds of Abstract Closures of which a text says what they take and return, against the closures that its steps make (spec 010 FR13).
//!
//! "A Matcher is an Abstract Closure that takes two arguments—a MatchState and a MatcherContinuation—and returns either a MatchState or
//! ~failure~" (§22.2.2.1). The machine has one kind of value for all closures, so nothing there would see one with another parameter. Here the
//! aliases of an algorithm get the types that headers, closures, Records and calls give them, and wherever a closure of a kind has to be, it is
//! compared: what an operation returns, what it is passed, what a closure is applied to, and what a field of a Record has.

use std::collections::BTreeMap;

use crate::file::{Header, Item};
use crate::term::{Line, Term};

/// What is known of a value.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Type {
    /// One of these types, none of which has another in it. No type at all is what nothing is known of.
    OneOf(Vec<Term>),
    /// A closure that steps make: its parameters, its steps, and what the aliases were where it was made.
    Made(Vec<String>, Vec<Line>, Aliases),
}

type Aliases = BTreeMap<String, Type>;

/// Nothing is known of it.
const UNKNOWN: Type = Type::OneOf(vec![]);

/// The kinds of closures of a text, and what its operations and Records say.
struct Checker<'a> {
    kinds: BTreeMap<&'a str, (&'a [Term], &'a Term)>,
    headers: BTreeMap<&'a str, &'a Header>,
    fields: BTreeMap<(&'a str, &'a str), &'a Term>,
    /// The type that the algorithm being read returns.
    returns: Option<&'a Term>,
    name: &'a str,
    /// How many closures inside of each other are being compared: each is made by the steps of the one before it.
    depth: usize,
    wrong: Vec<String>,
    /// How many closures were compared with a kind.
    compared: usize,
}

/// What is wrong with the closures that steps make, and how many were compared.
pub fn check<'a>(items: impl Iterator<Item = &'a Item> + Clone) -> (Vec<String>, usize) {
    let mut checker = Checker {
        kinds: BTreeMap::new(),
        headers: BTreeMap::new(),
        fields: BTreeMap::new(),
        returns: None,
        name: "",
        depth: 0,
        wrong: vec![],
        compared: 0,
    };
    for item in items.clone() {
        match item {
            Item::Closure(kind) => {
                let [name, params, returns] = kind.parts() else { unreachable!("a kind has three parts") };
                checker.kinds.insert(name.text(), (params.parts(), returns));
            }
            Item::Algorithm(header, _) => {
                checker.headers.insert(&header.name, header);
            }
            Item::Members(members) if members.kind == "fields" => {
                for member in &members.all {
                    let [name, of, _] = member.parts() else { unreachable!("a member has three parts") };
                    checker.fields.insert((&members.of, name.parts()[0].text()), of);
                }
            }
            _ => {}
        }
    }
    if checker.kinds.is_empty() {
        return (vec![], 0);
    }
    // The header of a syntax-directed operation holds for the rules after it.
    let mut operation: Option<&Header> = None;
    for item in items {
        let (header, steps) = match item {
            Item::Algorithm(header, steps) => {
                operation = Some(header);
                (Some(header), steps)
            }
            Item::Rules(name, _) => {
                operation = checker.headers.get(name.as_str()).copied();
                continue;
            }
            Item::Rule(_, steps) => (operation, steps),
            _ => continue,
        };
        let mut aliases = Aliases::new();
        for param in header.iter().flat_map(|header| &header.params) {
            let [_, name, of] = param.parts() else { continue };
            aliases.insert(name.text().to_string(), known(of));
        }
        checker.returns = header.and_then(|header| header.returns.as_ref());
        checker.name = header.map_or("", |header| &header.name);
        checker.steps(steps, &mut aliases);
    }
    (checker.wrong, checker.compared)
}

/// What the values of a type can be.
fn known(of: &Term) -> Type {
    fn all(of: &Term, out: &mut Vec<Term>) {
        match of {
            Term::Node("teither", parts) => parts[0].parts().iter().for_each(|one| all(one, out)),
            Term::Node("tany", _) => {}
            _ => out.push(of.clone()),
        }
    }
    let mut out = Vec::new();
    all(of, &mut out);
    Type::OneOf(out)
}

fn named(name: &str) -> Term {
    Term::node("tname", vec![Term::word(name)])
}

/// The closure that a step makes, whose steps are the ones under it.
fn made(term: &Term, body: &[Line], aliases: &Aliases) -> Option<Type> {
    let Term::Node("closure" | "jobclosure", parts) = term else { return None };
    let params = parts[0].parts().iter().map(|param| param.parts()[1].text().to_string()).collect();
    Some(Type::Made(params, body.to_vec(), aliases.clone()))
}

impl<'a> Checker<'a> {
    fn say(&mut self, what: String) {
        let what = format!("in {}: {what}", self.name);
        if !self.wrong.contains(&what) {
            self.wrong.push(what);
        }
    }

    /// Go through steps, with what is known of the aliases, and compare what is passed and returned.
    fn steps(&mut self, lines: &[Line], aliases: &mut Aliases) {
        for line in lines {
            self.step(&line.step, &line.body, aliases);
        }
    }

    fn step(&mut self, step: &Term, body: &[Line], aliases: &mut Aliases) {
        match step {
            Term::Node("let", parts) => {
                let value = self.value(&parts[1], body, aliases);
                self.calls(&parts[1], aliases);
                aliases.insert(parts[0].text().to_string(), value);
            }
            Term::Node("set", parts) => {
                let value = self.value(&parts[1], body, aliases);
                self.calls(&parts[1], aliases);
                if let Term::Node("var", name) = &parts[0] {
                    let before = aliases.get(name[0].text()).cloned();
                    aliases.insert(name[0].text().to_string(), join(before, value));
                }
            }
            Term::Node("return", parts) => {
                self.calls(&parts[0], aliases);
                let value = self.value(&parts[0], body, aliases);
                if let Some(returns) = self.returns {
                    self.compare(&value, returns, "it returns");
                }
            }
            Term::Node("assert", _) => {
                self.calls(step, aliases);
                // What an assertion says of an alias is so from there on.
                if let Term::Node("isa", parts) = &step.parts()[0]
                    && let Term::Node("var", name) = &parts[0]
                {
                    aliases.insert(name[0].text().to_string(), known(&parts[1]));
                }
            }
            Term::Node("foreach", parts) => {
                self.calls(&parts[1], aliases);
                aliases.insert(parts[0].text().to_string(), UNKNOWN);
                self.steps(body, aliases);
            }
            Term::Node("ifthen" | "elseifthen", parts) => {
                self.calls(&parts[0], aliases);
                self.step(&parts[1], &[], aliases);
            }
            Term::Node("ifthenelse", parts) => {
                self.calls(&parts[0], aliases);
                self.branch(&parts[1], aliases);
                self.branch(&parts[2], aliases);
            }
            Term::Node("elsedo", parts) => self.branch(&parts[0], aliases),
            Term::Node("steps", parts) => {
                parts[0].parts().iter().for_each(|step| self.step(step, &[], aliases));
            }
            _ => {
                self.calls(step, aliases);
                let mut inside = aliases.clone();
                self.steps(body, &mut inside);
                for (name, value) in inside {
                    let before = aliases.remove(&name);
                    aliases.insert(name, join(before, value));
                }
            }
        }
    }

    /// One of several steps: an alias can be what it was before it, too.
    fn branch(&mut self, step: &Term, aliases: &mut Aliases) {
        let mut inside = aliases.clone();
        self.step(step, &[], &mut inside);
        for (name, value) in inside {
            let before = aliases.remove(&name);
            aliases.insert(name, join(before, value));
        }
    }

    /// What is known of the value of an expression.
    fn value(&self, term: &Term, body: &[Line], aliases: &Aliases) -> Type {
        if let Some(closure) = made(term, body, aliases) {
            return closure;
        }
        match term {
            Term::Node("var", parts) => aliases.get(parts[0].text()).cloned().unwrap_or(UNKNOWN),
            Term::Node("enum", _) => Type::OneOf(vec![Term::node("tvalue", vec![term.clone()])]),
            Term::Node("record", parts) => Type::OneOf(vec![named(parts[0].text())]),
            Term::Node("call", parts) => self.result_of(parts[0].text()),
            Term::Node("sdo", parts) => self.result_of(parts[0].text()),
            Term::Node("apply", parts) => match self.kind_of(&self.value(&parts[0], &[], aliases)) {
                Some((_, _, returns)) => known(returns),
                None => UNKNOWN,
            },
            _ => UNKNOWN,
        }
    }

    /// Whether a type is one of the kinds, or one of those that they take and return.
    fn is_told(&self, of: &Term) -> bool {
        let is_kind =
            |of: &Term| matches!(of, Term::Node("tname", parts) if self.kinds.contains_key(parts[0].text()));
        let of_kind = |(params, returns): &(&[Term], &Term)| {
            let Type::OneOf(results) = known(returns) else { return false };
            params.contains(of) || results.contains(of)
        };
        is_kind(of) || self.kinds.values().any(of_kind)
    }

    fn result_of(&self, name: &str) -> Type {
        self.headers.get(name).and_then(|header| header.returns.as_ref()).map_or(UNKNOWN, known)
    }

    /// The kind that a value is of, if it is of one.
    fn kind_of(&self, value: &Type) -> Option<(&'a str, &'a [Term], &'a Term)> {
        let Type::OneOf(types) = value else { return None };
        let [Term::Node("tname", parts)] = types.as_slice() else { return None };
        let (name, (params, returns)) = self.kinds.get_key_value(parts[0].text())?;
        Some((name, params, returns))
    }

    /// The operations that an expression or a condition calls, and what they are passed.
    fn calls(&mut self, term: &Term, aliases: &Aliases) {
        term.parts().iter().for_each(|part| self.calls(part, aliases));
        match term {
            Term::Node("call", parts) => {
                let Some(header) = self.headers.get(parts[0].text()).copied() else { return };
                for (param, passed) in header.params.iter().zip(parts[1].parts()) {
                    let value = self.value(passed, &[], aliases);
                    self.compare(
                        &value,
                        &param.parts()[2],
                        &format!("it passes {} to {}", param.parts()[1].text(), header.name),
                    );
                }
            }
            Term::Node("apply", parts) => {
                let function = self.value(&parts[0], &[], aliases);
                if let Some((name, params, _)) = self.kind_of(&function) {
                    let passed = parts[1].parts();
                    if passed.len() != params.len() {
                        self.say(format!(
                            "a {name} takes {} arguments, and gets {}",
                            params.len(),
                            passed.len()
                        ));
                    }
                    for (param, passed) in params.iter().zip(passed) {
                        let value = self.value(passed, &[], aliases);
                        self.compare(&value, param, &format!("it passes to a {name}"));
                    }
                }
            }
            Term::Node("record", parts) => {
                for field in parts[1].parts() {
                    let (name, value) =
                        (field.parts()[0].text(), self.value(&field.parts()[1], &[], aliases));
                    if let Some(of) = self.fields.get(&(parts[0].text(), name)).copied() {
                        self.compare(&value, of, &format!("[[{name}]] of a {} is", parts[0].text()));
                    }
                }
            }
            _ => {}
        }
    }

    /// Compare a value with the type that it has to be of. A closure that steps make is one of a kind when it takes as many arguments, and
    /// its steps, with parameters of the types of the kind, return what the kind does.
    fn compare(&mut self, value: &Type, wanted: &Term, what: &str) {
        let wanted = known(wanted);
        let Type::OneOf(types) = &wanted else { return };
        let kind = self.kind_of(&wanted);
        match (value, kind) {
            (Type::Made(params, body, aliases), Some((name, takes, returns))) => {
                self.compared += 1;
                if params.len() != takes.len() {
                    self.say(format!(
                        "{what} a closure with {} parameters where a {name} has {}",
                        params.len(),
                        takes.len()
                    ));
                    return;
                }
                if self.depth > 4 {
                    return;
                }
                let mut aliases = aliases.clone();
                // What the closure's own assertions say of a parameter has to be so.
                for (param, of) in params.iter().zip(takes) {
                    aliases.insert(param.clone(), known(of));
                    if let Some(said) = asserted(body, param)
                        && known(said) != known(of)
                    {
                        self.say(format!(
                            "{what} a {name} that asserts another type of its parameter {param}"
                        ));
                    }
                }
                let before = self.returns.replace(returns);
                self.depth += 1;
                self.steps(body, &mut aliases);
                self.depth -= 1;
                self.returns = before;
            }
            // A closure where something else has to be: “Abstract Closure” is all that the text says of it.
            (Type::Made(..), None) => {
                let is_closure = |of: &Term| matches!(of, Term::Node("tname", parts) if parts[0].text().contains("Closure"));
                if !types.is_empty() && !types.iter().any(is_closure) && !types.iter().any(|of| of.is("tany"))
                {
                    self.say(format!("{what} a closure, and that has to be something else"));
                }
            }
            (Type::OneOf(given), _) => {
                // Only the kinds and what they take and return are compared: types that a condition narrows, such as those of Numbers and
                // BigInts, are not known well enough.
                let about = types.iter().chain(given).any(|of| self.is_told(of));
                if about
                    && !types.is_empty()
                    && !given.is_empty()
                    && !given.iter().all(|one| types.contains(one))
                {
                    let shown =
                        |all: &[Term]| all.iter().map(crate::print::ty).collect::<Vec<_>>().join(" | ");
                    self.say(format!("{what} {}, and that has to be {}", shown(given), shown(types)));
                }
            }
        }
    }
}

/// What the assertions at the start of a closure say of one of its parameters.
fn asserted<'t>(body: &'t [Line], param: &str) -> Option<&'t Term> {
    body.iter().map(|line| &line.step).take_while(|step| step.is("assert")).find_map(|step| {
        match &step.parts()[0] {
            Term::Node("isa", parts) if parts[0].is("var") && parts[0].parts()[0].text() == param => {
                Some(&parts[1])
            }
            _ => None,
        }
    })
}

/// What an alias is when it was one thing before and can be another now.
fn join(before: Option<Type>, now: Type) -> Type {
    match (before, now) {
        (None, now) => now,
        (Some(before), now) if before == now => now,
        (Some(Type::OneOf(mut all)), Type::OneOf(more)) if !all.is_empty() && !more.is_empty() => {
            all.extend(more.into_iter().filter(|one| !all.contains(one)).collect::<Vec<_>>());
            Type::OneOf(all)
        }
        _ => UNKNOWN,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::file;

    const TEXT: &str = "\
clause sec-a

  closure Reader(Place): Place | ~failure~

  closure Runner(Place, Reader): Place | ~failure~

  closure Change(List of byte value): List of byte value

  fields Place
    [[At]]: integer

  fields Event
    [[Op]]: Change

  operation Nothing(): Runner
    return closure(p, r)
      assert p is a Place
      assert r is a Reader
      return r.(p)

  operation Both(a: Runner, b: Runner): Runner
    return closure(p, r) captures (a, b)
      let next = closure(q) captures (r, b)
        return b.(q, r)
      let found = a.(p, next)
      if found is ~failure~ then return ~failure~
      return found

  operation Step(n: integer): Runner
    if n is 0 then return Nothing()
    return closure(p, r) captures (n)
      return r.(Place { [[At]]: n })

  operation Changed(event: Event): List of byte value
    let same = closure(bytes)
      return bytes
    let other = Event { [[Op]]: same }
    return bytes

  operation All(): anything
    let one = Both(Nothing(), Step(1))
    return one
";

    fn said(text: &str) -> (Vec<String>, usize) {
        let clauses = file::parse(text).expect("it is notation");
        check(clauses.iter().flat_map(|clause| &clause.items))
    }

    /// spec 010 FR13: a closure that is returned, passed, applied or put in a Record as one of a kind takes and returns what the text says of the
    /// kind. Each change of one thing is seen.
    #[test]
    fn closures_are_what_their_kind_says() {
        // The three that are returned, the one that is passed, and the one in a Record.
        assert_eq!(said(TEXT), (vec![], 5));
        for (from, to, why) in [
            (
                "operation Nothing(): Runner\n    return closure(p, r)",
                "operation Nothing(): Runner\n    return closure(p)",
                "in Nothing: it returns a closure with 1 parameters where a Runner has 2",
            ),
            (
                "assert r is a Reader",
                "assert r is a Runner",
                "in Nothing: it returns a Runner that asserts another type of its parameter r",
            ),
            (
                "return r.(p)",
                "return r.(r)",
                "in Nothing: it passes to a Reader Reader, and that has to be Place",
            ),
            (
                "return r.(p)",
                "return r",
                "in Nothing: it returns Reader, and that has to be Place | ~failure~",
            ),
            ("return b.(q, r)", "return b.(q)", "in Both: a Runner takes 2 arguments, and gets 1"),
            (
                "return b.(q, r)",
                "return ~empty~",
                "in Both: it returns ~empty~, and that has to be Place | ~failure~",
            ),
            (
                "let next = closure(q)",
                "let next = closure(q, s)",
                "in Both: it passes to a Runner a closure with 2 parameters where a Reader has 1",
            ),
            ("a.(p, next)", "a.(p, b)", "in Both: it passes to a Runner Runner, and that has to be Reader"),
            (
                "r.(Place { [[At]]: n })",
                "r.(Event { })",
                "in Step: it passes to a Reader Event, and that has to be Place",
            ),
            (
                "let same = closure(bytes)",
                "let same = closure()",
                "in Changed: [[Op]] of a Event is a closure with 0 parameters where a Change has 1",
            ),
            (
                "Both(Nothing(), Step(1))",
                "Both(Nothing(), ~failure~)",
                "in All: it passes b to Both ~failure~, and that has to be Runner",
            ),
        ] {
            assert!(TEXT.contains(from), "{from}");
            let (wrong, _) = said(&TEXT.replacen(from, to, 1));
            assert!(wrong.contains(&why.to_string()), "{to}: {wrong:?}");
        }
        // Without a kind there is nothing to compare with.
        assert_eq!(
            said("clause sec-a\n\n  operation A(): anything\n    return closure(x)\n      return x\n"),
            (vec![], 0)
        );
    }
}
