//! Whether the calls in the steps of the web's texts fit what they call (spec 020 FR1, spec 004 FR25).
//!
//! ECMA-262 names the parameters of its operations, and its calls have the arguments in the same order. A text of the web says them in words, “a
//! ⟦promise resolved with⟧ _x_”, and a wording that leaves one out reads well: a run stops there. So every call is held against the header of what it
//! calls:
//!
//! - It gives as many arguments as that takes.
//! - What returns a Completion Record is called with `?` or `!`, or something looks at the completion: “If _nextResult_ is an abrupt completion”.
//!   Without that, a record stands where a value is meant.
//! - `?` and `!` stand in front of nothing else.
//! - A List has no item at a Number: _index_ of “Let _index_ be ! ToUint32(_P_)” is one, and the items of a List are counted by mathematical values.

use std::collections::{BTreeMap, BTreeSet};

use crate::file::Header;
use crate::term::{Line, NOT_GIVEN, Term};
use crate::{print, program};

/// The headers of everything that steps can call, by name.
pub type Headers<'a> = BTreeMap<&'a str, &'a Header>;

/// The operations of ECMA-262 that return a Number for any value.
const NUMBERS: &[&str] =
    &["ToNumber", "ToInt32", "ToUint32", "ToInt16", "ToUint16", "ToInt8", "ToUint8", "ToUint8Clamp"];

/// What is wrong with the calls in the steps of an algorithm, each once.
pub fn wrong(steps: &[Line], headers: &Headers) -> Vec<String> {
    let mut checker = Checker {
        headers,
        asked: BTreeSet::new(),
        numbers: BTreeSet::new(),
        others: BTreeSet::new(),
        wrong: BTreeSet::new(),
    };
    checker.note(steps);
    checker.steps(steps);
    checker.wrong.into_iter().collect()
}

struct Checker<'a> {
    headers: &'a Headers<'a>,
    /// The aliases whose completion some step looks at.
    asked: BTreeSet<&'a str>,
    /// Those that a step gives a Number, and those that one gives something else.
    numbers: BTreeSet<&'a str>,
    others: BTreeSet<&'a str>,
    wrong: BTreeSet<String>,
}

fn alias(term: &Term) -> Option<&str> {
    match term {
        Term::Node("var", parts) => Some(parts[0].text()),
        _ => None,
    }
}

fn is_number(term: &Term) -> bool {
    match term {
        Term::Node("try" | "bang", parts) => is_number(&parts[0]),
        Term::Node("call", parts) => NUMBERS.contains(&parts[0].text()),
        _ => false,
    }
}

impl<'a> Checker<'a> {
    fn note(&mut self, steps: &'a [Line]) {
        for line in steps {
            self.note_in(&line.step);
            self.note(&line.body);
        }
    }

    fn note_in(&mut self, term: &'a Term) {
        match term {
            Term::Node("isa", parts) if parts[1].is("tcompletion") => self.asked.extend(alias(&parts[0])),
            Term::Node("return" | "try" | "bang", parts) => self.asked.extend(alias(&parts[0])),
            // `catch e of x`
            Term::Node("catch", parts) => drop(self.asked.insert(parts[1].text())),
            Term::Node("field", parts) if matches!(parts[1].text(), "Value" | "Type" | "Target") => {
                self.asked.extend(alias(&parts[0]));
            }
            Term::Node("call", parts) if parts[0].text() == "Completion" => {
                self.asked.extend(parts[1].parts().iter().filter_map(alias));
            }
            Term::Node("let", parts) => self.gives(parts[0].text(), &parts[1]),
            Term::Node("set", parts) => {
                if let Some(name) = alias(&parts[0]) {
                    self.gives(name, &parts[1]);
                }
            }
            _ => {}
        }
        term.parts().iter().for_each(|part| self.note_in(part));
    }

    fn gives(&mut self, name: &'a str, value: &Term) {
        match is_number(value) {
            true => self.numbers.insert(name),
            false => self.others.insert(name),
        };
    }

    fn steps(&mut self, steps: &'a [Line]) {
        for line in steps {
            self.term(&line.step, false);
            self.steps(&line.body);
        }
    }

    /// `is_looked_at`: whether something looks at the completion that the term can give.
    fn term(&mut self, term: &'a Term, is_looked_at: bool) {
        match term {
            Term::Node("call", parts) => self.call(term, parts[0].text(), parts[1].parts(), is_looked_at),
            Term::Node("index", parts)
                if alias(&parts[1])
                    .is_some_and(|name| self.numbers.contains(name) && !self.others.contains(name)) =>
            {
                self.wrong.insert(format!("`{}`: a List has no item at a Number", print::expr(term)));
            }
            _ => {}
        }
        let looks = |at: usize| match term {
            Term::Node("try" | "bang" | "return", _) => at == 0,
            Term::Node("let", parts) => at == 1 && self.asked.contains(parts[0].text()),
            Term::Node("set", parts) => {
                at == 1 && alias(&parts[0]).is_some_and(|name| self.asked.contains(name))
            }
            Term::Node("isa", parts) => at == 0 && parts[1].is("tcompletion"),
            // `let x = e or jump to "l" with c`
            Term::Node("letorjump", _) => at == 1,
            _ => false,
        };
        let looks: Vec<bool> = (0..term.parts().len()).map(looks).collect();
        let is_completion = matches!(term, Term::Node("call", parts) if parts[0].text() == "Completion");
        for (part, looks) in term.parts().iter().zip(looks) {
            match part {
                Term::List(items) => items.iter().for_each(|item| self.term(item, is_completion)),
                part => self.term(part, looks),
            }
        }
        if let Term::Node("try" | "bang", parts) = term
            && let Term::Node("call", called) = &parts[0]
            && let Some(header) = self.headers.get(called[0].text())
            && !program::returns_completion(header)
        {
            let mark = if term.is("try") { '?' } else { '!' };
            self.wrong.insert(format!("`{mark} {}(…)`: it returns no Completion Record", called[0].text()));
        }
    }

    fn call(&mut self, term: &Term, name: &str, given: &[Term], is_looked_at: bool) {
        let Some(header) = self.headers.get(name) else { return };
        let mode = |param: &Term| param.parts()[0].text().to_string();
        let is_left_out =
            |term: &Term| matches!(term, Term::Node("enum", parts) if parts[0].text() == NOT_GIVEN);
        let modes: Vec<String> = header.params.iter().map(mode).collect();
        let least = modes.iter().filter(|mode| *mode == "required").count();
        let has_rest = modes.iter().any(|mode| mode == "rest");
        let leaves_out = given.iter().zip(&modes).any(|(term, mode)| is_left_out(term) && mode == "required");
        if given.len() < least || given.len() > modes.len() && !has_rest || leaves_out {
            let names: Vec<&str> = header.params.iter().map(|param| param.parts()[1].text()).collect();
            self.wrong.insert(format!("`{}`: it takes ({})", print::expr(term), names.join(", ")));
        }
        if program::returns_completion(header) && !is_looked_at {
            self.wrong.insert(format!(
                "`{}`: it returns a Completion Record, and nothing looks at it",
                print::expr(term)
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::file::{self, Item};

    /// What is wrong with the steps of the last algorithm.
    fn found(text: &str) -> Vec<String> {
        let headers = "clause a\n\n  operation Two(x, optional y)\n    return x\n\n  operation Throws(x): normal(anything) | throw\n    return x\n\n";
        let clauses =
            file::parse(&format!("{headers}  operation Last(P, list)\n{text}")).expect("the notation reads");
        let items: Vec<&Item> = clauses.iter().flat_map(|clause| &clause.items).collect();
        let headers: Headers = items
            .iter()
            .filter_map(|item| match item {
                Item::Algorithm(header, _) => Some((header.name.as_str(), header)),
                _ => None,
            })
            .collect();
        let Some(Item::Algorithm(_, steps)) = items.last() else { panic!("an algorithm") };
        wrong(steps, &headers)
    }

    /// spec 020 FR1: a call with another number of arguments than its header has is found, also where an argument that has to be there is said to
    /// be left out.
    #[test]
    fn a_call_has_the_arguments_of_its_header() {
        assert!(found("    return Two(P)\n").is_empty());
        assert!(found("    return Two(P, list)\n").is_empty());
        assert_eq!(found("    return Two()\n"), ["`Two()`: it takes (x, y)"]);
        assert_eq!(found("    return Two(P, list, 1)\n"), ["`Two(P, list, 1)`: it takes (x, y)"]);
        assert_eq!(found("    return Two(~not given~, 1)\n"), ["`Two(~not given~, 1)`: it takes (x, y)"]);
    }

    /// spec 020 FR1: a Completion Record is no value: something has to look at it, in whichever of the ways that the notation has.
    #[test]
    fn something_looks_at_a_completion() {
        for steps in [
            "    return ? Throws(P)\n",
            "    return Throws(P)\n",
            "    let x = ! Throws(P)\n    return x\n",
            "    let x = Throws(P)\n    if x is a throw then return x\n    return x.[[Value]]\n",
            "    let x = Completion(Throws(P))\n    return Two(1)\n",
        ] {
            assert!(found(steps).is_empty(), "{steps}");
        }
        let is_lost = ["`Throws(P)`: it returns a Completion Record, and nothing looks at it"];
        assert_eq!(found("    let x = Throws(P)\n    return Two(x)\n"), is_lost);
        assert_eq!(found("    perform Throws(P)\n"), is_lost);
        assert_eq!(found("    return Two(Throws(P))\n"), is_lost);
        assert_eq!(found("    return ? Two(P)\n"), ["`? Two(…)`: it returns no Completion Record"]);
    }

    /// spec 020 FR1: the items of a List are counted by mathematical values, and ToUint32 returns a Number.
    #[test]
    fn a_list_has_no_item_at_a_number() {
        let number = "    let index = ! ToUint32(P)\n    return list[index]\n";
        assert_eq!(found(number), ["`list[index]`: a List has no item at a Number"]);
        assert!(found("    let index = #toMath(! ToUint32(P))\n    return list[index]\n").is_empty());
    }
}
