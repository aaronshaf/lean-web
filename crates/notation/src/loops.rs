//! One name is one place in the machine: a loop over things that are called _node_ writes over a _node_ that was there before it, and after the
//! loop there is the last one of them. The standards mean the one before then. So steps that use such a name after the loop are refused.
//!
//! What “If _xs_ contains an item _x_ such that …, then return _x_” finds is meant to be there afterwards, where nothing had its name before.

use std::collections::BTreeSet;

use anyhow::{Result, bail};

use crate::aliases::{closures, free_inside, params_of, taken_by};
use crate::term::{Line, Term, in_chains};

/// A step that uses a name which a loop has written over.
#[derive(Debug, PartialEq, Eq)]
pub struct WrittenOver {
    pub name: String,
    pub place: Vec<usize>,
}

/// Check that no step uses a name for what it had before a loop with the same one.
pub fn check(params: &[Term], lines: &[Line]) -> Result<()> {
    if let Some(WrittenOver { name, place }) = written_over(params, lines) {
        let place = place.iter().map(usize::to_string).collect::<Vec<_>>().join(".");
        bail!(
            "step {place} uses _{name}_ after a loop over things with this name, which has written over it"
        );
    }
    Ok(())
}

/// The first step that uses such a name.
pub fn written_over(params: &[Term], lines: &[Line]) -> Option<WrittenOver> {
    let known = params.iter().map(|param| param.parts()[1].text().to_string()).collect();
    Names { known, done: BTreeSet::new() }.lines(lines).err()
}

/// Nothing, or the step that is found. Its place gets longer on the way out of the steps that it is under.
type Found = std::result::Result<(), WrittenOver>;

fn under(found: Found, at: usize) -> Found {
    found.map_err(|WrittenOver { name, place }| WrittenOver { name, place: [vec![at], place].concat() })
}

/// What is known of the names while the steps are gone over in their order.
#[derive(Clone, Default)]
struct Names {
    /// Those that have a value.
    known: BTreeSet<String>,
    /// Those that a loop has written over which is done.
    done: BTreeSet<String>,
}

/// The condition of a branch and what is on its line.
pub fn branch(step: &Term) -> Option<(Option<&Term>, Option<&Term>)> {
    match step {
        Term::Node("if" | "elseif", parts) => Some((Some(&parts[0]), None)),
        Term::Node("ifthen" | "elseifthen" | "ifgoeson" | "elseifgoeson", parts) => {
            Some((Some(&parts[0]), Some(&parts[1])))
        }
        Term::Node("elsedo", parts) => Some((None, Some(&parts[0]))),
        Term::Node("else", _) => Some((None, None)),
        _ => None,
    }
}

impl Names {
    fn lines(&mut self, lines: &[Line]) -> Found {
        self.lines_from(lines, 0)?;
        // Steps that others jump to can run after those.
        for at in (0..lines.len()).filter(|&at| lines[at].label.is_some()) {
            self.lines_from(lines, at)?;
        }
        Ok(())
    }

    fn lines_from(&mut self, lines: &[Line], first: usize) -> Found {
        // What there is when the condition of the next branch is asked. What one branch does is not done in another.
        let mut asked = self.clone();
        for (at, line) in in_chains(&lines[first..]).into_iter().map(|(i, line)| (first + i + 1, line)) {
            let Some((condition, then)) = branch(&line.step) else {
                under(self.step(&line.step, &line.body), at)?;
                continue;
            };
            if matches!(line.step, Term::Node("if" | "ifthen" | "ifgoeson", _)) {
                asked = self.clone();
            }
            under(condition.map_or(Ok(()), |condition| asked.term(condition, &[])), at)?;
            let mut here = asked.clone();
            let found = match then {
                Some(then) => here.step(then, &line.body),
                None => here.lines(&line.body),
            };
            under(found, at)?;
            for names in [&asked, &here] {
                self.known.extend(names.known.iter().cloned());
                self.done.extend(names.done.iter().cloned());
            }
        }
        Ok(())
    }

    /// A step with those under it.
    fn step(&mut self, step: &Term, body: &[Line]) -> Found {
        let names =
            |all: &[usize]| all.iter().map(|i| step.parts()[*i].text().to_string()).collect::<Vec<_>>();
        let (over, list) = match step {
            Term::Node("foreach" | "foreachif", parts) => (names(&[0]), Some(&parts[1])),
            Term::Node("foreachpair", parts) => (names(&[0, 1]), Some(&parts[2])),
            Term::Node("foreachtuple", parts) => {
                (parts[0].parts().iter().map(|name| name.text().to_string()).collect(), Some(&parts[1]))
            }
            Term::Node("foreachat", parts) => (names(&[0, 2]), Some(&parts[1])),
            _ => (vec![], None),
        };
        if let Some(list) = list {
            self.term(list, &[])?;
            return self.for_each(&over, |here| {
                if let Term::Node("foreachif", parts) = step {
                    here.term(&parts[2], &[])?;
                }
                here.lines(body)
            });
        }
        self.term(step, body)?;
        let of_closures = closures(step);
        if !of_closures.is_empty() {
            // The steps under the line are the closure's, which has places of its own.
            for closure in of_closures {
                let known = self.known.union(&params_of(&closure.parts()[0])).cloned().collect();
                Names { known, done: BTreeSet::new() }.lines(body)?;
            }
            return Ok(());
        }
        self.lines(body)?;
        // The steps of a loop run after themselves, and its condition is asked again.
        if matches!(step, Term::Node("while" | "until" | "repeat" | "repeatwith" | "abortwhen", _)) {
            self.term(step, &[])?;
            self.lines(body)?;
        }
        Ok(())
    }

    /// What a loop does each time, which it can do after itself. Then its names are done.
    fn for_each(&mut self, over: &[String], does: impl Fn(&mut Names) -> Found) -> Found {
        for _ in 0..2 {
            over.iter().for_each(|name| self.defined(name));
            does(self)?;
        }
        self.done.extend(over.iter().cloned());
        Ok(())
    }

    fn defined(&mut self, name: &str) {
        self.done.remove(name);
        self.known.insert(name.to_string());
    }

    fn used(&self, name: &str) -> Found {
        match self.done.contains(name) {
            true => Err(WrittenOver { name: name.to_string(), place: vec![] }),
            false => Ok(()),
        }
    }

    /// What a step or a part of it uses and defines. `body` are the steps under the line, which a closure in it has.
    fn term(&mut self, term: &Term, body: &[Line]) -> Found {
        let Term::Node(head, parts) = term else {
            return term.parts().iter().try_for_each(|part| self.term(part, body));
        };
        match (*head, parts.as_slice()) {
            ("var", [name]) => self.used(name.text()),
            ("let", [name, value]) => {
                self.term(value, body)?;
                self.defined(name.text());
                Ok(())
            }
            ("lets", [names, value]) => {
                self.term(value, body)?;
                names.parts().iter().for_each(|name| self.defined(name.text()));
                Ok(())
            }
            ("letorjump", [name, value, result, _]) => {
                self.term(value, body)?;
                self.used(result.text())?;
                self.defined(name.text());
                Ok(())
            }
            ("ifthrows", [call, name]) => {
                self.term(call, body)?;
                self.defined(name.text());
                Ok(())
            }
            ("catch", [name, result]) => {
                self.used(result.text())?;
                self.defined(name.text());
                Ok(())
            }
            // A closure takes its values where it is made, and its steps are under the line or on it.
            ("closure" | "jobclosure", [params, _]) => {
                taken_by(params, body).iter().try_for_each(|name| self.used(name))
            }
            ("inline", parts) => free_inside(parts).iter().try_for_each(|name| self.used(name)),
            ("foreachdo", [name, list, step]) => {
                self.term(list, body)?;
                self.for_each(&[name.text().to_string()], |here| here.term(step, body))
            }
            ("some" | "every" | "one" | "find" | "filter", [name, list, condition]) => {
                self.term(list, body)?;
                let name = name.text();
                let is_there = self.known.contains(name);
                self.done.remove(name);
                self.term(condition, body)?;
                if is_there {
                    self.done.insert(name.to_string());
                }
                Ok(())
            }
            _ => parts.iter().try_for_each(|part| self.term(part, body)),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::file::{self, Item};

    fn check(steps: &str) -> anyhow::Result<()> {
        let steps: String = steps.lines().map(|line| format!("    {line}\n")).collect();
        let clauses = file::parse(&format!("clause c\n\n  operation Op(x, node)\n{steps}"))?;
        let Item::Algorithm(header, lines) = &clauses[0].items[0] else { panic!("an algorithm") };
        super::check(&header.params, lines)
    }

    /// spec 010 FR2, spec 020 FR1: a name that a loop writes over is not used for what it had before.
    #[test]
    fn what_a_loop_writes_over_is_not_used_after_it() {
        for steps in [
            "for each node in x\n  perform Op(node, x)\nreturn node",
            "for each node in x do perform Op(node, x)\nreturn node",
            "let n = 0\nfor each n in x\n  perform Op(n, x)\nset x = n",
            "for each (node, y) in x\n  perform Op(node, y)\nreturn node",
            "for each (y, z, node) in x\n  perform Op(node, y)\nreturn node",
            "if some node in x satisfies (node is null) then return x\nreturn node",
            "if x is null then\n  for each node in x\n    perform Op(node, x)\nelse return x\nreturn node",
            "for each y in x\n  perform Op(node, y)\n  for each node in y\n    perform Op(node, y)",
            "while node is null\n  for each node in x\n    perform Op(node, x)",
            "[again] perform Op(node, x)\nfor each node in x\n  perform Op(node, x)\nif x is null then jump to \"again\"\nreturn x",
            "for each node in x do perform Op(node, x)\nlet f = closure()\n  return node\nreturn f",
            "for each node in x do perform Op(node, x)\nreturn steps(return node)",
            "let f = closure(n)\n  for each n in x\n    perform Op(n, x)\n  return n\nreturn f",
        ] {
            let error = check(steps).expect_err(steps);
            assert!(format!("{error:#}").contains("written over it"), "{steps}: {error:#}");
        }
        let error =
            check("for each node in x do perform Op(node, x)\nif x is null then\n  let y = 0\n  return node")
                .expect_err("it is");
        assert!(error.to_string().starts_with("step 2.2 uses _node_ after a loop"), "{error}");
    }

    /// spec 010 FR2, spec 020 FR1: what a condition finds is there afterwards, a new value is one, and what is done in one branch is not in
    /// another.
    #[test]
    fn other_names_can_be_used() {
        for steps in [
            "if some y in x satisfies (y is null) then return y\nif some y in node satisfies (y is x) then return y\nreturn x",
            "for each node in x do perform Op(node, x)\nlet node = 0\nreturn node",
            "for each y in x\n  perform Op(y, x)\nfor each y in node\n  perform Op(y, x)\nreturn node",
            "if x is null then\n  for each node in x\n    perform Op(node, x)\n  return x\nelse return node",
            "for each node in x do perform Op(node, closure())\n  return node\nreturn x",
            "for each y in x\n  let f = closure(node)\n    for each y in node\n      perform Op(y, node)\n    return node\nreturn node",
        ] {
            check(steps).unwrap_or_else(|error| panic!("{steps}: {error:#}"));
        }
    }
}
