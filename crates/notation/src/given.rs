//! Which aliases have a value where a step reads them (spec 010 FR2, spec 020 FR1).
//!
//! A text of the web can begin an alias with “Set” (`aliases`). Then no step says which one is the first, and a phrase that gives an alias another
//! name than the text would go unnoticed: `set aliass = 1` begins one that nothing reads. So for those the steps are followed on every way that a
//! run can take, with conditions, loops and jumps, and one that a step reads where some way has given it no value is refused. What a closure reads
//! counts as read, but it runs at another time, and nobody can say here what has a value then.

use std::collections::{BTreeMap, BTreeSet};

use crate::aliases;
use crate::before::FOLLOWING;
use crate::loops::branch;
use crate::term::{BEFORE, Line, SEVERAL, Term, UNTRANSCRIBED, in_chains};

/// What is wrong with some aliases of an algorithm.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Wrong {
    /// Those that a step reads where a run can come without having given them a value.
    pub unsure: BTreeSet<String>,
    /// Those that nothing reads. There are none where a step is left out, which could read them.
    pub unread: BTreeSet<String>,
}

/// Follow the steps of an algorithm, and say what is wrong with these aliases.
pub fn follow(names: &BTreeSet<String>, params: &[Term], lines: &[Line]) -> Wrong {
    let given = params.iter().map(|param| param.parts()[1].text().to_string()).collect();
    let mut ways = Ways {
        read: BTreeSet::new(),
        unsure: BTreeSet::new(),
        breaks: vec![],
        jumps: BTreeMap::new(),
        before: BTreeMap::new(),
    };
    ways.scope(lines, &given);
    let unread =
        if leaves_out(lines) { BTreeSet::new() } else { names.difference(&ways.read).cloned().collect() };
    Wrong { unsure: ways.unsure.intersection(names).cloned().collect(), unread }
}

fn leaves_out(lines: &[Line]) -> bool {
    lines.iter().any(|line| line.step.is(UNTRANSCRIBED) || leaves_out(&line.body))
}

/// The aliases that a step or a condition can give a value: also behind a condition on the line, in a loop, or in a closure on it.
pub fn given_by(step: &Term) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut names = |all: &[&Term]| out.extend(all.iter().map(|name| name.text().to_string()));
    match step {
        // What “If _xs_ contains an item _x_ such that …” finds is there afterwards.
        Term::Node(
            "let" | "foreach" | "foreachif" | "foreachdo" | "catch" | "some" | "every" | "one" | "find"
            | "filter",
            parts,
        ) => names(&[&parts[0]]),
        Term::Node("foreachpair", parts) => names(&[&parts[0], &parts[1]]),
        Term::Node("foreachat", parts) => names(&[&parts[0], &parts[2]]),
        Term::Node("ifthrows", parts) => names(&[&parts[1]]),
        // “… or jump to the step labeled _end_ with _completion_”
        Term::Node("letorjump", parts) => names(&[&parts[0], &parts[2]]),
        Term::Node("lets" | "foreachtuple", parts) => names(&parts[0].parts().iter().collect::<Vec<_>>()),
        Term::Node("set", parts) if parts[0].is("var") => names(&[&parts[0].parts()[0]]),
        Term::Node("pred" | "prim", parts) if parts[0].text() == "threw" => {
            names(&parts[1].parts().iter().map(|name| &name.parts()[0]).collect::<Vec<_>>());
        }
        _ => {}
    }
    step.parts().iter().for_each(|part| out.extend(given_by(part)));
    out
}

/// The same without what a closure on the line gives, which is its own or runs at another time.
fn given(step: &Term) -> BTreeSet<String> {
    fn without_closures(term: &Term) -> Term {
        match term {
            Term::Node("inline", _) => Term::word(""),
            Term::Node(head, parts) => Term::Node(head, parts.iter().map(without_closures).collect()),
            Term::List(parts) => Term::List(parts.iter().map(without_closures).collect()),
            other => other.clone(),
        }
    }
    given_by(&without_closures(step))
}

/// What has a value on every way to a place; nothing where no way leads.
type Here = Option<BTreeSet<String>>;

/// What has a value after two ways that come together.
fn both(one: Here, other: Here) -> Here {
    match (one, other) {
        (Some(one), Some(other)) => Some(one.intersection(&other).cloned().collect()),
        (one, other) => one.or(other),
    }
}

fn with(here: Here, names: impl IntoIterator<Item = String>) -> Here {
    here.map(|mut here| {
        here.extend(names);
        here
    })
}

struct Ways {
    read: BTreeSet<String>,
    unsure: BTreeSet<String>,
    /// For each loop around a step, what has a value where a step has ended it.
    breaks: Vec<Here>,
    /// What has a value where a step jumps to a label.
    jumps: BTreeMap<String, Here>,
    /// The same when the steps were followed the last time: a step can jump back to one that comes before it.
    before: BTreeMap<String, Here>,
}

impl Ways {
    /// The steps of an algorithm or of a closure, which starts with these. They are followed until the jumps bring nothing new: each time a label
    /// has what it had before, or less.
    fn scope(&mut self, lines: &[Line], given: &BTreeSet<String>) {
        let around = (
            std::mem::take(&mut self.breaks),
            std::mem::take(&mut self.jumps),
            std::mem::take(&mut self.before),
        );
        // The steps that give the defaults run before the others, and are the last line.
        let (first, others): (Vec<&Line>, Vec<&Line>) = lines.iter().partition(|line| line.step.is(BEFORE));
        loop {
            let mut here = Some(given.clone());
            for line in &first {
                here = self.lines(&line.body.iter().collect::<Vec<_>>(), here);
            }
            self.lines(&others, here);
            let now = std::mem::take(&mut self.jumps);
            if now == self.before {
                break;
            }
            self.before = now;
        }
        (self.breaks, self.jumps, self.before) = around;
    }

    fn lines(&mut self, lines: &[&Line], mut here: Here) -> Here {
        // What there is where the condition of the next branch is asked, and what there is behind the branches so far.
        let mut chain: Option<(Here, Here)> = None;
        for (_, line) in in_chains(lines.iter().copied()) {
            let Some((condition, then)) = branch(&line.step) else {
                here = chain.take().map_or(here, |(asked, behind)| both(asked, behind));
                here = self.labelled(line, here);
                here = self.step(&line.step, &line.body, here);
                continue;
            };
            let is_first = matches!(line.step, Term::Node("if" | "ifthen" | "ifgoeson", _));
            let (asked, behind) = match chain.take() {
                Some((asked, behind)) if !is_first => (self.labelled(line, asked), behind),
                Some((asked, behind)) => (self.labelled(line, both(asked, behind)), None),
                None => (self.labelled(line, here.clone()), None),
            };
            let (mut inside, mut asked) = (asked.clone(), asked);
            if let Some(condition) = condition {
                self.reads(condition, &line.body, &asked);
                (inside, asked) = (with(inside, given(condition)), with(asked, given(condition)));
            }
            let is_else = condition.is_none();
            let body: Vec<&Line> = line.body.iter().collect();
            let end = match then {
                // The steps under the line go on after the one on it.
                Some(then) if matches!(line.step, Term::Node("ifgoeson" | "elseifgoeson", _)) => {
                    let inside = self.step(then, &[], inside);
                    self.lines(&body, inside)
                }
                // Those under another one belong to what is on it: to a loop, or to a closure.
                Some(then) => self.step(then, &line.body, inside),
                None => self.lines(&body, inside),
            };
            chain = Some((if is_else { None } else { asked }, both(behind, end)));
        }
        chain.map_or(here, |(asked, behind)| both(asked, behind))
    }

    /// A step that others jump to starts with what those have too, wherever they are.
    fn labelled(&mut self, line: &Line, here: Here) -> Here {
        let Some(label) = &line.label else { return here };
        let jumps = [&self.jumps, &self.before].into_iter().filter_map(|jumps| jumps.get(label).cloned());
        jumps.fold(here, both)
    }

    /// One step with those under it, and what has a value after it.
    fn step(&mut self, step: &Term, body: &[Line], here: Here) -> Here {
        let Term::Node(head, parts) = step else { return here };
        let under: Vec<&Line> = body.iter().collect();
        match (*head, parts.as_slice()) {
            ("steps", [steps]) => {
                let (last, before) = steps.parts().split_last().expect("there are several");
                let here = before.iter().fold(here, |here, step| self.step(step, &[], here));
                self.step(last, body, here)
            }
            ("ifthen", [condition, then]) => {
                self.reads(condition, body, &here);
                let here = with(here, given(condition));
                both(self.step(then, body, here.clone()), here)
            }
            ("ifthenelse", [condition, then, other]) => {
                self.reads(condition, body, &here);
                let here = with(here, given(condition));
                let then = self.step(then, &[], here.clone());
                both(then, self.step(other, body, here))
            }
            ("goeson", [first]) => {
                let here = self.step(first, &[], here);
                self.lines(&under, here)
            }
            ("return" | "throw", _) => {
                self.reads(step, body, &here);
                None
            }
            (UNTRANSCRIBED, _) => None,
            ("break", _) => {
                if let Some(ends) = self.breaks.last_mut() {
                    *ends = both(ends.take(), here);
                }
                None
            }
            ("continue", _) => None,
            ("jumpto", [label]) => {
                self.jumps_to(label.text(), here);
                None
            }
            ("letorjump", [alias, value, result, label]) => {
                self.reads(value, body, &here);
                self.jumps_to(label.text(), with(here.clone(), [result.text().to_string()]));
                with(here, [alias.text().to_string()])
            }
            ("repeat" | "repeatwith", after) => {
                self.breaks.push(None);
                let end = self.lines(&under, here);
                after.iter().fold(end, |here, step| self.step(step, &[], here));
                self.breaks.pop().expect("it was pushed")
            }
            // They run several times or not at all.
            (
                "while" | "until" | "whiledo" | "foreach" | "foreachif" | "foreachpair" | "foreachtuple"
                | "foreachat" | "foreachdo",
                _,
            ) => {
                self.breaks.push(here.clone());
                let inside = with(here.clone(), given(&loop_line(step)));
                self.reads(&loop_line(step), body, &inside);
                match (*head, parts.last()) {
                    ("whiledo" | "foreachdo", Some(then)) => self.step(then, body, inside),
                    _ => self.lines(&under, inside),
                };
                self.breaks.pop().expect("it was pushed")
            }
            // Its condition is asked before each step under it, and the steps end where it holds.
            ("abortwhen", [condition, ..]) => {
                self.reads(condition, body, &here);
                self.lines(&under, here.clone());
                here
            }
            ("anyorder", _) => {
                // Each runs, and nobody knows which of them before it.
                let ends: Vec<Here> = under.iter().map(|line| self.lines(&[line], here.clone())).collect();
                ends.into_iter().fold(here, |here, end| with(here, end.unwrap_or_default()))
            }
            ("bytype", _) => {
                self.reads(step, &[], &here);
                let ends: Vec<Here> = under
                    .iter()
                    .map(|case| self.lines(&case.body.iter().collect::<Vec<_>>(), here.clone()))
                    .collect();
                ends.into_iter().fold(here, both)
            }
            ("landing" | "parts" | SEVERAL | FOLLOWING, _) => self.lines(&under, here),
            // The steps under it run when the call has thrown, and _e_ is there in any case.
            ("ifthrows", [call, alias]) => {
                self.reads(call, body, &here);
                let here = with(here, [alias.text().to_string()]);
                both(self.lines(&under, here.clone()), here)
            }
            // Where nothing was thrown the algorithm ends here.
            ("catch", [alias, result]) => {
                self.reads(result, body, &here);
                let here = with(here, [alias.text().to_string()]);
                self.lines(&under, here)
            }
            ("set", [target, value]) => {
                self.reads(value, body, &here);
                if !target.is("var") {
                    self.reads(target, body, &here);
                }
                with(here, given(step))
            }
            _ => {
                self.reads(step, body, &here);
                let here = with(here, given(step));
                // The steps under a closure are its own. Of any others nobody says here when they run.
                match aliases::closures(step).is_empty() {
                    true => both(self.lines(&under, here.clone()), here),
                    false => here,
                }
            }
        }
    }

    fn jumps_to(&mut self, label: &str, here: Here) {
        let before = self.jumps.remove(label);
        // The first one that jumps there says what there is.
        self.jumps.insert(label.to_string(), before.map_or(here.clone(), |before| both(before, here)));
    }

    /// What a step or a condition reads, and the steps of the closures that it makes, which are under its line or on it.
    fn reads(&mut self, term: &Term, body: &[Line], here: &Here) {
        for name in aliases::used(term) {
            if here.as_ref().is_some_and(|here| !here.contains(&name)) && !in_closures(term).contains(&name) {
                self.unsure.insert(name.clone());
            }
            self.read.insert(name);
        }
        for closure in aliases::closures(term) {
            // It runs at another time, and then what is around it can have more.
            let mut given: BTreeSet<String> = aliases::taken_by(&closure.parts()[0], body);
            self.read.extend(given.iter().cloned());
            given.extend(aliases::params_of(&closure.parts()[0]));
            self.scope(body, &given);
        }
    }
}

/// What the closures on the line of a step take from around them.
fn in_closures(term: &Term) -> BTreeSet<String> {
    match term {
        Term::Node("inline", parts) => aliases::free_inside(parts),
        _ => term.parts().iter().flat_map(in_closures).collect(),
    }
}

/// The line of a loop without the step that is on it.
fn loop_line(step: &Term) -> Term {
    match step {
        Term::Node(head @ ("whiledo" | "foreachdo"), parts) => Term::node(
            head,
            parts[..parts.len() - 1].iter().cloned().chain([Term::word("")]).collect::<Vec<_>>(),
        ),
        other => other.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::file::{self, Item};

    /// The aliases that a step reads where a run can come without a value for them, and those that nothing reads.
    fn wrong(steps: &str) -> (String, String) {
        let steps: String = steps.lines().map(|line| format!("    {line}\n")).collect();
        let clauses = file::parse(&format!("clause a\n\n  operation A(x, y)\n{steps}")).expect("it reads");
        let Item::Algorithm(header, lines) = &clauses[0].items[0] else { panic!("an algorithm") };
        let mut names = BTreeSet::new();
        fn all(lines: &[Line], out: &mut BTreeSet<String>) {
            for line in lines {
                out.extend(given_by(&line.step));
                all(&line.body, out);
            }
        }
        all(lines, &mut names);
        let Wrong { unsure, unread } = follow(&names, &header.params, lines);
        let list = |names: BTreeSet<String>| names.into_iter().collect::<Vec<_>>().join(" ");
        (list(unsure), list(unread))
    }

    /// spec 010 FR2, spec 020 FR1: a step reads what every way to it has given a value: both branches, the steps before a loop, what stands in front of a
    /// jump. What a closure reads counts as read.
    #[test]
    fn a_value_is_there_on_every_way() {
        for (steps, unsure, unread) in [
            ("let z = 1\nreturn z", "", ""),
            ("let z = 1\nreturn x", "", "z"),
            ("let z = 1\nuntranscribed", "", ""),
            ("if x is null then let z = 1\nreturn z", "z", ""),
            ("if x is null then let z = 1 else let z = 2\nreturn z", "", ""),
            (
                "if x is null then\n  let z = 1\nelse if y is null then\n  let z = 2\nelse\n  return x\nreturn z",
                "",
                "",
            ),
            ("if x is null then\n  let z = 1\nelse if y is null then\n  let z = 2\nreturn z", "z", ""),
            // The next "if" is about something else than the branches before it.
            ("if x is null then let z = 1\nif y is null then return z\nreturn x", "z", ""),
            ("if x is null then let z = 1 and then\n  return z\nreturn x", "", ""),
            // A loop may never run, and one that is left by "break" has what is there then.
            ("for each z in x\n  let w = z\nreturn w", "w", ""),
            ("while x is null\n  let z = 1\nreturn z", "z", ""),
            ("repeat\n  let z = 1\n  if z is x then break\nreturn z", "", ""),
            ("repeat\n  if y is x then break\n  let z = 1\nreturn z", "z", ""),
            // What a condition finds is there where it holds.
            ("if some z in x satisfies (z is y) then return z\nreturn x", "", ""),
            // A jump goes past the steps between.
            ("if x is null then jump to \"end\"\nlet z = 1\n[end] return z", "z", ""),
            ("let z = 1\nif x is null then jump to \"end\"\nset z = 2\n[end] return z", "", ""),
            // One that goes back brings what it has to a step before it, and so does one that goes back to that.
            ("if x is null then jump to \"b\"\nlet z = 1\n[a] return z\n[b] jump to \"a\"", "z", ""),
            (
                "if x is null then jump to \"b\"\nlet z = 1\n[a] return z\n[b] let z = 2; jump to \"a\"",
                "",
                "",
            ),
            (
                "if x is null then jump to \"c\"\nlet z = 1\n[a] return z\n[b] jump to \"a\"\n[c] jump to \"b\"",
                "z",
                "",
            ),
            // What was thrown has a name in any case, and the steps under it run only then.
            ("if x is null then let z = 1\nif B(x) throws e then\n  return z\nreturn x", "z", "e"),
            ("if B(x) throws e then\n  let z = 1\n  return z\nreturn e", "", ""),
            ("if B(x) throws e then\n  let z = 1\nreturn z", "z", "e"),
            ("let w = ? B(x) or jump to \"end\" with z\nreturn w\n[end] return z", "", ""),
            ("let w = ? B(x) or jump to \"end\" with z\n[end] return z", "z", "w"),
            // A closure takes its values where it is, and runs later.
            ("let f = closure(a)\n  return z\nlet z = 1\nreturn f", "", ""),
            ("let f = closure(a)\n  if a is null then let w = 1\n  return w\nreturn f", "w", ""),
            ("let (z, w) = B(x)\nreturn z", "", "w"),
        ] {
            assert_eq!(wrong(steps), (unsure.to_string(), unread.to_string()), "{steps}");
        }
    }
}
