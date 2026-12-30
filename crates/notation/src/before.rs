//! What a step says of the one before it (“If this throws an exception, …”, “If it returns false, …”, “… and return the result.”), and of those
//! after it (“Return _p_ and perform the remaining steps in parallel.”).
//!
//! The notation has these words as they are: `#threw()`, or `#threw(e)` with a name for the exception, `#exception()`,
//! `#result()`, `#target()`, `#aborted()` and `rest()`.
//! The machine has none of them. Before an algorithm is generated, [`settle`] puts in what they stand for:
//!
//! - The step that `#threw()` is about keeps its completion in an alias: `let x = ? Op(y)` becomes `let it = Completion(Op(y))`, and `x` gets the
//!   value when
//!   it is no exception.
//! - `#target()` is what the last step in front of it sets: “If _c_, set _x_ to 1. Otherwise, set it to 0.”
//! - `#result()` is the alias that the step before gives a value to, or a new one when it is only performed.
//! - `rest()` is a closure with the steps after its line, which keep their numbers. One behind a condition has a copy of them, since they also run
//!   where the condition is false, and it has those after the whole “if” too. Such a line has to end its own case (“return _p_ and …”), or they
//!   would run twice there.
//! - `#aborted()` says that the condition of the `abort when` in front of the line ended its steps.
//! - `#following()` is the closure that the next step behind it makes: “Call the following procedure with the 'text' element node.” (SVG 2 §11.5)
//!   The closure is made right before the call then, under the number that its step has.
//! - `earlier set x = Op(x)` is what a paragraph behind some steps says of a value that one of them gave: “User agents may limit values of _σ_ to
//!   an implementation-specific maximum value” (HTML §4.12.5.1.19), behind the step that uses _σ_. It is done right after _x_ has its value.
//!
//! The step before is the one in front of it in the same list, and has to call something. Where that is not so, the words mean something else, and
//! the steps are refused.

use std::collections::BTreeSet;

use anyhow::{Context, Result, bail, ensure};

use crate::given::given_by;
use crate::term::{BEFORE, Line, SEVERAL, Term};

/// The words of the notation that `settle` puts something else in for, beside `rest()`, which stands where a call does. No primitive of the machine has such a name.
pub const WORDS: &[&str] = &["threw", "exception", "result", "target", "aborted", "following"];

/// The steps after a line with `rest()`, which have their numbers in the list that they are in: the place of that list in the algorithm and the
/// number of the first of them are its parts.
pub const FOLLOWING: &str = "following";

/// Some steps that keep the numbers that they have in the list at a place.
fn following(place: &[usize], first: usize, body: Vec<Line>) -> Line {
    let place = place.iter().map(|n| Term::word(n.to_string())).collect();
    Line {
        label: None,
        step: Term::node(FOLLOWING, vec![Term::List(place), Term::word(first.to_string())]),
        body,
    }
}

/// The place of the list that such steps are in, and the number of the first.
pub fn place_of(parts: &[Term]) -> Option<(Vec<usize>, usize)> {
    let [place, first] = parts else { return None };
    let number = |term: &Term| term.text().parse().ok();
    Some((place.parts().iter().map(number).collect::<Option<_>>()?, number(first)?))
}

/// What “this throws”, “that exception” and “the result” are about at some place.
#[derive(Clone, Default)]
struct About {
    /// The alias with the completion of the step.
    completion: Option<Term>,
    /// What it gave.
    result: Option<Term>,
    /// What the last step set that sets something: “Otherwise, set it to null.”
    target: Option<Term>,
    /// The alias that says whether the steps in front of the line were aborted.
    aborted: Option<Term>,
}

/// Where a step is in a list: its line, the one inside it (`in one step`), whether it is behind a condition, and which it is of several on the line.
/// The condition of a line has the place of the line.
#[derive(Clone, Copy, PartialEq)]
struct At {
    line: usize,
    inner: Option<usize>,
    behind: bool,
    nth: Option<usize>,
}

/// What a step asks for.
#[derive(Default)]
struct Asked {
    threw: bool,
    exception: bool,
    result: bool,
    target: bool,
    aborted: bool,
    /// The name that it gives to the exception.
    name: Option<String>,
}

impl Asked {
    fn any(&self) -> bool {
        self.threw || self.exception || self.result || self.target || self.aborted
    }

    fn of(term: &Term, out: &mut Asked) {
        // The steps under the line are asked by themselves.
        if let Term::Node("pred" | "prim", parts) = term {
            match parts[0].text() {
                "threw" => {
                    out.threw = true;
                    out.name = parts[1].parts().first().map(|name| name.parts()[0].text().to_string());
                }
                "exception" => out.exception = true,
                "result" => out.result = true,
                "target" => out.target = true,
                "aborted" => out.aborted = true,
                _ => {}
            }
        }
        term.parts().iter().for_each(|part| Asked::of(part, out));
    }
}

/// The part of a step on one line with its condition that is the step.
fn behind(step: &Term) -> Option<usize> {
    match step {
        Term::Node("ifthen" | "elseifthen" | "ifgoeson" | "elseifgoeson", _) => Some(1),
        Term::Node("elsedo" | "goeson", _) => Some(0),
        Term::Node("foreachdo", _) => Some(2),
        _ => None,
    }
}

fn is_else(step: &Term) -> bool {
    matches!(step, Term::Node("elseif" | "elseifthen" | "elseifgoeson" | "else" | "elsedo", _))
}

fn part_of(term: &mut Term, i: usize) -> &mut Term {
    match term {
        Term::Node(_, parts) | Term::List(parts) => &mut parts[i],
        other => panic!("no parts: {other:?}"),
    }
}

/// The places of a list in the order in which they are read: the condition of a line, and then its steps.
fn places(lines: &[Line]) -> Vec<At> {
    fn of(line: &Line, at: At, out: &mut Vec<At>) {
        let (step, at) = match behind(&line.step) {
            Some(i) => {
                out.push(at);
                (&line.step.parts()[i], At { behind: true, ..at })
            }
            None => (&line.step, at),
        };
        match step {
            Term::Node("steps", parts) => {
                out.extend((0..parts[0].parts().len()).map(|n| At { nth: Some(n), ..at }))
            }
            _ => out.push(at),
        }
    }
    let mut out = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let at = At { line: i, inner: None, behind: false, nth: None };
        match line.step.is(SEVERAL) {
            true => line
                .body
                .iter()
                .enumerate()
                .for_each(|(n, inner)| of(inner, At { inner: Some(n), ..at }, &mut out)),
            false => of(line, at, &mut out),
        }
    }
    out
}

fn line_at(lines: &mut [Line], at: At) -> &mut Line {
    let line = &mut lines[at.line];
    match at.inner {
        Some(n) => &mut line.body[n],
        None => line,
    }
}

fn step_at(lines: &mut [Line], at: At) -> &mut Term {
    let mut term = &mut line_at(lines, at).step;
    if at.behind {
        let i = behind(term).expect("a step behind a condition");
        term = part_of(term, i);
    }
    match at.nth {
        Some(n) => part_of(part_of(term, 0), n),
        None => term,
    }
}

fn var(name: &str) -> Term {
    Term::node("var", vec![Term::word(name)])
}

fn call(name: &str, args: Vec<Term>) -> Term {
    Term::node("call", vec![Term::word(name), Term::List(args)])
}

fn value_of(completion: &Term) -> Term {
    Term::node("field", vec![completion.clone(), Term::word("Value")])
}

fn is_a_throw(completion: &Term) -> Term {
    Term::node(
        "isa",
        vec![
            completion.clone(),
            Term::node("tcompletion", vec![Term::word("throw"), Term::node("tany", vec![])]),
        ],
    )
}

fn steps(all: Vec<Term>) -> Term {
    Term::node("steps", vec![Term::List(all)])
}

fn has(term: &Term, heads: &[&str]) -> bool {
    matches!(term, Term::Node(head, _) if heads.contains(head))
        || term.parts().iter().any(|part| has(part, heads))
}

/// Whether a step asks whether the steps in front of it were aborted.
fn has_aborted(term: &Term) -> bool {
    matches!(term, Term::Node("pred", parts) if parts[0].text() == "aborted")
        || term.parts().iter().any(has_aborted)
}

/// The value that a step computes, if it does: “set _x_ to 0” has no result to speak of.
fn computed(step: &Term) -> Option<&Term> {
    let value = match step {
        Term::Node("let" | "set" | "lets", parts) => &parts[1],
        Term::Node("perform", parts) => &parts[0],
        _ => return None,
    };
    has(value, &["call", "apply", "sdo", "prim"]).then_some(value)
}

/// The completion of a value: what a `?` in it returns stays in it.
fn completion_of(value: &Term) -> Result<Term> {
    let plain = match value {
        Term::Node("try" | "bang", parts) => &parts[0],
        other => other,
    };
    if matches!(plain, Term::Node("call" | "apply", _)) && !has(plain, &["try"]) {
        return Ok(call("Completion", vec![plain.clone()]));
    }
    ensure!(
        !has(value, &["closure"]),
        "something else in the step before can throw than what has the steps under it"
    );
    let inline =
        crate::parse::inline(Term::List(vec![Term::node("return", vec![value.clone()])]), Term::List(vec![]));
    Ok(call("Completion", vec![call(crate::lean::RUN_STEPS, vec![inline])]))
}

/// What a term says, with what it is about put in.
fn answered(term: &Term, about: &About) -> Term {
    match term {
        Term::Node("pred" | "prim", parts) if parts[0].text() == "threw" => {
            is_a_throw(about.completion.as_ref().expect("asked for"))
        }
        Term::Node("prim" | "pred", parts) if parts[0].text() == "exception" => {
            value_of(about.completion.as_ref().expect("asked for"))
        }
        Term::Node("prim" | "pred", parts) if parts[0].text() == "result" => {
            about.result.clone().expect("asked for")
        }
        Term::Node("prim" | "pred", parts) if parts[0].text() == "target" => {
            about.target.clone().expect("asked for")
        }
        Term::Node("pred", parts) if parts[0].text() == "aborted" => {
            Term::node("is", vec![about.aborted.clone().expect("asked for"), Term::node("true", vec![])])
        }
        Term::Node(head, parts) => Term::Node(head, parts.iter().map(|part| answered(part, about)).collect()),
        Term::List(parts) => Term::List(parts.iter().map(|part| answered(part, about)).collect()),
        other => other.clone(),
    }
}

/// Steps that run before a list, which the others do not count.
fn in_front(lines: &mut Vec<Line>, step: Term) {
    match lines.last_mut() {
        Some(last) if last.step.is(BEFORE) => last.body.push(Line::of(step)),
        _ => lines.push(Line { label: None, step: Term::node(BEFORE, vec![]), body: vec![Line::of(step)] }),
    }
}

/// Goes over an algorithm.
struct Settling {
    /// The aliases that it has made.
    made: BTreeSet<String>,
    /// The lines that say something of a step that is not there, by their places, when they are only looked for.
    wrong: Option<Vec<Vec<usize>>>,
}

impl Settling {
    fn alias(&mut self, place: &str) -> Term {
        let name = (1..).map(|n| {
            if n == 1 { format!("what step {place} gives") } else { format!("what step {place} gives, {n}") }
        });
        let name = name.into_iter().find(|name| self.made.insert(name.clone())).expect("numbers do not end");
        var(&name)
    }

    /// What a step at `at` asks about: the step before, which changes for it, or what the one before it asked about.
    fn about(
        &mut self,
        lines: &mut Vec<Line>,
        asked: &Asked,
        before: Option<At>,
        known: &About,
        (path, first): (&[usize], usize),
    ) -> Result<About> {
        let one = before.filter(|at| computed(step_at(lines, *at)).is_some());
        ensure!(!asked.target || known.target.is_some(), "nothing before it sets something");
        ensure!(!asked.aborted || known.aborted.is_some(), "no steps in front of it can be aborted");
        if let Some(at) = one
            && (asked.threw || asked.result)
        {
            let place = path
                .iter()
                .copied()
                .chain([first + at.line])
                .map(|n| n.to_string())
                .collect::<Vec<_>>()
                .join(".");
            let is_sure = !at.behind && !is_else(&line_at(lines, at).step);
            let step = step_at(lines, at);
            let (about, made) = match (&*step, asked.threw) {
                (Term::Node(head, parts), true) => {
                    let it = self.alias(&place);
                    let first = Term::node(
                        "let",
                        vec![
                            Term::word(it.parts()[0].text()),
                            completion_of(computed(step).expect("just seen"))?,
                        ],
                    );
                    let mut all = vec![first];
                    if *head != "perform" {
                        let gets = Term::Node(head, vec![parts[0].clone(), value_of(&it)]);
                        all.push(Term::node("ifthen", vec![Term::node("not", vec![is_a_throw(&it)]), gets]));
                    }
                    (
                        About {
                            result: Some(value_of(&it)),
                            completion: Some(it.clone()),
                            target: known.target.clone(),
                            aborted: known.aborted.clone(),
                        },
                        Some((it, steps(all))),
                    )
                }
                (Term::Node("perform", parts), false) => {
                    let it = self.alias(&place);
                    let step = Term::node("let", vec![Term::word(it.parts()[0].text()), parts[0].clone()]);
                    (
                        About {
                            completion: None,
                            result: Some(it.clone()),
                            target: known.target.clone(),
                            aborted: known.aborted.clone(),
                        },
                        Some((it, step)),
                    )
                }
                (Term::Node("let", parts), false) => (
                    About {
                        completion: None,
                        result: Some(var(parts[0].text())),
                        target: known.target.clone(),
                        aborted: known.aborted.clone(),
                    },
                    None,
                ),
                (Term::Node("set", parts), false) => (
                    About {
                        completion: None,
                        result: Some(parts[0].clone()),
                        target: known.target.clone(),
                        aborted: known.aborted.clone(),
                    },
                    None,
                ),
                // “Let _a_ and _b_ be the result of …. If this returns failure, …”: they are what is in a list.
                (Term::Node("lets", parts), false) => {
                    let it = self.alias(&place);
                    let first = Term::node("let", vec![Term::word(it.parts()[0].text()), parts[1].clone()]);
                    let is_a_list =
                        Term::node("isa", vec![it.clone(), Term::node("tname", vec![Term::word("List")])]);
                    let gets = Term::node(
                        "ifthen",
                        vec![is_a_list, Term::node("lets", vec![parts[0].clone(), it.clone()])],
                    );
                    (
                        About {
                            completion: None,
                            result: Some(it.clone()),
                            target: known.target.clone(),
                            aborted: known.aborted.clone(),
                        },
                        Some((it, steps(vec![first, gets]))),
                    )
                }
                _ => bail!("the step before computes nothing"),
            };
            if let Some((it, changed)) = made {
                *step = changed;
                if !is_sure {
                    in_front(
                        lines,
                        Term::node(
                            "let",
                            vec![
                                Term::word(it.parts()[0].text()),
                                Term::node("enum", vec![Term::word("unused")]),
                            ],
                        ),
                    );
                }
            }
            return Ok(about);
        }
        ensure!(
            !(asked.threw || asked.exception) || known.completion.is_some(),
            "nothing before it says what throws"
        );
        ensure!(!asked.result || known.result.is_some(), "nothing before it has a result");
        ensure!(!asked.target || known.target.is_some(), "nothing before it sets something");
        Ok(known.clone())
    }

    /// Goes over a list of steps, the first of which is the step `first` at `path`.
    fn list(&mut self, lines: &mut Vec<Line>, outer: &About, path: &[usize], first: usize) -> Result<()> {
        let mut known = outer.clone();
        // Every series that can be aborted has an alias for whether it was.
        for (i, line) in lines.iter_mut().enumerate() {
            if let Term::Node("abortwhen", parts) = &mut line.step
                && parts.len() == 1
            {
                let place = path
                    .iter()
                    .copied()
                    .chain([first + i])
                    .map(|n| n.to_string())
                    .collect::<Vec<_>>()
                    .join(".");
                let alias = format!("whether step {place} was aborted");
                self.made.insert(alias.clone());
                parts.push(Term::word(alias));
            }
        }
        let mut before: Option<At> = None;
        // The step before an “if”, for the “otherwise” after it.
        let mut chain: (Option<At>, About) = (None, outer.clone());
        let mut names: Vec<(At, String, Term)> = Vec::new();
        // The line whose condition is about the step before it.
        let mut about_before = None;
        let all = places(lines);
        for (i, &at) in all.iter().enumerate() {
            let is_first = i == 0 || (all[i - 1].line, all[i - 1].inner) != (at.line, at.inner);
            let step = line_at(lines, at).step.clone();
            let is_condition =
                !at.behind && behind(&step).is_some() || matches!(step, Term::Node("if" | "elseif", _));
            if is_first {
                // “the subsequent step can be annotated to run if aborted”
                let one_before = at
                    .line
                    .checked_sub(1)
                    .filter(|_| at.inner.is_none_or(|n| n == 0))
                    .map(|line| &lines[line].step);
                known.aborted = match one_before {
                    Some(Term::Node("abortwhen", parts)) => Some(var(parts[1].text())),
                    Some(before) if is_else(&step) || has_aborted(before) => {
                        known.aborted.take().or(chain.1.aborted.clone())
                    }
                    _ => None,
                };
                chain.1.aborted.clone_from(&known.aborted);
                match is_else(&step) {
                    true => (before, known) = chain.clone(),
                    false => chain = (before, known.clone()),
                }
            }
            let mut asked = Asked::default();
            match behind(&step) {
                Some(n) if !at.behind => step
                    .parts()
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != n)
                    .for_each(|(_, part)| Asked::of(part, &mut asked)),
                _ => Asked::of(step_at(lines, at), &mut asked),
            }
            if asked.any() {
                // “If the value of _x_ is not null, set _y_ to that value.” is about the value in the condition, and not about the step before.
                let condition = behind(&step).filter(|_| at.behind).map(|n| {
                    step.parts()
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| *i != n)
                        .any(|(_, part)| has(part, &["call"]))
                });
                let is_ambiguous = asked.result
                    && condition == Some(true)
                    && before.is_none_or(|before| before.line != at.line || !before.behind)
                    && !{
                        let mut of_condition = Asked::default();
                        let n = behind(&step).expect("it is behind one");
                        step.parts()
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| *i != n)
                            .for_each(|(_, part)| Asked::of(part, &mut of_condition));
                        of_condition.any()
                    };
                let about = if is_ambiguous {
                    Err(anyhow::anyhow!("its condition computes something as well"))
                } else {
                    self.about(lines, &asked, before, &known, (path, first))
                };
                match about {
                    Ok(about) => known = about,
                    Err(why) => {
                        let place: Vec<usize> = path.iter().copied().chain([first + at.line]).collect();
                        match &mut self.wrong {
                            Some(wrong) => wrong.push(place),
                            None => bail!(
                                "step {}: {why}",
                                place.iter().map(usize::to_string).collect::<Vec<_>>().join(".")
                            ),
                        }
                        continue;
                    }
                }
                // What stands behind the condition is asked by itself.
                match behind(&step).filter(|_| !at.behind) {
                    Some(n) => {
                        let term = &mut line_at(lines, at).step;
                        for i in (0..term.parts().len()).filter(|i| *i != n) {
                            let part = part_of(term, i);
                            *part = answered(part, &known);
                        }
                    }
                    None => {
                        let term = step_at(lines, at);
                        *term = answered(term, &known);
                    }
                }
                if let Some(name) = asked.name.clone() {
                    names.push((at, name, value_of(known.completion.as_ref().expect("it was asked for"))));
                }
            }
            // What it sets, for “set it to” in the next one, also in an “otherwise”.
            let sets = match step_at(lines, at) {
                Term::Node("set", parts) => Some(parts[0].clone()),
                Term::Node("let", parts) => Some(var(parts[0].text())),
                _ => None,
            };
            if let Some(target) = sets {
                known.target = Some(target.clone());
                chain.1.target = Some(target);
            }
            if is_condition {
                chain.1 = known.clone();
                about_before = asked.any().then_some((at.line, at.inner));
            } else {
                before = Some(at);
            }
            // The steps under the line, and what the next line can still ask for.
            let is_last = all.get(i + 1).is_none_or(|next| (next.line, next.inner) != (at.line, at.inner));
            if is_last {
                let mut asked = Asked::default();
                Asked::of(&step, &mut asked);
                if !asked.any() && !is_else(&step) {
                    known = About { target: known.target.clone(), ..outer.clone() };
                }
                // “For each _x_ of _xs_, do it. If this throws an exception, …”: what a loop on the line does is done many times, and no step
                // after it can be about one of them.
                if has(&step, &["foreachdo"]) {
                    (before, known) = (None, outer.clone());
                    chain = (None, outer.clone());
                }
                // “If this throws an exception, report it. If it returned false, …” is about the same step twice.
                if about_before == Some((at.line, at.inner)) {
                    before = None;
                }
                let path: Vec<usize> = path.iter().copied().chain([first + at.line]).collect();
                let line = line_at(lines, at);
                let mut body = std::mem::take(&mut line.body);
                let (path, first) = match &line.step {
                    Term::Node(FOLLOWING, parts) => place_of(parts).context("the place of some steps")?,
                    _ => (path, 1),
                };
                self.list(&mut body, &known, &path, first)?;
                line_at(lines, at).body = body;
            }
        }
        for (at, name, value) in names {
            let line = line_at(lines, at);
            let first = Term::node("let", vec![Term::word(name), value]);
            match behind(&line.step) {
                Some(n) => {
                    let step = part_of(&mut line.step, n);
                    *step = steps(vec![first, step.clone()]);
                }
                None => in_front(&mut line.body, first),
            }
        }
        Ok(())
    }
}

/// Whether some steps, or those under them, have `rest()`.
fn has_the_rest(lines: &[Line]) -> bool {
    lines.iter().any(|line| has(&line.step, &["rest"]) || has_the_rest(&line.body))
}

/// Whether nothing runs after a step, as after “Return _x_.”
fn ends_all(step: &Term) -> bool {
    match step {
        Term::Node("steps", parts) => parts[0].parts().last().is_some_and(ends_all),
        step => step.is("return") || step.is("throw"),
    }
}

/// Whether some `rest()` is in a part of a step with one of these heads.
fn has_the_rest_in(step: &Term, heads: &[&str]) -> bool {
    matches!(step, Term::Node(head, _) if heads.contains(head)) && has(step, &["rest"])
        || step.parts().iter().any(|part| has_the_rest_in(part, heads))
}

/// Give each `rest()` the steps after its line: a closure with them.
///
/// `after` are the steps that run when the list is done, if there is nothing else that it is in: “If _c_, then: Return _p_ and perform the
/// remaining steps in parallel.” is about those after the whole “if” too. They stay where they are, for the other case, and the closure has a
/// copy of them. The first of the lines is the step `first` of the list at `path`.
fn take_the_rest(lines: &mut Vec<Line>, after: Option<&[Line]>, path: &[usize], first: usize) -> Result<()> {
    fn closure(term: &mut Term, found: &mut usize) {
        if let Term::Node("rest", params) = term {
            *found += 1;
            *term = Term::node("closure", vec![params[0].clone(), Term::List(vec![])]);
            return;
        }
        if let Term::Node(_, parts) | Term::List(parts) = term {
            parts.iter_mut().for_each(|part| closure(part, found));
        }
    }
    // The steps from a line on, as they are in the text, and those after the list.
    let rest_from = |lines: &[Line], from: usize| -> Vec<Line> {
        let own = &lines[from..];
        let own = (!own.is_empty()).then(|| following(path, first + from, own.to_vec()));
        own.into_iter().chain(after.unwrap_or_default().iter().cloned()).collect()
    };
    let mut i = 0;
    while i < lines.len() {
        // What follows an “if” is behind its last “otherwise”.
        let next = (i + 1..lines.len()).find(|&n| !is_else(&lines[n].step)).unwrap_or(lines.len());
        if has(&lines[i].step, &["rest"]) {
            ensure!(
                after.is_some(),
                "`rest()` is for the steps after a line of the whole algorithm, and not of a list inside"
            );
            ensure!(lines[i].body.is_empty(), "`rest()` and steps under its line");
            ensure!(
                !has_the_rest_in(&lines[i].step, &["foreachdo", "whiledo"]),
                "`rest()` in a loop on its line"
            );
            ensure!(
                !has_the_rest_in(&lines[i].step, &["ifthenelse"]),
                "`rest()` in an “if” with its “else” on one line"
            );
            let does = behind(&lines[i].step);
            let is_behind = does.is_some();
            let rest = rest_from(lines, if is_behind { next } else { i + 1 });
            // Behind a condition nobody else runs the steps after it only when the case ends here.
            let goes_on = if is_behind { !rest.is_empty() } else { !after.unwrap_or_default().is_empty() };
            let step = does.map_or(&lines[i].step, |n| &lines[i].step.parts()[n]);
            ensure!(
                !goes_on || ends_all(step),
                "`rest()` behind a condition, and then the same steps again: no “return” ends the case"
            );
            let mut body = Vec::new();
            for (n, mut one) in rest.iter().cloned().enumerate() {
                let Term::Node(FOLLOWING, parts) = &one.step else { unreachable!("they are made here") };
                let (place, first) = place_of(parts).context("the place of the steps")?;
                // They can have such words of their own, which are about all that comes after them. Nothing comes after a “return”.
                let is_the_end = one.body.last().is_some_and(|line| ends_all(&line.step));
                take_the_rest(&mut one.body, Some(&rest[n + 1..]), &place, first)?;
                body.push(one);
                if is_the_end {
                    break;
                }
            }
            if body.is_empty() {
                body.push(Line::of(Term::node(
                    "return",
                    vec![Term::node("enum", vec![Term::word("unused")])],
                )));
            }
            let mut found = 0;
            closure(&mut lines[i].step, &mut found);
            ensure!(found == 1, "two times `rest()` in a step");
            lines[i].body = body;
            // Without a condition nothing else runs them.
            if !is_behind {
                lines.truncate(i + 1);
                return Ok(());
            }
            i += 1;
            continue;
        }
        // The sentences of a step are in the list around it.
        ensure!(
            !lines[i].step.is(SEVERAL) || lines[i].body.iter().all(|inner| !has(&inner.step, &["rest"])),
            "`rest()` in one of several sentences"
        );
        if has_the_rest(&lines[i].body) {
            let is_block =
                matches!(lines[i].step, Term::Node("if" | "elseif" | "else", _)) && after.is_some();
            let inner = match has(&lines[i].step, &["closure"]) {
                true => Some(vec![]),
                false => is_block.then(|| rest_from(lines, next)),
            };
            let here: Vec<usize> = path.iter().copied().chain([first + i]).collect();
            take_the_rest(&mut lines[i].body, inner.as_deref(), &here, 1)?;
        }
        i += 1;
    }
    Ok(())
}

/// The lines with `rest()` where the steps after them are not those of a whole algorithm or closure.
fn rest_elsewhere(lines: &[Line], is_whole: bool, path: &[usize], out: &mut Vec<Vec<usize>>) {
    for (i, line) in lines.iter().enumerate() {
        let path: Vec<usize> = path.iter().copied().chain([i + 1]).collect();
        let is_in_several =
            line.step.is(SEVERAL) && line.body.iter().any(|inner| has(&inner.step, &["rest"]));
        if is_in_several || has(&line.step, &["rest"]) && (!is_whole || !line.body.is_empty()) {
            out.push(path);
        } else {
            let goes_on = is_whole && matches!(line.step, Term::Node("if" | "elseif" | "else", _));
            rest_elsewhere(&line.body, goes_on || has(&line.step, &["closure"]), &path, out);
        }
    }
}

/// `earlier set x = e` belongs to the last step in front of it that gives _x_ a value. Its own line says nothing more. That step has to be in the
/// same list: behind one that is under a condition or in a loop, _x_ can still have the value of another step, which would stay as it is. The
/// places of those for which there is no such step.
fn say_earlier(lines: &mut [Line], path: &[usize], wrong: &mut Vec<Vec<usize>>) {
    for i in 0..lines.len() {
        let place: Vec<usize> = path.iter().copied().chain([i + 1]).collect();
        say_earlier(&mut lines[i].body, &place, wrong);
        let Term::Node("earlier", parts) = &lines[i].step else { continue };
        let set = parts[0].clone();
        let gives = |line: &Line| match (&line.step, &set) {
            (Term::Node("let", own), Term::Node("set", parts)) => parts[0] == var(own[0].text()),
            (Term::Node("set", own), Term::Node("set", parts)) => parts[0] == own[0],
            _ => false,
        };
        let name = &set.parts()[0];
        match lines[..i].iter().rposition(|line| may_give(line, name)).filter(|at| gives(&lines[*at])) {
            Some(at) => {
                lines[at].step = steps(vec![lines[at].step.clone(), set]);
                lines[i].step = Term::node("note", vec![Term::word("It is said of an earlier step.")]);
            }
            None => wrong.push(place),
        }
    }
}

/// Whether a line, or a step under it, can give a name a value.
fn may_give(line: &Line, name: &Term) -> bool {
    given_by(&line.step).iter().any(|given| *name == var(given))
        || line.body.iter().any(|inner| may_give(inner, name))
}

/// The steps with `#following()`, each with the place of the next one that makes a closure and gives it a name. Those that have none go to `wrong`.
fn procedures(
    all: &[Line],
    lines: &[Line],
    path: &[usize],
    waiting: &mut Vec<Vec<usize>>,
    out: &mut Vec<Procedure>,
    wrong: &mut Vec<Vec<usize>>,
) {
    for (i, line) in lines.iter().enumerate() {
        let place: Vec<usize> = path.iter().copied().chain([i + 1]).collect();
        let is_one = |line: &Line| has_prim(&line.step, "following");
        if is_one(line) {
            waiting.push(place.clone());
        } else if let Term::Node("let", parts) = &line.step
            && parts[1].is("closure")
            && !waiting.is_empty()
        {
            let name = parts[0].text().to_string();
            // The steps behind a condition or in a loop do not always run, and the closure would not always be there.
            let is_always = |call: &Vec<usize>| {
                let same = call.iter().zip(&place).take_while(|(a, b)| a == b).count();
                (same + 1..call.len()).all(|end| found_at(all, &call[..end]).step.is("parts"))
            };
            let (calls, others) = std::mem::take(waiting).into_iter().partition(is_always);
            out.push(Procedure { calls, at: place.clone(), name });
            wrong.extend(others);
        }
        if has(&line.step, &["closure"]) {
            // The steps of a closure run at another time.
            let mut own = Vec::new();
            procedures(all, &line.body, &place, &mut own, out, wrong);
            wrong.append(&mut own);
        } else if line.step.is(SEVERAL) && line.body.iter().any(is_one) {
            wrong.push(place);
        } else {
            procedures(all, &line.body, &place, waiting, out, wrong);
        }
    }
}

/// A closure that steps in front of it call: the places of the calls, that of the closure, and its name.
struct Procedure {
    calls: Vec<Vec<usize>>,
    at: Vec<usize>,
    name: String,
}

fn has_prim(term: &Term, name: &str) -> bool {
    matches!(term, Term::Node("prim", parts) if parts[0].text() == name)
        || term.parts().iter().any(|part| has_prim(part, name))
}

fn with_prim(term: &Term, name: &str, value: &Term) -> Term {
    match term {
        Term::Node("prim", parts) if parts[0].text() == name => value.clone(),
        Term::Node(head, parts) => {
            Term::Node(head, parts.iter().map(|part| with_prim(part, name, value)).collect())
        }
        Term::List(parts) => Term::List(parts.iter().map(|part| with_prim(part, name, value)).collect()),
        other => other.clone(),
    }
}

/// The line at a place, which is there.
fn found_at<'l>(lines: &'l [Line], place: &[usize]) -> &'l Line {
    let (first, rest) = place.split_first().expect("a place has a number");
    if rest.is_empty() { &lines[first - 1] } else { found_at(&lines[first - 1].body, rest) }
}

/// The same, to change it.
fn at_place<'l>(lines: &'l mut [Line], place: &[usize]) -> &'l mut Line {
    let (first, rest) = place.split_first().expect("a place has a number");
    let line = &mut lines[first - 1];
    if rest.is_empty() { line } else { at_place(&mut line.body, rest) }
}

/// Make each closure that the steps before it call where the first of them does. The places of those that nothing follows.
fn say_procedures(lines: &mut [Line]) -> Vec<Vec<usize>> {
    let (mut waiting, mut found, mut wrong) = (Vec::new(), Vec::new(), Vec::new());
    procedures(lines, lines, &[], &mut waiting, &mut found, &mut wrong);
    wrong.append(&mut waiting);
    for Procedure { calls, at, name } in found.into_iter().filter(|found| !found.calls.is_empty()) {
        let said = Line::of(Term::node("note", vec![Term::word("It is said for an earlier step.")]));
        let made = std::mem::replace(at_place(lines, &at), said);
        let (last, list) = at.split_last().expect("a place has a number");
        for call in &calls {
            let line = at_place(lines, call);
            line.step = with_prim(&line.step, "following", &var(&name));
        }
        let first = at_place(lines, &calls[0]);
        let own = Line { label: None, step: first.step.clone(), body: std::mem::take(&mut first.body) };
        first.step = Term::node(SEVERAL, vec![]);
        first.body = vec![following(list, *last, vec![made]), own];
    }
    wrong
}

/// Put in what the words about the step before and the steps after stand for.
pub fn settle(lines: &mut Vec<Line>) -> Result<()> {
    let mut wrong = say_procedures(lines);
    ensure!(wrong.is_empty(), "no step behind {wrong:?} has the procedure that it calls");
    say_earlier(lines, &[], &mut wrong);
    ensure!(wrong.is_empty(), "no step in front of {wrong:?} gives the value that it is about");
    take_the_rest(lines, Some(&[]), &[], 1)?;
    Settling { made: BTreeSet::new(), wrong: None }.list(lines, &About::default(), &[], 1)
}

/// The places of the lines that say something of a step that is not in front of them.
pub fn unanswered(lines: &[Line]) -> Vec<Vec<usize>> {
    let mut settling = Settling { made: BTreeSet::new(), wrong: Some(vec![]) };
    let mut lines = lines.to_vec();
    let wrong = settling.wrong.as_mut().expect("just made");
    wrong.extend(say_procedures(&mut lines));
    say_earlier(&mut lines, &[], wrong);
    rest_elsewhere(&lines, true, &[], settling.wrong.as_mut().expect("just made"));
    match settling.list(&mut lines, &About::default(), &[], 1).context("only looked for") {
        Ok(()) => settling.wrong.unwrap_or_default(),
        Err(_) => (1..=lines.len()).map(|n| vec![n]).collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::file::{self, Item};
    use crate::print;

    fn steps_of(text: &str) -> Vec<Line> {
        let text: String = text.lines().map(|line| format!("    {line}\n")).collect();
        let clauses = file::parse(&format!("clause a\n\n  operation A(x, y)\n{text}")).expect("it reads");
        let Item::Algorithm(_, lines) = &clauses[0].items[0] else { panic!("an algorithm") };
        lines.clone()
    }

    fn shown(lines: &[Line], depth: usize, out: &mut String) {
        for line in lines {
            *out += &format!("{}{}\n", "  ".repeat(depth), print::step(&line.step));
            shown(&line.body, depth + 1, out);
        }
    }

    /// spec 010 FR2, spec 020 FR1: “If this throws an exception”, “that exception” and “the result” are about the step before, also behind a
    /// condition, and an “otherwise” is about the same one.
    #[test]
    fn words_about_the_step_before_get_what_they_mean() {
        for (steps, expected) in [
            (
                "let z = ? Op(x)\nif #threw() then let z = false\nreturn z",
                "let what step 1 gives = Completion(Op(x)); if what step 1 gives is not a throw then let z = what step 1 gives.[[Value]]\n\
                 if what step 1 gives is a throw then let z = false\nreturn z\n",
            ),
            (
                "perform Op(x)\nif #result() is 0 then set y = null\nelse set y = #result()\nreturn y",
                "let what step 1 gives = Op(x)\nif what step 1 gives is 0 then set y = null\nelse set y = what step 1 gives\nreturn y\n",
            ),
            (
                "if x is null then set y = ? Op(x)\nif #threw(e) then\n  perform Report(e)\n  return #exception()",
                "if x is null then let what step 1 gives = Completion(Op(x)); if what step 1 gives is not a throw then set y = what step 1 gives.[[Value]]\n\
                 if what step 1 gives is a throw then\n  perform Report(e)\n  return what step 1 gives.[[Value]]\n  before the first step\n    let e = what step 1 gives.[[Value]]\n\
                 before the first step\n  let what step 1 gives = ~unused~\n",
            ),
            ("let z = Op(x)\nreturn #result()", "let z = Op(x)\nreturn z\n"),
            (
                "if x is null then set y.[[n]] = 1\nelse set #target() = 0\nset #target() = y\nreturn y",
                "if x is null then set y.[[n]] = 1\nelse set y.[[n]] = 0\nset y.[[n]] = y\nreturn y\n",
            ),
            (
                "set x.[[n]] = x.[[n]] + 1; let z = #result()\nreturn z",
                "set x.[[n]] = x.[[n]] + 1; let z = x.[[n]]\nreturn z\n",
            ),
            (
                "let (a, b) = Op(x)\nif #result() is ~failure~ then return null\nreturn b",
                "let what step 1 gives = Op(x); if what step 1 gives is a List then let (a, b) = what step 1 gives\n\
                 if what step 1 gives is ~failure~ then return null\nreturn b\n",
            ),
            (
                "for each z in x do perform Op(z); #append(#result(), y)\nreturn y",
                "for each z in x do let what step 1 gives = Op(z); #append(what step 1 gives, y)\nreturn y\n\
                 before the first step\n  let what step 1 gives = ~unused~\n",
            ),
            (
                "if x is null then perform Op(? Get(x)); return #result()\nreturn x",
                "if x is null then let what step 1 gives = Op(? Get(x)); return what step 1 gives\nreturn x\nbefore the first step\n  let what step 1 gives = ~unused~\n",
            ),
            (
                "perform Op(? Get(x))\nif #threw() then return null",
                "let what step 1 gives = Completion(RunSteps(steps(return Op(? Get(x)))))\nif what step 1 gives is a throw then return null\n",
            ),
        ] {
            let mut lines = steps_of(steps);
            settle(&mut lines).unwrap_or_else(|e| panic!("{e:#}\n{steps}"));
            let mut out = String::new();
            shown(&lines, 0, &mut out);
            assert_eq!(out, expected, "{steps}");
        }
    }

    /// spec 020 FR1: “Call the following procedure” is about the closure that the next step makes, also in the list around it, and “User agents may
    /// limit _x_” about the last step that gave _x_ a value.
    #[test]
    fn words_about_other_steps_get_what_they_mean() {
        for (steps, expected) in [
            (
                "in parts\n  let z = x\n  perform #following().(z)\nlet walk = closure(node)\n  perform walk.(node)\nreturn y",
                "in parts\n  let z = x\n  in one step\n    from step 2\n      let walk = closure(node)\n        perform walk.(node)\n    perform walk.(z)\n\
                 note \"It is said for an earlier step.\"\nreturn y\n",
            ),
            (
                "if x is null then\n  let z = 1\n  perform Op(z)\n  earlier set z = Least(z)\nreturn y",
                "if x is null then\n  let z = 1; set z = Least(z)\n  perform Op(z)\n  note \"It is said of an earlier step.\"\nreturn y\n",
            ),
        ] {
            let mut lines = steps_of(steps);
            assert_eq!(unanswered(&lines), Vec::<Vec<usize>>::new(), "{steps}");
            settle(&mut lines).unwrap_or_else(|e| panic!("{e:#}\n{steps}"));
            let mut out = String::new();
            shown(&lines, 0, &mut out);
            assert_eq!(out, expected, "{steps}");
        }
        for (steps, place) in [
            ("perform #following().(x)\nreturn y", vec![1]),
            // The one that is made later is another step's: this one runs at another time.
            (
                "let f = closure()\n  perform #following().(x)\nlet g = closure()\n  return x\nreturn f",
                vec![1, 1],
            ),
            ("let g = closure()\n  return x\nperform #following().(x)", vec![2]),
            (
                "if x is null then\n  perform #following().(x)\nlet g = closure()\n  return x\nreturn g",
                vec![1, 1],
            ),
            (
                "for each z in x\n  perform #following().(z)\nlet g = closure()\n  return x\nreturn g",
                vec![1, 1],
            ),
            ("if x is null then\n  let z = 1\nearlier set z = Least(z)", vec![2]),
            // A step between the two gives it a value too, but not always: what the first one gave would stay as it is.
            ("let z = 1\nif x is null then set z = 2\nperform Op(z)\nearlier set z = Least(z)", vec![4]),
            ("let z = 1\nif x is null then\n  set z = 2\nperform Op(z)\nearlier set z = Least(z)", vec![4]),
            ("let z = 1\nfor each y in x\n  set z = y\nperform Op(z)\nearlier set z = Least(z)", vec![4]),
            ("let z = 1\nlet f = closure()\n  set z = 2\nperform f.()\nearlier set z = Least(z)", vec![4]),
            (
                "let z = 1\nif x is null then let (y, z) = Op(x)\nperform Op(z)\nearlier set z = Least(z)",
                vec![4],
            ),
            ("let z = 1\nlet (z, y) = Op(x)\nperform Op(z)\nearlier set z = Least(z)", vec![4]),
            (
                "let z = 1\nlet y = ? Op(x) or jump to \"end\" with z\nearlier set z = Least(z)\n[end] return z",
                vec![3],
            ),
            ("let z = 1\nfor each (y, z) in x\n  perform Op(z)\nearlier set z = Least(z)", vec![3]),
        ] {
            assert_eq!(unanswered(&steps_of(steps)), [place], "{steps}");
            assert!(settle(&mut steps_of(steps)).is_err(), "{steps}");
        }
    }

    /// spec 020 FR1, spec 002 FR13: words about a step that is not there, or that calls nothing, are refused.
    #[test]
    fn words_about_no_step_are_refused() {
        for (steps, place) in [
            ("if #threw() then return null", vec![1]),
            ("perform Op(x)\nset y = 0\nif #result() is 0 then return null", vec![3]),
            ("perform Op(x)\nif #threw() then return null\nset y = 0\nreturn #exception()", vec![4]),
            ("if x is null then\n  perform Op(x)\nif #threw() then return null", vec![2]),
            ("if x is null then\n  return #result()", vec![1, 1]),
            ("if x is null then perform Op(x)\nelse set #target() = 0", vec![2]),
            ("perform Op(x)\nif Op(y) is not null then set y = #result()", vec![2]),
            ("for each z in x do perform Op(z)\nif #threw() then return null", vec![2]),
            ("for each z in x do perform Op(z); #append(#result(), y)\nreturn #result()", vec![2]),
            ("for each z in x do set z.[[n]] = 1\nset #target() = 0", vec![2]),
        ] {
            assert!(settle(&mut steps_of(steps)).is_err(), "{steps}");
            assert_eq!(unanswered(&steps_of(steps)), [place], "{steps}");
        }
        assert!(unanswered(&steps_of("perform Op(x)\nif #threw() then return #exception()")).is_empty());
    }

    /// The steps after `settle`, as they are shown.
    fn settled(steps: &str) -> String {
        let mut lines = steps_of(steps);
        settle(&mut lines).unwrap_or_else(|e| panic!("{e:#}\n{steps}"));
        let mut out = String::new();
        shown(&lines, 0, &mut out);
        out
    }

    /// spec 020 FR1: “perform the remaining steps in parallel” (Payment Request §3.3) takes the steps after it, which keep their numbers. Nothing
    /// else runs them.
    #[test]
    fn the_remaining_steps_are_a_closure() {
        assert_eq!(
            settled(
                "let z = Op(x)\nperform InParallel(rest()); return z\nperform Op(z)\nif #result() is 0 then return y\nreturn y"
            ),
            "let z = Op(x)\nperform InParallel(closure()); return z\n  from step 3\n    let what step 3 gives = Op(z)\n    \
             if what step 3 gives is 0 then return y\n    return y\n"
        );
        // There can be none, and one of them can have such words of its own.
        assert_eq!(
            settled("perform InParallel(rest()); return x\nset x = 1\nperform InParallel(rest())"),
            "perform InParallel(closure()); return x\n  from step 2\n    set x = 1\n    perform InParallel(closure())\n      return ~unused~\n"
        );
    }

    /// spec 020 FR1: behind a condition the steps after an “if” also run where the condition is false. They stay where they are, and the closure
    /// has a copy of them behind those of its own list.
    #[test]
    fn the_remaining_steps_run_without_the_condition_too() {
        assert_eq!(
            settled(
                "if x is null then perform InParallel(rest()); return x\nelse set x = 0\nset y = x\nreturn y"
            ),
            "if x is null then perform InParallel(closure()); return x\n  from step 3\n    set y = x\n    return y\n\
             else set x = 0\nset y = x\nreturn y\n"
        );
        assert_eq!(
            settled(
                "let z = Op(x)\nif x is null then\n  perform InParallel(rest()); return x\n  set x = y\nset y = z\nreturn x"
            ),
            "let z = Op(x)\nif x is null then\n  perform InParallel(closure()); return x\n    from step 2.2\n      set x = y\n    \
             from step 3\n      set y = z\n      return x\nset y = z\nreturn x\n"
        );
        // An “if” in another one: first come the steps between them, and then those after both. After a “return” comes nothing.
        assert_eq!(
            settled(
                "if x is null then\n  if y is null then\n    perform InParallel(rest()); return x\n    set x = 1\n  set x = 2\nset x = 3\nreturn x"
            ),
            "if x is null then\n  if y is null then\n    perform InParallel(closure()); return x\n      from step 1.1.2\n        set x = 1\n      \
             from step 1.2\n        set x = 2\n      from step 2\n        set x = 3\n        return x\n  set x = 2\nset x = 3\nreturn x\n"
        );
        // Such words at the end of a list are about the steps after the “if” too, though nothing else comes to them from there.
        assert_eq!(
            settled(
                "if x is null then\n  perform InParallel(rest()); return x\n  perform Later(rest()); return y\nset y = 0\nreturn y"
            ),
            "if x is null then\n  perform InParallel(closure()); return x\n    from step 1.2\n      perform Later(closure()); return y\n        \
             from step 2\n          set y = 0\n          return y\nset y = 0\nreturn y\n"
        );
        assert_eq!(
            settled("if x is null then\n  perform InParallel(rest()); return x\n  return 0\nreturn x"),
            "if x is null then\n  perform InParallel(closure()); return x\n    from step 1.2\n      return 0\nreturn x\n"
        );
    }

    /// spec 020 FR1, spec 002 FR13: behind a condition the steps that remain stay for the other case, so that a line which goes on after it has
    /// given them away would run them twice.
    #[test]
    fn the_remaining_steps_do_not_run_twice() {
        for steps in [
            "if x is null then perform Later(rest())\nreturn y",
            "if x is null then\n  perform Later(rest())\n  set x = 1\nreturn y",
            "if x is null then set x = 1\nelse perform Later(rest())\nreturn y",
            "if x is null then\n  if y is null then perform Later(rest())\nreturn y",
        ] {
            let error = settle(&mut steps_of(steps)).expect_err(steps).to_string();
            assert!(error.contains("the same steps again"), "{steps}: {error}");
        }
        for steps in [
            "if x is null then perform Later(rest()); return x\nreturn y",
            "if x is null then\n  perform Later(rest()); throw TypeError\nreturn y",
            // Here nothing else comes to them.
            "perform Later(rest())\nreturn y",
            "set x = 1\nif x is null then perform Later(rest())",
        ] {
            assert!(settle(&mut steps_of(steps)).is_ok(), "{steps}");
        }
    }

    /// spec 020 FR1, spec 002 FR13: in a loop, and in one of several sentences, the steps that remain are not those after the line.
    #[test]
    fn the_remaining_steps_are_those_of_a_whole_algorithm() {
        for steps in [
            "for each z in x\n  perform InParallel(rest())\n  return y\nreturn x",
            "in one step\n  perform InParallel(rest())\nreturn x",
        ] {
            assert!(settle(&mut steps_of(steps)).is_err(), "{steps}");
            assert_eq!(unanswered(&steps_of(steps)).len(), 1, "{steps}");
        }
        for (steps, expected) in [
            ("for each z in x do perform InParallel(rest())\nreturn x", "in a loop on its line"),
            ("if x is null then return y else return Later(rest())\nreturn x", "with its “else” on one line"),
        ] {
            assert!(settle(&mut steps_of(steps)).expect_err(steps).to_string().contains(expected), "{steps}");
        }
    }
}
