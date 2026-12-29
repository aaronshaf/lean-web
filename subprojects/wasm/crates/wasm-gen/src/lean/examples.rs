//! Examples of the generated functions, with the results that the source's own evaluator gives. That evaluator is a port of the
//! official tool's, and it shares nothing with the translation to Lean but the source: each example says that the two agree,
//! and the build fails where they do not.
//!
//! The search goes on while something is left that no example has: a choice for one of the arguments (`values`), something that can
//! become of a clause, or a mistake that no example would find (`mutants`). What is left at the end is in [`Examples`], which
//! `gen --coverage` prints.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use anyhow::{Context, Result, anyhow, bail, ensure};
use spectec::env::{DefEntry, Env, Outcome};
use spectec::il::*;
use spectec::subst::Subst;

use super::defining::{defining, defining_type};
use super::exp::{Cx, Fun, Lang, app, infix};
use super::hand;
use super::mutants::{Mutant, mutants};
use super::parameter_type;
use super::types::vars_of_args;
use super::values::{Known, Values};
use crate::source::Source;

/// How many examples a function has at least, if they are found: with a result, and without one.
const WANTED: [usize; 2] = [3, 2];
/// How many arguments are tried for a function without finding anything new, and how many steps of the evaluator it gets at most.
const PATIENCE: usize = 200;
const STEPS: u64 = 10_000_000;
/// How many arguments are tried for a function that needs one that the evaluator cannot compute, and has no example yet.
const HOPELESS: usize = 40;
/// An example that is longer says no more, and takes long to check.
const LONGEST: usize = 2000;
/// How many examples a module has.
const EACH: usize = 250;

/// Something that can become of a clause: its function, its place, and what.
pub type Fate = (Name, usize, Outcome);

#[derive(Default)]
pub struct Examples {
    pub modules: Vec<(String, String)>,
    pub count: usize,
    pub functions: usize,
    /// The functions that have none, each with the reason.
    pub without: Vec<(Name, &'static str)>,
    /// How many things can become of the clauses of the others, and those that no example shows.
    pub fates: usize,
    pub not_seen: Vec<(Fate, String)>,
    /// What no example shows and nothing explains.
    pub errors: Vec<String>,
    /// How many choices there were for their arguments, and those that no example has.
    pub choices: usize,
    pub not_used: Vec<(Name, String)>,
    /// How many single changes of these functions there are where the evaluator can compute them, and those that no example sees.
    pub mutants: usize,
    pub not_found: Vec<(Name, usize, String)>,
}

/// Examples of every function that can be computed. `last` is the module that has all functions.
pub fn examples(lang: &Lang, last: &str, source: &Source) -> Result<Examples> {
    let mut out = Examples::default();
    let mut lines: Vec<String> = Vec::new();
    let funs: BTreeMap<Name, Fun> = lang.funs.borrow().clone();
    let (env, open) = computing(lang);
    let mut seen: BTreeSet<Fate> = BTreeSet::new();
    let mut possible: BTreeSet<Fate> = BTreeSet::new();
    let known = Known::default();
    let hidden = hidden(&env, &unknown(&env, &funs));
    // Why an example cannot show something.
    let reason = |fate @ (x, i, outcome): &Fate| {
        hand::never(x, *i, *outcome).map(str::to_string).or_else(|| why(fate, &hidden))
    };
    for (x, kind) in &funs {
        let def = &lang.types.env.defs[x];
        if def.clauses.is_empty() || !matches!(kind, Fun::Total | Fun::Partial) {
            continue;
        }
        if def.params.iter().any(|p| matches!(p.it, DefP(..))) {
            out.without.push((x.clone(), "it takes a function"));
            continue;
        }
        let mine = fates(lang, x);
        let mut search = Search {
            lang,
            env: &env,
            x,
            kind: *kind,
            open: open.contains(x),
            wanted: &mine.iter().filter(|fate| reason(fate).is_none()).cloned().collect(),
            seen: &mut seen,
            known: &known,
            // The one that is written by hand has a theorem that says of all characters what these would.
            mutants: (0..def.clauses.len())
                .filter(|i| hand::defined(x).is_none() && !hidden.contains_key(&(x.clone(), *i)))
                .flat_map(|i| mutants(&env, x, i))
                .collect(),
        };
        let count = search.mutants.len();
        let given = source.given.iter().filter(|(f, _)| f == x).map(|(_, args)| args.clone());
        let (mut found, choices, not_used) = search.run(given.collect())?;
        if found.is_empty() {
            let why =
                if open.contains(x) { "the evaluator cannot compute it" } else { "no arguments were found" };
            out.without.push((x.clone(), why));
        } else {
            out.functions += 1;
            if !found.iter().any(|example| !example.ends_with("= none := by compute\n")) {
                out.errors.push(format!("${x} has no example with a result"));
            }
            out.mutants += count;
            out.not_found.extend(search.mutants.into_iter().map(|m| (x.clone(), m.clause, m.what)));
            out.choices += choices;
            out.not_used.extend(not_used.into_iter().map(|c| (x.clone(), c)));
            possible.extend(mine);
        }
        lines.append(&mut found);
    }
    out.count = lines.len();
    out.fates = possible.len();
    for fate in possible.difference(&seen) {
        match reason(fate) {
            Some(why) => out.not_seen.push((fate.clone(), why)),
            None => out.errors.push(format!("no example, and no reason why, where {}", show(fate))),
        }
    }
    for fate in seen.iter().filter(|(x, i, outcome)| hand::never(x, *i, *outcome).is_some()) {
        out.errors.push(format!("an example shows what is said to be impossible: {}", show(fate)));
    }
    let mut left: BTreeMap<(&str, usize), Vec<&str>> = BTreeMap::new();
    if source.is_whole {
        for fate in hand::impossible().filter(|fate| !possible.contains(fate)) {
            out.errors.push(format!(
                "there is no clause any more where it has to be impossible that {}",
                show(&fate)
            ));
        }
        left.extend(hand::with_mistakes().map(|clause| (clause, vec![])));
    }
    for (x, i, what) in &out.not_found {
        left.entry((x, *i)).or_default().push(what);
    }
    for ((x, i), what) in left {
        let expected = hand::not_found(x, i).map_or(0, |(n, _)| n);
        if what.len() != expected {
            let list = what.iter().map(|what| format!("\n    {what}")).collect::<String>();
            let n = what.len();
            out.errors.push(format!(
                "clause {} of {x}: no example finds {n} mistakes, and not {expected}:{list}",
                i + 1
            ));
        }
    }
    let modules = lines.chunks(EACH).enumerate().map(|(i, lines)| {
        let head = format!(
            "import {last}\nimport Wasm.Tactic.Compute\n\n/-!\nExamples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.\n-/\n\nnamespace Wasm\n"
        );
        (format!("Examples{}.lean", i + 1), format!("{head}\n{}\nend Wasm\n", lines.concat()))
    });
    out.modules = modules.collect();
    Ok(out)
}

/// The functions without clauses, and those with premises that the evaluator cannot compute.
fn unknown(env: &Env, funs: &BTreeMap<Name, Fun>) -> BTreeSet<Name> {
    let known = |x: &Name| matches!(funs.get(x), Some(Fun::Total | Fun::Partial));
    env.defs.iter().filter(|(x, d)| d.clauses.is_empty() || !known(x)).map(|(x, _)| x.clone()).collect()
}

/// For each clause that needs a function that the evaluator cannot compute, itself or through others, the first of them.
fn hidden(env: &Env, unknown: &BTreeSet<Name>) -> BTreeMap<(Name, usize), Name> {
    // The functions of which some clause needs one.
    let mut through: BTreeMap<Name, Name> = unknown.iter().map(|x| (x.clone(), x.clone())).collect();
    let mut out = BTreeMap::new();
    loop {
        let before = out.len();
        for (x, d) in env.defs.iter() {
            for (i, c) in d.clauses.iter().enumerate() {
                let one = ph(DecD(id(x, NO_REGION), vec![], nat_t(NO_REGION), vec![c.clone()]), NO_REGION);
                let found =
                    free_def(&one).def.iter().filter(|y| *y != x).find_map(|y| through.get(y).cloned());
                if let Some(y) = found {
                    out.entry((x.clone(), i)).or_insert_with(|| y.clone());
                    through.entry(x.clone()).or_insert(y);
                }
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// The thing in words.
pub fn show((x, i, outcome): &Fate) -> String {
    let what = match outcome {
        Outcome::Taken => "is taken",
        Outcome::False => "has a condition that is false",
        Outcome::Undefined => "has a condition that is undefined",
    };
    format!("clause {} of {x} {what}", i + 1)
}

/// Why no example shows something, if the source tells: it needs what the evaluator cannot compute.
fn why((x, i, outcome): &Fate, hidden: &BTreeMap<(Name, usize), Name>) -> Option<String> {
    let here = hidden.get(&(x.clone(), *i));
    // Where a clause does not apply, a later one has to give the result.
    let later = hidden.iter().find(|((y, j), _)| y == x && *j > *i).map(|(_, f)| f);
    match (outcome, here, later) {
        (_, Some(f), _) => Some(format!("it needs ${f}, which has no clauses that the evaluator computes")),
        (Outcome::False | Outcome::Undefined, None, Some(f)) => {
            Some(format!("what follows needs ${f}, which has no clauses that the evaluator computes"))
        }
        _ => None,
    }
}

/// What can become of the clauses of a function.
fn fates(lang: &Lang, x: &Name) -> BTreeSet<Fate> {
    let mut out = BTreeSet::new();
    for (i, asks) in lang.asks.borrow().get(x).into_iter().flatten().enumerate() {
        let all = [
            (asks.reached, Outcome::Taken),
            (asks.can_be_false, Outcome::False),
            (asks.can_be_undefined, Outcome::Undefined),
        ];
        out.extend(all.into_iter().filter(|(can, _)| *can).map(|(_, outcome)| (x.clone(), i, outcome)));
    }
    out
}

/// What the evaluator needs to compute functions, and the functions that it cannot compute, or not always.
fn computing(lang: &Lang) -> (Env, BTreeSet<Name>) {
    let mut env = lang.types.env.clone();
    let mut open = BTreeSet::new();
    let mut defs = BTreeMap::new();
    for (x, d) in env.defs.iter() {
        let mut d = (**d).clone();
        for c in &mut d.clauses {
            let known = vars_of_args(&c.args).into_iter().map(|(x, _)| x).collect();
            match defining(&lang.types.env, known, &c.prems) {
                Some(prems) => c.prems = prems,
                None => drop(open.insert(x.clone())),
            }
        }
        defs.insert(x.clone(), Rc::new(d));
    }
    env.defs = Rc::new(defs);
    let typs = env.typs.iter().map(|(x, t)| (x.clone(), Rc::new(defining_type(&lang.types.env, t))));
    env.typs = Rc::new(typs.collect());
    env.strict = true;
    env.trace = Some(Rc::default());
    let open = not_computed(&env, open);
    (env, open)
}

/// The functions that need, themselves or through others, one that the evaluator cannot compute: it has no clauses, or
/// is in `open`.
fn not_computed(env: &Env, open: BTreeSet<Name>) -> BTreeSet<Name> {
    let mut out = open;
    out.extend(env.defs.iter().filter(|(_, d)| d.clauses.is_empty()).map(|(x, _)| x.clone()));
    loop {
        let before = out.len();
        for (x, d) in env.defs.iter() {
            let def =
                ph(DecD(id(x, NO_REGION), d.params.clone(), d.typ.clone(), d.clauses.clone()), NO_REGION);
            if free_def(&def).def.iter().any(|y| out.contains(y)) {
                out.insert(x.clone());
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// The search for examples of a function.
struct Search<'a> {
    lang: &'a Lang,
    env: &'a Env,
    x: &'a Name,
    kind: Fun,
    /// Whether it needs something that the evaluator cannot compute.
    open: bool,
    /// What can become of its clauses, as far as an example can show it.
    wanted: &'a BTreeSet<Fate>,
    /// What an example shows, of any function.
    seen: &'a mut BTreeSet<Fate>,
    known: &'a Known,
    /// Single changes of the function that no example has seen yet.
    mutants: Vec<Mutant>,
}

impl Search<'_> {
    /// The examples, of which the first ones have the `given` arguments; how many choices there were for the arguments that were
    /// searched; and those that no example has.
    fn run(&mut self, given: Vec<Vec<Arg>>) -> Result<(Vec<String>, usize, Vec<String>)> {
        let trace = Rc::clone(self.env.trace.as_ref().context("no trace")?);
        trace.steps.set(0);
        let mut values = Values::new(self.env, &self.lang.types, self.known, self.x);
        let mut found = [0, 0];
        let mut written = BTreeSet::new();
        let mut out = Vec::new();
        let mut given = given.into_iter();
        let mut last = 0;
        for turn in 0.. {
            let done = !values.has_more()
                && self.wanted.is_subset(self.seen)
                && found[0] >= WANTED[0]
                && self.mutants.iter().all(|m| hand::not_found(self.x, m.clause).is_some())
                && (0..self.env.defs[self.x].clauses.len()).all(|i| {
                    let expected = hand::not_found(self.x, i).map_or(0, |(n, _)| n);
                    self.mutants.iter().filter(|m| m.clause == i).count() <= expected
                });
            // What the evaluator cannot compute stays so.
            let hopeless = self.open && out.is_empty() && turn > HOPELESS;
            if turn > 0 && done || hopeless || turn > last + PATIENCE || trace.steps.get() > STEPS {
                break;
            }
            values.clear();
            let next = given.next();
            let is_given = next.is_some();
            let Some((args, s)) = next.map(|args| self.with(args)).or_else(|| self.arguments(&mut values))
            else {
                continue;
            };
            trace.outcomes.borrow_mut().clear();
            let before = trace.steps.get();
            let DefEntry { typ, .. } = &*self.env.defs[self.x];
            let call = exp(CallE(id(self.x, NO_REGION), args.clone()), NO_REGION, s.typ(typ));
            let (result, defined) = self.env.reduce_exp(false, &call).map_err(|e| anyhow!("{e}"))?;
            // Without a result it is undefined, unless it needs something that the evaluator cannot compute.
            let which = match (spectec::eval::is_value(&result), defined) {
                (true, true) => 0,
                (false, false) if !self.open => 1,
                _ if is_given => bail!("the evaluator does not compute {}", spectec::print::exp(&call)),
                _ => continue,
            };
            let shown = std::mem::take(&mut *trace.outcomes.borrow_mut());
            let given = if which == 0 { Some(&result) } else { None };
            let steps = trace.steps.get();
            let x = self.x;
            let finds = |m: &Mutant| m.is_seen(x, &call, (given, steps - before), &shown);
            let is_new =
                found[which] < WANTED[which] || values.is_new() || !shown.is_subset(self.seen) || is_given;
            let is_new = is_new || self.mutants.iter().any(finds);
            if !is_new {
                trace.steps.set(steps);
                continue;
            }
            let text = self.text(&call, &args, given)?;
            if text.len() > LONGEST && !is_given || !written.insert(text.clone()) {
                continue;
            }
            found[which] += 1;
            last = turn;
            self.mutants.retain(|m| !finds(m));
            trace.steps.set(steps);
            values.use_them();
            self.seen.extend(shown);
            out.push(text);
        }
        let (count, not_used) = values.choices();
        Ok((out, count, not_used))
    }

    /// The arguments with what the parameters stand for.
    fn with(&self, args: Vec<Arg>) -> (Vec<Arg>, Subst) {
        let mut s = Subst::default();
        for (p, a) in self.env.defs[self.x].params.iter().zip(&args) {
            if let (ExpP(y, _), ExpA(e)) = (&p.it, &a.it) {
                s.add_var(y, e.clone());
            }
        }
        (args, s)
    }

    fn arguments(&self, values: &mut Values) -> Option<(Vec<Arg>, Subst)> {
        let mut s = Subst::default();
        let mut args = Vec::new();
        for (i, p) in self.env.defs[self.x].params.iter().enumerate() {
            args.push(match &p.it {
                ExpP(y, t) => {
                    let e = values.argument(i, &s.typ(t))?;
                    s.add_var(y, e.clone());
                    ph(ExpA(e), NO_REGION)
                }
                TypP(y) => {
                    let t = nat_t(NO_REGION);
                    s.add_typ(y, t.clone());
                    ph(TypA(t), NO_REGION)
                }
                _ => return None,
            });
        }
        Some((args, s))
    }

    /// The example that says what the call gives, or that it gives nothing.
    fn text(&self, call: &Exp, args: &[Arg], result: Option<&Exp>) -> Result<String> {
        let shown = || match result {
            Some(result) => format!("{} = {}", spectec::print::exp(call), spectec::print::exp(result)),
            None => format!("{} is undefined", spectec::print::exp(call)),
        };
        let mut cx = Cx::new(self.lang);
        cx.closed = true;
        let (term, _, _) = cx.call_term(&id(self.x, NO_REGION), args).with_context(shown)?;
        let right = match result {
            None => {
                ensure!(self.kind == Fun::Partial, "a total function: {}", shown());
                "none".to_string()
            }
            Some(result) => {
                let r = cx.exp_as(result, &call.note).with_context(shown)?;
                if self.kind == Fun::Partial { app("some", &[r]) } else { r }
            }
        };
        ensure!(cx.steps.is_empty(), "an example with conditions, {:?}: {}", cx.steps, shown());
        let binders: String = cx.open.iter().map(|p| format!(" ({p} : {})", parameter_type(p))).collect();
        let types = self.env.defs[self.x]
            .params
            .iter()
            .filter_map(|p| if let TypP(y) = &p.it { Some(format!(" ({} := Nat)", y.it)) } else { None });
        let name = self.lang.function_name(self.x);
        let term = term.replacen(&name, &(name.clone() + &types.collect::<String>()), 1);
        Ok(format!("example{binders} : {} := by compute\n", infix(&term, "=", &right, 50, true)))
    }
}
