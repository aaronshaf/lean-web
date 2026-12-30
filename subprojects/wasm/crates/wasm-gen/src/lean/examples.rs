//! Examples of the generated functions, with the results that the source's own evaluator gives. That evaluator is a port of the
//! official tool's, and it shares nothing with the translation to Lean but the source: each example says that the two agree,
//! and the build fails where they do not.
//!
//! The search goes on while something is left that no example has: a choice for one of the arguments (`values`), something that can
//! become of a clause, or a mistake that no example would find (`mutants`). What is left at the end is in [`Examples`], which
//! `gen --coverage` prints.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context, Result, anyhow, bail, ensure};
use spectec::env::{DefEntry, Env, Outcome};
use spectec::il::*;
use spectec::int::Z;
use spectec::subst::Subst;

use super::Again;
use super::defining::{defining, defining_type};
use super::exp::{Cx, Fun, Lang, app, infix};
use super::hand;
use super::mutants::{Mutant, Part, mutants};
use super::names;
use super::parameter_type;
use super::types::{vars_of_args, walk};
use super::values::{Known, Values};
use crate::source::Source;

/// How many examples a function has at least, if they are found: with a result, and without one.
const WANTED: [usize; 2] = [3, 2];
/// How many arguments are tried for a function without finding anything new, or for each clause with something left to find if that is
/// more, and how many steps of the evaluator it gets at most.
const PATIENCE: usize = 200;
const PATIENCE_FOR_EACH: usize = 40;
const STEPS: u64 = 10_000_000;
/// How many arguments are tried for a function that needs one that the evaluator cannot compute, and has no example yet.
const HOPELESS: usize = 40;
/// An example that is longer says no more, and takes long to check.
const LONGEST: usize = 2000;
/// The longest sequence in what an example computes. There are 2^52 NaNs of 64 bits: what such a function gives is a theorem.
const LONGEST_SEQUENCE: usize = 300;
/// How many examples a module has at most, and how many steps the evaluator needs for all of them: a module is to take less than 2 GB,
/// and Lean needs 1 GB before the first example.
const EACH: usize = 250;
const STEPS_OF_EACH: u64 = 100_000;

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
    /// How long the search took for each function, and how many examples it found.
    pub times: Vec<(Name, Duration, usize)>,
    /// How many choices there were for their arguments, and those that no example has.
    pub choices: usize,
    pub not_used: Vec<(Name, String)>,
    /// How many single changes of these functions there are where the evaluator can compute them, and those that no example sees.
    pub mutants: usize,
    pub not_found: Vec<(Name, usize, String)>,
    /// How many more are in clauses that repeat what others give, and how many have a result that is too large to compute.
    pub repeated: usize,
    pub too_large: usize,
}

/// What the examples choose where the source leaves something open: whether operations may give any of their results, and the place of
/// the result that each relaxed one gives, among those that it has.
const CHOICES: [(bool, i64); 5] = [(false, 0), (true, 0), (true, 1), (true, 2), (true, 3)];

/// The values of the constants that the source leaves open, for each of `CHOICES`.
fn choices(lang: &Lang) -> Result<Vec<Map<Exp>>> {
    let of = |(any, place): (bool, i64)| {
        let one = |x: &Name| {
            let typ = lang.types.env.defs[x].typ.clone();
            let r = lang.types.reduce(&typ)?;
            let it = match &r.it {
                BoolT => BoolE(any),
                TupT(xts) if xts.is_empty() => TupE(vec![]),
                _ => {
                    // `syntax relaxed2 = 0 | 1`
                    let (v, _) = lang.types.variant(&r)?;
                    let [case] = v.cases.as_slice() else { bail!("a choice of the type {}", v.lean) };
                    let count = if v.lean == "Relaxed4" { 4 } else { 2 };
                    let n = exp(NumE(Num::Nat(Z::from(place % count))), NO_REGION, nat_t(NO_REGION));
                    let content = exp(TupE(vec![n]), NO_REGION, case.con.typ.clone());
                    CaseE(case.op.clone(), content, true)
                }
            };
            Ok((x.clone(), exp(it, NO_REGION, r)))
        };
        lang.choices.iter().map(one).collect::<Result<Map<Exp>>>()
    };
    CHOICES.into_iter().map(of).collect()
}

/// The module with these choices in Lean, as `Choices.example_1` and so on.
fn choices_module(lang: &Lang, last: &str) -> Result<(String, String)> {
    let mut out = format!(
        "import {last}\n\n/-!\nWhat the examples of the generated functions choose where the specification leaves something open. Do not edit.\n-/\n\nnamespace Wasm\n"
    );
    for (i, all) in choices(lang)?.iter().enumerate() {
        out += &format!(
            "\n/-- The choices {0} of the examples. -/\ndef Choices.example_{0} : Choices where\n",
            i + 1
        );
        for (x, e) in all {
            let mut cx = Cx::new(lang);
            cx.closed = true;
            let term = cx.exp_as(e, &lang.types.env.defs[x].typ)?;
            out += &format!("  {} := {term}\n", names::def(x));
        }
    }
    Ok(("ExampleChoices.lean".to_string(), out + "\nend Wasm\n"))
}

/// How many functions are searched at the same time.
const THREADS: usize = 24;

/// An example in Lean, with the steps that the evaluator needs for it.
type Example = (String, u64);

/// What the search finds for one function. Names are strings here, since a `Name` stays in its thread.
struct Found {
    x: String,
    /// Why there is no search, or no example.
    without: Option<&'static str>,
    examples: Vec<Example>,
    /// What its examples show, of any function, and what can become of its own clauses.
    seen: BTreeSet<(String, usize, Outcome)>,
    possible: BTreeSet<(String, usize, Outcome)>,
    choices: usize,
    not_used: Vec<String>,
    mutants: usize,
    /// By the place of the clause, with whether the result was too large to compute.
    not_found: Vec<(usize, Part, String, bool)>,
    time: Duration,
}

/// The same things of the clauses, by names of this thread.
fn named(all: BTreeSet<(String, usize, Outcome)>) -> impl Iterator<Item = Fate> {
    all.into_iter().map(|(x, i, outcome)| (Name::from(x), i, outcome))
}

/// The same things by strings.
fn unnamed(all: &BTreeSet<Fate>) -> BTreeSet<(String, usize, Outcome)> {
    all.iter().map(|(x, i, outcome)| (x.to_string(), *i, *outcome)).collect()
}

/// Examples of every function that can be computed. `last` is the module that has all functions. The functions are searched side by
/// side, and what is found for one does not depend on the others: the examples are the same every time. What is known of the language
/// stays in one thread, so each has its own from the source that `again` reads.
pub fn examples(lang: &Lang, last: &str, source: &Source, again: Option<Again>) -> Result<Examples> {
    let count = lang.funs.borrow().len();
    let next = AtomicUsize::new(0);
    let found: Vec<Found> = match again {
        None => {
            let all = All::new(lang, source)?;
            (0..count).filter_map(|i| all.find(i).transpose()).collect::<Result<_>>()?
        }
        Some(again) => std::thread::scope(|scope| {
            let of_thread = || {
                let source = again()?;
                let mut lang = Lang::new(&source)?;
                super::decl::written(&source, &mut lang)?;
                let all = All::new(&lang, &source)?;
                let mut mine = Vec::new();
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= count {
                        return anyhow::Ok(mine);
                    }
                    mine.extend(all.find(i)?.map(|found| (i, found)));
                }
            };
            let start = |_| {
                let thread = std::thread::Builder::new().stack_size(super::STACK);
                thread.spawn_scoped(scope, of_thread).context("a thread")
            };
            let running: Vec<_> = (0..THREADS).map(start).collect();
            let mut found = Vec::new();
            for one in running {
                found.append(&mut one?.join().map_err(|_| anyhow!("it panicked"))??);
            }
            found.sort_by_key(|(i, _)| *i);
            anyhow::Ok(found.into_iter().map(|(_, found)| found).collect())
        })?,
    };
    let (env, _) = computing(lang);
    let hidden = hidden(&env, &unknown(lang, &env));
    // Why an example cannot show something.
    let reason = |fate @ (x, i, outcome): &Fate| {
        hand::never(x, *i, *outcome).map(str::to_string).or_else(|| why(fate, &hidden))
    };
    let mut out = Examples::default();
    let mut lines: Vec<Example> = Vec::new();
    let mut seen: BTreeSet<Fate> = BTreeSet::new();
    let mut possible: BTreeSet<Fate> = BTreeSet::new();
    // The clauses that are said to repeat something, but for those where that was seen.
    let mut repeated: BTreeSet<(Name, usize)> = BTreeSet::new();
    if source.is_whole {
        repeated.extend(hand::repeated().map(|(x, i)| (Name::from(x), i)));
    }
    for mut one in found {
        let x = Name::from(one.x);
        out.times.push((x.clone(), one.time, one.examples.len()));
        if let Some(why) = one.without {
            out.without.push((x.clone(), why));
            continue;
        }
        out.functions += 1;
        if !one.examples.iter().any(|(example, _)| !example.ends_with("= none := by compute\n")) {
            out.errors.push(format!("${x} has no example with a result"));
        }
        out.mutants += one.mutants;
        // A clause that repeats what others give cannot be told from one that is not there, and what is in it neither.
        for (i, part, what, too_large) in one.not_found {
            let is_there = part == Part::Whole && repeated.remove(&(x.clone(), i));
            if is_there || hand::is_repeated(&x, i) && matches!(part, Part::Pattern | Part::Condition) {
                out.repeated += 1;
            } else if too_large && hand::too_large(&x).is_some() {
                out.too_large += 1;
            } else {
                out.not_found.push((x.clone(), i, what));
            }
        }
        out.choices += one.choices;
        out.not_used.extend(one.not_used.into_iter().map(|c| (x.clone(), c)));
        possible.extend(named(one.possible));
        seen.extend(named(one.seen));
        lines.append(&mut one.examples);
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
    for (x, i) in repeated {
        out.errors.push(format!(
            "clause {} of {x} does not repeat what others give: without it an example is another one",
            i + 1
        ));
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
    let mut parts: Vec<(Vec<String>, u64)> = Vec::new();
    for (line, steps) in lines {
        match parts.last_mut() {
            Some((part, sum)) if part.len() < EACH && *sum + steps <= STEPS_OF_EACH => {
                part.push(line);
                *sum += steps;
            }
            _ => parts.push((vec![line], steps)),
        }
    }
    let modules = parts.into_iter().enumerate().map(|(i, (lines, _))| {
        let head = "import Wasm.Gen.ExampleChoices\nimport Wasm.Tactic.Compute\n\n/-!\nExamples of the generated functions, with the results of the evaluator that belongs to the source. Do not edit.\n-/\n\nnamespace Wasm\n";
        (format!("Examples{}.lean", i + 1), format!("{head}\n{}\nend Wasm\n", lines.concat()))
    });
    out.modules = modules.collect();
    if !out.modules.is_empty() {
        out.modules.insert(0, choices_module(lang, last)?);
    }
    Ok(out)
}

/// What the search needs to know of all functions.
struct All<'a> {
    lang: &'a Lang,
    source: &'a Source,
    funs: Vec<(Name, Fun)>,
    env: Env,
    open: BTreeSet<Name>,
    hidden: BTreeMap<(Name, usize), Name>,
    known: Known,
    choices: Vec<Map<Exp>>,
    /// The functions and the types that each function and each type names.
    names: Vec<(Name, bool, Sets)>,
}

impl All<'_> {
    fn new<'a>(lang: &'a Lang, source: &'a Source) -> Result<All<'a>> {
        let (env, open) = computing(lang);
        let hidden = hidden(&env, &unknown(lang, &env));
        let funs = lang.funs.borrow().iter().map(|(x, kind)| (x.clone(), *kind)).collect();
        let mut names = Vec::new();
        for d in source.defs.iter().flat_map(super::decl::members) {
            match &d.it {
                DecD(x, ..) => names.push((x.it.clone(), true, free_def(d))),
                TypD(x, ..) => names.push((x.it.clone(), false, free_def(d))),
                _ => {}
            }
        }
        let known = Known::default();
        Ok(All { lang, source, funs, env, open, hidden, known, choices: choices(lang)?, names })
    }

    /// The functions that use one, themselves or through others or a type; and itself.
    fn users(&self, x: &Name) -> BTreeSet<Name> {
        let (mut funs, mut typs) = (BTreeSet::from([x.clone()]), BTreeSet::new());
        loop {
            let before = funs.len() + typs.len();
            for (y, is_function, all) in &self.names {
                if !all.def.is_disjoint(&funs) || !all.typ.is_disjoint(&typs) {
                    if *is_function {
                        funs.insert(y.clone())
                    } else {
                        typs.insert(y.clone())
                    };
                }
            }
            if funs.len() + typs.len() == before {
                return funs;
            }
        }
    }

    /// The examples of the function at this place, unless it is none that an example could be about.
    fn find(&self, i: usize) -> Result<Option<Found>> {
        let (x, kind) = &self.funs[i];
        let def = &self.lang.types.env.defs[x];
        // What the document says of a function of the source is proved to be the same for all arguments.
        let is_beside = x.starts_with(crate::numerics::DOCUMENT);
        if def.clauses.is_empty() || is_beside || !matches!(kind, Fun::Total | Fun::Partial) {
            return Ok(None);
        }
        let (mut seen, possible) = (BTreeSet::new(), fates(self.lang, x));
        let mut out = Found {
            x: x.to_string(),
            without: None,
            examples: vec![],
            seen: BTreeSet::new(),
            possible: unnamed(&possible),
            choices: 0,
            not_used: vec![],
            mutants: 0,
            not_found: vec![],
            time: Duration::ZERO,
        };
        if def.params.iter().any(|p| matches!(p.it, DefP(..))) {
            out.without = Some("it takes a function");
            return Ok(Some(out));
        }
        let has_reason = |fate @ (x, i, outcome): &Fate| {
            hand::never(x, *i, *outcome).is_some() || why(fate, &self.hidden).is_some()
        };
        let mut search = Search {
            lang: self.lang,
            env: &self.env,
            x,
            kind: *kind,
            open: self.open.contains(x),
            // Whether it depends on what is left open.
            choices: match self.lang.open.borrow().get(x) {
                Some(open) if open.contains("P") => &self.choices,
                _ => &[],
            },
            users: Rc::new(self.users(x)),
            wanted: &possible.iter().filter(|fate| !has_reason(fate)).cloned().collect(),
            seen: &mut seen,
            known: &self.known,
            // The one that is written by hand has a theorem that says of all characters what these would.
            mutants: (0..def.clauses.len())
                .filter(|i| hand::defined(x).is_none() && !self.hidden.contains_key(&(x.clone(), *i)))
                .flat_map(|i| mutants(&self.env, x, i))
                .collect(),
        };
        self.env.trace.as_ref().context("no trace")?.memo.borrow_mut().is_on = true;
        let start = Instant::now();
        out.mutants = search.mutants.len();
        let given = self.source.given.iter().filter(|(f, _)| f == x).map(|(_, args)| args.clone());
        (out.examples, out.choices, out.not_used) = search.run(given.collect())?;
        out.not_found =
            search.mutants.into_iter().map(|m| (m.clause, m.part, m.what, m.too_large.get())).collect();
        out.time = start.elapsed();
        out.seen = unnamed(&seen);
        if out.examples.is_empty() {
            let why = if self.open.contains(x) {
                "the evaluator cannot compute it"
            } else {
                "no arguments were found"
            };
            out.without = Some(why);
        }
        Ok(Some(out))
    }
}

/// Whether the evaluator has a value for the function without its clauses.
fn is_given(lang: &Lang, x: &Name) -> bool {
    lang.choices.contains(x) || hand::number(x).is_some()
}

/// The functions without clauses, and those with premises that the evaluator cannot compute.
fn unknown(lang: &Lang, env: &Env) -> BTreeSet<Name> {
    let funs = lang.funs.borrow();
    let known = |x: &Name| matches!(funs.get(x), Some(Fun::Total | Fun::Partial));
    let all = env.defs.iter().filter(|(x, d)| !is_given(lang, x) && (d.clauses.is_empty() || !known(x)));
    all.map(|(x, _)| x.clone()).collect()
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
            match defining(&lang.types.env, &lang.inverse, known, &c.prems) {
                Some(prems) => c.prems = prems,
                None => drop(open.insert(x.clone())),
            }
        }
        defs.insert(x.clone(), Rc::new(d));
    }
    env.defs = Rc::new(defs);
    let typ = |t| Rc::new(defining_type(&lang.types.env, &lang.inverse, t));
    let typs = env.typs.iter().map(|(x, t)| (x.clone(), typ(t)));
    env.typs = Rc::new(typs.collect());
    env.strict = true;
    env.trace = Some(Rc::default());
    let open = not_computed(lang, &env, open);
    (env, open)
}

/// The functions that need, themselves or through others, one that the evaluator cannot compute: it has no clauses, or
/// is in `open`.
fn not_computed(lang: &Lang, env: &Env, open: BTreeSet<Name>) -> BTreeSet<Name> {
    let mut out = open;
    let without = env.defs.iter().filter(|(x, d)| d.clauses.is_empty() && !is_given(lang, x));
    out.extend(without.map(|(x, _)| x.clone()));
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

/// The variable that an expression is the number of.
fn number_of(e: &Exp) -> Option<&Name> {
    match &e.it {
        VarE(x) => Some(&x.it),
        CvtE(e, ..) | SubE(e, ..) | ProjE(e, 0) | UncaseE(e, _) => number_of(e),
        _ => None,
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
    /// The choices to try, if it depends on them.
    choices: &'a [Map<Exp>],
    /// What can become of its clauses, as far as an example can show it.
    wanted: &'a BTreeSet<Fate>,
    /// What an example shows, of any function.
    seen: &'a mut BTreeSet<Fate>,
    known: &'a Known,
    /// Single changes of the function that no example has seen yet, and what a change makes a difference to.
    mutants: Vec<Mutant>,
    users: Rc<BTreeSet<Name>>,
}

impl Search<'_> {
    /// The examples, of which the first ones have the `given` arguments; how many choices there were for the arguments that were
    /// searched; and those that no example has.
    fn run(&mut self, given: Vec<Vec<Arg>>) -> Result<(Vec<Example>, usize, Vec<String>)> {
        let trace = Rc::clone(self.env.trace.as_ref().context("no trace")?);
        trace.steps.set(0);
        trace.longest.set(LONGEST_SEQUENCE);
        let mut values = Values::new(self.env, &self.lang.types, self.known, self.x);
        let mut found = [0, 0];
        let mut written = BTreeSet::new();
        let mut out = Vec::new();
        // Each of those with everything that can be chosen.
        let ways = self.choices.len().max(1);
        let mut given = given.into_iter().flat_map(|args| (0..ways).map(move |i| (args.clone(), i)));
        // How many steps its own examples took. What it takes to make arguments depends on what is known from other functions.
        let mut used = 0;
        let mut last = 0;
        for turn in 0.. {
            let done = !values.has_more()
                && self.wanted.is_subset(self.seen)
                && found[0] >= WANTED[0]
                && self.mutants.iter().all(|m| hand::not_found(self.x, m.clause).is_some())
                && (0..self.env.defs[self.x].clauses.len()).all(|i| {
                    // `REPEATED` and `TOO_LARGE` are no reasons to stop: something may still be seen.
                    let expected = hand::not_found(self.x, i).map_or(0, |(n, _)| n);
                    self.mutants.iter().filter(|m| m.clause == i).count() <= expected
                });
            // What the evaluator cannot compute stays so.
            let hopeless = self.open && out.is_empty() && turn > HOPELESS;
            let patience = PATIENCE.max(PATIENCE_FOR_EACH * self.left().len());
            if turn > 0 && done || hopeless || turn > last + patience || used > STEPS {
                break;
            }
            values.clear();
            let next = given.next();
            let choices = if self.choices.is_empty() {
                None
            } else {
                Some(next.as_ref().map_or_else(|| values.choices_of(self.choices.len()), |(_, i)| *i))
            };
            if let Some(i) = choices {
                trace.choices.replace(self.choices[i].clone());
            }
            let is_given = next.is_some();
            // Every other time, something that has the patterns of a clause with something left to show, or of a change of it.
            let left = if turn % 2 == 1 { self.left() } else { vec![] };
            let clause = if left.is_empty() { None } else { Some(&left[turn / 2 % left.len()]) };
            let other = || match clause {
                Some(clause) => self.fitting(&mut values, clause),
                None => self.arguments(&mut values),
            };
            let Some((args, s)) = next.map(|(args, _)| self.with(args)).or_else(other) else { continue };
            trace.outcomes.borrow_mut().clear();
            trace.memo.borrow_mut().clear();
            trace.too_large.set(false);
            let before = trace.steps.get();
            let DefEntry { typ, .. } = &*self.env.defs[self.x];
            let call = exp(CallE(id(self.x, NO_REGION), args.clone()), NO_REGION, s.typ(typ));
            let (result, defined) = self.env.reduce_exp(false, &call).map_err(|e| anyhow!("{e}"))?;
            // Without a result it is undefined, unless it needs something that the evaluator cannot compute.
            let which = match (spectec::eval::is_value(&result), defined) {
                _ if trace.too_large.get() && !is_given => {
                    // Nor is it known then what the clauses that it came to give with a change.
                    let shown = trace.outcomes.borrow();
                    let is_reached =
                        |m: &&Mutant| shown.iter().any(|(y, i, _)| y == self.x && *i == m.clause);
                    self.mutants.iter().filter(is_reached).for_each(|m| m.too_large.set(true));
                    continue;
                }
                (true, true) => 0,
                (false, false) if !self.open => 1,
                _ if is_given => bail!("the evaluator does not compute {}", spectec::print::exp(&call)),
                _ => continue,
            };
            let shown = std::mem::take(&mut *trace.outcomes.borrow_mut());
            let given = if which == 0 { Some(&result) } else { None };
            let steps = trace.steps.get();
            used += steps - before;
            let x = self.x;
            let finds = |m: &Mutant| m.is_seen(x, &call, (given, steps - before), &shown, &self.users);
            let is_new =
                found[which] < WANTED[which] || values.is_new() || !shown.is_subset(self.seen) || is_given;
            let is_new = is_new || self.mutants.iter().any(finds);
            if !is_new {
                trace.steps.set(steps);
                continue;
            }
            let text = self.text(&call, &args, given, choices)?;
            if text.len() > LONGEST && !is_given || !written.insert(text.clone()) {
                continue;
            }
            found[which] += 1;
            last = turn;
            self.mutants.retain(|m| !finds(m));
            trace.steps.set(steps);
            values.use_them();
            self.seen.extend(shown);
            out.push((text, steps - before));
        }
        let (count, not_used) = values.choices();
        Ok((out, count, not_used))
    }

    /// The clauses that have something left to show, as they are and with each change of a pattern that is left: what has the old pattern
    /// can see such a change, and so can what has the new one.
    fn left(&self) -> Vec<Clause> {
        let clause = |env: &Env, i: usize| env.defs[self.x].clauses[i].clone();
        let not_seen = self.wanted.difference(self.seen).filter(|(x, ..)| x == self.x).map(|(_, i, _)| *i);
        let same: BTreeSet<usize> = not_seen.chain(self.mutants.iter().map(|m| m.clause)).collect();
        let mut left: Vec<Clause> = same.into_iter().map(|i| clause(self.env, i)).collect();
        left.extend(
            self.mutants.iter().filter(|m| m.part == Part::Pattern).map(|m| clause(&m.env, m.clause)),
        );
        left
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

    /// Arguments with the patterns of a clause.
    fn fitting(&self, values: &mut Values, clause: &Clause) -> Option<(Vec<Arg>, Subst)> {
        let mut s = Subst::default();
        for (i, a) in clause.args.iter().enumerate() {
            if let ExpA(e) = &a.it {
                values.variables(i, e, &mut s)?;
            }
        }
        if values.below(3) > 0 {
            self.aim(values, clause, &mut s);
        }
        let mut args = Vec::new();
        for (p, a) in self.env.defs[self.x].params.iter().zip(&clause.args) {
            args.push(match (&p.it, &a.it) {
                (ExpP(..), ExpA(e)) => {
                    let (e, defined) = self.env.reduce_exp(false, &s.exp(e)).ok()?;
                    if !defined || !spectec::eval::is_value(&e) || !values.is_one(&e) {
                        return None;
                    }
                    ph(ExpA(e), NO_REGION)
                }
                (TypP(_), TypA(t)) => {
                    let VarT(y, _) = &t.it else { return None };
                    let t = nat_t(NO_REGION);
                    s.add_typ(y, t.clone());
                    ph(TypA(t), NO_REGION)
                }
                _ => return None,
            });
        }
        let (args, mut s) = self.with(args);
        for (p, a) in self.env.defs[self.x].params.iter().zip(&args) {
            if let (TypP(y), TypA(t)) = (&p.it, &a.it) {
                s.add_typ(y, t.clone());
            }
        }
        Some((args, s))
    }

    /// Puts a number that a condition of the clause compares with another one next to that, or on it.
    fn aim(&self, values: &mut Values, clause: &Clause, s: &mut Subst) -> Option<()> {
        let mut all = Vec::new();
        for p in &clause.prems {
            if let IfPr(e) = &p.it {
                walk(e, &mut |e| {
                    if let CmpE(_, _, a, b) = &e.it {
                        all.extend([(a.clone(), b.clone()), (b.clone(), a.clone())]);
                    }
                });
            }
        }
        all.retain(|(a, _)| number_of(a).is_some_and(|x| s.var.contains_key(x)));
        if all.is_empty() {
            return None;
        }
        let (a, b) = &all[values.below(all.len())];
        let x = number_of(a)?;
        let (NumE(n), true) = (&self.env.reduce_exp(false, &s.exp(b)).ok()?.0.it, true) else { return None };
        let (Num::Nat(n) | Num::Int(n) | Num::Rat(n, _)) = n;
        let n = n.add(&Z::from(values.below(3) as i64 - 1));
        let old = s.var.get(x)?.clone();
        let put = |old: &Exp| {
            let it = match &old.it {
                NumE(Num::Nat(_)) if !n.is_neg() => NumE(Num::Nat(n.clone())),
                NumE(Num::Int(_)) => NumE(Num::Int(n.clone())),
                NumE(Num::Rat(..)) => NumE(Num::Rat(n.clone(), Z::from(1))),
                _ => return None,
            };
            Some(exp(it, old.at, old.note.clone()))
        };
        let new = match &old.it {
            CaseE(op, content, c) => {
                let TupE(es) = &content.it else { return None };
                let [e] = es.as_slice() else { return None };
                let content = exp(TupE(vec![put(e)?]), content.at, content.note.clone());
                exp(CaseE(op.clone(), content, *c), old.at, old.note.clone())
            }
            _ => put(&old)?,
        };
        s.add_var(&id(x, NO_REGION), new);
        Some(())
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
    fn text(&self, call: &Exp, args: &[Arg], result: Option<&Exp>, choices: Option<usize>) -> Result<String> {
        let shown = || match result {
            Some(result) => format!("{} = {}", spectec::print::exp(call), spectec::print::exp(result)),
            None => format!("{} is undefined", spectec::print::exp(call)),
        };
        let mut cx = Cx::new(self.lang);
        cx.closed = true;
        if let Some(i) = choices {
            cx.choices = format!("Choices.example_{}", i + 1);
        }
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
        let left = cx.open.iter().filter(|p| choices.is_none() || **p != "P");
        let binders: String = left.map(|p| format!(" ({p} : {})", parameter_type(p))).collect();
        let types = self.env.defs[self.x]
            .params
            .iter()
            .filter_map(|p| if let TypP(y) = &p.it { Some(format!(" ({} := Nat)", y.it)) } else { None });
        let name = self.lang.function_name(self.x);
        let term = term.replacen(&name, &(name.clone() + &types.collect::<String>()), 1);
        Ok(format!("example{binders} : {} := by compute\n", infix(&term, "=", &right, 50, true)))
    }
}
