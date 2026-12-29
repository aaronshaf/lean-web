//! Relations as inductive propositions: a constructor for each rule. The functions that cannot be computed are
//! propositions of the same kind, over the arguments and the result, with a constructor for each clause.

use std::collections::BTreeSet;

use anyhow::{Context, Result, bail, ensure};
use spectec::il::*;
use spectec::subst::Subst;

use super::con::{Builder, Contents, components, contents, key, parts};
use super::exp::{Cx, Fun, Lang, app, operand};
use super::fun::{Decl, binders};
use super::names;
use super::pat::coerced;
use super::types::*;

/// How many of the parts of a relation its rules are chosen by, for `otherwise`: those before the arrow, or all.
pub fn inputs(op: &Mixop, n: usize) -> usize {
    fn count<A>(m: &Mix<A>, seen: &mut usize, arrow: &mut Option<usize>) {
        let atom = |a: &Atom, seen: usize, arrow: &mut Option<usize>| {
            if a.it.text().starts_with("~>") {
                arrow.get_or_insert(seen);
            }
        };
        match m {
            Mix::Arg(_) => *seen += 1,
            Mix::Atom(a) => atom(a, *seen, arrow),
            Mix::Brack(_, m, _) => count(m, seen, arrow),
            Mix::Infix(m1, a, m2) => {
                count(m1, seen, arrow);
                atom(a, *seen, arrow);
                count(m2, seen, arrow);
            }
            Mix::Seq(ms) => ms.iter().for_each(|m| count(m, seen, arrow)),
        }
    }
    let (mut seen, mut arrow) = (0, None);
    count(op, &mut seen, &mut arrow);
    arrow.unwrap_or(n)
}

/// Whether no value can be both, as far as constructors tell.
fn apart(types: &Types, a: &Exp, b: &Exp) -> bool {
    let apart = |a: &Exp, b: &Exp| apart(types, a, b);
    // A case is the same one in a larger type.
    let strip = |e: &Exp| match &e.it {
        SubE(e1, ..) if matches!(e1.it, CaseE(..)) => e1.clone(),
        _ => e.clone(),
    };
    let (a, b) = (strip(a), strip(b));
    match (&a.it, &b.it) {
        (CaseE(o1, e1, _), CaseE(o2, e2, _)) => !o1.same(o2) || apart(e1, e2),
        (TupE(xs), TupE(ys)) => xs.iter().zip(ys).any(|(x, y)| apart(x, y)),
        (OptE(None), OptE(Some(_))) | (OptE(Some(_)), OptE(None)) => true,
        (OptE(Some(x)), OptE(Some(y))) => apart(x, y),
        // A value of a smaller type is no case that this type does not have.
        (SubE(_, small, _), CaseE(op, ..)) | (CaseE(op, ..), SubE(_, small, _)) => {
            let small = types.reduce(small).and_then(|t| Ok(types.variant(&t)?.0));
            small.is_ok_and(|v| !v.cases.iter().any(|c| c.op.same(op)))
        }
        (ListE(_) | CatE(..), ListE(_) | CatE(..)) => {
            let (xs, ys) = (runs(&a), runs(&b));
            match (xs.as_slice(), ys.as_slice()) {
                ([Some(xs)], [Some(ys)]) => {
                    xs.len() != ys.len() || xs.iter().zip(ys).any(|(x, y)| apart(x, y))
                }
                ([Some(whole)], runs) | (runs, [Some(whole)]) => !has_place(types, whole, runs),
                _ => {
                    let front = |xs: &[Option<Vec<Exp>>]| xs.first().cloned().flatten().unwrap_or_default();
                    let back = |xs: &[Option<Vec<Exp>>]| {
                        xs.last().cloned().flatten().unwrap_or_default().into_iter().rev().collect::<Vec<_>>()
                    };
                    front(&xs).iter().zip(&front(&ys)).any(|(x, y)| apart(x, y))
                        || back(&xs).iter().zip(&back(&ys)).any(|(x, y)| apart(x, y))
                }
            }
        }
        _ => false,
    }
}

/// The elements of a list that are known, in runs, with `None` for a sequence of any length.
fn runs(e: &Exp) -> Vec<Option<Vec<Exp>>> {
    match &e.it {
        CatE(e1, e2) => {
            let (mut out, more) = (runs(e1), runs(e2));
            for run in more {
                match (out.last_mut(), run) {
                    (Some(Some(xs)), Some(ys)) => xs.extend(ys),
                    (_, run) => out.push(run),
                }
            }
            out
        }
        ListE(es) => vec![Some(es.clone())],
        _ => vec![None],
    }
}

/// Whether the runs, with anything where they have `None`, can be the whole list.
fn has_place(types: &Types, whole: &[Exp], runs: &[Option<Vec<Exp>>]) -> bool {
    match runs {
        [] => whole.is_empty(),
        [None, rest @ ..] => (0..=whole.len()).any(|i| has_place(types, &whole[i..], rest)),
        [Some(run), rest @ ..] => {
            run.len() <= whole.len()
                && !run.iter().zip(whole).any(|(x, y)| apart(types, x, y))
                && has_place(types, &whole[run.len()..], rest)
        }
    }
}

/// A rule of a relation, or a clause of a function that is a proposition.
struct Case {
    name: String,
    quants: Vec<Param>,
    /// The parts of the relation: first what the case is chosen by.
    parts: Vec<Exp>,
    prems: Vec<Prem>,
    line: u32,
}

impl Case {
    fn contents(&self, lang: &Lang) -> Contents {
        let mut out = Contents::new();
        self.parts.iter().for_each(|e| contents(&lang.types, e, &mut out));
        out
    }
}

/// A proposition over some parts, of which the first `inputs` choose the case.
struct Shape<'a> {
    name: String,
    /// What it is in the source.
    doc: String,
    parts: &'a [(Id, Typ)],
    inputs: usize,
}

/// The type of a proposition over the parts.
fn arrows(cx: &Cx, parts: &[(Id, Typ)]) -> Result<String> {
    let mut cx = cx.inner();
    let mut out = String::new();
    for (i, (x, t)) in parts.iter().enumerate() {
        let typ = cx.typ(t)?;
        let used = parts[i + 1..].iter().any(|(_, t)| vars_of_typ(t).iter().any(|(y, _)| *y == x.it));
        out += &if used {
            format!("({} : {typ}) → ", cx.bind(&x.it, t))
        } else {
            format!("{} → ", operand(&typ, 25))
        };
    }
    Ok(out + "Prop")
}

/// That a case before `cases[i]` applies, as a proposition over the inputs: its name, and its text.
fn before(lang: &Lang, shape: &Shape, cases: &[Case], i: usize) -> Result<(String, String)> {
    let (mine, n) = (&cases[i], shape.inputs);
    let name = format!("Spec.{}.before_{}", shape.name, mine.name);
    let mut text = String::new();
    // Only those that can be for the same thing.
    let possible = |c: &&Case| !c.parts[..n].iter().zip(&mine.parts).any(|(a, b)| apart(&lang.types, a, b));
    for c in cases[..i].iter().filter(possible) {
        let mut b = Builder::new(lang);
        b.quantify(&c.quants, &c.contents(lang))?;
        let terms = b.values(&shape.parts[..n], &c.parts[..n], &mut Subst::default())?;
        // Where its own `otherwise` does not hold, another of these applies.
        b.premises(&c.prems)?;
        ensure!(b.cx.open.is_empty(), "an `otherwise` that depends on a parameter");
        text += &b.finish(&c.name, app(&name, &terms)).text();
    }
    ensure!(!text.is_empty(), "an `otherwise` after nothing");
    let from = arrows(&Cx::new(lang), &shape.parts[..n])?;
    let head = format!("/-- Something before `{}` applies. -/\ninductive {name} : {from} where\n", mine.name);
    Ok((name, head + &text))
}

/// The inductive proposition with a constructor for each case, and before it those that say when an `otherwise`
/// does not hold. `open` gets the parameters that it needs, and has those that it takes.
fn inductive(
    lang: &Lang,
    shape: &Shape,
    cases: &[Case],
    open: &mut BTreeSet<&'static str>,
) -> Result<Vec<String>> {
    let mut out = Vec::new();
    let taken = open.clone();
    let mut cons = String::new();
    let name = format!("Spec.{}", shape.name);
    for (i, c) in cases.iter().enumerate() {
        let here = || format!("line {}, {}", c.line, c.name);
        let mut b = Builder::new(lang);
        b.quantify(&c.quants, &c.contents(lang)).with_context(here)?;
        let mut s = Subst::default();
        let n = shape.inputs;
        let mut terms = b.values(&shape.parts[..n], &c.parts[..n], &mut s).with_context(here)?;
        if c.prems.iter().any(|p| matches!(p.it, ElsePr)) {
            let (other, text) = before(lang, shape, cases, i).with_context(here)?;
            b.premise(format!("¬ {}", app(&other, &terms)));
            out.push(text);
        }
        b.premises(&c.prems).with_context(here)?;
        terms.extend(b.values(&shape.parts[n..], &c.parts[n..], &mut s).with_context(here)?);
        open.extend(b.cx.open.iter().copied());
        let args: Vec<String> = taken.iter().map(|p| p.to_string()).chain(terms).collect();
        cons += &b.finish(&c.name, app(&name, &args)).text();
    }
    let mut cx = Cx::new(lang);
    let head = binders(&mut cx, &[], &taken, false)?;
    let from = arrows(&cx, shape.parts)?;
    out.push(format!("/-- `{}` -/\ninductive {name}{head} : {from} where\n{cons}", shape.doc));
    Ok(out)
}

/// Relations that need each other, or one.
pub fn relations(lang: &Lang, defs: &[&Def]) -> Result<Vec<String>> {
    let mut rels = Vec::new();
    for d in defs {
        let RelD(x, params, op, typ, rules) = &d.it else { bail!("a relation") };
        ensure!(params.is_empty(), "a relation with parameters");
        let mut names_: BTreeSet<String> = BTreeSet::new();
        let mut cases = Vec::new();
        for r in rules {
            let base = if r.id.it.is_empty() { "mk".to_string() } else { names::rule(&r.id.it) };
            let mut name = base.clone();
            let mut k = 2;
            while !names_.insert(name.clone()) {
                name = format!("{}_{k}", base);
                k += 1;
            }
            let (quants, prems) = (r.quants.clone(), r.prems.clone());
            cases.push(Case { name, quants, parts: components(&r.exp), prems, line: r.at.left.line });
        }
        rels.push((x, op, parts(typ), cases));
    }
    // What they take first is known when all of their rules are, which can use them themselves.
    let mut open: BTreeSet<&'static str> = BTreeSet::new();
    loop {
        let taken = open.clone();
        for (x, ..) in &rels {
            lang.open.borrow_mut().insert(key(&x.it), taken.clone());
        }
        let (mut first, mut out) = (Vec::new(), Vec::new());
        for (x, op, parts, cases) in &rels {
            let doc = op.text().replace('`', "");
            let shape = Shape { name: names::def(&x.it), doc, parts, inputs: inputs(op, parts.len()) };
            let mut own = taken.clone();
            let mut texts = inductive(lang, &shape, cases, &mut own).with_context(|| x.it.to_string())?;
            open.extend(own);
            out.extend(texts.pop());
            first.append(&mut texts);
        }
        if open == taken {
            first.push(if out.len() == 1 {
                out.remove(0)
            } else {
                format!("mutual\n{}end\n", out.join("\n"))
            });
            return Ok(first);
        }
    }
}

/// A function as a proposition over its arguments and its result, under the name `name`.
pub fn graph(lang: &Lang, d: &Decl, name: &str) -> Result<Vec<String>> {
    let mut parts = Vec::new();
    for p in d.params {
        let ExpP(x, t) = &p.it else { bail!("a proposition over what is no value") };
        parts.push((x.clone(), t.clone()));
    }
    parts.push((id("_", d.typ.at), d.typ.clone()));
    let mut cases = Vec::new();
    for (i, c) in d.clauses.iter().enumerate() {
        let all = split(lang, c)?;
        let several = all.len() > 1;
        for (k, c) in all.into_iter().enumerate() {
            let name =
                if several { format!("clause_{}_{}", i + 1, k + 1) } else { format!("clause_{}", i + 1) };
            let mut parts = Vec::new();
            for a in &c.args {
                let ExpA(e) = &a.it else { bail!("a proposition over what is no value") };
                parts.push(e.clone());
            }
            parts.push(c.exp);
            cases.push(Case { name, quants: c.quants, parts, prems: c.prems, line: c.at.left.line });
        }
    }
    let inputs = d.params.len();
    let shape = Shape { name: name.to_string(), doc: format!("${} = …", d.id.it), parts: &parts, inputs };
    lang.funs.borrow_mut().insert(d.id.it.clone(), Fun::Graph);
    let mut open = BTreeSet::new();
    loop {
        let taken: BTreeSet<&'static str> = open.clone();
        lang.open.borrow_mut().insert(d.id.it.clone(), taken.clone());
        let out = inductive(lang, &shape, &cases, &mut open)?;
        if open == taken {
            return Ok(out);
        }
    }
}

/// The clause for each case of the variables whose values are of a larger type, without the cases that no value
/// of these types has: the types of the others depend on which case it is.
fn split(lang: &Lang, c: &Clause) -> Result<Vec<Clause>> {
    let mut xs = Vec::new();
    for a in &c.args {
        if let ExpA(e) = &a.it {
            coerced(e, &mut xs);
        }
    }
    xs.retain(|(_, t)| matches!(lang.types.names_of(t), Ok(Some(_))));
    let mut out = Vec::new();
    for s in Cx::new(lang).splits(&xs)? {
        let args = s.args(&c.args);
        let mut fits = true;
        for a in &args {
            if let ExpA(e) = &a.it {
                fits = fits && is_possible(lang, e)?;
            }
        }
        if fits {
            let quants =
                c.quants.iter().filter(|q| !matches!(&q.it, ExpP(x, _) if s.var.contains_key(&x.it)));
            out.push(Clause {
                quants: quants.map(|q| s.param(q)).collect(),
                args,
                exp: s.exp(&c.exp),
                prems: s.prems(&c.prems),
                at: c.at,
            });
        }
    }
    Ok(out)
}

/// Whether the side conditions of the cases in a value can hold.
fn is_possible(lang: &Lang, e: &Exp) -> Result<bool> {
    match &e.it {
        CaseE(op, e1, _) => {
            let r = lang.types.reduce(&e.note)?;
            if lang.types.is_own(&r).is_none() {
                let (v, mut s) = lang.types.variant(&r)?;
                let case = v.cases.iter().find(|c| c.op.same(op)).context("a case")?;
                if let (TupT(xts), TupE(es)) = (&case.con.typ.it, &e1.it) {
                    xts.iter().zip(es).for_each(|((x, _), e)| s.add_var(x, e.clone()));
                }
                for p in &case.con.prems {
                    if let IfPr(e) = &p.it
                        && matches!(lang.types.reduce_exp(&s.exp(e))?.it, BoolE(false))
                    {
                        return Ok(false);
                    }
                }
            }
            is_possible(lang, e1)
        }
        TupE(es) | ListE(es) => {
            for e in es {
                if !is_possible(lang, e)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        SubE(e1, ..) | OptE(Some(e1)) => is_possible(lang, e1),
        _ => Ok(true),
    }
}
