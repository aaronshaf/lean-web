//! Functions of the source as definitions of Lean.
//!
//! The clauses are tried in order, as the source's evaluator does: one applies if its patterns match and its
//! premises hold. A function is partial if no clause applies to some arguments, or if what a clause gives can be
//! undefined; then it gives an `Option`.

use std::collections::BTreeSet;
use std::rc::Rc;

use anyhow::{Context, Result, bail, ensure};
use spectec::il::*;
use spectec::subst::Subst;

use super::code::{Block, block, optional, tried};
use super::exp::{Asks, Cx, Extra, Fun, Group, Lang, Member, Step, app, paren};
use super::names;
use super::pat::{Pat, Supply, coerced, missing};
use super::types::*;

/// A clause, or one of the cases it was split into.
struct Row {
    /// Which clause it is of.
    clause: usize,
    pats: Vec<Pat>,
    /// What has to hold for the clause to apply.
    guards: Vec<Step>,
    /// What has to be defined for its result.
    steps: Vec<Step>,
    term: String,
}

/// A function that is defined.
pub struct Defined {
    pub text: String,
    /// The function by its name, where `text` defines it on a list from its end.
    after: String,
    pub kind: Fun,
    pub open: BTreeSet<&'static str>,
    pub compares: bool,
    /// The functions of its group that it calls, and those that it calls on each element of a list.
    pub calls: BTreeSet<Name>,
    pub eaches: BTreeSet<Name>,
}

pub struct Decl<'a> {
    pub id: &'a Id,
    pub params: &'a [Param],
    pub typ: &'a Typ,
    pub clauses: &'a [Clause],
}

/// Whether what a clause asks for can lead to the next one: because it does not hold, or because it is undefined.
fn can_fail(steps: &[Step]) -> bool {
    can_be_false(steps) || can_be_undefined(steps)
}

fn can_be_false(steps: &[Step]) -> bool {
    steps.iter().any(|s| matches!(s, Step::Cond(_) | Step::Match { sure: false, .. }))
}

/// Whether something in the steps can be undefined.
fn can_be_undefined(steps: &[Step]) -> bool {
    steps.iter().any(|s| matches!(s, Step::Let { .. } | Step::Need { .. }))
}

impl Cx<'_> {
    /// Takes the premises in an order in which each variable is defined before it is used.
    pub fn premises(&mut self, prems: &[Prem]) -> Result<()> {
        let mut todo: Vec<Prem> = Vec::new();
        prems.iter().for_each(|p| conjuncts(p, &mut todo));
        while !todo.is_empty() {
            let before = todo.len();
            let mut left = Vec::new();
            for p in todo {
                if !self.premise(&p)? {
                    left.push(p);
                }
            }
            ensure!(
                left.len() < before,
                "variables that no premise defines: {}",
                left.iter().map(spectec::print::prem).collect::<Vec<_>>().join("; ")
            );
            todo = left;
        }
        Ok(())
    }

    fn all_known(&self, vs: &[(Name, Typ)]) -> bool {
        vs.iter().all(|(x, _)| self.vars.contains_key(x))
    }

    /// Whether the premise could be taken now.
    fn premise(&mut self, p: &Prem) -> Result<bool> {
        match &p.it {
            ElsePr => Ok(true),
            IfPr(e) => {
                if self.all_known(&vars(e)) {
                    let prop = self.prop(e)?;
                    self.cond(prop);
                    return Ok(true);
                }
                let CmpE(CmpOp::Eq, _, e1, e2) = &e.it else { return Ok(false) };
                // A side whose variables are known defines those of the other.
                let first = self.all_known(&vars(e1));
                let (known, other) = if first { (e1, e2) } else { (e2, e1) };
                if !self.all_known(&vars(known)) || !self.solvable(other) {
                    return Ok(false);
                }
                let (term, t) = self.exp(known)?;
                self.define(other, &term, &t)?;
                Ok(true)
            }
            LetPr(_, e1, e2) => {
                if !self.all_known(&vars(e2)) {
                    return Ok(false);
                }
                let (term, t) = self.exp(e2)?;
                self.define(e1, &term, &t)?;
                Ok(true)
            }
            RulePr(x, _, _, e) => {
                // A relation with one rule that only gives another name to a premise.
                let rel = self.lang.types.env.rels.get(&x.it).context("a relation")?.clone();
                let [rule] = rel.rules.as_slice() else { bail!("the relation {} in a function", x.it) };
                let (TupE(formal), TupE(actual)) = (&rule.exp.it, &e.it) else {
                    bail!("the relation {}", x.it)
                };
                let mut s = Subst::default();
                for (a, b) in formal.iter().zip(actual) {
                    let VarE(y) = &a.it else { bail!("the relation {} in a function", x.it) };
                    s.add_var(y, b.clone());
                }
                self.premises(&s.prems(&rule.prems))?;
                Ok(true)
            }
            IterPr(p1, ite) => {
                let known = ite.vars.iter().all(|(_, source)| self.all_known(&vars(source)));
                let index_known = match &ite.iter {
                    Iter::ListN(n, _) => self.all_known(&vars(n)),
                    _ => true,
                };
                if !known || !index_known {
                    return self.define_each(p1, ite);
                }
                let mut inner = self.inner();
                let prop = match (ite.vars.as_slice(), &ite.iter) {
                    ([(x, source)], Iter::Opt | Iter::List) => {
                        let (xs, t) = self.exp(source)?;
                        let name = inner.bind(&x.it, &element(&self.lang.types.reduce(&t)?)?.0);
                        inner.premise(p1)?;
                        format!("∀ {name} ∈ {xs}, {}", super::exp::exists(&inner.steps, "True")?)
                    }
                    _ => {
                        // The elements are parts of a tuple, so that the condition can be decided.
                        let n = ite.vars.len() + usize::from(matches!(&ite.iter, Iter::ListN(_, Some(_))));
                        let Some((source, _)) = self.sources(ite, &mut inner)? else {
                            bail!("a premise for each of nothing")
                        };
                        let p = inner.fresh("p");
                        let part = |i| if n == 1 { p.clone() } else { format!("{p}{}", tuple_part(i, n)) };
                        let mut i = 0;
                        for (x, _) in &ite.vars {
                            inner.vars.get_mut(&x.it).context("a variable")?.term = part(i);
                            i += 1;
                        }
                        if let Iter::ListN(_, Some(x)) = &ite.iter {
                            inner.vars.get_mut(&x.it).context("an index")?.term = part(i);
                        }
                        inner.premise(p1)?;
                        format!("∀ {p} ∈ {source}, {}", super::exp::exists(&inner.steps, "True")?)
                    }
                };
                self.leave(&inner);
                self.cond(prop);
                Ok(true)
            }
        }
    }

    /// `(x = e)*` for a sequence `x*` that is not known: it is `e*`.
    fn define_each(&mut self, p: &Prem, ite: &IterExp) -> Result<bool> {
        let IfPr(e) = &p.it else { return Ok(false) };
        let CmpE(CmpOp::Eq, _, e1, e2) = &e.it else { return Ok(false) };
        for (a, b) in [(e1, e2), (e2, e1)] {
            let used = vars(b);
            let (theirs, others): (Vec<_>, Vec<_>) =
                ite.vars.iter().cloned().partition(|(x, _)| used.iter().any(|(y, _)| *y == x.it));
            let known = theirs.iter().all(|(_, source)| self.all_known(&vars(source)));
            if !known || theirs.is_empty() {
                continue;
            }
            // Both sides as sequences, each over its own variables.
            let mine: Vec<_> =
                ite.vars.iter().filter(|(x, _)| vars(a).iter().any(|(y, _)| *y == x.it)).cloned().collect();
            ensure!(
                others.iter().all(|(x, _)| mine.iter().any(|(y, _)| x.it == y.it)),
                "a variable of no side"
            );
            let it = if matches!(ite.iter, Iter::Opt) { Iter::Opt } else { Iter::List };
            let whole = exp(
                IterE(b.clone(), IterExp { iter: ite.iter.clone(), vars: theirs }),
                b.at,
                sequence(&b.note, it.clone()),
            );
            let (term, t) = self.exp(&whole)?;
            let side =
                exp(IterE(a.clone(), IterExp { iter: it.clone(), vars: mine }), a.at, sequence(&a.note, it));
            self.define(&side, &term, &t)?;
            return Ok(true);
        }
        Ok(false)
    }

    /// Whether an equation can define the unknown variables of the expression.
    fn solvable(&self, e: &Exp) -> bool {
        if self.all_known(&vars(e)) {
            return true;
        }
        match &e.it {
            VarE(_) => true,
            CvtE(e1, _, _) | CaseE(_, e1, _) | OptE(Some(e1)) | SubE(e1, _, _) => self.solvable(e1),
            ProjE(e1, 0) => match &e1.it {
                UncaseE(e2, _) => self.solvable(e2),
                _ => false,
            },
            TupE(es) | ListE(es) => es.iter().all(|e| self.solvable(e)),
            StrE(efs, _) => efs.iter().all(|(_, e)| self.solvable(e)),
            CatE(e1, e2) => {
                (matches!(e1.it, ListE(_)) || self.known_length(e1).is_some())
                    && self.solvable(e1)
                    && self.solvable(e2)
            }
            IterE(e1, ite) => {
                let mut inner = self.clone();
                ite.vars.iter().for_each(|(x, _)| {
                    inner.vars.remove(&x.it);
                });
                inner.solvable(e1) && ite.vars.iter().all(|(_, source)| self.solvable(source))
            }
            CallE(f, args) => {
                let Some((last, before)) = args.split_last() else { return false };
                let ExpA(e1) = &last.it else { return false };
                self.lang.inverse_of(&f.it).is_some()
                    && self.all_known(&vars_of_args(before))
                    && self.solvable(e1)
            }
            _ => false,
        }
    }
}

fn tuple_part(i: usize, n: usize) -> String {
    super::exp::projection(i, n)
}

/// The premises that a conjunction is.
fn conjuncts(p: &Prem, out: &mut Vec<Prem>) {
    if let IfPr(e) = &p.it
        && let BinE(BinOp::And, _, e1, e2) = &e.it
    {
        [e1, e2].into_iter().for_each(|e| conjuncts(&ph(IfPr(e.clone()), p.at), out));
        return;
    }
    out.push(p.clone());
}

impl Lang {
    /// The function that the source names as the inverse of another one.
    pub fn inverse_of(&self, x: &str) -> Option<Id> {
        self.inverse.get(x).map(|y| Id { it: y.clone(), at: NO_REGION })
    }
}

/// Functions that are defined together, in the order in which they use each other.
pub fn group(lang: &Lang, decls: &[Decl], recursive: bool) -> Result<Vec<String>> {
    let set = |x: &Name, kind: Fun| lang.funs.borrow_mut().insert(x.clone(), kind);
    for d in decls {
        extra(lang, d)?;
    }
    // Which parameter gets smaller is the first one that a clause takes apart.
    let mut members = Map::new();
    if recursive {
        for d in decls {
            let taken = d
                .params
                .iter()
                .enumerate()
                .position(|(i, _)| d.clauses.iter().any(|c| is_taken(lang, &c.args[i])));
            let member =
                Member { on: taken.unwrap_or(0), consumes: taken.is_some(), clauses: d.clauses.to_vec() };
            members.insert(d.id.it.clone(), member);
        }
    }
    let group = Rc::new(Group { members });
    // A function is total unless something in it is not.
    decls.iter().for_each(|d| {
        set(&d.id.it, Fun::Total);
    });
    let done = loop {
        let mut again = false;
        let mut done = Vec::new();
        for d in decls {
            if recursive && !group.members[&d.id.it].consumes {
                // It is written out where it is called, and defined at the end.
                done.push(None);
                continue;
            }
            let one = define(lang, d, recursive.then(|| group.clone()))?;
            again |= lang.funs.borrow().get(&d.id.it) != Some(&one.kind);
            set(&d.id.it, one.kind);
            if one.compares {
                lang.compares.borrow_mut().insert(d.id.it.clone());
            }
            lang.open.borrow_mut().insert(d.id.it.clone(), one.open.clone());
            done.push(Some(one));
        }
        if !again {
            break done;
        }
    };
    if !recursive {
        return Ok(done.into_iter().flatten().map(|d| d.text + &d.after).collect());
    }
    // Functions that call each other, directly or through others, are one definition.
    let calls = |i: usize| -> Vec<usize> {
        let all = done[i].iter().flat_map(|d| d.calls.iter().chain(&d.eaches));
        all.filter_map(|x| decls.iter().position(|d| d.id.it == *x)).collect()
    };
    let reaches = |from: usize, to: usize| {
        let (mut seen, mut todo) = (BTreeSet::new(), calls(from));
        while let Some(i) = todo.pop() {
            if seen.insert(i) {
                todo.extend(calls(i));
            }
        }
        seen.contains(&to)
    };
    let cyclic: Vec<usize> = (0..decls.len()).filter(|i| reaches(*i, *i)).collect();
    for i in &cyclic {
        ensure!(cyclic.iter().all(|j| reaches(*i, *j)), "two recursions in one group");
    }
    let mut out = Vec::new();
    let mut parts = Vec::new();
    let mut wrappers = Vec::new();
    for i in &cyclic {
        let (d, on) = (&decls[*i], group.members[&decls[*i].id.it].on);
        let (text, after) = done[*i].as_ref().map_or(("", ""), |d| (&d.text, &d.after));
        parts.push(format!("{text}{}", ending(d, on)));
        wrappers.extend((!after.is_empty()).then(|| after.to_string()));
    }
    let eaches: BTreeSet<Name> =
        cyclic.iter().filter_map(|i| done[*i].as_ref()).flat_map(|d| d.eaches.iter().cloned()).collect();
    for x in &eaches {
        let i = decls.iter().position(|d| d.id.it == *x).context("a function of the group")?;
        let (d, on) = (&decls[i], group.members[x].on);
        parts.push(format!(
            "{}{}",
            each(lang, d, on, lang.funs.borrow().get(x) == Some(&Fun::Partial))?,
            ending(d, on)
        ));
    }
    if parts.len() == 1 {
        out.append(&mut parts);
    } else if !parts.is_empty() {
        out.push(format!("mutual\n{}end\n", parts.join("\n")));
    }
    out.append(&mut wrappers);
    // The others are no recursions: they call what is there by now.
    let mut left: Vec<usize> = (0..decls.len()).filter(|i| !cyclic.contains(i)).collect();
    let uses = |i: usize| free_def(&decl_of(&decls[i])).def;
    while !left.is_empty() {
        let ready = left.iter().position(|i| {
            let used = uses(*i);
            !left.iter().any(|j| j != i && used.contains(&decls[*j].id.it))
        });
        let i = left.remove(ready.context("functions that are no recursion call each other")?);
        let one = define(lang, &decls[i], None)?;
        set(&decls[i].id.it, one.kind);
        lang.open.borrow_mut().insert(decls[i].id.it.clone(), one.open);
        out.push(one.text + &one.after);
    }
    Ok(out)
}

fn decl_of(d: &Decl) -> Def {
    ph(DecD(d.id.clone(), d.params.to_vec(), d.typ.clone(), d.clauses.to_vec()), d.id.at)
}

/// Whether the pattern is more than a variable.
fn is_taken(lang: &Lang, a: &Arg) -> bool {
    fn plain(lang: &Lang, e: &Exp) -> bool {
        match &e.it {
            VarE(_) => true,
            IterE(e1, ite) => plain(lang, e1) && ite.vars.iter().all(|(_, e)| plain(lang, e)),
            // A list in the source's type for lists.
            CaseE(_, e1, _) => {
                let own = lang.types.reduce(&e.note).ok().and_then(|t| lang.types.is_own(&t));
                matches!(&e1.it, TupE(es) if own.is_some() && es.iter().all(|e| plain(lang, e)))
            }
            _ => false,
        }
    }
    matches!(&a.it, ExpA(e) if !plain(lang, e))
}

/// What says which parameter gets smaller.
fn ending(d: &Decl, on: usize) -> String {
    let exps: Vec<bool> = d.params.iter().map(|p| matches!(p.it, ExpP(..))).collect();
    let on = exps[..on].iter().filter(|e| **e).count();
    let n = exps.iter().filter(|e| **e).count();
    let names: Vec<&str> = (0..n).map(|i| if i == on { "x" } else { "_" }).collect();
    let last = names.iter().rposition(|x| *x == "x").unwrap_or(0);
    format!("termination_by structural {} => x\n", names[..=last].join(" "))
}

/// The function on each element of a list.
fn each(lang: &Lang, d: &Decl, on: usize, partial: bool) -> Result<String> {
    let mut cx = Cx::new(lang);
    let name = names::ident(&format!("{}_each", d.id.it));
    let mut from = String::new();
    let (mut nil, mut cons, mut one, mut rest) = (vec![], vec![], vec![], vec![]);
    for (i, p) in d.params.iter().enumerate() {
        let ExpP(_, t) = &p.it else { bail!("{} on each element", d.id.it) };
        let typ = cx.typ(t)?;
        if i == on {
            from += &format!("{} → ", app("List", &[typ]));
            nil.push("[]".to_string());
            cons.push("x :: xs".to_string());
            one.push("x".to_string());
            rest.push("xs".to_string());
        } else {
            from += &format!("{typ} → ");
            let a = cx.fresh("a");
            nil.push("_".to_string());
            for v in [&mut cons, &mut one, &mut rest] {
                v.push(a.clone());
            }
        }
    }
    let result = app("List", &[cx.typ(d.typ)?]);
    let f = app(&format!("Spec.{}", names::def(&d.id.it)), &one);
    let fs = app(&format!("Spec.{name}"), &rest);
    let (typ, nothing, body) = if partial {
        let body = format!("({f}).bind fun y => ({fs}).bind fun ys => some (y :: ys)");
        (app("Option", &[result]), "some []", body)
    } else {
        (result, "[]", format!("{f} :: {fs}"))
    };
    Ok(format!(
        "/-- `${}` of each element. -/\ndef Spec.{name} : {from}{typ}\n  | {} => {nothing}\n  | {} => {body}\n",
        d.id.it,
        nil.join(", "),
        cons.join(", ")
    ))
}

/// Finds out whether the types of a function depend on a partial one.
fn extra(lang: &Lang, d: &Decl) -> Result<()> {
    let partial = |e: &Exp| match &strip_sub(e).it {
        CallE(f, _) => lang.funs.borrow().get(&f.it) == Some(&Fun::Partial),
        _ => false,
    };
    let in_typ = |t: &Typ| match &t.it {
        VarT(_, args) => args.iter().find_map(|a| match &a.it {
            ExpA(e) if partial(e) => Some(strip_sub(e).clone()),
            _ => None,
        }),
        _ => None,
    };
    let types: Vec<Option<Exp>> = d
        .params
        .iter()
        .map(|p| if let ExpP(_, t) = &p.it { in_typ(t) } else { None })
        .chain([in_typ(d.typ)])
        .collect();
    let Some(at) = types.iter().position(Option::is_some) else { return Ok(()) };
    let e = types[at].clone().context("a type")?;
    let new = var("extra", &e.note);
    let mut params: Vec<Param> = Vec::new();
    for (i, p) in d.params.iter().enumerate() {
        if i == at {
            params.push(ph(ExpP(id("extra", e.at), e.note.clone()), e.at));
        }
        params.push(match &p.it {
            ExpP(x, t) => ph(ExpP(x.clone(), replace(t, &e, &new)), p.at),
            _ => p.clone(),
        });
    }
    if at == d.params.len() {
        params.push(ph(ExpP(id("extra", e.at), e.note.clone()), e.at));
    }
    let extra = Extra { at, exp: e.clone(), params, typ: replace(d.typ, &e, &new) };
    lang.extra.borrow_mut().insert(d.id.it.clone(), extra);
    Ok(())
}

fn strip_sub(e: &Exp) -> &Exp {
    match &e.it {
        SubE(e1, _, _) => strip_sub(e1),
        _ => e,
    }
}

/// The type with another expression in place of `from` in its arguments.
fn replace(t: &Typ, from: &Exp, to: &Exp) -> Typ {
    fn in_exp(e: &Exp, from: &Exp, to: &Exp) -> Exp {
        match &e.it {
            _ if eq_exp(e, from) => to.clone(),
            SubE(e1, s, t) => exp(SubE(in_exp(e1, from, to), s.clone(), t.clone()), e.at, e.note.clone()),
            _ => e.clone(),
        }
    }
    let VarT(x, args) = &t.it else { return t.clone() };
    let args = args.iter().map(|a| match &a.it {
        ExpA(e) => ph(ExpA(in_exp(e, from, to)), a.at),
        _ => a.clone(),
    });
    ph(VarT(x.clone(), args.collect()), t.at)
}

/// Defines a function, unless its premises are relations or do not say how to compute it.
pub fn define(lang: &Lang, d: &Decl, group: Option<Rc<Group>>) -> Result<Defined> {
    // A value that the types depend on is a parameter too.
    let extra = lang.extra.borrow().get(&d.id.it).cloned();
    let clauses: Vec<Clause>;
    let d = &match &extra {
        None => Decl { id: d.id, params: d.params, typ: d.typ, clauses: d.clauses },
        Some(extra) => {
            clauses = d.clauses.iter().map(|c| with_extra(d, extra, c)).collect::<Result<_>>()?;
            Decl { id: d.id, params: &extra.params, typ: &extra.typ, clauses: &clauses }
        }
    };
    let mut open = BTreeSet::new();
    let mut compares = false;
    let (mut calls, mut eaches) = (BTreeSet::new(), BTreeSet::new());
    let mut write_row = |i: usize, s: &Subst, terms: Option<Vec<String>>| -> Result<Row> {
        let c = &d.clauses[i];
        let mut cx = Cx::new(lang);
        cx.reversed = reversed(d).map(|i| (d.id.it.clone(), i));
        cx.group = group.clone();
        let mut row = row(&mut cx, d, c, s, terms).with_context(|| format!("line {}", c.at.left.line))?;
        row.clause = i;
        open.extend(cx.open.iter().copied());
        compares |= cx.compares;
        calls.append(&mut cx.calls);
        eaches.append(&mut cx.eaches);
        Ok(row)
    };
    let mut rows = Vec::new();
    for (i, c) in d.clauses.iter().enumerate() {
        for s in splits(lang, d, c)? {
            let row = write_row(i, &s, None)?;
            rows.push((s, row));
        }
    }
    let width = d.params.iter().filter(|p| matches!(p.it, ExpP(..))).count();
    let whole = vec![Pat::Any; width];
    let first: Vec<(&[Pat], bool)> =
        rows.iter().map(|(_, r)| (r.pats.as_slice(), can_fail(&r.guards))).collect();
    // Rows that no value comes to are left out.
    let mut kept: Vec<Vec<Row>> = Vec::new();
    let mut done: Vec<Vec<Pat>> = Vec::new();
    for (mut pats, tried) in cases(&first, whole.clone(), vec![])
        .with_context(|| format!("clauses of {} with other patterns", d.id.it))?
    {
        if tried.is_empty() || missing(&done, &pats).is_none() {
            continue;
        }
        name(&mut pats, tried.iter().map(|i| first[*i].0));
        let mut group = Vec::new();
        for i in tried {
            let (s, row) = &rows[i];
            let mut row = write_row(row.clause, s, Some(terms(&row.pats, &pats)))?;
            row.pats = pats.clone();
            group.push(row);
        }
        done.push(pats);
        kept.push(group);
    }
    let mut partial = false;
    // The patterns where some clause always applies.
    let sure = kept.iter().filter(|g| g.last().is_some_and(|r| !can_fail(&r.guards)));
    let sure: Vec<Vec<Pat>> = sure.map(|g| g[0].pats.clone()).collect();
    let mut asks = vec![Asks::default(); d.clauses.len()];
    for r in kept.iter().flatten() {
        let a = &mut asks[r.clause];
        a.reached = true;
        a.can_be_false |= can_be_false(&r.guards);
        a.can_be_undefined |= can_be_undefined(&r.guards);
    }
    lang.asks.borrow_mut().insert(d.id.it.clone(), asks);
    let uncovered = missing(&sure, &whole).is_some();
    // What a clause asks for can be undefined in a total function, where another clause follows.
    let binds = |r: &Row| r.guards.iter().any(|s| matches!(s, Step::Let { .. }));
    partial |= uncovered || kept.iter().flatten().any(|r| can_fail(&r.steps) || binds(r));
    let is_whole = |kept: &[Vec<Row>]| {
        missing(&kept.iter().map(|g| g[0].pats.clone()).collect::<Vec<_>>(), &whole).is_none()
    };
    let mut arms = Vec::new();
    for g in &kept {
        let mut out = Block::new("none");
        for r in g.iter().rev() {
            let term = if partial { app("some", std::slice::from_ref(&r.term)) } else { r.term.clone() };
            let result = block(&r.steps, Block::new(term), &Block::new("none"))?;
            out = block(&r.guards, result, &out)?;
        }
        arms.push((g[0].pats.clone(), out));
    }
    if !is_whole(&kept) {
        arms.push((whole.clone(), Block::new("none")));
    }
    let clauses = if kept.iter().any(|g| g[..g.len() - 1].iter().any(|r| can_fail(&r.guards))) {
        ensure!(reversed(d).is_none(), "conditions in {}, which starts from the end of a list", d.id.it);
        let mut arms = Vec::new();
        for g in &kept {
            let rows = g.iter().map(|r| tried(&r.guards, &optional(&r.steps, &r.term)?));
            let mut lines = vec!["[".to_string()];
            lines.extend(rows.collect::<Result<Vec<_>>>()?.iter().map(|r| format!("  {r},")));
            if let Some(last) = lines.last_mut() {
                *last = format!("{}]", last.trim_end_matches(','));
            }
            arms.push((g[0].pats.clone(), Block { monadic: false, lines }));
        }
        if !is_whole(&kept) {
            arms.push((whole.clone(), Block::new("[]")));
        }
        Some(tried_clauses(lang, d, &arms, partial, &open, compares)?)
    } else {
        None
    };
    // Whether an undefined premise leads from one clause to another.
    let undefined = kept.iter().any(|g| g[..g.len() - 1].iter().any(|r| can_be_undefined(&r.guards)));
    lang.tried.borrow_mut().insert(d.id.it.clone(), clauses.map(|text| (text, undefined)));
    let (text, after) = write(lang, d, &arms, partial, &open, compares)?;
    let kind = if partial { Fun::Partial } else { Fun::Total };
    Ok(Defined { text, after, kind, open, compares, calls, eaches })
}

/// The clause with the value that the types depend on among its arguments.
fn with_extra(d: &Decl, extra: &Extra, c: &Clause) -> Result<Clause> {
    let mut s = Subst::default();
    for (p, a) in d.params.iter().zip(&c.args) {
        let (ExpP(x, _), ExpA(e)) = (&p.it, &a.it) else { bail!("an argument of another kind") };
        s.add_var(x, e.clone());
    }
    let mut c = c.clone();
    c.args.insert(extra.at, ph(ExpA(s.exp(&extra.exp)), c.at));
    Ok(c)
}

/// The rows that values come to, by their patterns: of the values that have the patterns `of` and do not get a result in the rows
/// `before`. Each of `rows` has its patterns, and whether it can lead to the next one. The first patterns that fit a value are its own,
/// and its rows are in the order of the source.
fn cases(rows: &[(&[Pat], bool)], of: Vec<Pat>, before: Vec<usize>) -> Result<Vec<(Vec<Pat>, Vec<usize>)>> {
    let shape = |ps: &[Pat]| ps.iter().map(Pat::shape).collect::<Vec<_>>();
    let mut out = Vec::new();
    for i in before.last().map_or(0, |i| i + 1)..rows.len() {
        let (pats, falls) = rows[i];
        let Some(both) = meet_all(&of, pats)? else { continue };
        let is_all = shape(&both) == shape(&of);
        let tried = [before.as_slice(), &[i]].concat();
        if falls {
            out.append(&mut cases(rows, both, tried)?);
        } else {
            out.push((both, tried));
        }
        if is_all {
            return Ok(out);
        }
    }
    out.push((of, before));
    Ok(out)
}

/// The pattern of what fits both, if there is something.
fn meet(a: &Pat, b: &Pat) -> Result<Option<Pat>> {
    Ok(match (a, b) {
        (Pat::Any, p) | (p, Pat::Any) => Some(p.clone()),
        (Pat::Var(_), Pat::Var(_)) => Some(a.clone()),
        (Pat::Var(_), p) | (p, Pat::Var(_)) => Some(p.clone()),
        (Pat::Literal(x), Pat::Literal(y)) => (x == y).then(|| a.clone()),
        (Pat::Con { name, args, all }, Pat::Con { name: other, args: others, .. }) => {
            if name != other {
                return Ok(None);
            }
            meet_all(args, others)?.map(|args| Pat::Con { name: name.clone(), args, all: all.clone() })
        }
        (Pat::Tuple(ps), Pat::Tuple(qs)) => meet_all(ps, qs)?.map(Pat::Tuple),
        _ => bail!("{} and {}", a.show(), b.show()),
    })
}

fn meet_all(a: &[Pat], b: &[Pat]) -> Result<Option<Vec<Pat>>> {
    a.iter().zip(b).map(|(p, q)| meet(p, q)).collect()
}

/// Gives a name to every part of the patterns that a row needs, and to no two the same.
fn name<'p>(pats: &mut [Pat], rows: impl Iterator<Item = &'p [Pat]>) {
    fn all(p: &mut Pat, f: &mut dyn FnMut(&mut Pat)) {
        match p {
            Pat::Any | Pat::Var(_) => f(p),
            Pat::Literal(_) => {}
            Pat::Con { args: ps, .. } | Pat::Tuple(ps) => ps.iter_mut().for_each(|p| all(p, f)),
        }
    }
    fn needed(p: &mut Pat, by: &Pat) {
        match (p, by) {
            (p @ Pat::Any, Pat::Var(x)) => *p = Pat::Var(x.clone()),
            // The whole of it is needed, so its parts are.
            (p, Pat::Var(_)) => all(p, &mut |p| {
                if matches!(p, Pat::Any) {
                    *p = Pat::Var("x".into());
                }
            }),
            (Pat::Con { args: ps, .. }, Pat::Con { args: qs, .. }) | (Pat::Tuple(ps), Pat::Tuple(qs)) => {
                ps.iter_mut().zip(qs).for_each(|(p, q)| needed(p, q));
            }
            _ => {}
        }
    }
    rows.for_each(|row| pats.iter_mut().zip(row).for_each(|(p, q)| needed(p, q)));
    // Two values cannot have one name.
    let (mut seen, mut n) = (BTreeSet::new(), 0);
    pats.iter_mut().for_each(|p| {
        all(p, &mut |p| {
            if let Pat::Var(x) = p
                && !seen.insert(x.clone())
            {
                *x = format!("{x}_{n}");
                seen.insert(x.clone());
            }
            n += 1;
        });
    });
}

/// What the variables of a row's patterns are, one after the other, where a value has the patterns `of`.
fn terms(row: &[Pat], of: &[Pat]) -> Vec<String> {
    let mut out = Vec::new();
    for pair in row.iter().zip(of) {
        match pair {
            (Pat::Any, _) | (Pat::Var(_), Pat::Any) => out.push("_".to_string()),
            (Pat::Var(_), p) => out.push(paren(&p.show())),
            (Pat::Con { args: ps, .. }, Pat::Con { args: qs, .. }) | (Pat::Tuple(ps), Pat::Tuple(qs)) => {
                out.append(&mut terms(ps, qs));
            }
            _ => {}
        }
    }
    out
}

/// The parameter that some clause takes apart from its end, `xs ++ [x]`.
fn reversed(d: &Decl) -> Option<usize> {
    let from_end = |a: &Arg| match &a.it {
        ExpA(e) => {
            matches!(&e.it, CatE(e1, e2) if matches!(e2.it, ListE(_)) && !matches!(e1.it, ListE(_) | CatE(..)))
        }
        _ => false,
    };
    d.clauses.iter().find_map(|c| c.args.iter().position(from_end))
}

/// Every way in which a clause's variables of a smaller type are values of the larger one that is matched.
fn splits(lang: &Lang, _: &Decl, c: &Clause) -> Result<Vec<Subst>> {
    let mut xs = Vec::new();
    for a in &c.args {
        if let ExpA(e) = &a.it {
            coerced(e, &mut xs);
        }
    }
    Cx::new(lang).splits(&xs)
}

fn row(cx: &mut Cx, d: &Decl, c: &Clause, s: &Subst, names_: Option<Vec<String>>) -> Result<Row> {
    let mut supply = match names_ {
        Some(names) => Supply::with(names),
        None => Supply::default(),
    };
    // The clause calls the parameters that are types and functions by its own names.
    let mut own = s.clone();
    let mut to_args = Subst::default();
    for (p, a) in d.params.iter().zip(&c.args) {
        match (&p.it, &a.it) {
            (TypP(x), TypA(t)) => {
                let VarT(y, _) = &t.it else { bail!("a type as a pattern") };
                own.add_typ(y, ph(VarT(x.clone(), vec![]), NO_REGION));
            }
            (DefP(_, ps, t), DefA(f)) => {
                let name = names::def(&f.it);
                cx.used.insert(name.clone());
                cx.defs.insert(f.it.clone(), (name, ps.clone(), t.clone()));
            }
            (ExpP(..), ExpA(_)) => {}
            _ => bail!("an argument of another kind"),
        }
    }
    let mut pats = Vec::new();
    let on = cx.group.as_ref().and_then(|g| g.members.get(&d.id.it)).filter(|m| m.consumes).map(|m| m.on);
    for (i, (p, a)) in d.params.iter().zip(&c.args).enumerate() {
        if let (ExpP(x, t), ExpA(e)) = (&p.it, &a.it) {
            let mut e = own.exp(e);
            if matches!(e.it, CallE(..)) || matches!(&e.it, SubE(e1, _, _) if matches!(e1.it, CallE(..))) {
                // The value that types depend on, for these arguments.
                e = cx.lang.types.reduce_exp(&e)?;
            }
            let before: BTreeSet<Name> = cx.vars.keys().cloned().collect();
            let pat = cx.pattern(&e, &to_args.typ(t), &mut supply)?;
            if on == Some(i) && !matches!(pat, Pat::Var(_) | Pat::Any) {
                cx.parts = cx.vars.keys().filter(|x| !before.contains(*x)).cloned().collect();
            }
            pats.push(pat);
            to_args.add_var(x, e);
        }
    }
    cx.settle(supply)?;
    cx.premises(&own.prems(&c.prems))?;
    let guards = std::mem::take(&mut cx.steps);
    let term = cx.exp_as(&own.exp(&c.exp), &to_args.typ(d.typ))?;
    Ok(Row { clause: 0, pats, guards, steps: std::mem::take(&mut cx.steps), term })
}

/// The type of a parameter that is a function: one that can be undefined.
pub fn function_type(cx: &Cx, ps: &[Param], t: &Typ) -> Result<String> {
    let mut cx = cx.inner();
    let mut out = String::new();
    for p in ps {
        let ExpP(x, t) = &p.it else { bail!("a parameter of a parameter") };
        let typ = cx.typ(t)?;
        let used =
            ps.iter().any(|q| matches!(&q.it, ExpP(_, u) if vars_of_typ(u).iter().any(|(y, _)| *y == x.it)))
                || vars_of_typ(t).iter().any(|(y, _)| *y == x.it);
        let name = cx.bind(&x.it, t);
        out += &if used || &*x.it == "N" {
            format!("({name} : {typ}) → ")
        } else {
            format!("{} → ", paren(&typ))
        };
    }
    Ok(out + &app("Option", &[cx.typ(t)?]))
}

/// The parameters that are types and functions, as binders.
pub fn binders(
    cx: &mut Cx,
    params: &[Param],
    open: &BTreeSet<&'static str>,
    compares: bool,
) -> Result<String> {
    let mut out = String::new();
    for p in open {
        out += &format!(" ({p} : {})", super::parameter_type(p));
    }
    for p in params {
        match &p.it {
            TypP(x) => {
                let x = names::ident(&x.it);
                out += &format!(" {{{x} : Type}}");
                if compares {
                    out += &format!(" [DecidableEq {x}]");
                }
            }
            DefP(x, ps, t) => {
                let name = names::def(&x.it);
                out += &format!(" ({name} : {})", function_type(cx, ps, t)?);
            }
            _ => {}
        }
    }
    Ok(out)
}

/// What becomes of each clause for some arguments, in their order, as `Spec.<f>_tried`; and the theorem that the function gives
/// what the first one gives that applies.
fn tried_clauses(
    lang: &Lang,
    d: &Decl,
    arms: &[(Vec<Pat>, Block)],
    partial: bool,
    open: &BTreeSet<&'static str>,
    compares: bool,
) -> Result<String> {
    let name = format!("{}_tried", names::def(&d.id.it));
    let (text, _) = write_as(lang, d, &name, arms, &|t| app("List", &[app("Tried", &[t])]), open, compares)?;
    let mut cx = Cx::new(lang);
    let mut head = binders(&mut cx, d.params, open, compares)?;
    let mut args: Vec<String> = open.iter().map(|p| p.to_string()).collect();
    args.extend(d.params.iter().filter_map(|p| match &p.it {
        DefP(x, ..) => Some(names::def(&x.it)),
        _ => None,
    }));
    // The source can give a value the name of its type.
    cx.used.extend(
        d.params.iter().filter_map(|p| if let TypP(x) = &p.it { Some(names::ident(&x.it)) } else { None }),
    );
    for p in d.params {
        if let ExpP(x, t) = &p.it {
            let typ = cx.typ(t)?;
            // One without a name in the source has none that others use.
            let x = if &*x.it == "_" { cx.fresh("x") } else { cx.bind(&x.it, t) };
            head += &format!(" ({x} : {typ})");
            args.push(x);
        }
    }
    let f = format!("Spec.{}", names::def(&d.id.it));
    let call = app(&f, &args);
    let call = if partial { call } else { app("some", &[call]) };
    let first = app("firstTaken", &[app(&format!("Spec.{name}"), &args)]);
    Ok(format!(
        "/-- What becomes of the clauses of `${0}`. -/\n{text}\n/-- `${0}` is what the first clause gives that applies. -/\ntheorem {f}_eq_first{head} : {call} = {first} := by\n  tried {f} Spec.{name}\n",
        d.id.it
    ))
}

fn write(
    lang: &Lang,
    d: &Decl,
    arms: &[(Vec<Pat>, Block)],
    partial: bool,
    open: &BTreeSet<&'static str>,
    compares: bool,
) -> Result<(String, String)> {
    let typ = |t| if partial { app("Option", &[t]) } else { t };
    write_as(lang, d, &names::def(&d.id.it), arms, &typ, open, compares)
}

/// A definition with the name, whose result `result` makes of the function's.
fn write_as(
    lang: &Lang,
    d: &Decl,
    name: &str,
    arms: &[(Vec<Pat>, Block)],
    result: &dyn Fn(String) -> String,
    open: &BTreeSet<&'static str>,
    compares: bool,
) -> Result<(String, String)> {
    let mut cx = Cx::new(lang);
    let head = binders(&mut cx, d.params, open, compares)?;
    let result = |cx: &Cx| -> Result<String> { Ok(result(cx.typ(d.typ)?)) };
    let exps: Vec<(&Id, &Typ)> =
        d.params.iter().filter_map(|p| if let ExpP(x, t) = &p.it { Some((x, t)) } else { None }).collect();
    // One clause for everything has its names as parameters.
    if let [(pats, body)] = arms
        && pats.iter().all(|p| matches!(p, Pat::Var(_) | Pat::Any))
    {
        let mut out = format!("def Spec.{name}{head}");
        for (p, (x, t)) in pats.iter().zip(&exps) {
            let typ = cx.typ(t)?;
            let x_ = match p {
                Pat::Var(y) => {
                    cx.vars.insert(x.it.clone(), super::exp::Var { term: y.clone(), typ: (*t).clone() });
                    y.clone()
                }
                _ => cx.bind(&x.it, t),
            };
            out += &format!(" ({x_} : {typ})");
        }
        let head = format!("{out} : {} :=", result(&cx)?);
        let lines = if body.lines.len() == 1 && !body.monadic {
            vec![head, format!("  {}", body.lines[0])]
        } else {
            body.after(&head)
        };
        return Ok((lines.join("\n") + "\n", String::new()));
    }
    let back = reversed(d);
    let mut out = format!("def Spec.{name}{}{head} :", if back.is_some() { "_rev" } else { "" });
    for (i, (x, t)) in exps.iter().enumerate() {
        let typ = cx.typ(t)?;
        let later = exps[i + 1..].iter().map(|(_, t)| *t).chain([d.typ]);
        let used = &*x.it != "_" && later.into_iter().any(|t| vars_of_typ(t).iter().any(|(y, _)| *y == x.it));
        if used {
            let x = cx.bind(&x.it, t);
            out += &format!(" ({x} : {typ}) →");
        } else {
            out += &format!(" {} →", if typ.contains('→') { paren(&typ) } else { typ });
        }
    }
    out += &format!(" {}\n", result(&cx)?);
    for (pats, body) in arms {
        let pats = pats.iter().map(Pat::show).collect::<Vec<_>>().join(", ");
        for line in body.after(&format!("| {pats} =>")) {
            out += &format!("  {line}\n");
        }
    }
    let mut after = String::new();
    if back.is_some() {
        // Only functions of one list are defined so.
        let [(x, t)] = exps.as_slice() else { bail!("a function of the end of a list and more") };
        let x = names::var(if &*x.it == "_" { "xs" } else { &x.it });
        after = format!(
            "def Spec.{name}{head} ({x} : {}) : {} := Spec.{name}_rev {x}.reverse\n",
            cx.typ(t)?,
            result(&cx)?
        );
    }
    Ok((out, after))
}
