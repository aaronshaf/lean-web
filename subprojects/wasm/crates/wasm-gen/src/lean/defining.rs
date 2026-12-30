//! The premises of the source in the form that its evaluator computes: it takes a premise that defines a variable only
//! where that is said (`LetPr`), and the source writes `if x = e`.

use std::collections::BTreeSet;

use spectec::env::{Env, TypEntry};
use spectec::il::*;
use spectec::subst::Subst;

use super::types::{sequence, vars, vars_of_args};

/// The functions that the source names as the inverse of others, by those.
type Inverse = Map<Name>;

/// The premises where those that define variables are definitions, each after what it uses; none if some variable has no
/// such premise.
pub fn defining(env: &Env, inverse: &Inverse, mut known: BTreeSet<Name>, all: &[Prem]) -> Option<Vec<Prem>> {
    let mut todo: Vec<Prem> = Vec::new();
    all.iter().for_each(|p| split(env, p, &mut todo));
    let mut prems = Vec::new();
    while !todo.is_empty() {
        let mut left = Vec::new();
        let before = todo.len();
        for p in todo {
            match define(&p, inverse, &known) {
                Some((p, new)) => {
                    known.extend(new);
                    prems.push(p);
                }
                None => left.push(p),
            }
        }
        if left.len() == before {
            return None;
        }
        todo = left;
    }
    Some(prems)
}

/// The type where the side conditions of its cases define their variables.
pub fn defining_type(env: &Env, inverse: &Inverse, entry: &TypEntry) -> TypEntry {
    let mut entry = entry.clone();
    for inst in &mut entry.insts {
        let VariantT(tcs) = &inst.typ.it else { continue };
        let mut tcs = tcs.clone();
        for tc in &mut tcs {
            let mut known: BTreeSet<Name> = vars_of_args(&inst.args).into_iter().map(|(x, _)| x).collect();
            if let TupT(xts) = &tc.con.typ.it {
                known.extend(xts.iter().map(|(x, _)| x.it.clone()));
            }
            if let Some(prems) = defining(env, inverse, known, &tc.con.prems) {
                tc.con.prems = prems;
            }
        }
        inst.typ = ph(VariantT(tcs), inst.typ.at);
    }
    entry
}

/// The premises that a conjunction is, and those of a relation that only gives them a name.
fn split(env: &Env, p: &Prem, out: &mut Vec<Prem>) {
    match &p.it {
        IfPr(e) => {
            if let BinE(BinOp::And, _, e1, e2) = &e.it {
                [e1, e2].into_iter().for_each(|e| split(env, &ph(IfPr(e.clone()), p.at), out));
                return;
            }
        }
        RulePr(x, _, _, e) => {
            if let Some([rule]) = env.rels.get(&x.it).map(|r| r.rules.as_slice())
                && let (TupE(formal), TupE(actual)) = (&rule.exp.it, &e.it)
                && formal.iter().all(|e| matches!(e.it, VarE(_)))
            {
                let mut s = Subst::default();
                for (a, b) in formal.iter().zip(actual) {
                    if let VarE(x) = &a.it {
                        s.add_var(x, b.clone());
                    }
                }
                s.prems(&rule.prems).iter().for_each(|p| split(env, p, out));
                return;
            }
        }
        _ => {}
    }
    out.push(p.clone());
}

/// Whether what is unknown in an expression follows from its value.
fn is_pattern(e: &Exp, known: &BTreeSet<Name>) -> bool {
    let go = |e: &Exp| is_pattern(e, known);
    match &e.it {
        VarE(_) => true,
        CaseE(_, e, _) | OptE(Some(e)) | SubE(e, ..) | CvtE(e, ..) | UncaseE(e, _) | ProjE(e, 0) => go(e),
        TupE(es) | ListE(es) => es.iter().all(go),
        StrE(fields, _) => fields.iter().all(|(_, e)| go(e)),
        CatE(e1, e2) => go(e1) && go(e2) && (has_length(e1, known) || has_length(e2, known)),
        IterE(e, ite) => go(e) && ite.vars.iter().all(|(_, e)| go(e)),
        _ => vars(e).iter().all(|(x, _)| known.contains(x)),
    }
}

/// Whether it is known how long a sequence is.
fn has_length(e: &Exp, known: &BTreeSet<Name>) -> bool {
    match &e.it {
        ListE(_) => true,
        IterE(_, IterExp { iter: Iter::ListN(n, _), .. }) => vars(n).iter().all(|(x, _)| known.contains(x)),
        CatE(e1, e2) => has_length(e1, known) && has_length(e2, known),
        _ => false,
    }
}

/// The premise where its variables are known, with the ones that it defines; none if some other has to come first.
fn define(p: &Prem, inverse: &Inverse, known: &BTreeSet<Name>) -> Option<(Prem, Vec<Name>)> {
    let unknown = |e: &Exp| -> Vec<Name> {
        vars(e).into_iter().map(|(x, _)| x).filter(|x| !known.contains(x)).collect()
    };
    match &p.it {
        IfPr(e) => {
            if unknown(e).is_empty() {
                return Some((p.clone(), vec![]));
            }
            let CmpE(CmpOp::Eq, _, e1, e2) = &e.it else { return None };
            for (pattern, value) in [(e1, e2), (e2, e1)] {
                if !unknown(value).is_empty() {
                    continue;
                }
                if is_pattern(pattern, known) {
                    return Some((ph(LetPr(vec![], pattern.clone(), value.clone()), p.at), unknown(pattern)));
                }
                // `$f(x, y) = z` for a `y` that is not known: it is `$inv_f(x, z)`.
                if let CallE(f, args) = &pattern.it
                    && let (Some((last, before)), Some(g)) = (args.split_last(), inverse.get(&f.it))
                    && let ExpA(y) = &last.it
                    && is_pattern(y, known)
                    && vars_of_args(before).iter().all(|(x, _)| known.contains(x))
                {
                    let mut args = before.to_vec();
                    args.push(ph(ExpA(value.clone()), last.at));
                    let call = CallE(Id { it: g.clone(), at: f.at }, args);
                    let value = exp(call, value.at, y.note.clone());
                    return Some((ph(LetPr(vec![], y.clone(), value), p.at), unknown(y)));
                }
            }
            None
        }
        IterPr(p1, ite) => {
            if ite.vars.iter().all(|(_, e)| unknown(e).is_empty()) {
                return Some((p.clone(), vec![]));
            }
            // `(x = e)*` for an `x*` that is not known: it is `e*`.
            let IfPr(e) = &p1.it else { return None };
            let CmpE(CmpOp::Eq, _, e1, e2) = &e.it else { return None };
            let whole = |e: &Exp| {
                let used = vars(e);
                let mine = ite.vars.iter().filter(|(x, _)| used.iter().any(|(y, _)| *y == x.it)).cloned();
                let t = sequence(&e.note, if matches!(ite.iter, Iter::Opt) { Iter::Opt } else { Iter::List });
                exp(IterE(e.clone(), IterExp { iter: ite.iter.clone(), vars: mine.collect() }), e.at, t)
            };
            let e = exp(CmpE(CmpOp::Eq, OpTyp::Bool, whole(e1), whole(e2)), p.at, bool_t(p.at));
            define(&ph(IfPr(e), p.at), inverse, known)
        }
        _ => Some((p.clone(), vec![])),
    }
}
