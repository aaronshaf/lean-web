//! Single changes of the clauses of a function, each a mistake that a translation could make: a number that is one more, another
//! comparison or operation, two arguments or two parts in the other order, another variable, case or field of the same type, a
//! condition the other way round or left out, a clause left out. An example sees a change when the evaluator gives something else with it: then the
//! build would fail if the function in Lean had that mistake.

use std::cell::Cell;
use std::collections::BTreeSet;
use std::rc::Rc;

use spectec::env::{Env, Outcome};
use spectec::il::*;
use spectec::int::Z;

use super::hand;
use super::types::vars_of_args;

/// How many steps the evaluator gets with a change, for each that it needs without one, and at least.
const TIMES: u64 = 20;
const LEAST: u64 = 2_000;

/// Where in a clause a change is. With one in a pattern other arguments can come to the clause.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part {
    /// All of it is left out.
    Whole,
    Pattern,
    Condition,
    Result,
}

/// A function with one change, which is in the clause at the place `clause`.
pub struct Mutant {
    pub clause: usize,
    pub what: String,
    pub part: Part,
    /// Whether some call of the changed function has a result that is too large to compute, so that it is not known what it gives.
    pub too_large: Cell<bool>,
    /// The evaluator with the function so changed.
    pub env: Env,
}

impl Mutant {
    /// Whether a call sees the change: it gives something else. Without the change it gives `result`, or nothing, after so many
    /// steps, and `shown` is what became of the clauses.
    pub fn is_seen(
        &self,
        x: &Name,
        call: &Exp,
        (result, steps): (Option<&Exp>, u64),
        shown: &BTreeSet<(Name, usize, Outcome)>,
        changed: &Rc<BTreeSet<Name>>,
    ) -> bool {
        // Only a clause that the evaluator comes to can make a difference, with the change or without it.
        let is_reached = shown.iter().any(|(y, i, _)| y == x && *i == self.clause);
        let comes_now = || match (&call.it, self.env.defs.get(x)) {
            (CallE(_, args), Some(def)) if self.part == Part::Pattern => {
                self.env.can_match(args, &def.clauses[self.clause])
            }
            _ => false,
        };
        if !is_reached && !comes_now() {
            return false;
        }
        let Some(trace) = &self.env.trace else { return false };
        let limit = LEAST.max(TIMES * steps);
        trace.steps.set(0);
        trace.limit.set(limit);
        trace.too_large.set(false);
        trace.memo.borrow_mut().changed = changed.clone();
        let other = self.env.reduce_exp(false, call);
        trace.memo.borrow_mut().changed = Rc::default();
        trace.limit.set(0);
        if trace.too_large.get() {
            self.too_large.set(true);
            return false;
        }
        match (other, result) {
            // The function would not end any more. Any other error is about the change and not about the result.
            (Err(_), _) => trace.steps.get() > limit,
            (Ok((e, true)), Some(result)) => spectec::eval::is_value(&e) && !eq_exp(&e, result),
            (Ok((e, true)), None) => spectec::eval::is_value(&e),
            (Ok((_, false)), Some(_)) => true,
            (Ok((_, false)), None) => false,
        }
    }
}

/// The variables that a part of a clause can use, with their types.
type Scope = Vec<(Id, Typ)>;

struct Changes<'a> {
    env: &'a Env,
    /// Whether it is a pattern: there only what is written down can be another one.
    pattern: bool,
}

impl Changes<'_> {
    /// What can stand in the place of `e`, with the change in words.
    fn here(&self, e: &Exp, scope: &Scope) -> Vec<(String, ExpK)> {
        let mut out = Vec::new();
        let mut put = |what: String, it: ExpK| out.push((what, it));
        let text = || spectec::print::exp(e);
        if self.pattern {
            match &e.it {
                NumE(Num::Nat(n)) => put(format!("{} + 1", text()), NumE(Num::Nat(n.add(&Z::from(1))))),
                BoolE(b) => put(format!("not {}", text()), BoolE(!b)),
                CaseE(..) => out.extend(self.next_case(e)),
                _ => {}
            }
            return out;
        }
        if let NumT(t @ (NumTyp::Nat | NumTyp::Int)) = e.note.it {
            let one = if t == NumTyp::Nat { Num::Nat(Z::from(1)) } else { Num::Int(Z::from(1)) };
            let one = exp(NumE(one), e.at, e.note.clone());
            put(format!("{} + 1", text()), BinE(BinOp::Add, OpTyp::Num(t), e.clone(), one));
        }
        if matches!(e.note.it, BoolT) {
            let not = if let BoolE(b) = e.it { BoolE(!b) } else { UnE(UnOp::Not, OpTyp::Bool, e.clone()) };
            put(format!("not {}", text()), not);
        }
        match &e.it {
            VarE(x) => {
                for (y, _) in scope.iter().filter(|(y, t)| y.it != x.it && eq_typ(t, &e.note)) {
                    put(format!("{} for {}", y.it, x.it), VarE(y.clone()));
                }
            }
            UnE(UnOp::Minus, _, e1) => put(format!("no minus in {}", text()), e1.it.clone()),
            BinE(op, t, a, b) => {
                let other = match op {
                    BinOp::Add => BinOp::Sub,
                    BinOp::Sub | BinOp::Mul | BinOp::Pow => BinOp::Add,
                    BinOp::Div => BinOp::Mul,
                    BinOp::Mod => BinOp::Div,
                    BinOp::And => BinOp::Or,
                    BinOp::Or => BinOp::And,
                    _ => BinOp::And,
                };
                put(format!("another operation in {}", text()), BinE(other, *t, a.clone(), b.clone()));
            }
            CmpE(op, t, a, b) => {
                let edge = match op {
                    CmpOp::Lt => Some(CmpOp::Le),
                    CmpOp::Le => Some(CmpOp::Lt),
                    CmpOp::Gt => Some(CmpOp::Ge),
                    CmpOp::Ge => Some(CmpOp::Gt),
                    CmpOp::Eq | CmpOp::Ne => None,
                };
                if let Some(edge) = edge {
                    put(format!("the edge in {}", text()), CmpE(edge, *t, a.clone(), b.clone()));
                }
            }
            CatE(a, b) => {
                put(format!("the other order in {}", text()), CatE(b.clone(), a.clone()));
            }
            ListE(es) if es.len() > 1 => {
                put(format!("the other order in {}", text()), ListE(es.iter().rev().cloned().collect()));
            }
            OptE(Some(_)) => put(format!("nothing for {}", text()), OptE(None)),
            CallE(f, args) => {
                for i in 0..args.len() {
                    if is_a_theorem(f, i) {
                        continue;
                    }
                    for j in i + 1..args.len() {
                        if let (ExpA(a), ExpA(b)) = (&args[i].it, &args[j].it)
                            && eq_typ(&a.note, &b.note)
                            && !eq_exp(a, b)
                            && !self.has_dependents(f, &[i, j])
                            && !hand::is_symmetric(&f.it, args, i, j)
                        {
                            let mut args = args.clone();
                            args.swap(i, j);
                            put(format!("the other order in {}", text()), CallE(f.clone(), args));
                        }
                    }
                }
            }
            CaseE(..) => out.extend(self.next_case(e)),
            DotE(e1, a) => {
                if let Ok((dt, true)) = self.env.reduce_typdef(&e1.note)
                    && let StructT(fields) = &dt.it
                    && let Some(i) = fields.iter().position(|f| f.atom.it == a.it)
                {
                    let others = fields[i + 1..].iter().chain(&fields[..i]);
                    if let Some(f) = others.into_iter().find(|f| eq_typ(&f.con.typ, &fields[i].con.typ)) {
                        put(format!("the next field in {}", text()), DotE(e1.clone(), f.atom.clone()));
                    }
                }
            }
            _ => {}
        }
        out
    }

    /// Whether the type of another argument or of the result depends on one of these arguments. In the other order such a call has no
    /// type, so no translation that Lean reads can have it.
    fn has_dependents(&self, f: &Id, places: &[usize]) -> bool {
        let Some(def) = self.env.defs.get(&f.it) else { return false };
        places.iter().filter_map(|i| def.params.get(*i)).any(|p| {
            let ExpP(x, _) = &p.it else { return false };
            let typs = def.params.iter().filter_map(|p| if let ExpP(_, t) = &p.it { Some(t) } else { None });
            typs.chain([&def.typ]).any(|t| free_typ(t).var.contains(&x.it))
        })
    }

    /// The next case of the type that has the same content.
    fn next_case(&self, e: &Exp) -> Option<(String, ExpK)> {
        let CaseE(op, content, checked) = &e.it else { return None };
        let Ok((dt, true)) = self.env.reduce_typdef(&e.note) else { return None };
        let VariantT(cases) = &dt.it else { return None };
        let i = cases.iter().position(|c| c.op.same(op))?;
        let fits = |c: &&TypCase| c.con.prems.is_empty() && eq_typ(&c.con.typ, &cases[i].con.typ);
        let next = cases[i + 1..].iter().chain(&cases[..i]).find(fits)?;
        let what = format!("the next case for {}", spectec::print::exp(e));
        Some((what, CaseE(next.op.clone(), content.clone(), *checked)))
    }

    /// `e` with a change in one place.
    fn exp(&self, e: &Exp, scope: &Scope) -> Vec<(String, Exp)> {
        let put = |it: ExpK| exp(it, e.at, e.note.clone());
        let mut out: Vec<(String, Exp)> =
            self.here(e, scope).into_iter().map(|(what, it)| (what, put(it))).collect();
        let mut part = |e1: &Exp, whole: &dyn Fn(Exp) -> ExpK| {
            out.extend(self.exp(e1, scope).into_iter().map(|(what, x)| (what, put(whole(x)))));
        };
        let with = |es: &[Exp], i: usize, x: Exp| {
            let mut es = es.to_vec();
            es[i] = x;
            es
        };
        match &e.it {
            VarE(_) | BoolE(_) | NumE(_) | TextE(_) | SizeE(_) | OptE(None) => {}
            UnE(op, t, e1) => part(e1, &|x| UnE(*op, *t, x)),
            BinE(op, t, e1, e2) => {
                part(e1, &|x| BinE(*op, *t, x, e2.clone()));
                part(e2, &|x| BinE(*op, *t, e1.clone(), x));
            }
            CmpE(op, t, e1, e2) => {
                part(e1, &|x| CmpE(*op, *t, x, e2.clone()));
                part(e2, &|x| CmpE(*op, *t, e1.clone(), x));
            }
            TupE(es) => (0..es.len()).for_each(|i| part(&es[i], &|x| TupE(with(es, i, x)))),
            ListE(es) => (0..es.len()).for_each(|i| part(&es[i], &|x| ListE(with(es, i, x)))),
            ProjE(e1, i) => part(e1, &|x| ProjE(x, *i)),
            CaseE(op, e1, c) => part(e1, &|x| CaseE(op.clone(), x, *c)),
            UncaseE(e1, op) => part(e1, &|x| UncaseE(x, op.clone())),
            OptE(Some(e1)) => part(e1, &|x| OptE(Some(x))),
            TheE(e1) => part(e1, &TheE),
            LiftE(e1) => part(e1, &LiftE),
            LenE(e1) => part(e1, &LenE),
            DotE(e1, a) => part(e1, &|x| DotE(x, a.clone())),
            CvtE(e1, t1, t2) => part(e1, &|x| CvtE(x, *t1, *t2)),
            SubE(e1, t1, t2) => part(e1, &|x| SubE(x, t1.clone(), t2.clone())),
            StrE(fields, c) => {
                for (i, (a, e1)) in fields.iter().enumerate() {
                    part(e1, &|x| {
                        let mut fields = fields.clone();
                        fields[i] = (a.clone(), x);
                        StrE(fields, *c)
                    });
                }
            }
            CompE(e1, e2) => {
                part(e1, &|x| CompE(x, e2.clone()));
                part(e2, &|x| CompE(e1.clone(), x));
            }
            MemE(e1, e2) => {
                part(e1, &|x| MemE(x, e2.clone()));
                part(e2, &|x| MemE(e1.clone(), x));
            }
            CatE(e1, e2) => {
                part(e1, &|x| CatE(x, e2.clone()));
                part(e2, &|x| CatE(e1.clone(), x));
            }
            IdxE(e1, e2) => {
                part(e1, &|x| IdxE(x, e2.clone()));
                part(e2, &|x| IdxE(e1.clone(), x));
            }
            SliceE(e1, e2, e3) => {
                part(e1, &|x| SliceE(x, e2.clone(), e3.clone()));
                part(e2, &|x| SliceE(e1.clone(), x, e3.clone()));
                part(e3, &|x| SliceE(e1.clone(), e2.clone(), x));
            }
            UpdE(e1, p, e2) => {
                part(e1, &|x| UpdE(x, p.clone(), e2.clone()));
                part(e2, &|x| UpdE(e1.clone(), p.clone(), x));
                let paths = self.path(p, scope).into_iter();
                out.extend(paths.map(|(what, p)| (what, put(UpdE(e1.clone(), p, e2.clone())))));
            }
            ExtE(e1, p, e2) => {
                part(e1, &|x| ExtE(x, p.clone(), e2.clone()));
                part(e2, &|x| ExtE(e1.clone(), p.clone(), x));
                let paths = self.path(p, scope).into_iter();
                out.extend(paths.map(|(what, p)| (what, put(ExtE(e1.clone(), p, e2.clone())))));
            }
            CallE(f, args) => {
                for (i, a) in args.iter().enumerate() {
                    if is_a_theorem(f, i) {
                        continue;
                    }
                    if let ExpA(e1) = &a.it {
                        part(e1, &|x| {
                            let mut args = args.clone();
                            args[i] = ph(ExpA(x), a.at);
                            CallE(f.clone(), args)
                        });
                    }
                }
            }
            IterE(e1, ite) => {
                let inner = inside(scope, ite);
                let bodies = self.exp(e1, &inner).into_iter();
                out.extend(bodies.map(|(what, x)| (what, put(IterE(x, ite.clone())))));
                let ites = self.iteration(ite, scope).into_iter();
                out.extend(ites.map(|(what, ite)| (what, put(IterE(e1.clone(), ite)))));
            }
        }
        out
    }

    fn iteration(&self, ite: &IterExp, scope: &Scope) -> Vec<(String, IterExp)> {
        let mut out = Vec::new();
        if let Iter::ListN(n, x) = &ite.iter {
            let counts = self.exp(n, scope).into_iter();
            out.extend(counts.map(|(what, n)| {
                (what, IterExp { iter: Iter::ListN(n, x.clone()), vars: ite.vars.clone() })
            }));
        }
        for (i, (x, e)) in ite.vars.iter().enumerate() {
            for (what, e) in self.exp(e, scope) {
                let mut vars = ite.vars.clone();
                vars[i] = (x.clone(), e);
                out.push((what, IterExp { iter: ite.iter.clone(), vars }));
            }
        }
        out
    }

    fn path(&self, p: &Path, scope: &Scope) -> Vec<(String, Path)> {
        let put = |it: PathK| path(it, p.at, p.note.clone());
        let mut out = Vec::new();
        let mut before = |p1: &Path, whole: &dyn Fn(Path) -> PathK| {
            out.extend(self.path(p1, scope).into_iter().map(|(what, x)| (what, put(whole(x)))));
        };
        match &p.it {
            RootP => {}
            IdxP(p1, e) => {
                before(p1, &|x| IdxP(x, e.clone()));
                out.extend(self.exp(e, scope).into_iter().map(|(what, x)| (what, put(IdxP(p1.clone(), x)))));
            }
            SliceP(p1, e1, e2) => {
                before(p1, &|x| SliceP(x, e1.clone(), e2.clone()));
                let first = self.exp(e1, scope).into_iter();
                out.extend(first.map(|(what, x)| (what, put(SliceP(p1.clone(), x, e2.clone())))));
                let second = self.exp(e2, scope).into_iter();
                out.extend(second.map(|(what, x)| (what, put(SliceP(p1.clone(), e1.clone(), x)))));
            }
            DotP(p1, a) => before(p1, &|x| DotP(x, a.clone())),
        }
        out
    }

    fn premise(&self, p: &Prem, scope: &Scope) -> Vec<(String, Prem)> {
        match &p.it {
            IfPr(e) => {
                let mut out: Vec<(String, Prem)> =
                    self.exp(e, scope).into_iter().map(|(what, e)| (what, ph(IfPr(e), p.at))).collect();
                let always = exp(BoolE(true), e.at, e.note.clone());
                out.push((
                    format!("without the condition {}", spectec::print::exp(e)),
                    ph(IfPr(always), p.at),
                ));
                out
            }
            LetPr(qs, e1, e2) => {
                let all = self.exp(e2, scope).into_iter();
                all.map(|(what, e2)| (what, ph(LetPr(qs.clone(), e1.clone(), e2), p.at))).collect()
            }
            IterPr(p1, ite) => {
                let mut out: Vec<(String, Prem)> = Vec::new();
                let bodies = self.premise(p1, &inside(scope, ite)).into_iter();
                out.extend(bodies.map(|(what, p1)| (what, ph(IterPr(p1, ite.clone()), p.at))));
                let ites = self.iteration(ite, scope).into_iter();
                out.extend(ites.map(|(what, ite)| (what, ph(IterPr(p1.clone(), ite), p.at))));
                out
            }
            RulePr(..) | ElsePr => vec![],
        }
    }
}

/// Whether no example can tell what an argument is for: of the NaNs that `$nans_` gets it only matters whether all of them are canonical,
/// and where they are not, the result is too large to compute. What each operator gives it is a theorem of `Wasm.Nans`.
fn is_a_theorem(f: &Id, i: usize) -> bool {
    &*f.it == "nans_" && i == 1
}

/// What the body of an iteration can use.
fn inside(scope: &Scope, ite: &IterExp) -> Scope {
    let mut out = scope.clone();
    for (x, e) in &ite.vars {
        let t = match &e.note.it {
            IterT(t, _) => t.clone(),
            _ => e.note.clone(),
        };
        out.push((x.clone(), t));
    }
    out
}

/// The clause with each of the changes, and the part that it is in.
fn changed(env: &Env, c: &Clause) -> Vec<(Clause, String, Part)> {
    let mut changes = Changes { env, pattern: true };
    // The variables that have a value: those of the patterns, and then what each premise defines.
    let mut known: BTreeSet<Name> = vars_of_args(&c.args).into_iter().map(|(x, _)| x).collect();
    let scope = |known: &BTreeSet<Name>| -> Scope {
        let all = c.quants.iter().filter_map(|q| if let ExpP(x, t) = &q.it { Some((x, t)) } else { None });
        all.filter(|(x, _)| known.contains(&x.it)).map(|(x, t)| (x.clone(), t.clone())).collect()
    };
    let mut out = Vec::new();
    for (i, a) in c.args.iter().enumerate() {
        let ExpA(e) = &a.it else { continue };
        for (what, e) in changes.exp(e, &vec![]) {
            let mut args = c.args.clone();
            args[i] = ph(ExpA(e), a.at);
            out.push((Clause { args, ..c.clone() }, what, Part::Pattern));
        }
    }
    changes.pattern = false;
    for (i, p) in c.prems.iter().enumerate() {
        for (what, p) in changes.premise(p, &scope(&known)) {
            let mut prems = c.prems.clone();
            prems[i] = p;
            out.push((Clause { prems, ..c.clone() }, what, Part::Condition));
        }
        known.extend(bound_prem(p).var);
    }
    for (what, e) in changes.exp(&c.exp, &scope(&known)) {
        out.push((Clause { exp: e, ..c.clone() }, what, Part::Result));
    }
    out
}

/// The function `x` with each of the changes in the clause at the place `i`.
pub fn mutants(env: &Env, x: &Name, i: usize) -> Vec<Mutant> {
    let put = |clause: Option<Clause>, what: String, part: Part| {
        let mut env = env.clone();
        let mut def = (*env.defs[x]).clone();
        match clause {
            Some(clause) => def.clauses[i] = clause,
            None => drop(def.clauses.remove(i)),
        }
        Rc::make_mut(&mut env.defs).insert(x.clone(), Rc::new(def));
        Mutant { clause: i, what, part, too_large: Cell::new(false), env }
    };
    // Without its only clause a function has no result, and one without an example that has a result stops the generator.
    let mut out = Vec::new();
    if env.defs[x].clauses.len() > 1 {
        out.push(put(None, "without this clause".to_string(), Part::Whole));
    }
    out.extend(
        changed(env, &env.defs[x].clauses[i])
            .into_iter()
            .map(|(clause, what, part)| put(Some(clause), what, part)),
    );
    out
}
