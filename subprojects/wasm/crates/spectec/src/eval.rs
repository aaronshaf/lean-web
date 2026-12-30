//! Reduction, matching, equivalence and subtyping in the internal language, as far as the
//! official tool goes with them: it computes what it can and leaves the rest.

use crate::env::{Env, Outcome, TypEntry};
use crate::il::*;
use crate::int::Z;
use crate::num::Partial;
use crate::subst::Subst;
use std::rc::Rc;

/// A result, and whether it is defined: an undefined one still carries how far it got.
pub type R<T> = Result<(T, bool), Error>;

/// The value of a result, noting in `$ok` when it is undefined.
macro_rules! get {
    ($ok:ident, $r:expr) => {{
        let (value, defined) = $r?;
        $ok &= defined;
        value
    }};
}

fn typ_error<T>(at: Region, t: &Typ, expected: &str) -> Result<T, Error> {
    error(at, format!("validation error: type `{}` is not {expected}", crate::print::typ(t)))
}

fn nat(n: usize) -> ExpK {
    NumE(Num::Nat(Z::from(n as i64)))
}

fn nat_e(n: usize, at: Region) -> Exp {
    exp(nat(n), at, nat_t(at))
}

/// `it` in the place of `e`.
fn at(it: ExpK, e: &Exp) -> Exp {
    exp(it, e.at, e.note.clone())
}

fn index(e: &Exp) -> Option<usize> {
    match &e.it {
        NumE(Num::Nat(n)) => n.to_usize(),
        _ => None,
    }
}

/// The sequence that `x*` ranges over, where the body is `x` itself.
fn whole<'e>(body: &Exp, ite: &'e IterExp) -> Option<&'e Exp> {
    match (&body.it, ite.vars.as_slice()) {
        (VarE(x), [(y, xs)]) if x.it == y.it => Some(xs),
        _ => None,
    }
}

/// The length of a sequence, if a pattern says it.
fn length(e: &Exp) -> Option<usize> {
    match &e.it {
        ListE(es) => Some(es.len()),
        IterE(_, IterExp { iter: Iter::ListN(n, _), .. }) => index(n),
        CatE(e1, e2) => Some(length(e1)? + length(e2)?),
        _ => None,
    }
}

fn head_normal(e: &Exp) -> bool {
    match &e.it {
        BoolE(_) | NumE(_) | TextE(_) | OptE(_) | ListE(_) | TupE(_) | CaseE(..) | StrE(..) => true,
        SubE(e, _, _) => head_normal(e),
        _ => false,
    }
}

pub fn is_value(e: &Exp) -> bool {
    if e.done.get() {
        return true;
    }
    match &e.it {
        BoolE(_) | NumE(_) | TextE(_) | OptE(None) => true,
        ListE(es) | TupE(es) => es.iter().all(is_value),
        OptE(Some(e)) | CaseE(_, e, true) | SubE(e, _, _) => is_value(e),
        StrE(efs, true) => efs.iter().all(|(_, e)| is_value(e)),
        _ => false,
    }
}

/// A sequence that is longer than this is not computed.
const LONGEST: usize = 1 << 12;

fn elements(e: &Exp) -> &Vec<Exp> {
    match &e.it {
        ListE(es) => es,
        _ => panic!("not a list: {}", crate::print::exp(e)),
    }
}

fn option(e: &Exp) -> &Option<Exp> {
    match &e.it {
        OptE(eo) => eo,
        _ => panic!("not an option: {}", crate::print::exp(e)),
    }
}

fn elem_typ(t: &Typ) -> &Typ {
    match &t.it {
        IterT(t1, _) => t1,
        _ => panic!("not the type of an iteration: {}", crate::print::typ(t)),
    }
}

/// What matches two elements, given what is found so far.
type Matcher<'a, T> = &'a mut dyn FnMut(&Subst, &T, &T) -> R<Option<Subst>>;

/// Matches lists element by element, each with what the ones before found.
fn match_list<T>(s: &Subst, xs: &[T], ys: &[T], f: Matcher<T>) -> R<Option<Subst>> {
    let mut ok = true;
    let mut s = s.clone();
    for i in 0..xs.len().max(ys.len()) {
        let (Some(x), Some(y)) = (xs.get(i), ys.get(i)) else { return Ok((None, false)) };
        match get!(ok, f(&s, x, y)) {
            Some(found) => s.extend(found),
            None => return Ok((None, ok)),
        }
    }
    Ok((Some(s), ok))
}

/// Whether a value has the form of a pattern, whatever its numbers and the lengths of its sequences are.
fn alike(x: &Exp, y: &Exp) -> bool {
    let all = |xs: &[Exp], ys: &[Exp]| xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| alike(x, y));
    match (&x.it, &y.it) {
        (_, VarE(_)) | (NumE(_), NumE(_)) | (OptE(None), OptE(None)) => true,
        (NumE(_), CvtE(..) | UnE(..)) => true,
        (CaseE(o1, x, _), CaseE(o2, y, _)) => o1.same(o2) && alike(x, y),
        (TupE(xs), TupE(ys)) | (ListE(xs), ListE(ys)) => all(xs, ys),
        (OptE(Some(x)), OptE(Some(y))) => alike(x, y),
        (ListE(xs), CatE(y1, y2)) => match (&y1.it, &y2.it) {
            (ListE(ys), _) if ys.len() <= xs.len() => {
                all(&xs[..ys.len()], ys) && alike(&at(ListE(xs[ys.len()..].to_vec()), x), y2)
            }
            (_, ListE(ys)) if ys.len() <= xs.len() => {
                let n = xs.len() - ys.len();
                alike(&at(ListE(xs[..n].to_vec()), x), y1) && all(&xs[n..], ys)
            }
            _ => false,
        },
        (ListE(xs), IterE(y, _)) => xs.iter().all(|x| alike(x, y)),
        (OptE(x), IterE(y, _)) => x.iter().all(|x| alike(x, y)),
        (SubE(x, ..), _) => alike(x, y),
        (_, SubE(y, ..)) => alike(x, y),
        _ => false,
    }
}

fn typfield<'a>(t: &Typ, tfs: &'a [TypField], a: &Atom) -> Result<&'a Content, Error> {
    match tfs.iter().find(|f| f.atom.it == a.it) {
        Some(f) => Ok(&f.con),
        None => typ_error(a.at, t, &format!("a record with field `{}`", a.it.text())),
    }
}

fn typcase<'a>(t: &Typ, tcs: &'a [TypCase], op: &Mixop, at: Region) -> Result<&'a Content, Error> {
    match tcs.iter().find(|c| c.op.same(op)) {
        Some(c) => Ok(&c.con),
        None => typ_error(at, t, &format!("a variant with case `{}`", op.text())),
    }
}

/// What to do with what a path leads to, and the part of the path that could not be followed.
type Then<'a> = &'a mut dyn FnMut(&Exp, &Path) -> R<Exp>;

impl Env {
    // Types.

    fn static_args(&self, args: &[Arg]) -> Result<Vec<Arg>, Error> {
        args.iter().map(|a| Ok(self.reduce_arg(true, a)?.0)).collect()
    }

    pub fn reduce_typ(&self, t: &Typ) -> R<Typ> {
        let VarT(x, args) = &t.it else { return Ok((t.clone(), true)) };
        let mut ok = true;
        // A type of its own, without parameters, is what it is. This is only here to be fast.
        if args.is_empty()
            && let Some(entry) = self.typs.get(&x.it)
            && let [inst] = entry.insts.as_slice()
            && inst.args.is_empty()
            && !matches!(inst.typ.it, AliasT(_))
        {
            return Ok((t.clone(), true));
        }
        let args = self.static_args(args)?;
        let dt = get!(ok, self.reduce_app(&args, self.typs.get(&x.it)));
        if let Some(dt) = dt
            && let AliasT(t1) = &dt.it
        {
            let t = get!(ok, self.reduce_typ(t1));
            return Ok((t, ok));
        }
        Ok((ph(VarT(x.clone(), args), t.at), ok))
    }

    pub fn reduce_typdef(&self, t: &Typ) -> R<DefTyp> {
        let mut ok = true;
        let t1 = get!(ok, self.reduce_typ(t));
        let dt = match &t1.it {
            VarT(x, args) => match get!(ok, self.reduce_app(args, self.typs.get(&x.it))) {
                Some(dt) => dt,
                None => ph(AliasT(t.clone()), t1.at),
            },
            _ => ph(AliasT(t.clone()), t1.at),
        };
        Ok((dt, ok))
    }

    fn reduce_app(&self, args: &[Arg], entry: Option<&Rc<TypEntry>>) -> R<Option<DefTyp>> {
        for inst in entry.iter().flat_map(|e| &e.insts) {
            let mut f = |s: &Subst, a: &Arg, b: &Arg| Ok((self.match_arg(true, s, a, b)?.0, true));
            if let (Some(s), true) = match_list(&Subst::default(), args, &inst.args, &mut f)? {
                return Ok((Some(s.deftyp(&inst.typ)), true));
            }
        }
        Ok((None, true))
    }

    pub fn reduce_typ_ok(&self, t: &Typ) -> Result<Typ, Error> {
        match self.reduce_typ(t)? {
            (t, true) => Ok(t),
            _ => typ_error(t.at, t, "defined"),
        }
    }

    pub fn reduce_typdef_ok(&self, t: &Typ) -> Result<DefTyp, Error> {
        match self.reduce_typdef(t)? {
            (dt, true) => Ok(dt),
            _ => typ_error(t.at, t, "defined"),
        }
    }

    fn as_tup(&self, t: &Typ, at: Region) -> Result<Vec<(Id, Typ)>, Error> {
        match &self.reduce_typ_ok(t)?.it {
            TupT(xts) => Ok(xts.clone()),
            _ => typ_error(at, t, "a tuple"),
        }
    }

    fn as_struct(&self, t: &Typ, at: Region) -> Result<Vec<TypField>, Error> {
        match &self.reduce_typdef_ok(t)?.it {
            StructT(tfs) => Ok(tfs.clone()),
            _ => typ_error(at, t, "a record"),
        }
    }

    fn as_variant(&self, t: &Typ, at: Region) -> Result<Vec<TypCase>, Error> {
        match &self.reduce_typdef_ok(t)?.it {
            VariantT(tcs) => Ok(tcs.clone()),
            _ => typ_error(at, t, "a variant"),
        }
    }

    // Expressions. With `st` the expression is one that a type depends on, and equality is
    // decided even where an expression is not a value.

    fn reduce_exps(&self, st: bool, es: &[Exp]) -> R<Vec<Exp>> {
        let mut ok = true;
        let mut out = Vec::new();
        for e in es {
            out.push(get!(ok, self.reduce_exp(st, e)));
        }
        Ok((out, ok))
    }

    pub fn reduce_exp(&self, st: bool, e: &Exp) -> R<Exp> {
        if e.done.get() {
            return Ok((e.clone(), true));
        }
        let (out, ok) = self.reduce_once(st, e)?;
        if self.strict && !st && ok && is_value(&out) {
            out.done.set(true);
        }
        Ok((out, ok))
    }

    fn reduce_once(&self, st: bool, e: &Exp) -> R<Exp> {
        if let Some(trace) = &self.trace {
            trace.steps.update(|n| n + 1);
            if trace.limit.get() > 0 && trace.steps.get() > trace.limit.get() {
                return error(e.at, "too many steps");
            }
        }
        let mut ok = true;
        let r = |e1: &Exp| self.reduce_exp(st, e1);
        let it = match &e.it {
            VarE(_) | BoolE(_) | NumE(_) | TextE(_) | SizeE(_) => return Ok((e.clone(), true)),
            UnE(op, t, e1) => {
                let e1 = get!(ok, r(e1));
                match (op, &e1.it) {
                    (UnOp::Not, BoolE(b)) => BoolE(!b),
                    (UnOp::Plus | UnOp::Minus, NumE(n)) => match Num::un(*op, n) {
                        Some(n) => NumE(n),
                        None => {
                            ok = false;
                            UnE(*op, *t, e1)
                        }
                    },
                    (UnOp::Not, UnE(UnOp::Not, _, e2)) | (UnOp::Minus, UnE(UnOp::Minus, _, e2)) => {
                        return Ok((e2.clone(), ok));
                    }
                    _ => UnE(*op, *t, e1),
                }
            }
            BinE(op, t, e1, e2) => {
                let (e1, e2) = (get!(ok, r(e1)), get!(ok, r(e2)));
                let known = if op.is_bool() {
                    let b = |e: &Exp| if let BoolE(b) = &e.it { Some(*b) } else { None };
                    match crate::num::bool_bin_partial(*op, b(&e1), b(&e2)) {
                        Partial::New(b) => Partial::New(BoolE(b)),
                        Partial::Left => Partial::Left,
                        Partial::Right => Partial::Right,
                        Partial::Unknown => Partial::Unknown,
                        Partial::Undefined => Partial::Undefined,
                    }
                } else {
                    let n = |e: &'_ Exp| if let NumE(n) = &e.it { Some(n.clone()) } else { None };
                    match Num::bin_partial(*op, n(&e1).as_ref(), n(&e2).as_ref()) {
                        Partial::New(n) => Partial::New(NumE(n)),
                        Partial::Left => Partial::Left,
                        Partial::Right => Partial::Right,
                        Partial::Unknown => Partial::Unknown,
                        Partial::Undefined => Partial::Undefined,
                    }
                };
                match known {
                    Partial::New(it) => it,
                    Partial::Left => e1.it.clone(),
                    Partial::Right => e2.it.clone(),
                    // Two numbers without a result: a remainder by 0, a difference that is no natural number. The official tool leaves
                    // it as it is and does not say that it is undefined.
                    Partial::Unknown if !(self.strict && is_value(&e1) && is_value(&e2)) => {
                        BinE(*op, *t, e1, e2)
                    }
                    Partial::Unknown | Partial::Undefined => {
                        ok = false;
                        if *op == BinOp::Pow && matches!(&e2.it, NumE(n) if n.is_large()) {
                            self.too_large();
                        }
                        BinE(*op, *t, e1, e2)
                    }
                }
            }
            CmpE(op, t, e1, e2) => {
                let (e1, e2) = (get!(ok, r(e1)), get!(ok, r(e2)));
                let values = is_value(&e1) && is_value(&e2);
                match (op, &e1.it, &e2.it) {
                    (CmpOp::Eq, _, _) if st || values => BoolE(eq_exp(&e1, &e2)),
                    (CmpOp::Ne, _, _) if values => BoolE(!eq_exp(&e1, &e2)),
                    (_, NumE(m), NumE(n)) => match Num::cmp(*op, m, n) {
                        Some(b) => BoolE(b),
                        None => CmpE(*op, *t, e1, e2),
                    },
                    _ => CmpE(*op, *t, e1, e2),
                }
            }
            IdxE(e1, e2) => {
                let (e1, e2) = (get!(ok, r(e1)), get!(ok, r(e2)));
                if let (ListE(es), Some(i)) = (&e1.it, index(&e2))
                    && i < es.len()
                {
                    return Ok((es[i].clone(), ok));
                }
                ok = false;
                IdxE(e1, e2)
            }
            SliceE(e1, e2, e3) => {
                let (e1, e2, e3) = (get!(ok, r(e1)), get!(ok, r(e2)), get!(ok, r(e3)));
                match (&e1.it, index(&e2), index(&e3)) {
                    (ListE(es), Some(i), Some(n)) if i + n <= es.len() => ListE(es[i..i + n].to_vec()),
                    _ => {
                        ok = false;
                        SliceE(e1, e2, e3)
                    }
                }
            }
            UpdE(e1, p, e2) => {
                let (e1, e2) = (get!(ok, r(e1)), get!(ok, r(e2)));
                let e = get!(
                    ok,
                    self.reduce_path(st, &e1, p, &mut |e, p| {
                        if matches!(p.it, RootP) {
                            return Ok((e2.clone(), true));
                        }
                        Ok((at(UpdE(e.clone(), p.clone(), e2.clone()), e), true))
                    })
                );
                return Ok((e, ok));
            }
            ExtE(e1, p, e2) => {
                let (e1, e2) = (get!(ok, r(e1)), get!(ok, r(e2)));
                let e = get!(
                    ok,
                    self.reduce_path(st, &e1, p, &mut |e, p| {
                        if matches!(p.it, RootP) {
                            return self.reduce_exp(st, &at(CatE(e.clone(), e2.clone()), e));
                        }
                        Ok((at(ExtE(e.clone(), p.clone(), e2.clone()), e), true))
                    })
                );
                return Ok((e, ok));
            }
            StrE(efs, c) => {
                let tfs = self.as_struct(&e.note, e.at)?;
                let mut out = Vec::new();
                let mut checked = true;
                for (a, e1) in efs {
                    let (e1, c) = get!(ok, self.reduce_field(st, &e.note, &tfs, *c, a, e1));
                    out.push((a.clone(), e1));
                    checked &= c;
                }
                StrE(out, checked)
            }
            DotE(e1, a) => {
                let e1 = get!(ok, r(e1));
                match &e1.it {
                    StrE(efs, true) if st || is_value(&e1) => {
                        let (_, e) = efs.iter().find(|(b, _)| a.it == b.it).expect("a field");
                        return Ok((e.clone(), ok));
                    }
                    _ => DotE(e1, a.clone()),
                }
            }
            CompE(e1, e2) => {
                let (e1, e2) = (get!(ok, r(e1)), get!(ok, r(e2)));
                match (&e1.it, &e2.it) {
                    (ListE(es1), ListE(es2)) => ListE([&es1[..], &es2[..]].concat()),
                    (OptE(None), OptE(_)) => return Ok((e2, ok)),
                    (OptE(_), OptE(None)) => return Ok((e1, ok)),
                    (StrE(efs1, true), StrE(efs2, true)) => {
                        let tfs = self.as_struct(&e.note, e.at)?;
                        let mut out = Vec::new();
                        assert_eq!(efs1.len(), efs2.len(), "records of one type");
                        for ((a, x), (b, y)) in efs1.iter().zip(efs2) {
                            assert_eq!(a.it, b.it, "records of one type");
                            let xy = at(CompE(x.clone(), y.clone()), x);
                            let f = self.reduce_field(st, &e.note, &tfs, true, a, &xy);
                            out.push((a.clone(), get!(ok, f).0));
                        }
                        StrE(out, true)
                    }
                    _ => CompE(e1, e2),
                }
            }
            MemE(e1, e2) => {
                let (e1, e2) = (get!(ok, r(e1)), get!(ok, r(e2)));
                match &e2.it {
                    OptE(None) => BoolE(false),
                    OptE(Some(x)) if st || is_value(&e1) && is_value(x) => BoolE(eq_exp(&e1, x)),
                    ListE(es) if es.is_empty() => BoolE(false),
                    ListE(es) if st || is_value(&e1) && es.iter().all(is_value) => {
                        BoolE(es.iter().any(|x| eq_exp(&e1, x)))
                    }
                    _ => MemE(e1, e2),
                }
            }
            LenE(e1) => {
                let e1 = get!(ok, r(e1));
                match &e1.it {
                    ListE(es) if st || is_value(&e1) => nat(es.len()),
                    _ => LenE(e1),
                }
            }
            TupE(es) => TupE(get!(ok, self.reduce_exps(st, es))),
            CallE(x, args) => {
                let def = self.find_def(x)?;
                let mut out = Vec::new();
                for a in args {
                    out.push(get!(ok, self.reduce_arg(st, a)));
                }
                // Nothing makes a call of what is undefined defined again. The official tool goes on all the same, and computes
                // the same again at every level.
                if self.strict && !ok {
                    return Ok((at(CallE(x.clone(), out), e), false));
                }
                // A parameter, or a function without a definition.
                if def.clauses.is_empty() {
                    let choice = self.trace.as_ref().and_then(|t| t.choices.borrow().get(&x.it).cloned());
                    if let Some(choice) = choice {
                        return Ok((choice, ok));
                    }
                    if let [a] = out.as_slice()
                        && let ExpA(e1) = &a.it
                        && let NumE(q) = &e1.it
                        && let Some(n) = q.builtin(&x.it)
                    {
                        return Ok(match n {
                            Some(n) => (at(NumE(n), e), ok),
                            None => (at(CallE(x.clone(), out), e), false),
                        });
                    }
                    return Ok((at(CallE(x.clone(), out), e), ok));
                }
                let trace = self.trace.as_ref().filter(|_| self.strict && !st && ok);
                let place = trace.and_then(|t| t.memo.borrow().place(x, &out));
                if let (Some(trace), Some(place)) = (trace, place)
                    && let Some(known) = trace.memo.borrow().find(place, x, &out)
                {
                    return Ok(known);
                }
                let was_too_large = trace.is_some_and(|t| t.too_large.get());
                let keep = |args: Vec<Arg>, result: (Exp, bool)| {
                    if let (Some(trace), Some(place)) = (trace, place)
                        && trace.too_large.get() == was_too_large
                    {
                        trace.memo.borrow_mut().keep(place, x, args, result.clone());
                    }
                    Ok(result)
                };
                match get!(ok, self.reduce_clauses(st, x, &out, &def.clauses)) {
                    None => {
                        let call = at(CallE(x.clone(), out.clone()), e);
                        return keep(out, (call, ok));
                    }
                    Some(e) => {
                        let e = get!(ok, r(&e));
                        return keep(out, (e, ok));
                    }
                }
            }
            IterE(e1, ite) => {
                let ite = get!(ok, self.reduce_iterexp(st, ite));
                let e = get!(ok, self.reduce_iteration(st, e, e1, ite));
                return Ok((e, ok));
            }
            ProjE(e1, i) => {
                let e1 = get!(ok, r(e1));
                match &e1.it {
                    TupE(es) if st || is_value(&e1) => return Ok((es[*i].clone(), ok)),
                    _ => ProjE(e1, *i),
                }
            }
            UncaseE(e1, op) => {
                let e1 = get!(ok, r(e1));
                match &e1.it {
                    CaseE(op1, e2, true) if op.same(op1) => return Ok((e2.clone(), ok)),
                    CaseE(op1, ..) if !op.same(op1) => ok = false,
                    _ => {}
                }
                UncaseE(e1, op.clone())
            }
            OptE(None) => return Ok((e.clone(), true)),
            OptE(Some(e1)) => OptE(Some(get!(ok, r(e1)))),
            TheE(e1) => {
                let e1 = get!(ok, r(e1));
                match &e1.it {
                    OptE(Some(e2)) => return Ok((e2.clone(), ok)),
                    OptE(None) => ok = false,
                    _ => {}
                }
                TheE(e1)
            }
            ListE(es) => ListE(get!(ok, self.reduce_exps(st, es))),
            LiftE(e1) => {
                let e1 = get!(ok, r(e1));
                match &e1.it {
                    OptE(None) => ListE(vec![]),
                    OptE(Some(e2)) => ListE(vec![e2.clone()]),
                    _ => LiftE(e1),
                }
            }
            CatE(e1, e2) => {
                let (e1, e2) = (get!(ok, r(e1)), get!(ok, r(e2)));
                match (&e1.it, &e2.it) {
                    (ListE(es1), ListE(es2)) => ListE([&es1[..], &es2[..]].concat()),
                    (OptE(None), OptE(_)) => return Ok((e2, ok)),
                    (OptE(_), OptE(None)) => return Ok((e1, ok)),
                    (OptE(_), OptE(_)) => {
                        ok = false;
                        CatE(e1, e2)
                    }
                    _ => CatE(e1, e2),
                }
            }
            CaseE(op, e1, false) if !st => {
                let tcs = self.as_variant(&e.note, e.at)?;
                let con = typcase(&e.note, &tcs, op, e.at)?;
                let e1 = get!(ok, r(e1));
                let s = get!(ok, self.match_exp_typ(st, &Subst::default(), &e1, &con.typ));
                let checked = match s {
                    Some(s) => get!(ok, self.reduce_prems(&s, &con.prems)).is_some(),
                    None => false,
                };
                CaseE(op.clone(), e1, checked)
            }
            CaseE(op, e1, _) => CaseE(op.clone(), get!(ok, r(e1)), true),
            CvtE(e1, t1, t2) => {
                let e1 = get!(ok, r(e1));
                match &e1.it {
                    NumE(n) => match n.cvt(*t2) {
                        Some(n) => NumE(n),
                        None => {
                            ok = false;
                            CvtE(e1, *t1, *t2)
                        }
                    },
                    _ => CvtE(e1, *t1, *t2),
                }
            }
            SubE(e1, t1, t2) => {
                let e1 = get!(ok, r(e1));
                let (t1, t2) = (get!(ok, self.reduce_typ(t1)), get!(ok, self.reduce_typ(t2)));
                let e = get!(ok, self.reduce_sub(st, e, e1, t1, t2));
                return Ok((e, ok));
            }
        };
        Ok((at(it, e), ok))
    }

    fn reduce_iteration(&self, st: bool, e: &Exp, e1: &Exp, ite: IterExp) -> R<Exp> {
        // Only here the body is reduced as it is, with variables. The official tool begins with that, and finds errors in
        // bodies that have none once the variables have values.
        let stuck = |defined| {
            let (e1, ok) = self.reduce_exp(st, e1)?;
            Ok((at(IterE(e1, ite.clone()), e), defined && ok))
        };
        let es: Vec<&Exp> = ite.vars.iter().map(|(_, e)| e).collect();
        let bounded = matches!(ite.iter, Iter::ListN(..));
        if !bounded && es.is_empty() || !es.iter().all(|e| head_normal(e)) {
            return stuck(true);
        }
        if let (Iter::List, Some(xs)) = (&ite.iter, whole(e1, &ite))
            && matches!(xs.it, ListE(_))
            && eq_typ(&e.note, &xs.note)
        {
            return Ok((xs.clone(), true));
        }
        match &ite.iter {
            Iter::Opt => {
                if es.iter().all(|e| option(e).is_none()) {
                    return Ok((at(OptE(None), e), true));
                }
                if !es.iter().all(|e| option(e).is_some()) {
                    return stuck(true);
                }
                let mut s = Subst::default();
                for (x, e) in &ite.vars {
                    s.add_var(x, option(e).clone().unwrap());
                }
                // The official tool gives the element itself here, which is of another type; its source never
                // comes here.
                self.reduce_exp(st, &at(OptE(Some(s.exp(e1))), e))
            }
            Iter::List | Iter::List1 => {
                let n = elements(es[0]).len();
                if n == 0 && matches!(ite.iter, Iter::List1) {
                    return stuck(false);
                }
                let iter = Iter::ListN(nat_e(n, e.at), None);
                let ite = IterExp { iter, vars: ite.vars.clone() };
                self.reduce_exp(st, &at(IterE(e1.clone(), ite), e))
            }
            Iter::ListN(n, x) => {
                let Some(n) = index(n) else {
                    // It is no number yet, or a number of more than 32 bits.
                    if matches!(n.it, NumE(_)) {
                        self.too_large();
                    }
                    return stuck(true);
                };
                let longest = self.trace.as_ref().map_or(0, |t| t.longest.get());
                if n > if longest > 0 { longest } else { LONGEST } {
                    self.too_large();
                    return stuck(true);
                }
                if !es.iter().all(|e| elements(e).len() == n) {
                    return stuck(false);
                }
                let mut out = Vec::new();
                for i in 0..n {
                    let mut s = Subst::default();
                    for (x, e) in &ite.vars {
                        s.add_var(x, elements(e)[i].clone());
                    }
                    if let Some(x) = x {
                        s.add_var(x, nat_e(i, x.at));
                    }
                    out.push(s.exp(e1));
                }
                self.reduce_exp(st, &at(ListE(out), e))
            }
        }
    }

    /// `e1` of type `t1` as a `t2`, for `e` the coercion.
    fn reduce_sub(&self, st: bool, e: &Exp, e1: Exp, t1: Typ, t2: Typ) -> R<Exp> {
        if self.equiv_typ(&t1, &t2)? {
            return Ok((e1, true));
        }
        match &e1.it {
            SubE(e2, t, _) => self.reduce_exp(st, &at(SubE(e2.clone(), t.clone(), t2), e)),
            TupE(es) => {
                let mut ok = true;
                let (xts1, xts2) = (self.as_tup(&t1, t1.at)?, self.as_tup(&t2, t2.at)?);
                assert!(es.len() == xts1.len() && es.len() == xts2.len(), "a tuple as long as its types");
                let (mut s1, mut s2) = (Subst::default(), Subst::default());
                let mut out = Vec::new();
                for (x, ((x1, t1), (x2, t2))) in es.iter().zip(xts1.iter().zip(&xts2)) {
                    let (t1, t2) = (s1.typ(t1), s2.typ(t2));
                    s1.add_var(x1, x.clone());
                    s2.add_var(x2, x.clone());
                    let y = exp(SubE(x.clone(), t1, t2.clone()), x.at, t2);
                    out.push(get!(ok, self.reduce_exp(st, &y)));
                }
                Ok((at(TupE(out), e), ok))
            }
            StrE(efs, _) => {
                let (tfs1, tfs2) = (self.as_struct(&t1, t1.at)?, self.as_struct(&t2, t2.at)?);
                assert!(
                    efs.len() == tfs1.len() && efs.len() == tfs2.len(),
                    "a record with the fields of its types"
                );
                let fields = efs.iter().zip(tfs1.iter().zip(&tfs2)).map(|((a, x), (f1, f2))| {
                    assert!(
                        a.it == f1.atom.it && a.it == f2.atom.it,
                        "a record with the fields of its types"
                    );
                    let t = f2.con.typ.clone();
                    (a.clone(), exp(SubE(x.clone(), f1.con.typ.clone(), t.clone()), x.at, t))
                });
                self.reduce_exp(st, &at(StrE(fields.collect(), false), e))
            }
            CaseE(op, x, _) => {
                let (tcs1, tcs2) = (self.as_variant(&t1, t1.at)?, self.as_variant(&t2, t2.at)?);
                let u1 = typcase(&t1, &tcs1, op, t1.at)?.typ.clone();
                let u2 = typcase(&t2, &tcs2, op, t2.at)?.typ.clone();
                let x = exp(SubE(x.clone(), u1, u2.clone()), x.at, u2);
                self.reduce_exp(st, &at(CaseE(op.clone(), x, false), e))
            }
            _ if head_normal(&e1) => Ok((exp(e1.it.clone(), e1.at, e.note.clone()), true)),
            _ => Ok((at(SubE(e1, t1, t2), e), true)),
        }
    }

    fn reduce_iter(&self, st: bool, it: &Iter) -> R<Iter> {
        match it {
            Iter::ListN(e, x) => {
                let (e, ok) = self.reduce_exp(st, e)?;
                Ok((Iter::ListN(e, x.clone()), ok))
            }
            _ => Ok((it.clone(), true)),
        }
    }

    fn reduce_iterexp(&self, st: bool, ite: &IterExp) -> R<IterExp> {
        let mut ok = true;
        let iter = get!(ok, self.reduce_iter(st, &ite.iter));
        let mut vars = Vec::new();
        for (x, e) in &ite.vars {
            vars.push((x.clone(), get!(ok, self.reduce_exp(st, e))));
        }
        Ok((IterExp { iter, vars }, ok))
    }

    fn reduce_field(
        &self,
        st: bool,
        t: &Typ,
        tfs: &[TypField],
        checked: bool,
        a: &Atom,
        e: &Exp,
    ) -> R<(Exp, bool)> {
        let mut ok = true;
        if checked || st {
            return Ok(((get!(ok, self.reduce_exp(st, e)), true), ok));
        }
        let con = typfield(t, tfs, a)?;
        let e = get!(ok, self.reduce_exp(st, e));
        // The official tool matches with the type of the record here.
        let checked = match get!(ok, self.match_exp_typ(st, &Subst::default(), &e, &con.typ)) {
            Some(s) => get!(ok, self.reduce_prems(&s, &con.prems)).is_some(),
            None => false,
        };
        Ok(((e, checked), ok))
    }

    fn reduce_path(&self, st: bool, e: &Exp, p: &Path, k: Then) -> R<Exp> {
        let mut ok = true;
        let further = |it: PathK| path(it, p.at, p.note.clone());
        let out = match &p.it {
            RootP => return k(e, p),
            IdxP(p1, e1) => {
                let e1 = get!(ok, self.reduce_exp(st, e1));
                self.reduce_path(st, e, p1, &mut |e, p1| {
                    let mut ok = true;
                    if let (ListE(es), Some(i)) = (&e.it, index(&e1)) {
                        if (st || is_value(e)) && i < es.len() {
                            let mut es = es.clone();
                            es[i] = get!(ok, k(&es[i], p1));
                            return Ok((at(ListE(es), e), ok));
                        }
                        ok = false;
                    }
                    let e = get!(ok, k(e, &further(IdxP(p1.clone(), e1.clone()))));
                    Ok((e, ok))
                })
            }
            SliceP(p1, e1, e2) => {
                let e1 = get!(ok, self.reduce_exp(st, e1));
                let e2 = get!(ok, self.reduce_exp(st, e2));
                self.reduce_path(st, e, p1, &mut |e, p1| {
                    let mut ok = true;
                    if let (ListE(es), Some(i), Some(n)) = (&e.it, index(&e1), index(&e2)) {
                        if i + n <= es.len() {
                            let part = |es: &[Exp]| at(ListE(es.to_vec()), e);
                            let mid = get!(ok, k(&part(&es[i..i + n]), p1));
                            let end = at(CatE(mid, part(&es[i + n..])), e);
                            let all = at(CatE(part(&es[..i]), end), e);
                            let all = get!(ok, self.reduce_exp(st, &all));
                            return Ok((all, ok));
                        }
                        ok = false;
                    }
                    let p = further(SliceP(p1.clone(), e1.clone(), e2.clone()));
                    let e = get!(ok, k(e, &p));
                    Ok((e, ok))
                })
            }
            DotP(p1, a) => self.reduce_path(st, e, p1, &mut |e, p1| {
                let mut ok = true;
                let StrE(efs, true) = &e.it else {
                    return k(e, &further(DotP(p1.clone(), a.clone())));
                };
                let tfs = self.as_struct(&e.note, e.at)?;
                let mut out = Vec::new();
                let mut checked = true;
                for (b, x) in efs {
                    if a.it != b.it {
                        out.push((b.clone(), x.clone()));
                        continue;
                    }
                    let x = get!(ok, k(x, p1));
                    let (x, c) = get!(ok, self.reduce_field(st, &e.note, &tfs, false, b, &x));
                    out.push((b.clone(), x));
                    checked &= c;
                }
                Ok((at(StrE(out, checked), e), ok))
            }),
        };
        let e = get!(ok, out);
        Ok((e, ok))
    }

    pub fn reduce_arg(&self, st: bool, a: &Arg) -> R<Arg> {
        match &a.it {
            ExpA(e) => {
                let (e, ok) = self.reduce_exp(st, e)?;
                Ok((ph(ExpA(e), a.at), ok))
            }
            // Types are reduced on demand.
            _ => Ok((a.clone(), true)),
        }
    }

    /// Notes what became of a clause.
    fn note(&self, x: &Id, i: usize, outcome: Outcome) {
        if let Some(trace) = &self.trace {
            trace.outcomes.borrow_mut().insert((x.it.clone(), i, outcome));
        }
    }

    /// Notes why a premise fails.
    fn fails(&self, why: Outcome) {
        if let Some(trace) = &self.trace {
            trace.why.set(why);
        }
    }

    /// Whether the patterns of a clause can be those of the arguments, which are values.
    pub fn can_match(&self, args: &[Arg], clause: &Clause) -> bool {
        let mut f = |s: &Subst, a: &Arg, b: &Arg| self.match_arg(false, s, a, b);
        !matches!(match_list(&Subst::default(), args, &clause.args, &mut f), Ok((_, false)))
    }

    fn reduce_clauses(&self, st: bool, x: &Id, args: &[Arg], clauses: &[Clause]) -> R<Option<Exp>> {
        // Whether a clause so far might apply.
        let mut open = false;
        for (i, c) in clauses.iter().enumerate() {
            let mut f = |s: &Subst, a: &Arg, b: &Arg| self.match_arg(st, s, a, b);
            match match_list(&Subst::default(), args, &c.args, &mut f)? {
                (_, false) => {
                    // Where only a number is another one, the clause has a condition that does not hold.
                    let alike = |a: &Arg, b: &Arg| match (&a.it, &b.it) {
                        (ExpA(a), ExpA(b)) => alike(a, b),
                        _ => true,
                    };
                    if self.trace.is_some() && args.iter().zip(&c.args).all(|(a, b)| alike(a, b)) {
                        self.note(x, i, Outcome::False);
                    }
                }
                (None, true) if self.strict => return Ok((None, true)),
                (None, true) => open = true,
                (Some(s), true) => match self.reduce_prems(&s, &c.prems)? {
                    (_, false) => {
                        self.note(x, i, self.trace.as_ref().map_or(Outcome::False, |t| t.why.get()));
                    }
                    (None, true) if self.strict => return Ok((None, true)),
                    (None, true) => open = true,
                    (Some(s), true) => {
                        self.note(x, i, Outcome::Taken);
                        return Ok((Some(s.exp(&c.exp)), true));
                    }
                },
            }
        }
        Ok((None, open))
    }

    fn too_large(&self) {
        if let Some(t) = &self.trace {
            t.too_large.set(true);
        }
    }

    /// What premises define beside `s`, if they hold.
    pub fn reduce_prems(&self, s: &Subst, prems: &[Prem]) -> R<Option<Subst>> {
        let mut ok = true;
        let mut s = s.clone();
        for p in prems {
            match get!(ok, self.reduce_prem(&s.prem(p))) {
                Some(found) => s.extend(found),
                None => return Ok((None, ok)),
            }
        }
        Ok((Some(s), ok))
    }

    fn reduce_prem(&self, p: &Prem) -> R<Option<Subst>> {
        let mut ok = true;
        match &p.it {
            RulePr(..) => Ok((None, true)),
            IfPr(e) => {
                let e = get!(ok, self.reduce_exp(false, e));
                self.fails(if ok { Outcome::False } else { Outcome::Undefined });
                match &e.it {
                    BoolE(true) => Ok((Some(Subst::default()), ok)),
                    BoolE(false) => Ok((None, false)),
                    _ => Ok((None, ok)),
                }
            }
            ElsePr => Ok((Some(Subst::default()), true)),
            LetPr(_, e1, e2) => {
                let e1 = get!(ok, self.reduce_exp(false, e1));
                let e2 = get!(ok, self.reduce_exp(false, e2));
                self.fails(if ok { Outcome::False } else { Outcome::Undefined });
                if self.strict && !ok {
                    return Ok((None, false));
                }
                let s = get!(ok, self.match_exp(false, &Subst::default(), &e2, &e1));
                Ok((s, ok))
            }
            // Only premises that define variables need more than this, and elaboration makes
            // none.
            IterPr(p1, ite) => {
                let ite = get!(ok, self.reduce_iterexp(false, ite));
                self.fails(if ok { Outcome::False } else { Outcome::Undefined });
                let es: Vec<&Exp> = ite.vars.iter().map(|(_, e)| e).collect();
                let bounded = matches!(ite.iter, Iter::ListN(..));
                if !es.iter().all(|e| head_normal(e)) || !bounded && es.is_empty() {
                    return Ok((None, ok));
                }
                let n = match &ite.iter {
                    Iter::Opt => {
                        if es.iter().all(|e| option(e).is_none()) {
                            return Ok((Some(Subst::default()), ok));
                        }
                        if es.iter().any(|e| option(e).is_none()) {
                            return Ok((None, false));
                        }
                        let mut s = Subst::default();
                        for (x, e) in &ite.vars {
                            s.add_var(x, option(e).clone().unwrap());
                        }
                        let found = get!(ok, self.reduce_prem(&s.prem(p1)));
                        return Ok((found.map(|_| Subst::default()), ok));
                    }
                    Iter::List => elements(es[0]).len(),
                    Iter::List1 if elements(es[0]).is_empty() => return Ok((None, false)),
                    Iter::List1 => elements(es[0]).len(),
                    Iter::ListN(n, _) => match index(n) {
                        Some(n) => n,
                        None => return Ok((None, ok)),
                    },
                };
                if !es.iter().all(|e| elements(e).len() == n) {
                    return Ok((None, false));
                }
                let mut all = true;
                for i in 0..n {
                    let mut s = Subst::default();
                    for (x, e) in &ite.vars {
                        s.add_var(x, elements(e)[i].clone());
                    }
                    if let Iter::ListN(_, Some(x)) = &ite.iter {
                        s.add_var(x, nat_e(i, x.at));
                    }
                    match self.reduce_prem(&s.prem(p1))? {
                        (_, false) => return Ok((None, false)),
                        (found, true) => all &= found.is_some(),
                    }
                }
                Ok((all.then(Subst::default), ok))
            }
        }
    }
}

// Matching: `x` against the pattern `y`, whose free variables `s` collects.

impl Env {
    fn match_iter(&self, st: bool, s: &Subst, x: &Iter, y: &Iter) -> R<Option<Subst>> {
        match (x, y) {
            (Iter::ListN(e1, _), Iter::ListN(e2, _)) => self.match_exp(st, s, e1, e2),
            (Iter::Opt, Iter::Opt) | (Iter::List1, Iter::List1) | (_, Iter::List) => {
                Ok((Some(s.clone()), true))
            }
            _ => Ok((None, false)),
        }
    }

    fn match_typ(&self, s: &Subst, x: &Typ, y: &Typ) -> R<Option<Subst>> {
        let mut ok = true;
        if let VarT(v, args) = &y.it
            && args.is_empty()
        {
            if s.typ.contains_key(&v.it) {
                return self.match_typ(s, x, &s.typ(y));
            }
            if !self.typs.contains_key(&v.it) {
                // A type that is not bound is a variable of the pattern.
                let mut s = s.clone();
                s.add_typ(v, x.clone());
                return Ok((Some(s), true));
            }
        }
        match (&x.it, &y.it) {
            (VarT(v, xs), VarT(w, ys)) if v.it == w.it => {
                let mut f = |s: &Subst, a: &Arg, b: &Arg| Ok((self.match_arg(true, s, a, b)?.0, true));
                if let (found, true) = match_list(s, xs, ys, &mut f)? {
                    return Ok((found, true));
                }
                let x1 = get!(ok, self.reduce_typ(x));
                let y1 = get!(ok, self.reduce_typ(y));
                if eq_typ(x, &x1) && eq_typ(y, &y1) {
                    return Ok((None, ok));
                }
                Ok((get!(ok, self.match_typ(s, &x1, &y1)), ok))
            }
            (VarT(..), _) => {
                let x1 = get!(ok, self.reduce_typ(x));
                if eq_typ(x, &x1) {
                    return Ok((None, ok));
                }
                Ok((get!(ok, self.match_typ(s, &x1, y)), ok))
            }
            (_, VarT(..)) => {
                let y1 = get!(ok, self.reduce_typ(y));
                if eq_typ(y, &y1) {
                    return Ok((None, ok));
                }
                Ok((get!(ok, self.match_typ(s, x, &y1)), ok))
            }
            (TupT(xs), TupT(ys)) => match_list(s, xs, ys, &mut |s, (x1, t1), (x2, t2)| {
                let mut inner = s.clone();
                inner.add_var(x2, var_e(x1, t1));
                self.match_typ(&inner, t1, &s.typ(t2))
            }),
            (IterT(t1, i1), IterT(t2, i2)) => match get!(ok, self.match_typ(s, t1, t2)) {
                Some(s) => Ok((self.match_iter(true, &s, i1, i2)?.0, ok)),
                None => Ok((None, ok)),
            },
            _ => Ok((None, true)),
        }
    }

    /// Binds the names of a tuple type to the parts of `e`.
    fn match_exp_typ(&self, st: bool, s: &Subst, e: &Exp, t: &Typ) -> R<Option<Subst>> {
        let mut ok = true;
        let e = get!(ok, self.reduce_exp(st, e));
        let t = get!(ok, self.reduce_typ(t));
        if let (TupE(es), TupT(xts)) = (&e.it, &t.it)
            && es.len() == xts.len()
        {
            let mut s = s.clone();
            for (e, (x, _)) in es.iter().zip(xts) {
                let e = s.exp(e);
                s.add_var(x, e);
            }
            return Ok((Some(s), ok));
        }
        // Only the parts of a tuple have names. The official tool finds no match where there is no tuple.
        Ok(if matches!(t.it, TupT(_)) { (None, false) } else { (Some(s.clone()), ok) })
    }

    pub fn match_exp(&self, st: bool, s: &Subst, x: &Exp, y: &Exp) -> R<Option<Subst>> {
        let mut ok = true;
        let x = get!(ok, self.reduce_exp(st, x));
        Ok((get!(ok, self.match_normal(st, s, &x, y)), ok))
    }

    /// `match_exp` for an `x` that is reduced already.
    fn match_normal(&self, st: bool, s: &Subst, x: &Exp, y: &Exp) -> R<Option<Subst>> {
        let mut ok = true;
        let found = |s: &Subst, ok| Ok((Some(s.clone()), ok));
        let y1 = get!(ok, self.reduce_exp(st, &s.exp(y)));
        if eq_exp(x, y) && (st || is_value(x) && is_value(y)) {
            return found(s, ok);
        }
        let go = |s: &Subst, x: &Exp, y: &Exp| self.match_normal(st, s, x, y);
        match (&x.it, &y1.it) {
            (_, VarE(v)) if s.var.contains_key(&v.it) => {
                // A variable that occurs twice.
                if self.equiv_exp(st, x, &s.exp(y))? {
                    return found(s, ok);
                }
                Ok((None, false))
            }
            (_, VarE(v)) => {
                let e = exp(SubE(x.clone(), x.note.clone(), y1.note.clone()), x.at, y1.note.clone());
                let e = get!(ok, self.reduce_exp(st, &e));
                let mut s = s.clone();
                s.add_var(v, e);
                Ok((Some(s), ok))
            }
            (BoolE(a), BoolE(b)) if a == b => found(s, ok),
            (NumE(a), NumE(b)) if a == b => found(s, ok),
            (TextE(a), TextE(b)) if a == b => found(s, ok),
            (NumE(n), UnE(UnOp::Plus, _, y2)) if !n.is_neg() => {
                Ok((get!(ok, self.match_exp(st, s, x, y2)), ok))
            }
            (NumE(n), UnE(UnOp::Minus, _, y2)) if n.is_neg() => {
                Ok((get!(ok, self.match_exp(st, s, &at(NumE(n.abs()), x), y2)), ok))
            }
            (NumE(n), CvtE(y2, t1, _)) => match n.cvt(*t1) {
                Some(n) => Ok((get!(ok, self.match_exp(st, s, &at(NumE(n), x), y2)), ok)),
                None => {
                    // A number that is none of the other type is one that is not defined.
                    self.fails(Outcome::Undefined);
                    Ok((None, false))
                }
            },
            // The official tool has no such case.
            (OptE(Some(x)), OptE(Some(y))) => Ok((get!(ok, go(s, x, y)), ok)),
            (ListE(xs), ListE(ys)) | (TupE(xs), TupE(ys)) => {
                let r = match_list(s, xs, ys, &mut |s, x, y| go(s, x, y));
                Ok((get!(ok, r), ok))
            }
            (_, TupE(ys)) => {
                let xs = self.eta_tup(x)?;
                let r = match_list(s, &xs, ys, &mut |s, x, y| go(s, x, y));
                Ok((get!(ok, r), ok))
            }
            (ListE(xs), CatE(y2, y3)) => {
                // The official tool only knows the length of a list that is written with its elements.
                let split = match (length(y2), length(y3)) {
                    (Some(n), _) if n <= xs.len() => Some(n),
                    (None, Some(n)) if n <= xs.len() => Some(xs.len() - n),
                    _ => None,
                };
                let Some(n) = split else { return Ok((None, false)) };
                let (x1, x2) = (at(ListE(xs[..n].to_vec()), x), at(ListE(xs[n..].to_vec()), x));
                match get!(ok, go(s, &x1, y2)) {
                    Some(s) => Ok((get!(ok, go(&s, &x2, y3)), ok)),
                    None => Ok((None, ok)),
                }
            }
            (StrE(xs, true), StrE(ys, _)) => {
                let r = match_list(s, xs, ys, &mut |s, (_, x), (_, y)| go(s, x, &s.exp(y)));
                Ok((get!(ok, r), ok))
            }
            (CaseE(o1, ..), CaseE(o2, y2, _)) if o1.same(o2) => {
                let e = get!(ok, self.reduce_exp(st, &at(UncaseE(x.clone(), o2.clone()), y2)));
                Ok((get!(ok, go(s, &e, y2)), ok))
            }
            (_, CaseE(o2, y2, _)) if self.as_variant(&y.note, y.at)?.len() == 1 => {
                let e = get!(ok, self.reduce_exp(st, &at(UncaseE(x.clone(), o2.clone()), y2)));
                Ok((get!(ok, go(s, &e, y2)), ok))
            }
            (_, UncaseE(y2, o)) => {
                let e = exp(CaseE(o.clone(), x.clone(), false), x.at, y2.note.clone());
                let e = get!(ok, self.reduce_exp(st, &e));
                Ok((get!(ok, go(s, &e, y2)), ok))
            }
            (_, ProjE(y2, 0)) => {
                let e = exp(TupE(vec![x.clone()]), x.at, y2.note.clone());
                Ok((get!(ok, go(s, &e, y2)), ok))
            }
            (_, IterE(y2, ite)) => Ok((get!(ok, self.match_iteration(st, s, x, &y1, y2, ite)), ok)),
            (SubE(x2, t1, _), SubE(y2, u1, _)) if self.sub_typ(t1, u1)? => {
                let e = at(SubE(x2.clone(), t1.clone(), u1.clone()), y2);
                let e = get!(ok, self.reduce_exp(st, &e));
                Ok((get!(ok, go(s, &e, y2)), ok))
            }
            (SubE(_, t1, _), SubE(_, u1, _)) if self.disj_typ(t1, u1)? => Ok((None, false)),
            (_, SubE(y2, u1, _)) => {
                if self.sub_typ(&x.note, u1)? {
                    let e = at(SubE(x.clone(), x.note.clone(), u1.clone()), y2);
                    let e = get!(ok, self.reduce_exp(st, &e));
                    return Ok((get!(ok, go(s, &e, y2)), ok));
                }
                if !head_normal(x) {
                    return Ok((None, ok));
                }
                let u2 = get!(ok, self.reduce_typ(u1));
                let fits = match (&x.it, &u2.it) {
                    (BoolE(_), BoolT) | (NumE(_), NumT(_)) | (TextE(_), TextT) => true,
                    (CaseE(o, ..), VarT(..)) => match &get!(ok, self.reduce_typdef(u1)).it {
                        VariantT(tcs) => tcs.iter().any(|c| c.op.same(o)),
                        _ => false,
                    },
                    _ => false,
                };
                if !fits {
                    // The official tool leaves this open, although a case that the smaller type has not does not match.
                    return Ok((None, false));
                }
                let e = exp(x.it.clone(), x.at, u1.clone());
                Ok((get!(ok, go(s, &e, y2)), ok))
            }
            _ if head_normal(x) => Ok((None, false)),
            _ => Ok((None, ok)),
        }
    }

    /// Matches `x` against `y = y1^iter`.
    fn match_iteration(
        &self,
        st: bool,
        s: &Subst,
        x: &Exp,
        y: &Exp,
        y1: &Exp,
        ite: &IterExp,
    ) -> R<Option<Subst>> {
        // `x*` alone is the whole sequence.
        if let (ListE(_), Iter::List, Some(whole)) = (&x.it, &ite.iter, whole(y1, ite))
            && eq_typ(&x.note, &whole.note)
        {
            return self.match_normal(st, s, x, whole);
        }
        let mut ok = true;
        let mut inner = s.clone();
        ite.vars.iter().for_each(|(v, _)| inner.remove_var(v));
        match (&x.it, &ite.iter) {
            (OptE(None), Iter::Opt) => {
                let mut s = s.clone();
                for (_, e) in &ite.vars {
                    match get!(ok, self.match_normal(st, &s, x, e)) {
                        Some(found) => s = found,
                        None => return Ok((None, ok)),
                    }
                }
                Ok((Some(s), ok))
            }
            (OptE(Some(x1)), Iter::Opt) => {
                let Some(found) = get!(ok, self.match_normal(st, s, x1, y1)) else {
                    return Ok((None, ok));
                };
                for (v, e) in &ite.vars {
                    let one = found.exp(&exp(VarE(v.clone()), e.at, elem_typ(&e.note).clone()));
                    let one = at(OptE(Some(one)), y);
                    match get!(ok, self.match_normal(st, &inner, &one, e)) {
                        Some(found) => inner = found,
                        None => return Ok((None, ok)),
                    }
                }
                Ok((Some(inner.union(s)), ok))
            }
            (ListE(es), Iter::List | Iter::List1) => {
                if es.is_empty() && matches!(ite.iter, Iter::List1) {
                    return Ok((None, false));
                }
                let n = exp(VarE(id("_", y.at)), y.at, nat_t(y.at));
                let ite = IterExp { iter: Iter::ListN(n, None), vars: ite.vars.clone() };
                self.match_normal(st, s, x, &at(IterE(y1.clone(), ite), y))
            }
            (ListE(es), Iter::ListN(n, i)) => {
                let len = nat_e(es.len(), x.at);
                let Some(s1) = get!(ok, self.match_normal(st, s, &len, n)) else {
                    return Ok((None, ok));
                };
                let mut inner = s1.clone();
                ite.vars.iter().for_each(|(v, _)| inner.remove_var(v));
                let mut founds = Vec::new();
                for (j, e) in es.iter().enumerate() {
                    let mut inner = inner.clone();
                    if let Some(i) = i {
                        inner.add_var(i, nat_e(j, x.at));
                    }
                    founds.push(get!(ok, self.match_normal(st, &inner, e, &inner.exp(y1))));
                }
                let Some(founds) = founds.into_iter().collect::<Option<Vec<_>>>() else {
                    return Ok((None, ok));
                };
                let mut all = s1;
                for (v, e) in &ite.vars {
                    let var = exp(VarE(v.clone()), e.at, elem_typ(&e.note).clone());
                    let list = at(ListE(founds.iter().map(|s| s.exp(&var)).collect()), y);
                    match get!(ok, self.match_normal(st, &all, &list, e)) {
                        Some(found) => all = all.union(&found),
                        None => return Ok((None, ok)),
                    }
                }
                Ok((Some(all.union(s)), ok))
            }
            _ => {
                let (x1, ite1) = self.eta_iter(x)?;
                let x1 = get!(ok, self.reduce_exp(st, &x1));
                let ite1 = get!(ok, self.reduce_iterexp(st, &ite1));
                match get!(ok, self.match_normal(st, s, &x1, y1)) {
                    Some(s) => Ok((get!(ok, self.match_iter(st, &s, &ite1.iter, &ite.iter)), ok)),
                    None => Ok((None, ok)),
                }
            }
        }
    }

    /// The parts of a tuple that is no tuple expression.
    fn eta_tup(&self, e: &Exp) -> Result<Vec<Exp>, Error> {
        let mut s = Subst::default();
        let mut out = Vec::new();
        for (i, (x, t)) in self.as_tup(&e.note, e.at)?.iter().enumerate() {
            let p = exp(ProjE(e.clone(), i), e.at, s.typ(t));
            s.add_var(x, p.clone());
            out.push(p);
        }
        Ok(out)
    }

    fn eta_iter(&self, e: &Exp) -> Result<(Exp, IterExp), Error> {
        let t = self.reduce_typ_ok(&e.note)?;
        match &t.it {
            IterT(t1, Iter::Opt) => {
                let e1 = exp(TheE(e.clone()), e.at, t1.clone());
                Ok((e1, IterExp { iter: Iter::Opt, vars: vec![] }))
            }
            IterT(t1, Iter::List) => {
                let i = id("_i_", e.at);
                let len = exp(LenE(e.clone()), e.at, nat_t(e.at));
                let e1 = exp(IdxE(e.clone(), var_e(&i, &nat_t(e.at))), e.at, t1.clone());
                Ok((e1, IterExp { iter: Iter::ListN(len, Some(i)), vars: vec![] }))
            }
            _ => typ_error(e.at, &e.note, "an iteration"),
        }
    }

    fn match_sym(&self, s: &Subst, x: &Sym, y: &Sym) -> R<Option<Subst>> {
        let mut ok = true;
        if let VarG(v, args) = &y.it
            && args.is_empty()
        {
            if s.gram.contains_key(&v.it) {
                return self.match_sym(s, x, &s.sym(y));
            }
            if !self.grams.contains_key(&v.it) {
                let mut s = s.clone();
                s.add_gram(v, x.clone());
                return Ok((Some(s), true));
            }
        }
        match (&x.it, &y.it) {
            (VarG(v, xs), VarG(w, ys)) if v.it == w.it => {
                let mut f = |s: &Subst, a: &Arg, b: &Arg| Ok((self.match_arg(true, s, a, b)?.0, true));
                match_list(s, xs, ys, &mut f)
            }
            (IterG(g1, i1), IterG(g2, i2)) => match get!(ok, self.match_sym(s, g1, g2)) {
                Some(s) => Ok((self.match_iter(true, &s, &i1.iter, &i2.iter)?.0, ok)),
                None => Ok((None, ok)),
            },
            _ => Ok((None, true)),
        }
    }

    pub fn match_arg(&self, st: bool, s: &Subst, x: &Arg, y: &Arg) -> R<Option<Subst>> {
        match (&x.it, &y.it) {
            (ExpA(e1), ExpA(e2)) => self.match_exp(st, s, e1, e2),
            (TypA(t1), TypA(t2)) => self.match_typ(s, t1, t2),
            (DefA(v), DefA(w)) => {
                // The official tool replaces `v` by `w` here; its source never comes here.
                let mut s = s.clone();
                s.add_def(w, v.clone());
                Ok((Some(s), true))
            }
            (GramA(g1), GramA(g2)) => self.match_sym(s, g1, g2),
            _ => panic!("arguments of different sorts"),
        }
    }

    /// Matches arguments against the patterns `ys`.
    pub fn match_args(&self, xs: &[Arg], ys: &[Arg]) -> R<Option<Subst>> {
        match_list(&Subst::default(), xs, ys, &mut |s, x, y| self.match_arg(false, s, x, y))
    }
}

// Equivalence, subtyping and disjointness of types.

impl Env {
    pub fn equiv_typ(&self, a: &Typ, b: &Typ) -> Result<bool, Error> {
        if eq_typ(a, b) {
            return Ok(true);
        }
        Ok(match (&a.it, &b.it) {
            (VarT(x, xs), VarT(y, ys)) => {
                if x.it == y.it && self.equiv_args(xs, ys)? {
                    return Ok(true);
                }
                let (a1, b1) = (self.reduce_typ_ok(a)?, self.reduce_typ_ok(b)?);
                if !(eq_typ(a, &a1) && eq_typ(b, &b1)) && self.equiv_typ(&a1, &b1)? {
                    return Ok(true);
                }
                eq_deftyp(&self.reduce_typdef_ok(&a1)?, &self.reduce_typdef_ok(&b1)?)
            }
            (VarT(..), _) => {
                let a1 = self.reduce_typ_ok(a)?;
                !eq_typ(a, &a1) && self.equiv_typ(&a1, b)?
            }
            (_, VarT(..)) => {
                let b1 = self.reduce_typ_ok(b)?;
                !eq_typ(b, &b1) && self.equiv_typ(a, &b1)?
            }
            (TupT(xs), TupT(ys)) => self.all_parts(xs, ys, &|t, u| self.equiv_typ(t, u))?,
            (IterT(t, i), IterT(u, j)) => self.equiv_typ(t, u)? && self.equiv_iter(i, j)?,
            _ => false,
        })
    }

    /// Whether `f` holds for each pair of parts, where the names of `xs` stand for those of `ys`.
    fn all_parts(
        &self,
        xs: &[(Id, Typ)],
        ys: &[(Id, Typ)],
        f: &dyn Fn(&Typ, &Typ) -> Result<bool, Error>,
    ) -> Result<bool, Error> {
        let mut s = Subst::default();
        for ((x, t), (y, u)) in xs.iter().zip(ys) {
            if !f(t, &s.typ(u))? {
                return Ok(false);
            }
            s.add_var(y, var_e(x, t));
        }
        Ok(xs.len() == ys.len())
    }

    fn equiv_iter(&self, a: &Iter, b: &Iter) -> Result<bool, Error> {
        match (a, b) {
            (Iter::ListN(e1, x1), Iter::ListN(e2, x2)) => {
                Ok(self.equiv_exp(true, e1, e2)? && x1.as_ref().map(|x| &x.it) == x2.as_ref().map(|x| &x.it))
            }
            _ => Ok(eq_iter(a, b)),
        }
    }

    fn equiv_exp(&self, st: bool, a: &Exp, b: &Exp) -> Result<bool, Error> {
        let ((a1, ok1), (b1, ok2)) = (self.reduce_exp(st, a)?, self.reduce_exp(st, b)?);
        if !st && !(ok1 && ok2) {
            let at = if ok1 { b.at } else { a.at };
            return error(at, "validation error: expression failed to evaluate in a pattern");
        }
        Ok(eq_exp(&a1, &b1))
    }

    fn equiv_args(&self, xs: &[Arg], ys: &[Arg]) -> Result<bool, Error> {
        if xs.len() != ys.len() {
            return Ok(false);
        }
        for (x, y) in xs.iter().zip(ys) {
            let same = match (&x.it, &y.it) {
                (ExpA(e1), ExpA(e2)) => self.equiv_exp(true, e1, e2)?,
                (TypA(t1), TypA(t2)) => self.equiv_typ(t1, t2)?,
                (DefA(v), DefA(w)) => v.it == w.it,
                (GramA(g1), GramA(g2)) => eq_sym(g1, g2),
                _ => false,
            };
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether two functions, or two grammars, have the same type.
    pub fn equiv_functyp(&self, (ps, t): (&[Param], &Typ), (qs, u): (&[Param], &Typ)) -> Result<bool, Error> {
        if ps.len() != qs.len() {
            return Ok(false);
        }
        let mut s = Subst::default();
        for (p, q) in ps.iter().zip(qs) {
            match (&p.it, &s.param(q).it) {
                (ExpP(x, t), ExpP(y, u)) => {
                    if !self.equiv_typ(t, u)? {
                        return Ok(false);
                    }
                    s.add_var(y, exp(VarE(x.clone()), p.at, t.clone()));
                }
                (TypP(_), TypP(_)) => {}
                (DefP(x, ps, t), DefP(y, qs, u)) => {
                    if !self.equiv_functyp((ps, t), (qs, u))? {
                        return Ok(false);
                    }
                    s.add_def(y, x.clone());
                }
                (GramP(x, ps, t), GramP(y, qs, u)) => {
                    if !self.equiv_functyp((ps, t), (qs, u))? {
                        return Ok(false);
                    }
                    s.add_gram(y, ph(VarG(x.clone(), vec![]), p.at));
                }
                _ => return Ok(false),
            }
        }
        self.equiv_typ(t, &s.typ(u))
    }

    pub fn sub_typ(&self, a: &Typ, b: &Typ) -> Result<bool, Error> {
        self.sub_typ_under(&mut Vec::new(), a, b)
    }

    fn sub_typ_under(&self, open: &mut Vec<(Typ, Typ)>, a: &Typ, b: &Typ) -> Result<bool, Error> {
        if self.equiv_typ(a, b)? || open.iter().any(|(x, y)| eq_typ(a, x) && eq_typ(b, y)) {
            return Ok(true);
        }
        let (a1, b1) = (self.reduce_typ_ok(a)?, self.reduce_typ_ok(b)?);
        open.push((a.clone(), b.clone()));
        let sub = self.sub_reduced(open, &a1, &b1);
        open.pop();
        sub
    }

    fn sub_reduced(&self, open: &mut Vec<(Typ, Typ)>, a: &Typ, b: &Typ) -> Result<bool, Error> {
        let sub_prems = |p: &Content, q: &Content| {
            q.prems.is_empty()
                || p.prems.len() == q.prems.len() && p.prems.iter().zip(&q.prems).all(|(x, y)| eq_prem(x, y))
        };
        match (&a.it, &b.it) {
            (TupT(xs), TupT(ys)) => {
                let mut s = Subst::default();
                for ((x, t), (y, u)) in xs.iter().zip(ys) {
                    if !self.sub_typ_under(open, t, &s.typ(u))? {
                        return Ok(false);
                    }
                    s.add_var(y, var_e(x, t));
                }
                Ok(xs.len() == ys.len())
            }
            (VarT(..), VarT(..)) => {
                let (da, db) = (self.reduce_typdef_ok(a)?, self.reduce_typdef_ok(b)?);
                match (&da.it, &db.it) {
                    (StructT(fs), StructT(gs)) => {
                        for g in gs {
                            let Some(f) = fs.iter().find(|f| f.atom.it == g.atom.it) else {
                                return Ok(false);
                            };
                            if !(self.sub_typ_under(open, &f.con.typ, &g.con.typ)?
                                && sub_prems(&f.con, &g.con))
                            {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    (VariantT(cs), VariantT(ds)) => {
                        for c in cs {
                            let Some(d) = ds.iter().find(|d| d.op.same(&c.op)) else {
                                return Ok(false);
                            };
                            if !(self.sub_typ_under(open, &c.con.typ, &d.con.typ)?
                                && sub_prems(&c.con, &d.con))
                            {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    _ => Ok(false),
                }
            }
            (IterT(t, i), IterT(u, j)) => Ok(self.sub_typ_under(open, t, u)? && eq_iter(i, j)),
            _ => Ok(false),
        }
    }

    fn disj_typ(&self, a: &Typ, b: &Typ) -> Result<bool, Error> {
        match (&a.it, &b.it) {
            (VarT(..), VarT(..)) => {
                let (da, db) = (self.reduce_typdef_ok(a)?, self.reduce_typdef_ok(b)?);
                match (&da.it, &db.it) {
                    (StructT(fs), StructT(gs)) => {
                        let has = |fs: &[TypField], g: &TypField| fs.iter().any(|f| f.atom.it == g.atom.it);
                        if !gs.iter().all(|g| has(fs, g)) {
                            return Ok(true);
                        }
                        for g in gs {
                            let f = fs.iter().find(|f| f.atom.it == g.atom.it).unwrap();
                            if self.disj_typ(&f.con.typ, &g.con.typ)? {
                                return Ok(true);
                            }
                        }
                        Ok(false)
                    }
                    (VariantT(cs), VariantT(ds)) => {
                        for c in cs {
                            if let Some(d) = ds.iter().find(|d| d.op.same(&c.op))
                                && !self.disj_typ(&c.con.typ, &d.con.typ)?
                            {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    _ => Ok(true),
                }
            }
            (VarT(..), _) => {
                let a1 = self.reduce_typ_ok(a)?;
                Ok(!eq_typ(a, &a1) && self.disj_typ(&a1, b)?)
            }
            (_, VarT(..)) => {
                let b1 = self.reduce_typ_ok(b)?;
                Ok(!eq_typ(b, &b1) && self.disj_typ(a, &b1)?)
            }
            (TupT(xs), TupT(ys)) => {
                let mut s = Subst::default();
                for ((x, t), (y, u)) in xs.iter().zip(ys) {
                    if self.disj_typ(t, &s.typ(u))? {
                        return Ok(true);
                    }
                    s.add_var(y, var_e(x, t));
                }
                Ok(xs.len() != ys.len())
            }
            (IterT(t, i), IterT(u, j)) => Ok(self.disj_typ(t, u)? || !eq_iter(i, j)),
            _ => Ok(!self.equiv_typ(a, b)?),
        }
    }
}
