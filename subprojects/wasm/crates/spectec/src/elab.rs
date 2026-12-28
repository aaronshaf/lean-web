//! Elaboration: from the external language to the internal one.
//!
//! What an expression means depends on the type it should have, and SpecTec's notation is
//! overloaded, so elaboration tries one reading after the other. It follows the official tool
//! step by step: the order of the attempts decides between readings.

use crate::det;
use crate::dim::{self, Dims, Parts};
use crate::el::{
    self, ArgK as EA, DefK as ED, Dots, ExpK as E, HintDefK as EH, Iter as EIter, Nl, NlList, ParamK as EP,
    PathK as EPath, PremK as EPr, ProdK as EProd, SymK as G, TypK as T, elems, strip_var_sub,
    strip_var_suffix,
};
use crate::env::*;
use crate::il::*;
use crate::int::Z;
use crate::lower;
use crate::order::recursify;
use crate::quant::{infer_no_quants, infer_quants, quoted};
use crate::subst::{Subst, retyp};
use std::collections::BTreeSet;
use std::rc::Rc;

// Attempts.

/// Why a reading was given up.
#[derive(Clone, Debug)]
struct Trace {
    at: Region,
    msg: Msg,
    because: Vec<Trace>,
}

/// Messages are written out only when they are shown.
#[derive(Clone, Debug)]
enum Msg {
    Text(String),
    Str(&'static str),
    AsTyp(Typ),
    NotTyp(&'static str, Typ),
    NotTyps(&'static str, Typ, Typ),
}

impl Msg {
    fn show(&self) -> String {
        use crate::print::typ;
        match self {
            Msg::Text(s) => s.clone(),
            Msg::Str(s) => s.to_string(),
            Msg::AsTyp(t) => format!("cannot parse expression as `{}`", typ(t)),
            Msg::NotTyp(what, t) => format!("{what} does not match type `{}`", typ(t)),
            Msg::NotTyps(what, t1, t2) => {
                format!("{what}'s type `{}` does not match type `{}`", typ(t1), typ(t2))
            }
        }
    }
}

#[derive(Debug)]
enum Stop {
    /// The text is wrong, whatever the reading.
    Error(Error),
    /// This reading is wrong; another one may do.
    Fail(Vec<Trace>),
}

impl From<Error> for Stop {
    fn from(e: Error) -> Stop {
        Stop::Error(e)
    }
}

type A<X> = Result<X, Stop>;
type R<X> = Result<X, Error>;

fn fail<X>(at: Region, msg: Msg) -> A<X> {
    Err(Stop::Fail(vec![Trace { at, msg, because: vec![] }]))
}

fn cannot_infer<X>(at: Region, what: &str) -> A<X> {
    fail(at, Msg::Text(format!("cannot infer type of {what}")))
}

/// A failure of `r` as one failure to read something as a `t`.
fn nest<X>(at: Region, t: &Typ, r: A<X>) -> A<X> {
    r.map_err(|stop| match stop {
        Stop::Fail(because) => Stop::Fail(vec![Trace { at, msg: Msg::AsTyp(t.clone()), because }]),
        stop => stop,
    })
}

/// The result of an attempt that has no alternative.
fn checkpoint<X>(r: A<X>) -> R<X> {
    r.map_err(|stop| match stop {
        Stop::Error(e) => e,
        Stop::Fail(traces) => {
            let mut trace = &traces[0];
            while let [one] = trace.because.as_slice() {
                trace = one;
            }
            fn show(t: &Trace, depth: usize, out: &mut String) {
                out.push_str(&t.msg.show());
                for b in &t.because {
                    out.push_str(&format!("\n{}- line {}: ", "  ".repeat(depth), b.at.left.line));
                    show(b, depth + 1, out);
                }
            }
            let mut msg = String::from("type error: ");
            show(trace, 1, &mut msg);
            Error { at: trace.at, msg }
        }
    })
}

/// An error as a failure of this reading only.
fn attempt<X>(r: R<X>) -> A<X> {
    r.or_else(|e| fail(e.at, Msg::Text(e.msg)))
}

type Try<'a, X> = &'a dyn Fn(&mut Env) -> A<X>;

/// The first of `readings` that works, with what it found out about variables.
fn choice<X>(env: &mut Env, readings: &[Try<X>]) -> A<X> {
    let mut traces = Vec::new();
    for reading in readings {
        let mut inner = env.clone();
        match reading(&mut inner) {
            Ok(x) => {
                env.promote(inner);
                return Ok(x);
            }
            Err(Stop::Fail(more)) => traces.extend(more),
            stop => return stop,
        }
    }
    Err(Stop::Fail(traces))
}

fn type_error<X>(at: Region, msg: impl AsRef<str>) -> R<X> {
    error(at, format!("type error: {}", msg.as_ref()))
}

/// How an expression is used: `Lhs` for a pattern.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Side {
    Lhs,
    Rhs,
}
use Side::*;

// Small constructions.

fn unparen(e: &el::Exp) -> &el::Exp {
    match &e.it {
        E::ParenE(e1) => e1,
        _ => e,
    }
}

fn unseq(e: &el::Exp) -> Vec<el::Exp> {
    match &e.it {
        E::EpsE => vec![],
        E::SeqE(es) => es.clone(),
        _ => vec![e.clone()],
    }
}

fn seq(es: Vec<el::Exp>, at: Region) -> el::Exp {
    ph(E::SeqE(es), at)
}

/// The region of `es`, which follow `first`.
fn rest_region(first: &el::Exp, es: &[el::Exp]) -> Region {
    over([first.at.after()].into_iter().chain(es.iter().map(|e| e.at)))
}

fn untup_typ(t: &Typ) -> Vec<(Id, Typ)> {
    match &t.it {
        TupT(xts) => xts.clone(),
        _ => vec![(id("_", t.at), t.clone())],
    }
}

fn tup_typ(ts: &[Typ], at: Region) -> Typ {
    ph(TupT(ts.iter().map(|t| (id("_", t.at), t.clone())).collect()), at)
}

/// `e` as a sequence of one.
fn lift_exp(e: Exp, it: &Iter) -> ExpK {
    if matches!(it, Iter::Opt) { OptE(Some(e)) } else { ListE(vec![e]) }
}

fn cat_exp(e1: &Exp, e2: &Exp) -> ExpK {
    match (&e1.it, &e2.it) {
        (_, ListE(es)) if es.is_empty() => e1.it.clone(),
        (ListE(es), _) if es.is_empty() => e2.it.clone(),
        (ListE(es1), ListE(es2)) => ListE([&es1[..], &es2[..]].concat()),
        _ => CatE(e1.clone(), e2.clone()),
    }
}

fn iter_t(t: Typ, it: Iter, at: Region) -> Typ {
    ph(IterT(t, it), at)
}

/// `t` at another place.
fn typ_at(t: &Typ, at: Region) -> Typ {
    ph(retyp(t), at)
}

fn subst_not(s: &Subst, not: &Notation) -> Notation {
    not.map(&mut |(x, t)| (x.clone(), s.typ(t)))
}

fn unboxed_field(t: &Typ) -> bool {
    !matches!(&t.it, TupT(xts) if xts.len() == 1)
}

fn unboxed_case(t: &Typ) -> bool {
    !matches!(t.it, TupT(_))
}

fn unbox_field(t: &Typ) -> &Typ {
    match &t.it {
        TupT(xts) if xts.len() == 1 => &xts[0].1,
        _ => t,
    }
}

fn unbox_case(t: &Typ) -> Vec<Typ> {
    match &t.it {
        TupT(xts) => xts.iter().map(|(_, t)| t.clone()).collect(),
        _ => vec![t.clone()],
    }
}

// What a type is.

fn reduce(env: &Env, t: &Typ) -> R<Typ> {
    match env.reduce_typ(t)? {
        (t, true) => Ok(t),
        _ => type_error(t.at, format!("the type `{}` is undefined", crate::print::typ(t))),
    }
}

fn expand_def(env: &Env, t: &Typ) -> R<(DefTyp, Dots)> {
    let t1 = reduce(env, t)?;
    let VarT(x, args) = &t1.it else {
        return Ok((ph(AliasT(typ_at(&t1, t.at)), t.at), Dots::NoDots));
    };
    let x = strip_var_suffix(x);
    let entry = env.find_typ(&x)?;
    let t2 = ph(VarT(x.clone(), args.clone()), x.at);
    let dt = match env.reduce_typdef(&t2)? {
        (dt, true) => dt,
        _ => return type_error(t.at, "undefined type"),
    };
    let dots = match &entry.kind {
        Kind::Defined(_, dots) => *dots,
        _ => Dots::NoDots,
    };
    Ok((dt, dots))
}

/// The content, the operator and the notation of a type that is defined as notation.
type Not = (Typ, Mixop, Notation);

fn expand_notation(env: &Env, t: &Typ) -> R<Option<Not>> {
    let t1 = reduce(env, t)?;
    let VarT(x, args) = &t1.it else { return Ok(None) };
    let entry = env.find_typ(&strip_var_suffix(x))?;
    if !matches!(entry.kind, Kind::Defined(..)) {
        return Ok(None);
    }
    let VariantT(tcs) = &entry.insts[0].typ.it else { return Ok(None) };
    let [tc] = tcs.as_slice() else { return Ok(None) };
    match env.match_args(args, &entry.insts[0].args)? {
        (Some(s), true) => {
            let tc = s.typcase(tc);
            let not = tc.op.apply(&untup_typ(&tc.con.typ));
            Ok(Some((tc.con.typ, tc.op, not)))
        }
        (None, true) => Ok(None),
        _ => type_error(t.at, "undefined type"),
    }
}

/// The name of a type, empty if it has none.
fn expand_id(env: &Env, t: &Typ) -> R<Id> {
    Ok(match &reduce(env, t)?.it {
        VarT(x, _) => x.clone(),
        _ => id("", NO_REGION),
    })
}

fn is_nat(env: &Env, t: &Typ) -> R<bool> {
    Ok(matches!(reduce(env, t)?.it, NumT(NumTyp::Nat)))
}

fn iter_typ(env: &Env, t: &Typ) -> R<Option<(Typ, Iter)>> {
    Ok(match &reduce(env, t)?.it {
        IterT(t1, it) => Some((t1.clone(), it.clone())),
        _ => None,
    })
}

fn is_iter(env: &Env, t: &Typ) -> R<bool> {
    Ok(iter_typ(env, t)?.is_some())
}

fn as_iter_typ(what: &'static str, env: &Env, t: &Typ, at: Region) -> A<(Typ, Iter)> {
    match iter_typ(env, t)? {
        Some(x) => Ok(x),
        None => fail(at, Msg::NotTyp(what, t.clone())),
    }
}

fn as_list_typ(what: &'static str, env: &Env, t: &Typ, at: Region) -> A<Typ> {
    match iter_typ(env, t)? {
        Some((t1, Iter::List)) => Ok(t1),
        _ => fail(at, Msg::NotTyp(what, t.clone())),
    }
}

fn as_num_typ(what: &'static str, env: &Env, t: &Typ, at: Region) -> A<NumTyp> {
    match reduce(env, t)?.it {
        NumT(n) => Ok(n),
        _ => fail(at, Msg::NotTyp(what, t.clone())),
    }
}

fn as_tup_typ(what: &'static str, env: &Env, t: &Typ, at: Region) -> A<Vec<(Id, Typ)>> {
    match &reduce(env, t)?.it {
        TupT(xts) => Ok(xts.clone()),
        _ => fail(at, Msg::NotTyp(what, t.clone())),
    }
}

fn as_struct_typ(what: &'static str, env: &Env, t: &Typ, at: Region) -> A<(Vec<TypField>, Dots)> {
    match expand_def(env, t)? {
        (dt, dots) if matches!(dt.it, StructT(_)) => match &dt.it {
            StructT(tfs) => Ok((tfs.clone(), dots)),
            _ => unreachable!(),
        },
        _ => fail(at, Msg::NotTyp(what, t.clone())),
    }
}

/// The fields of a record type that has to be complete.
fn whole_struct_typ(what: &'static str, env: &Env, t: &Typ, at: Region) -> A<Vec<TypField>> {
    match as_struct_typ(what, env, t, at)? {
        (_, Dots::Dots) => Ok(type_error(at, "used record type is only partially defined at this point")?),
        (tfs, _) => Ok(tfs),
    }
}

fn variant_typ(env: &Env, t: &Typ) -> R<Option<(Vec<TypCase>, Dots)>> {
    let (dt, dots) = expand_def(env, t)?;
    Ok(match &dt.it {
        VariantT(tcs) => Some((tcs.clone(), dots)),
        _ => None,
    })
}

fn as_variant_typ(what: &'static str, env: &Env, t: &Typ, at: Region) -> A<(Vec<TypCase>, Dots)> {
    match variant_typ(env, t)? {
        Some(x) => Ok(x),
        None => fail(at, Msg::NotTyp(what, t.clone())),
    }
}

/// Types whose values can be put after one another: iterations and records of such.
fn as_cat_typ(env: &Env, t: &Typ, at: Region) -> A<()> {
    let (dt, dots) = expand_def(env, t)?;
    match &dt.it {
        AliasT(t1) if matches!(t1.it, IterT(..)) => Ok(()),
        StructT(tfs) => {
            if dots == Dots::Dots {
                return Ok(type_error(at, "used record type is only partially defined")?);
            }
            tfs.iter().try_for_each(|f| as_cat_typ(env, &f.con.typ, at))
        }
        _ => fail(at, Msg::Str("not a type of sequences")),
    }
}

fn is_empty_notation(env: &Env, t: &Typ) -> R<bool> {
    Ok(matches!(expand_notation(env, t)?, Some((_, _, Mix::Seq(ms))) if ms.is_empty()))
}

/// Subtyping of numbers, equivalence of everything else.
fn narrow_typ(env: &Env, t1: &Typ, t2: &Typ) -> R<bool> {
    match (&reduce(env, t1)?.it, &reduce(env, t2)?.it) {
        (NumT(m), NumT(n)) => Ok(m.fits(*n)),
        _ => env.equiv_typ(t1, t2),
    }
}

/// The type below notation with one part.
fn typ_rep(env: &Env, t: &Typ) -> R<Typ> {
    let t1 = typ_at(&reduce(env, t)?, t.at);
    match &t1.it {
        VarT(..) => match variant_typ(env, &t1)? {
            Some((tcs, Dots::NoDots)) if tcs.len() == 1 => typ_rep(env, &tcs[0].con.typ),
            _ => Ok(t1),
        },
        TupT(xts) if xts.len() == 1 => typ_rep(env, &xts[0].1),
        _ => Ok(t1),
    }
}

fn find_field<'a>(tfs: &'a [TypField], a: &Atom, at: Region) -> R<&'a TypField> {
    match tfs.iter().find(|f| f.atom.it == a.it) {
        Some(f) => Ok(f),
        None => type_error(at, format!("unbound field `{}`", a.it.text())),
    }
}

fn find_case_atom<'a>(tcs: &'a [TypCase], a: &Atom) -> R<&'a TypCase> {
    let fits = |c: &&TypCase| c.op.head().is_some_and(|b| b.it == a.it || b.it.sub(&a.it));
    match tcs.iter().find(fits) {
        Some(c) => Ok(c),
        None => type_error(a.at, format!("unknown case `{}`", a.it.text())),
    }
}

// Hints and atoms.

fn elab_hints(tid: &Id, case: &str, hints: &[el::Hint]) -> Vec<el::Hint> {
    for h in hints {
        el::visit_exp(&h.exp, &mut |part| {
            let el::Part::Atom(a) = part else { return };
            assert!(!tid.it.is_empty() && a.note.def.borrow().is_empty());
            *a.note.def.borrow_mut() = tid.it.clone();
            *a.note.case.borrow_mut() = case.into();
        });
    }
    hints.to_vec()
}

/// Notes whose notation an atom belongs to.
fn elab_atom(a: &Atom, tid: &Id) -> Atom {
    assert!(!tid.it.is_empty());
    *a.note.def.borrow_mut() = tid.it.clone();
    a.clone()
}

fn num_t(n: NumTyp, at: Region) -> Typ {
    ph(NumT(n), at)
}

fn first_typ<'a>(
    env: &Env,
    ts: &'a [(NumTyp, NumTyp)],
    fits: impl Fn(&Env, NumTyp) -> R<bool>,
) -> R<Option<&'a (NumTyp, NumTyp)>> {
    for t in ts {
        if fits(env, t.0)? {
            return Ok(Some(t));
        }
    }
    Ok(None)
}

const NAT: NumTyp = NumTyp::Nat;
const INT: NumTyp = NumTyp::Int;
const RAT: NumTyp = NumTyp::Rat;
const REAL: NumTyp = NumTyp::Real;

/// The operator, the type it works on, and the types of its operand and its result.
fn infer_unop(env: &Env, op: UnOp, t: &Typ, at: Region) -> A<(UnOp, OpTyp, Typ, Typ)> {
    let op = match op {
        UnOp::PlusMinus => UnOp::Plus,
        UnOp::MinusPlus => UnOp::Minus,
        op => op,
    };
    if op == UnOp::Not {
        return match narrow_typ(env, t, &bool_t(at))? {
            true => Ok((op, OpTyp::Bool, bool_t(at), bool_t(at))),
            false => fail(at, Msg::NotTyp("operand", t.clone())),
        };
    }
    let ts = [(INT, INT), (RAT, RAT), (REAL, REAL)];
    match first_typ(env, &ts, |env, n| narrow_typ(env, t, &num_t(n, at)))? {
        Some((n, _)) => Ok((op, OpTyp::Num(*n), num_t(*n, at), num_t(*n, at))),
        None => fail(at, Msg::NotTyp("operand", t.clone())),
    }
}

/// The operator, the type it works on, and the types of its operands and its result.
fn infer_binop(env: &Env, op: BinOp, t: &Typ, at: Region) -> A<(OpTyp, Typ, Typ, Typ)> {
    if op.is_bool() {
        return match narrow_typ(env, t, &bool_t(at))? {
            true => Ok((OpTyp::Bool, bool_t(at), bool_t(at), bool_t(at))),
            false => fail(at, Msg::NotTyp("operand", t.clone())),
        };
    }
    let ts: &[(NumTyp, NumTyp)] = match op {
        BinOp::Sub => &[(INT, INT), (RAT, RAT), (REAL, REAL)],
        BinOp::Div => &[(RAT, RAT), (REAL, REAL)],
        BinOp::Mod => &[(NAT, NAT), (INT, INT)],
        BinOp::Pow => &[(NAT, NAT), (RAT, INT), (REAL, INT)],
        _ => &[(NAT, NAT), (INT, INT), (RAT, RAT), (REAL, REAL)],
    };
    match first_typ(env, ts, |env, n| narrow_typ(env, t, &num_t(n, at)))? {
        Some((n, m)) => Ok((OpTyp::Num(*n), num_t(*n, at), num_t(*m, at), num_t(*n, at))),
        None => fail(at, Msg::NotTyp("operand", t.clone())),
    }
}

fn infer_cmpop(env: &Env, t1: &Typ, t2: &Typ, at: Region) -> A<(OpTyp, Typ)> {
    for n in [NAT, INT, RAT, REAL] {
        let t = num_t(n, at);
        if narrow_typ(env, t1, &t)? && narrow_typ(env, t2, &t)? {
            return Ok((OpTyp::Num(n), t));
        }
    }
    fail(at, Msg::NotTyps("operand", t1.clone(), t2.clone()))
}

fn check_atoms(atoms: impl Iterator<Item = Atom>, at: Region) -> R<()> {
    let mut seen = BTreeSet::new();
    for a in atoms {
        if !seen.insert(a.it.text().to_string()) {
            return type_error(at, format!("the type contains `{}` twice", a.it.text()));
        }
    }
    Ok(())
}

// Iterations and types.

fn elab_iter(side: Side, env: &mut Env, it: &EIter) -> R<Iter> {
    Ok(match it {
        EIter::Opt => Iter::Opt,
        EIter::List => Iter::List,
        EIter::List1 => Iter::List1,
        EIter::ListN(e, x) => {
            if let Some(x) = x {
                let var = ph(E::VarE(x.clone(), vec![]), x.at);
                let e1 = checkpoint(elab_exp(Rhs, env, &var, &nat_t(x.at)))?;
                if !matches!(e1.it, VarE(_)) {
                    return type_error(x.at, "iteration variable is not a number");
                }
            }
            let e1 = checkpoint(elab_exp(side, env, e, &nat_t(e.at)))?;
            Iter::ListN(e1, x.clone())
        }
    })
}

fn elab_itertyp(it: &EIter) -> Iter {
    if matches!(it, EIter::Opt) { Iter::Opt } else { Iter::List }
}

fn elab_iterexp<X>(
    side: Side,
    env: &mut Env,
    f: impl FnOnce(&mut Env) -> A<X>,
    it: &EIter,
    at: Region,
) -> A<(X, IterExp, Iter)> {
    let outer = elab_itertyp(it);
    let body = (|| {
        let x = match it {
            EIter::ListN(_, x) => x.clone(),
            _ => None,
        };
        let before = x.as_ref().and_then(|x| env.vars.get(&x.it).cloned());
        let iter = elab_iter(side, env, it)?;
        let body = f(env)?;
        // The index is only known in the body.
        if let Some(x) = x {
            let vars = Rc::make_mut(&mut env.vars);
            match before {
                None => vars.remove(&x.it),
                Some(t) => vars.insert(x.it.clone(), t),
            };
        }
        // The dimensions tell later which variables the iteration ranges over.
        Ok((body, IterExp { iter, vars: vec![] }, outer.clone()))
    })();
    nest(at, &iter_t(unit_t(at), outer.clone(), at), body)
}

fn elab_typ(env: &mut Env, t: &el::Typ) -> R<Typ> {
    let it = match &t.it {
        T::VarT(x, args) => {
            let x1 = strip_var_suffix(x);
            if x1.it != x.it && args.is_empty() {
                return elab_typ(env, &el::typ_of_varid(&x1));
            }
            let entry = env.find_typ(&x1)?;
            let (args, _) = elab_args(Rhs, env, args, &entry.params, t.at)?;
            VarT(x1, args)
        }
        T::BoolT => BoolT,
        T::NumT(n) => NumT(*n),
        T::TextT => TextT,
        T::ParenT(t1) => match &t1.it {
            T::SeqT(ts) if ts.is_empty() => TupT(vec![]),
            _ => return elab_typ(env, t1),
        },
        T::TupT(ts) => {
            let ts = ts.iter().map(|t| elab_typ(env, t)).collect::<R<Vec<_>>>()?;
            return Ok(tup_typ(&ts, t.at));
        }
        T::IterT(t1, it) => IterT(elab_typ(env, t1)?, elab_itertyp(it)),
        _ => return type_error(t.at, "this type is only allowed in type definitions"),
    };
    Ok(ph(it, t.at))
}

fn before_dots<X>(
    env: &Env,
    dots: Dots,
    tid: &Id,
    at: Region,
    parts: impl FnOnce(&Typ) -> A<(Vec<X>, Dots)>,
) -> R<Vec<X>> {
    if dots == Dots::NoDots {
        return Ok(vec![]);
    }
    if !env.typs.contains_key(&tid.it) {
        return type_error(at, "extension of previously undefined syntax type");
    }
    match checkpoint(parts(&ph(VarT(tid.clone(), vec![]), tid.at)))? {
        (_, Dots::NoDots) => type_error(at, "extension of non-extensible syntax type"),
        (xs, _) => Ok(xs),
    }
}

/// A definition, with the dots before and after it.
fn elab_typ_definition(env: &mut Env, outer: &Dims, tid: &Id, t: &el::Typ) -> R<(Dots, DefTyp, Dots)> {
    let whole = |dots, at| match dots {
        Dots::Dots => type_error(at, "inclusion of incomplete syntax type"),
        Dots::NoDots => Ok(()),
    };
    let none = Dots::NoDots;
    match &t.it {
        T::StrT(dots1, ts, tfs, dots2) => {
            let own = |t: &Typ| as_struct_typ("own type", env, t, t.at);
            let mut out = before_dots(env, *dots1, tid, t.at, own)?;
            for t1 in elems(ts) {
                let t1 = elab_typ(env, t1)?;
                let (tfs, dots) = checkpoint(as_struct_typ("parent type", env, &t1, t1.at))?;
                whole(dots, t.at)?;
                out.extend(tfs);
            }
            for tf in elems(tfs) {
                let (_, con) = elab_typ_notation(unboxed_field, env, outer, tid, t.at, &tf.con)?;
                let hints = elab_hints(tid, "", &tf.con.hints);
                out.push(TypField { atom: elab_atom(&tf.atom, tid), con, hints });
            }
            check_atoms(out.iter().map(|f| f.atom.clone()), t.at)?;
            Ok((*dots1, ph(StructT(out), t.at), *dots2))
        }
        T::CaseT(dots1, ts, tcs, dots2) => {
            let own = |t: &Typ| as_variant_typ("own type", env, t, t.at);
            let mut out = before_dots(env, *dots1, tid, t.at, own)?;
            for t1 in elems(ts) {
                let t1 = elab_typ(env, t1)?;
                let (tcs, dots) = checkpoint(as_variant_typ("parent type", env, &t1, t1.at))?;
                whole(dots, t.at)?;
                out.extend(tcs);
            }
            for tc in elems(tcs) {
                let (op, con) = elab_typ_notation(unboxed_case, env, outer, tid, t.at, &tc.con)?;
                let hints = elab_hints(tid, "", &tc.con.hints);
                out.push(TypCase { op, con, hints });
            }
            check_atoms(out.iter().map(|c| c.op.head().expect("a case's atom").clone()), t.at)?;
            Ok((*dots1, ph(VariantT(out), t.at), *dots2))
        }
        T::ConT(tc) => {
            let (op, con) = elab_typ_notation(unboxed_case, env, outer, tid, t.at, tc)?;
            let hints = elab_hints(tid, &tid.it, &tc.hints);
            Ok((none, ph(VariantT(vec![TypCase { op, con, hints }]), t.at), none))
        }
        T::RangeT(tes) => {
            let tes: Vec<_> = elems(tes).collect();
            let mut typs = Vec::new();
            for (e1, e2) in &tes {
                typs.push(typ_of_range(env, e1, e2.as_ref())?);
            }
            let mut u = typs[0].clone();
            for v in &typs[1..] {
                if !narrow_typ(env, v, &u)? {
                    u = v.clone();
                }
            }
            let NumT(n) = u.it else { return type_error(t.at, "a range that is not of numbers") };
            let x = id("i", t.at);
            let i = exp(VarE(x.clone()), t.at, u.clone());
            let mut cond: Option<Exp> = None;
            for (e1, e2) in tes {
                let c = elab_range(env, outer, e1, e2.as_ref(), &i, n)?;
                cond = Some(match cond {
                    None => c,
                    Some(b) => {
                        let at = over([b.at, c.at]);
                        exp(BinE(BinOp::Or, OpTyp::Bool, b, c), at, bool_t(at))
                    }
                });
            }
            let prems = vec![ph(IfPr(cond.unwrap()), t.at)];
            let con = Content { typ: ph(TupT(vec![(x, u)]), t.at), quants: vec![], prems };
            let op = Rc::new(Mix::Arg(()));
            Ok((none, ph(VariantT(vec![TypCase { op, con, hints: vec![] }]), t.at), none))
        }
        _ => Ok((none, ph(AliasT(elab_typ(env, t)?), t.at), none)),
    }
}

/// The type of the numbers from `e1`, up to `e2` if there is one.
fn typ_of_range(env: &mut Env, e1: &el::Exp, e2: Option<&el::Exp>) -> R<Typ> {
    // The elements are integers at most.
    if let Err(Stop::Error(e)) = elab_exp(Rhs, env, e1, &num_t(INT, e1.at)) {
        return Err(e);
    }
    let (_, t1) = checkpoint(infer_exp(env, e1))?;
    let Some(e2) = e2 else { return Ok(t1) };
    checkpoint(elab_exp(Rhs, env, e2, &num_t(INT, e2.at)))?;
    let (_, t2) = checkpoint(infer_exp(env, e2))?;
    let t = if narrow_typ(env, &t2, &t1)? { t1 } else { t2 };
    Ok(typ_at(&t, over([e1.at, e2.at])))
}

/// That `i` is in the range, for numbers of type `n`.
fn elab_range(env: &mut Env, outer: &Dims, e1: &el::Exp, e2: Option<&el::Exp>, i: &Exp, n: NumTyp) -> R<Exp> {
    let mut es = vec![checkpoint(elab_exp(Rhs, env, e1, &num_t(n, e1.at)))?];
    let mut at = e1.at;
    if let Some(e2) = e2 {
        es.push(checkpoint(elab_exp(Rhs, env, e2, &num_t(n, e2.at)))?);
        at = over([e1.at, e2.at]);
    }
    let dims = dim::check(outer, Parts { exps: &es, ..Parts::default() })?;
    let es = dim::annot_exps(&dims, &es)?;
    let parts = Parts { exps: &es, ..Parts::default() };
    infer_no_quants(env, &dims, &Sets::default(), parts, at)?;
    let cmp = |op, t, e: &Exp| exp(CmpE(op, t, i.clone(), e.clone()), e.at, bool_t(e.at));
    let num = OpTyp::Num(n);
    Ok(match es.as_slice() {
        [e] => cmp(CmpOp::Eq, OpTyp::Bool, e),
        [e, f] => {
            let (a, b) = (cmp(CmpOp::Ge, num, e), cmp(CmpOp::Le, num, f));
            exp(BinE(BinOp::And, OpTyp::Bool, a, b), at, bool_t(at))
        }
        _ => unreachable!(),
    })
}

/// The operator and the content of a type that is written as notation.
fn elab_typ_notation(
    unboxed: fn(&Typ) -> bool,
    env: &mut Env,
    outer: &Dims,
    tid: &Id,
    at: Region,
    tc: &el::TypCon,
) -> R<(Mixop, Content)> {
    let mut env1 = env.clone();
    let mut parts = Vec::new();
    let op = Rc::new(elab_notation(&mut env1, tid, &tc.typ, &mut parts)?);
    let (xs, ts): (Vec<Id>, Vec<Typ>) = parts.into_iter().unzip();
    let mut outer = outer.clone();
    for x in &xs {
        outer.insert(x.it.clone(), (x.at, vec![]));
    }
    let dims1 = dim::check(&outer, Parts { typs: &ts, ..Parts::default() })?;
    let ts = dim::annot_typs(&dims1, &ts)?;
    let t = ph(TupT(xs.iter().cloned().zip(ts.iter().cloned()).collect()), tc.typ.at);
    let det1 = det::det_typ(&t);
    let whole = Parts { typs: std::slice::from_ref(&t), ..Parts::default() };
    infer_no_quants(env, &dims1, &det1, whole, at)?;

    let mut env2 = env1.clone();
    let prems = elab_prems(&mut env2, &tc.prems)?;
    outer.extend(dims1);
    let dims2 = dim::check(&outer, Parts { prems: &prems, ..Parts::default() })?;
    let prems = dim::annot_prems(&dims2, &prems)?;
    let det2 = all(&prems, det::det_prem);
    let parts = Parts { prems: &prems, ..Parts::default() };
    let quants = infer_quants(&env1, &env2, &dims2, &det2, parts, at)?;
    let typ = match (xs.as_slice(), ts.as_slice()) {
        ([x], [t1]) if unboxed(t1) && !free_prems(&prems).var.contains(&x.it) => t1.clone(),
        _ => t,
    };
    Ok((op, Content { typ, quants, prems }))
}

fn elab_notation(env: &mut Env, tid: &Id, t: &el::Typ, parts: &mut Vec<(Id, Typ)>) -> R<Mix<()>> {
    Ok(match &t.it {
        T::AtomT(a) => Mix::Atom(elab_atom(a, tid)),
        T::SeqT(ts) => {
            let ms = ts.iter().map(|t| elab_notation(env, tid, t, parts));
            Mix::Seq(ms.collect::<R<_>>()?)
        }
        T::InfixT(t1, a, t2) => {
            let m1 = elab_notation(env, tid, t1, parts)?;
            let m2 = elab_notation(env, tid, t2, parts)?;
            Mix::Infix(Box::new(m1), elab_atom(a, tid), Box::new(m2))
        }
        T::BrackT(l, t1, r) => {
            let m = elab_notation(env, tid, t1, parts)?;
            Mix::Brack(elab_atom(l, tid), Box::new(m), elab_atom(r, tid))
        }
        T::VarT(..) | T::NumT(_) | T::BoolT | T::TextT | T::IterT(..) | T::ParenT(_) => {
            fn name(t: &el::Typ, mut ctx: Vec<Iter>) -> Id {
                match &t.it {
                    T::ParenT(t1) => name(t1, ctx),
                    T::IterT(t1, it) => {
                        ctx.insert(0, elab_itertyp(it));
                        name(t1, ctx)
                    }
                    _ => {
                        let x = el::varid_of_typ(t);
                        if &*x.it == "_" { x } else { dim::annot_varid(&x, &ctx) }
                    }
                }
            }
            let x = name(t, vec![]);
            let t1 = elab_typ(env, t)?;
            // The same type can occur several times; the first one gives its name.
            if !env.vars.contains_key(&x.it) {
                env.bind_var(&x, t1.clone())?;
            }
            parts.push((x, t1));
            Mix::Arg(())
        }
        _ => {
            let t1 = elab_typ(env, t)?;
            parts.push((id("_", t.at), t1));
            Mix::Arg(())
        }
    })
}

// Expressions whose type is not known.

fn infer_exp(env: &mut Env, e: &el::Exp) -> A<(Exp, Typ)> {
    let (it, t) = infer_exp_it(env, e)?;
    let t = typ_at(&t, e.at);
    Ok((exp(it, e.at, t.clone()), t))
}

fn infer_exp_it(env: &mut Env, e: &el::Exp) -> A<(ExpK, Typ)> {
    let at = e.at;
    let boolean = || bool_t(at);
    match &e.it {
        E::VarE(x, args) => {
            // Arguments are only read for types that look like expressions.
            if !args.is_empty() {
                return Ok(type_error(at, "malformed expression")?);
            }
            if &*x.it == "_" {
                return cannot_infer(at, "wildcard");
            }
            let base = strip_var_suffix(x);
            if env.vars.contains_key(&x.it) {
                Ok((VarE(x.clone()), env.find_var(x)?))
            } else if env.gvars.contains_key(&base.it) {
                let t = env.find_gvar(&base)?;
                env.bind_var(x, t.clone())?;
                Ok((VarE(x.clone()), t))
            } else {
                cannot_infer(at, "variable")
            }
        }
        E::AtomE(_) => cannot_infer(at, "atom"),
        E::BoolE(b) => Ok((BoolE(*b), boolean())),
        E::NumE(_, n) => Ok((NumE(Num::Nat(n.clone())), nat_t(at))),
        E::TextE(s) => Ok((TextE(s.clone()), ph(TextT, at))),
        E::CvtE(e1, n) => {
            let (e2, t1) = infer_exp(env, e1)?;
            let n1 = as_num_typ("conversion", env, &t1, e1.at)?;
            let e2 = cast_exp(Rhs, "operand", env, &e2, &t1, &num_t(n1, e1.at))?;
            Ok((CvtE(e2, n1, *n), num_t(*n, at)))
        }
        E::UnE(op, e1) => {
            let (e2, t1) = infer_exp(env, e1)?;
            let rep = typ_rep(env, &t1)?;
            let (op1, ot, t2, t) = infer_unop(env, *op, &rep, at)?;
            let e2 = cast_exp(Rhs, "operand", env, &e2, &t1, &t2)?;
            if matches!(op, UnOp::PlusMinus | UnOp::MinusPlus) {
                env.pm = true;
            }
            Ok((UnE(op1, ot, e2), t))
        }
        E::BinE(e1, op, e2) => {
            let (f1, t1) = infer_exp(env, e1)?;
            let (f2, t2) = infer_exp(env, e2)?;
            let rep = typ_rep(env, &t1)?;
            let (ot, u1, u2, t) = infer_binop(env, *op, &rep, at)?;
            let f1 = cast_exp(Rhs, "operand", env, &f1, &t1, &u1)?;
            let f2 = cast_exp(Rhs, "operand", env, &f2, &t2, &u2)?;
            Ok((BinE(*op, ot, f1, f2), t))
        }
        E::CmpE(e1, op, e2) => {
            if let E::CmpE(e21, ..) = &e2.it {
                // A chain: `a < b < c`.
                let first = ph(E::CmpE(e1.clone(), *op, e21.clone()), at);
                let (f1, _) = infer_exp(env, &first)?;
                let (f2, _) = infer_exp(env, e2)?;
                return Ok((BinE(BinOp::And, OpTyp::Bool, f1, f2), boolean()));
            }
            if matches!(op, CmpOp::Eq | CmpOp::Ne) {
                let (f1, f2) = choice(
                    env,
                    &[
                        &|env| {
                            let (f2, t2) = infer_exp(env, e2)?;
                            Ok((elab_exp(Rhs, env, e1, &t2)?, f2))
                        },
                        &|env| {
                            let (f1, t1) = infer_exp(env, e1)?;
                            let f2 = elab_exp(Rhs, env, e2, &t1)?;
                            Ok((f1, f2))
                        },
                    ],
                )?;
                return Ok((CmpE(*op, OpTyp::Bool, f1, f2), boolean()));
            }
            let (f1, t1) = infer_exp(env, e1)?;
            let (f2, t2) = infer_exp(env, e2)?;
            let (ot, t) = infer_cmpop(env, &typ_rep(env, &t1)?, &typ_rep(env, &t2)?, at)?;
            let f1 = cast_exp(Rhs, "operand", env, &f1, &t1, &t)?;
            let f2 = cast_exp(Rhs, "operand", env, &f2, &t2, &t)?;
            Ok((CmpE(*op, ot, f1, f2), boolean()))
        }
        E::IdxE(e1, e2) => {
            let (f1, t1) = infer_exp(env, e1)?;
            let t = as_list_typ("expression", env, &t1, e1.at)?;
            let f2 = elab_exp(Rhs, env, e2, &nat_t(e2.at))?;
            Ok((IdxE(f1, f2), t))
        }
        E::SliceE(e1, e2, e3) => {
            let (f1, t1) = infer_exp(env, e1)?;
            as_list_typ("expression", env, &t1, e1.at)?;
            let f2 = elab_exp(Rhs, env, e2, &nat_t(e2.at))?;
            let f3 = elab_exp(Rhs, env, e3, &nat_t(e3.at))?;
            Ok((SliceE(f1, f2, f3), t1))
        }
        E::UpdE(e1, p, e2) => {
            let (f1, t1) = infer_exp(env, e1)?;
            let (p, t2) = elab_path(env, p, &t1)?;
            let f2 = elab_exp(Rhs, env, e2, &t2)?;
            Ok((UpdE(f1, p, f2), t1))
        }
        E::ExtE(e1, p, e2) => {
            let (f1, t1) = infer_exp(env, e1)?;
            let (p1, t2) = elab_path(env, p, &t1)?;
            as_list_typ("path", env, &t2, p.at)?;
            let f2 = elab_exp(Rhs, env, e2, &t2)?;
            Ok((ExtE(f1, p1, f2), t1))
        }
        E::StrE(_) => cannot_infer(at, "record"),
        E::DotE(e1, a) => {
            let (f1, t1) = infer_exp(env, e1)?;
            let tfs = whole_struct_typ("expression", env, &t1, e1.at)?;
            let tf = attempt(find_field(&tfs, a, e1.at))?.con.typ.clone();
            let f = DotE(f1, elab_atom(a, &expand_id(env, &t1)?));
            let f = if unboxed_field(&tf) { f } else { ProjE(exp(f, at, tf.clone()), 0) };
            Ok((f, unbox_field(&tf).clone()))
        }
        E::CommaE(e1, e2) => {
            let (f1, t1) = infer_exp(env, e1)?;
            let f2 = elab_comma(env, e, e1, e2, &t1)?;
            Ok((CompE(f2, f1), t1))
        }
        E::CatE(e1, e2) => {
            let (f1, t1) = infer_exp(env, e1)?;
            as_cat_typ(env, &t1, e1.at)?;
            let f2 = elab_exp(Rhs, env, e2, &t1)?;
            Ok((if is_iter(env, &t1)? { CatE(f1, f2) } else { CompE(f1, f2) }, t1))
        }
        E::MemE(e1, e2) => {
            let (f1, f2) = choice(
                env,
                &[
                    &|env| {
                        let (f1, t1) = infer_exp(env, e1)?;
                        let f2 = elab_exp(Rhs, env, e2, &iter_t(t1, Iter::List, e2.at))?;
                        Ok((f1, f2))
                    },
                    &|env| {
                        let (f2, t2) = infer_exp(env, e2)?;
                        let t1 = as_list_typ("operand", env, &t2, e2.at)?;
                        Ok((elab_exp(Rhs, env, e1, &t1)?, f2))
                    },
                ],
            )?;
            Ok((MemE(f1, f2), boolean()))
        }
        E::LenE(e1) => {
            let (f1, t1) = infer_exp(env, e1)?;
            let f = match iter_typ(env, &t1)? {
                Some((_, Iter::List)) => f1,
                Some((t2, Iter::Opt)) => exp(LiftE(f1), e1.at, iter_t(t2, Iter::List, e1.at)),
                _ => return fail(e1.at, Msg::NotTyp("expression", t1)),
            };
            Ok((LenE(f), nat_t(at)))
        }
        E::SizeE(x) => {
            env.find_gram(x)?;
            Ok((SizeE(ph(VarG(x.clone(), vec![]), x.at)), nat_t(at)))
        }
        E::ParenE(e1) | E::ArithE(e1) => infer_exp_it(env, e1),
        E::TupE(es) => {
            let (es, ts) = infer_exps(env, es)?;
            Ok((TupE(es), tup_typ(&ts, at)))
        }
        E::CallE(x, args) => {
            let def = env.find_def(x)?;
            let (args, s) = elab_args(Rhs, env, args, &def.params, at)?;
            Ok((CallE(x.clone(), args), s.typ(&def.typ)))
        }
        E::EpsE => cannot_infer(at, "empty sequence"),
        E::SeqE(es) if es.is_empty() => Ok((TupE(vec![]), unit_t(at))),
        E::ListE(es) if es.is_empty() => cannot_infer(at, "empty list"),
        E::SeqE(es) | E::ListE(es) => {
            // A sequence of elements of one type.
            let (es, ts) = infer_exps(env, es)?;
            if matches!(e.it, E::SeqE(_)) && is_iter(env, &ts[0])? {
                return cannot_infer(at, "expression sequence");
            }
            for t in &ts[1..] {
                if !env.equiv_typ(&ts[0], t)? {
                    return cannot_infer(at, "expression sequence");
                }
            }
            Ok((ListE(es), iter_t(ts[0].clone(), Iter::List, at)))
        }
        E::InfixE(..) => cannot_infer(at, "infix expression"),
        E::BrackE(..) => cannot_infer(at, "bracket expression"),
        E::IterE(e1, it) => {
            let ((f1, t1), ite, it) = elab_iterexp(Rhs, env, |env| infer_exp(env, e1), it, at)?;
            Ok((IterE(f1, ite), iter_t(t1, it, at)))
        }
        E::TypE(e1, t) => {
            let t = elab_typ(env, t)?;
            let f1 = elab_exp(Rhs, env, e1, &t)?;
            Ok((f1.it.clone(), t))
        }
        E::HoleE(_) => Ok(type_error(at, "misplaced hole")?),
        E::FuseE(..) => Ok(type_error(at, "misplaced token concatenation")?),
        E::UnparenE(_) => Ok(type_error(at, "misplaced unparenthesize")?),
        E::LatexE(_) => Ok(type_error(at, "misplaced latex literal")?),
    }
}

fn infer_exps(env: &mut Env, es: &[el::Exp]) -> A<(Vec<Exp>, Vec<Typ>)> {
    let mut out = (Vec::new(), Vec::new());
    for e in es {
        let (e, t) = infer_exp(env, e)?;
        out.0.push(e);
        out.1.push(t);
    }
    Ok(out)
}

/// The record of the one field after the comma, for `e1, FIELD e2` of the record type `t`.
fn elab_comma(env: &mut Env, e: &el::Exp, e1: &el::Exp, e2: &el::Exp, t: &Typ) -> A<Exp> {
    let tfs = whole_struct_typ("expression", env, t, e1.at)?;
    as_cat_typ(env, t, e.at)?;
    let malformed = || Ok(type_error(e.at, "malformed comma operator")?);
    let E::SeqE(es) = &e2.it else { return malformed() };
    let Some((first, rest)) = es.split_first() else { return malformed() };
    let E::AtomE(a) = &first.it else { return malformed() };
    attempt(find_field(&tfs, a, first.at))?;
    let value = match rest {
        [e] => e.clone(),
        _ => seq(rest.to_vec(), e2.at),
    };
    let record = ph(E::StrE(vec![Nl::Elem((a.clone(), value))]), e2.at);
    elab_exp(Rhs, env, &record, t)
}

// Expressions of a known type.

fn elab_exp(side: Side, env: &mut Env, e: &el::Exp, t: &Typ) -> A<Exp> {
    let r = (|| {
        if let Some((t1, it)) = iter_typ(env, t)? {
            return choice(
                env,
                &[
                    // As a single element first, so that `(x*) : t**` is `[x*]`. A wildcard or an
                    // empty sequence stands for the whole sequence.
                    &|env| {
                        let whole = match &e.it {
                            E::VarE(x, args) => &*x.it == "_" && args.is_empty(),
                            E::EpsE => true,
                            E::SeqE(es) => es.is_empty(),
                            _ => false,
                        };
                        if whole {
                            return Err(Stop::Fail(vec![]));
                        }
                        let e1 = elab_exp(side, env, e, &t1)?;
                        Ok(exp(lift_exp(e1, &it), e.at, t.clone()))
                    },
                    &|env| elab_exp_plain(side, env, e, t),
                ],
            );
        }
        if let Some(not) = expand_notation(env, t)? {
            let tid = expand_id(env, t)?;
            return choice(
                env,
                &[&|env| elab_exp_plain(side, env, e, t), &|env| {
                    elab_exp_notation(side, env, &tid, e, &not, t)
                }],
            );
        }
        elab_exp_plain(side, env, e, t)
    })();
    nest(e.at, t, r)
}

fn elab_exp_plain(side: Side, env: &mut Env, e: &el::Exp, t: &Typ) -> A<Exp> {
    Ok(exp(elab_exp_it(side, env, e, t)?, e.at, t.clone()))
}

fn elab_exp_it(side: Side, env: &mut Env, e: &el::Exp, t: &Typ) -> A<ExpK> {
    let inferred = |env: &mut Env| {
        let (e1, t1) = infer_exp(env, e)?;
        cast_exp_it(side, "expression", env, &e1, &t1, t)
    };
    match &e.it {
        E::TextE(s) => {
            // One character can stand for its number.
            let mut chars = std::str::from_utf8(s).unwrap_or("").chars();
            if let (Some(c), None) = (chars.next(), chars.next())
                && is_nat(env, t)?
            {
                let n = NumE(Num::Nat(Z::from(c as i64)));
                let n = exp(n, e.at, nat_t(e.at));
                return cast_exp_it(side, "character", env, &n, &nat_t(e.at), t);
            }
            inferred(env)
        }
        E::VarE(x, _) if &*x.it == "_" => Ok(VarE(x.clone())),
        E::VarE(x, _) => choice(
            env,
            &[&|env| inferred(env), &|env| {
                if let Some((t1, it)) = iter_typ(env, t)? {
                    // A variable never gets the type of an iteration from its context.
                    let e1 = elab_exp(side, env, e, &t1)?;
                    return Ok(lift_exp(e1, &it));
                }
                if env.vars.contains_key(&x.it) || env.gvars.contains_key(&strip_var_suffix(x).it) {
                    return Err(Stop::Fail(vec![]));
                }
                env.bind_var(x, t.clone())?;
                Ok(VarE(x.clone()))
            }],
        ),
        E::SliceE(e1, e2, e3) => {
            as_list_typ("expression", env, t, e1.at)?;
            let f1 = elab_exp(Rhs, env, e1, t)?;
            let f2 = elab_exp(Rhs, env, e2, &nat_t(e2.at))?;
            let f3 = elab_exp(Rhs, env, e3, &nat_t(e3.at))?;
            Ok(SliceE(f1, f2, f3))
        }
        E::UpdE(e1, p, e2) => {
            let f1 = elab_exp(Rhs, env, e1, t)?;
            let (p, t2) = elab_path(env, p, t)?;
            Ok(UpdE(f1, p, elab_exp(Rhs, env, e2, &t2)?))
        }
        E::ExtE(e1, p, e2) => {
            let f1 = elab_exp(Rhs, env, e1, t)?;
            let (p1, t2) = elab_path(env, p, t)?;
            as_list_typ("path", env, &t2, p.at)?;
            Ok(ExtE(f1, p1, elab_exp(Rhs, env, e2, &t2)?))
        }
        E::StrE(efs) => {
            let tfs = whole_struct_typ("record", env, t, e.at)?;
            let efs: Vec<_> = elems(efs).cloned().collect();
            let tid = expand_id(env, t)?;
            let efs = elab_expfields(side, env, &tid, &efs, &tfs, e.at)?;
            Ok(StrE(efs, side == Lhs))
        }
        E::CommaE(e1, e2) => {
            let f1 = elab_exp(Rhs, env, e1, t)?;
            Ok(CompE(elab_comma(env, e, e1, e2, t)?, f1))
        }
        E::CatE(e1, e2) => {
            as_cat_typ(env, t, e.at)?;
            let f1 = elab_exp(side, env, e1, t)?;
            let f2 = elab_exp(side, env, e2, t)?;
            Ok(if is_iter(env, t)? { CatE(f1, f2) } else { CompE(f1, f2) })
        }
        E::ParenE(e1) | E::ArithE(e1) => elab_exp_it(side, env, e1, t),
        E::TupE(es) => {
            let xts = as_tup_typ("tuple", env, t, e.at)?;
            Ok(TupE(elab_exps(side, env, es, &xts, e.at)?))
        }
        E::ListE(es) => {
            let (t1, it) = as_iter_typ("list", env, t, e.at)?;
            if !matches!(it, Iter::List) {
                return fail(e.at, Msg::NotTyp("list", t.clone()));
            }
            let xts = vec![(id("_", t1.at), t1); es.len()];
            Ok(ListE(elab_exps(side, env, es, &xts, e.at)?))
        }
        E::SeqE(es) if es.is_empty() && is_empty_notation(env, t)? => {
            let (e1, t1) = infer_exp(env, e)?;
            cast_exp_it(side, "empty expression", env, &e1, &t1, t)
        }
        E::EpsE | E::SeqE(_) if is_iter(env, t)? => {
            let (t1, it) = iter_typ(env, t)?.unwrap();
            elab_exp_iter(side, env, &unseq(e), &t1, &it, t, e.at)
        }
        E::EpsE | E::AtomE(_) | E::InfixE(..) | E::BrackE(..) | E::SeqE(_) => {
            // These forms are notation, or the case of a variant.
            if let Some(not) = expand_notation(env, t)? {
                let tid = expand_id(env, t)?;
                return Ok(elab_exp_notation(side, env, &tid, e, &not, t)?.it.clone());
            }
            if let Some((tcs, _)) = variant_typ(env, t)? {
                let tid = expand_id(env, t)?;
                return elab_exp_variant(side, env, &tid, e, &tcs, t);
            }
            fail(e.at, Msg::NotTyp("notation", t.clone()))
        }
        E::IterE(e1, it2) => {
            let (t1, it) = as_iter_typ("iteration", env, t, e.at)?;
            let (f1, ite, it3) = elab_iterexp(side, env, |env| elab_exp(side, env, e1, &t1), it2, e.at)?;
            let f = IterE(f1, ite);
            match (it2, it) {
                (EIter::Opt, Iter::Opt) => Ok(f),
                (EIter::Opt, Iter::List) => Ok(LiftE(exp(f, e.at, iter_t(t1, it3, e1.at)))),
                (_, Iter::Opt) => fail(e.at, Msg::NotTyp("iteration", t.clone())),
                _ => Ok(f),
            }
        }
        _ => inferred(env),
    }
}

fn elab_exps(side: Side, env: &mut Env, es: &[el::Exp], xts: &[(Id, Typ)], at: Region) -> A<Vec<Exp>> {
    let mut out = Vec::new();
    for (e, (_, t)) in es.iter().zip(xts) {
        out.push(elab_exp(side, env, e, t)?);
    }
    if es.len() != xts.len() {
        return fail(at, Msg::Str("arity mismatch for expression list"));
    }
    Ok(out)
}

/// The fields in the order of their type, with empty ones where they are left out.
fn elab_expfields(
    side: Side,
    env: &mut Env,
    tid: &Id,
    efs: &[(Atom, el::Exp)],
    tfs: &[TypField],
    at: Region,
) -> A<Vec<(Atom, Exp)>> {
    let mut left: Vec<&TypField> = tfs.iter().collect();
    let mut found = Vec::new();
    for (a, e) in efs {
        let Some(i) = left.iter().position(|f| f.atom.it == a.it) else {
            return fail(e.at, Msg::Str("undefined or misplaced record field"));
        };
        let t = &left.remove(i).con.typ;
        let mut e1 = elab_exp(side, env, e, t)?;
        if !unboxed_field(t) {
            e1 = exp(TupE(vec![e1]), e.at, t.clone());
        }
        found.push((a, e1));
    }
    let mut omitted = Vec::new();
    for f in left {
        omitted.push((&f.atom, cast_empty("omitted record field", env, &f.con.typ, at)?));
    }
    found.extend(omitted);
    // The atoms are noted from the last to the first, as the official tool returns from them.
    let noted: Vec<_> = found.into_iter().map(|(a, e)| (elab_atom(a, tid), e)).collect();
    let field = |f: &TypField| noted.iter().find(|(a, _)| a.it == f.atom.it).unwrap().clone();
    Ok(tfs.iter().map(field).collect())
}

fn elab_exp_iter(
    side: Side,
    env: &mut Env,
    es: &[el::Exp],
    t1: &Typ,
    it: &Iter,
    t: &Typ,
    at: Region,
) -> A<ExpK> {
    match (es, it) {
        ([], Iter::Opt) => Ok(OptE(None)),
        ([e1], Iter::Opt) => Ok(OptE(Some(elab_exp(side, env, e1, t1)?))),
        (_, Iter::Opt) => fail(at, Msg::NotTyp("expression", t.clone())),
        ([], _) => Ok(ListE(vec![])),
        ([e1, es2 @ ..], _) => {
            let f1 = elab_exp(side, env, e1, t)?;
            let at2 = rest_region(e1, es2);
            let f2 = elab_exp_iter(side, env, es2, t1, it, t, at2)?;
            Ok(cat_exp(&f1, &exp(f2, at2, t.clone())))
        }
    }
}

/// `e` as the notation `not`, for the type `t` named `tid`.
fn elab_exp_notation(
    side: Side,
    env: &mut Env,
    tid: &Id,
    e: &el::Exp,
    (t1, op, not): &Not,
    t: &Typ,
) -> A<Exp> {
    let parts = elab_exp_parts(side, env, tid, e, not);
    let (mut es, _) = nest(e.at, t, parts)?;
    let content = match es.len() {
        1 if unboxed_case(t1) => es.pop().unwrap(),
        _ => exp(TupE(es), e.at, t1.clone()),
    };
    Ok(exp(CaseE(op.clone(), content, false), e.at, t.clone()))
}

/// The arguments of the notation `not` in `e`, and what they say about its names.
type Args = (Vec<Exp>, Subst);

fn both((mut es1, s1): Args, (es2, s2): Args) -> Args {
    es1.extend(es2);
    (es1, s1.union(&s2))
}

fn one(x: &Id, e: Exp) -> Args {
    let mut s = Subst::default();
    s.add_var(x, e.clone());
    (vec![e], s)
}

fn elab_exp_parts(side: Side, env: &mut Env, tid: &Id, e: &el::Exp, not: &Notation) -> A<Args> {
    assert!(!tid.it.is_empty());
    let mismatch = || fail(e.at, Msg::Str("expression does not match expected notation"));
    let nothing = || Ok((vec![], Subst::default()));
    let empty = |at| ph(E::ParenE(seq(vec![], at)), at);
    match (&e.it, not) {
        (E::AtomE(a), Mix::Atom(b)) => {
            if a.it != b.it {
                return mismatch();
            }
            elab_atom(a, tid);
            nothing()
        }
        (E::InfixE(e1, a, e2), Mix::Infix(_, b, _)) if b.it.sub(&a.it) => {
            // The subscript is left out.
            let e2 = seq(vec![empty(e2.at), e2.clone()], e2.at);
            let e = ph(E::InfixE(e1.clone(), b.clone(), e2), e.at);
            elab_exp_parts(side, env, tid, &e, not)
        }
        (E::InfixE(e1, a, e2), Mix::Infix(n1, b, n2)) => {
            if a.it != b.it {
                return mismatch();
            }
            let r1 = elab_exp_parts(side, env, tid, e1, n1)?;
            let r2 = elab_exp_parts(side, env, tid, e2, &subst_not(&r1.1, n2))?;
            elab_atom(a, tid);
            Ok(both(r1, r2))
        }
        (E::BrackE(l, e1, r), Mix::Brack(l1, n1, r1)) => {
            if (&l.it, &r.it) != (&l1.it, &r1.it) {
                return mismatch();
            }
            elab_atom(l, tid);
            elab_atom(r, tid);
            elab_exp_parts(side, env, tid, e1, n1)
        }
        (E::SeqE(es), Mix::Seq(ns)) if es.is_empty() && ns.is_empty() => nothing(),
        (_, Mix::Seq(ns)) if first_iter(env, ns)?.is_some() => {
            let (x, t, it) = first_iter(env, ns)?.unwrap();
            elab_parts_iter(side, env, tid, &unseq(e), &it, &x, &t, None, &ns[1..], e.at).map(
                |(e1, (mut es, s))| {
                    es.insert(0, e1);
                    (es, s)
                },
            )
        }
        (E::SeqE(es), Mix::Seq(ns)) => {
            let Some((e1, es2)) = es.split_first() else {
                // Elements at the end can be left out if they can be empty.
                let Some(Mix::Arg((x, t))) = ns.first() else {
                    return elab_exp_parts(side, env, tid, &seq(vec![e.clone()], e.at), not);
                };
                let r1 = one(x, cast_empty("omitted sequence tail", env, t, e.at)?);
                let rest = subst_not(&r1.1, &Mix::Seq(ns[1..].to_vec()));
                return Ok(both(r1, elab_exp_parts(side, env, tid, e, &rest)?));
            };
            let Some((n1, ns2)) = ns.split_first() else {
                return fail(e1.at, Msg::Str("expression is not empty"));
            };
            if let (E::AtomE(a), Mix::Atom(b)) = (&e1.it, n1)
                && b.it.sub(&a.it)
            {
                let mut es = vec![ph(E::AtomE(b.clone()), a.at), empty(a.at)];
                es.extend(es2.iter().cloned());
                return elab_exp_parts(side, env, tid, &seq(es, e.at), not);
            }
            let split = |env: &mut Env| {
                let r1 = elab_exp_parts(side, env, tid, unparen(e1), n1)?;
                let e2 = seq(es2.to_vec(), rest_region(e1, es2));
                let rest = subst_not(&r1.1, &Mix::Seq(ns2.to_vec()));
                let r2 = elab_exp_parts(side, env, tid, &e2, &rest)?;
                Ok(both(r1, r2))
            };
            match (n1, ns2) {
                // The last argument can take all that is left.
                (Mix::Arg((x, t)), []) => {
                    choice(env, &[&split, &|env| Ok(one(x, elab_exp(side, env, e, t)?))])
                }
                _ => split(env),
            }
        }
        (_, Mix::Seq(_)) => elab_exp_parts(side, env, tid, &seq(vec![e.clone()], e.at), not),
        (_, Mix::Arg((x, t))) => Ok(one(x, elab_exp(side, env, e, t)?)),
        _ => mismatch(),
    }
}

/// The first argument of a sequence, if it is an iteration.
fn first_iter(env: &Env, ns: &[Notation]) -> R<Option<(Id, Typ, Iter)>> {
    let Some(Mix::Arg((x, t))) = ns.first() else { return Ok(None) };
    Ok(iter_typ(env, t)?.map(|(_, it)| (x.clone(), t.clone(), it)))
}

/// Reads as many of `es` as belong to the iteration `x : t`, `so_far` before them, and the
/// notation `ns` from the rest.
#[allow(clippy::too_many_arguments)]
fn elab_parts_iter(
    side: Side,
    env: &mut Env,
    tid: &Id,
    es: &[el::Exp],
    it: &Iter,
    x: &Id,
    t: &Typ,
    so_far: Option<Exp>,
    ns: &[Notation],
    at: Region,
) -> A<(Exp, Args)> {
    // The iteration is `e0`; the rest has to be the rest of the notation.
    let rest = |env: &mut Env, e0: Exp, es: &[el::Exp], at: Region| {
        let (_, s0) = one(x, e0.clone());
        let not = subst_not(&s0, &Mix::Seq(ns.to_vec()));
        let (es, s) = elab_exp_parts(side, env, tid, &seq(es.to_vec(), at), &not)?;
        Ok((e0, (es, s0.union(&s))))
    };
    if matches!(it, Iter::Opt) {
        assert!(so_far.is_none());
        let Some((e1, es2)) = es.split_first() else {
            return rest(env, exp(OptE(None), at, t.clone()), &[], at);
        };
        return choice(
            env,
            &[&|env| rest(env, exp(OptE(None), e1.at.before(), t.clone()), es, at), &|env| {
                let f1 = elab_exp(side, env, e1, t)?;
                rest(env, f1, es2, rest_region(e1, es2))
            }],
        );
    }
    let whole = || so_far.clone().unwrap_or_else(|| exp(ListE(vec![]), at, t.clone()));
    let Some((e1, es2)) = es.split_first() else { return rest(env, whole(), &[], at) };
    let more = |f1: Exp| match &so_far {
        None => f1,
        Some(e0) => exp(cat_exp(e0, &f1), over([e0.at, f1.at]), t.clone()),
    };
    choice(
        env,
        &[
            // The iteration ends here.
            &|env| rest(env, whole(), es, at),
            // The next expression is an element, or several.
            &|env| {
                let f1 = more(elab_exp(side, env, e1, t)?);
                let at2 = rest_region(e1, es2);
                elab_parts_iter(side, env, tid, es2, it, x, t, Some(f1), ns, at2)
            },
            // All of the rest is one element.
            &|env| {
                let f1 = more(elab_exp(side, env, &seq(es.to_vec(), at), t)?);
                rest(env, f1, &[], at)
            },
        ],
    )
}

/// `e` as the case of a variant that its first atom names.
fn elab_exp_variant(side: Side, env: &mut Env, tid: &Id, e: &el::Exp, tcs: &[TypCase], t: &Typ) -> A<ExpK> {
    fn head(e: &el::Exp) -> Option<&Atom> {
        match &e.it {
            E::AtomE(a) | E::InfixE(_, a, _) | E::BrackE(a, ..) => Some(a),
            E::SeqE(es) => es.iter().find_map(head),
            _ => None,
        }
    }
    let Some(a) = head(e) else { return fail(e.at, Msg::NotTyp("expression", t.clone())) };
    let tc = attempt(find_case_atom(tcs, a))?;
    let content = &tc.con.typ;
    let xts = if unboxed_case(content) {
        vec![(id("_", content.at), content.clone())]
    } else {
        as_tup_typ("tuple", env, content, e.at)?
    };
    let (mut es, _) = elab_exp_parts(side, env, tid, e, &tc.op.apply(&xts))?;
    let e1 = match es.len() {
        1 if unboxed_case(content) => es.pop().unwrap(),
        _ => exp(TupE(es), e.at, content.clone()),
    };
    Ok(CaseE(tc.op.clone(), e1, side == Lhs))
}

fn elab_path(env: &mut Env, p: &el::Path, t: &Typ) -> A<(Path, Typ)> {
    let (it, t1) = match &p.it {
        EPath::RootP => (RootP, t.clone()),
        EPath::IdxP(p1, e1) => {
            let (q1, t1) = elab_path(env, p1, t)?;
            let f1 = checkpoint(elab_exp(Rhs, env, e1, &nat_t(e1.at)))?;
            let t2 = as_list_typ("path", env, &t1, p1.at)?;
            (IdxP(q1, f1), t2)
        }
        EPath::SliceP(p1, e1, e2) => {
            let (q1, t1) = elab_path(env, p1, t)?;
            let f1 = checkpoint(elab_exp(Rhs, env, e1, &nat_t(e1.at)))?;
            let f2 = checkpoint(elab_exp(Rhs, env, e2, &nat_t(e2.at)))?;
            as_list_typ("path", env, &t1, p1.at)?;
            (SliceP(q1, f1, f2), t1)
        }
        EPath::DotP(p1, a) => {
            let (q1, t1) = elab_path(env, p1, t)?;
            let tfs = whole_struct_typ("path", env, &t1, p1.at)?;
            let tf = attempt(find_field(&tfs, a, p1.at))?.con.typ.clone();
            let q = DotP(q1, elab_atom(a, &expand_id(env, &t1)?));
            if !unboxed_field(&tf) {
                return Ok(type_error(p1.at, "a path through a field with premises")?);
            }
            (q, tf)
        }
    };
    Ok((path(it, p.at, t1.clone()), t1))
}

// Conversions between types.

fn cast_empty(what: &'static str, env: &Env, t: &Typ, at: Region) -> A<Exp> {
    let r = (|| {
        let empty = |it| Ok(exp(it, at, t.clone()));
        match &reduce(env, t)?.it {
            IterT(_, Iter::Opt) => empty(OptE(None)),
            IterT(_, Iter::List) => empty(ListE(vec![])),
            VarT(..) if is_empty_notation(env, t)? => empty(ListE(vec![])),
            _ => fail(at, Msg::NotTyp(what, t.clone())),
        }
    })();
    nest(at, t, r)
}

fn cast_exp(side: Side, what: &'static str, env: &mut Env, e: &Exp, t1: &Typ, t2: &Typ) -> A<Exp> {
    let r = cast_exp_it(side, what, env, e, t1, t2);
    Ok(exp(nest(e.at, t2, r)?, e.at, t2.clone()))
}

/// `e`, which has type `t1`, as a `t2`.
fn cast_exp_it(side: Side, what: &'static str, env: &mut Env, e: &Exp, t1: &Typ, t2: &Typ) -> A<ExpK> {
    if env.equiv_typ(t1, t2)? {
        return Ok(e.it.clone());
    }
    let (u1, u2) = (reduce(env, t1)?, reduce(env, t2)?);
    let mismatch = || fail(e.at, Msg::NotTyps(what, t1.clone(), t2.clone()));
    if env.sub_typ(&u1, &u2)? {
        return Ok(SubE(e.clone(), u1, u2));
    }
    match (&u1.it, &u2.it) {
        (NumT(m), NumT(n)) => Ok(CvtE(e.clone(), *m, *n)),
        (TupT(xts), VarT(..)) if xts.is_empty() && is_empty_notation(env, &u2)? => Ok(e.it.clone()),
        (VarT(..), _) => choice(
            env,
            &[
                // Notation with one part, as its part.
                &|env| {
                    let (tcs, dots) = match variant_typ(env, &u1)? {
                        Some(x) => x,
                        None => return mismatch(),
                    };
                    let ([tc], Dots::NoDots) = (tcs.as_slice(), dots) else { return mismatch() };
                    let content = &tc.con.typ;
                    let parts = unbox_case(content);
                    let [part] = parts.as_slice() else { return mismatch() };
                    choice(
                        env,
                        &[
                            &|env| {
                                let IterT(t21, it) = &u2.it else { return Err(Stop::Fail(vec![])) };
                                let e1 = cast_exp(side, what, env, e, t1, t21)?;
                                Ok(lift_exp(e1, it))
                            },
                            &|env| {
                                let e1 = exp(UncaseE(e.clone(), tc.op.clone()), e.at, content.clone());
                                let e1 = if unboxed_case(content) {
                                    e1
                                } else {
                                    exp(ProjE(e1, 0), e.at, part.clone())
                                };
                                cast_exp_it(side, what, env, &e1, part, &u2)
                            },
                        ],
                    )
                },
                // A variant as a larger one.
                &|env| {
                    if !matches!(u2.it, VarT(..)) {
                        return mismatch();
                    }
                    let (Some((tcs1, dots1)), Some((tcs2, dots2))) =
                        (variant_typ(env, &u1)?, variant_typ(env, &u2)?)
                    else {
                        return mismatch();
                    };
                    for c1 in &tcs1 {
                        let Some(c2) = tcs2.iter().find(|c| c.op.same(&c1.op)) else {
                            return mismatch();
                        };
                        if !env.sub_typ(&c1.con.typ, &c2.con.typ)? {
                            return mismatch();
                        }
                    }
                    if (dots1, dots2) != (Dots::NoDots, Dots::NoDots) {
                        return Ok(type_error(e.at, "used variant type is only partially defined")?);
                    }
                    Ok(SubE(e.clone(), u1.clone(), u2.clone()))
                },
            ],
        ),
        (_, VarT(..)) => {
            // A part as the notation around it.
            let Some((tcs, Dots::NoDots)) = variant_typ(env, &u2)? else { return mismatch() };
            let [tc] = tcs.as_slice() else { return mismatch() };
            let content = &tc.con.typ;
            let parts = unbox_case(content);
            let [part] = parts.as_slice() else { return mismatch() };
            let e1 = cast_exp(side, what, env, e, &u1, part)?;
            let e1 = if unboxed_case(content) { e1 } else { exp(TupE(vec![e1]), e.at, content.clone()) };
            Ok(CaseE(tc.op.clone(), e1, false))
        }
        (IterT(t11, Iter::Opt), IterT(t21, Iter::List)) => choice(
            env,
            &[
                &|env| {
                    let list = iter_t(t11.clone(), Iter::List, e.at);
                    let e1 = exp(LiftE(e.clone()), e.at, list.clone());
                    cast_exp_it(side, what, env, &e1, &list, t2)
                },
                &|env| Ok(ListE(vec![cast_exp(side, what, env, e, t1, t21)?])),
            ],
        ),
        (_, IterT(t21, Iter::List | Iter::List1)) => Ok(ListE(vec![cast_exp(side, what, env, e, t1, t21)?])),
        _ => mismatch(),
    }
}

// Premises.

fn elab_prems(env: &mut Env, prems: &[Nl<el::Prem>]) -> R<Vec<Prem>> {
    let mut out = Vec::new();
    for p in elems(prems) {
        out.extend(elab_prem(env, p)?);
    }
    Ok(out)
}

/// The premise; the declaration of a variable leaves none.
fn elab_prem(env: &mut Env, p: &el::Prem) -> R<Option<Prem>> {
    let it = match &p.it {
        EPr::VarPr(x, t) => {
            let t = elab_typ(env, t)?;
            env.bind_var(x, t)?;
            return Ok(None);
        }
        EPr::RulePr(x, args, e) => {
            let rel = env.find_rel(x)?;
            let (args, s) = elab_args(Rhs, env, args, &rel.params, p.at)?;
            let parts = elab_exp_parts(Rhs, env, x, e, &subst_not(&s, &rel.not));
            let (es, _) = checkpoint(nest(p.at, &rel.typ, parts))?;
            let e1 = exp(TupE(es), e.at, rel.typ.clone());
            RulePr(x.clone(), args, rel.op.clone(), e1)
        }
        EPr::IfPr(e) => IfPr(checkpoint(elab_exp(Rhs, env, e, &bool_t(e.at)))?),
        EPr::ElsePr => ElsePr,
        EPr::IterPr(p1, it) => {
            if matches!(p1.it, EPr::VarPr(..)) {
                return type_error(p1.at, "misplaced variable premise");
            }
            let body = |env: &mut Env| Ok(elab_prem(env, p1)?.expect("a premise"));
            let (p1, ite, _) = checkpoint(elab_iterexp(Rhs, env, body, it, p.at))?;
            IterPr(p1, ite)
        }
    };
    Ok(Some(ph(it, p.at)))
}

// Grammars.

/// A symbol, and the type of what it denotes.
fn infer_sym(env: &mut Env, g: &el::Sym) -> A<(Sym, Typ)> {
    let r = infer_sym_it(env, g);
    nest(g.at, &unit_t(g.at), r)
}

fn infer_sym_it(env: &mut Env, g: &el::Sym) -> A<(Sym, Typ)> {
    let at = g.at;
    let (it, t) = match &g.it {
        G::VarG(x, args) => {
            let gram = env.find_gram(x)?;
            let (args, s) = elab_args(Rhs, env, args, &gram.params, at)?;
            (VarG(x.clone(), args), s.typ(&gram.typ))
        }
        G::NumG(op, n) => {
            let max = if *op == el::NumOp::Char { 0x10ffff } else { 0xff };
            match n.to_usize() {
                Some(n) if n <= max => (NumG(n as u32), nat_t(at)),
                _ => return fail(at, Msg::Str("value out of range")),
            }
        }
        G::TextG(s) => (TextG(s.clone()), ph(TextT, at)),
        G::EpsG => (EpsG, unit_t(at)),
        G::SeqG(gs) => (SeqG(elab_syms(env, gs, &unit_t(at))?), unit_t(at)),
        G::AltG(gs) => {
            return choice(
                env,
                &[
                    &|env| {
                        let (mut syms, mut typs) = (Vec::new(), Vec::new());
                        for g in elems(gs) {
                            let (g, t) = infer_sym(env, g)?;
                            syms.push(g);
                            typs.push(t);
                        }
                        let mut same = !typs.is_empty();
                        for t in &typs {
                            same = same && env.equiv_typ(&typs[0], t)?;
                        }
                        if !same {
                            return fail(at, Msg::Str("inconsistent types"));
                        }
                        Ok((ph(AltG(syms), at), typs[0].clone()))
                    },
                    // Texts of one character stand for the character.
                    &|env| Ok((elab_sym(env, g, &nat_t(at))?, nat_t(at))),
                    &|env| Ok((elab_sym(env, g, &unit_t(at))?, unit_t(at))),
                ],
            );
        }
        G::RangeG(g1, g2) => {
            let side = |g: &el::Sym| -> A<Sym> {
                let mut inner = env.clone();
                let h = elab_sym(&mut inner, g, &nat_t(g.at))?;
                if !Rc::ptr_eq(&inner.vars, &env.vars) {
                    return Ok(type_error(g.at, "invalid symbol in range")?);
                }
                Ok(h)
            };
            (RangeG(side(g1)?, side(g2)?), nat_t(at))
        }
        G::ParenG(g1) => return infer_sym(env, g1),
        G::TupG(_) => return Ok(type_error(at, "malformed grammar")?),
        G::ArithG(e) => return infer_sym(env, &el::sym_of_exp(e)?),
        G::IterG(g1, it) => {
            let body = |env: &mut Env| infer_sym(env, g1);
            let ((g1, t1), ite, it) = elab_iterexp(Rhs, env, body, it, at)?;
            (IterG(g1, ite), iter_t(t1, it, at))
        }
        G::AttrG(e, g1) => {
            return choice(
                env,
                &[
                    &|env| {
                        let t1 = nat_t(g1.at);
                        let g2 = elab_sym(env, g1, &t1)?;
                        let e1 = elab_exp(Lhs, env, e, &t1)?;
                        Ok((ph(AttrG(e1, g2), at), t1))
                    },
                    &|env| {
                        let (g2, t1) = infer_sym(env, g1)?;
                        let e1 = elab_exp(Lhs, env, e, &t1)?;
                        Ok((ph(AttrG(e1, g2), at), t1))
                    },
                ],
            );
        }
        G::FuseG(..) => return Ok(type_error(at, "misplaced token concatenation")?),
        G::UnparenG(_) => return Ok(type_error(at, "misplaced token unparenthesize")?),
    };
    Ok((ph(it, at), t))
}

fn elab_syms(env: &mut Env, gs: &[Nl<el::Sym>], t: &Typ) -> A<Vec<Sym>> {
    elems(gs).map(|g| elab_sym(env, g, t)).collect()
}

/// A symbol that denotes a `t`.
fn elab_sym(env: &mut Env, g: &el::Sym, t: &Typ) -> A<Sym> {
    let r = (|| match &g.it {
        G::TextG(s) if is_nat(env, t)? => {
            let mut chars = std::str::from_utf8(s).unwrap_or("").chars();
            if let (Some(c), None) = (chars.next(), chars.next()) {
                return Ok(ph(NumG(c as u32), g.at));
            }
            let (g1, t1) = infer_sym(env, g)?;
            cast_sym(env, g1, &t1, t)
        }
        G::AltG(gs) => Ok(ph(AltG(elab_syms(env, gs, t)?), g.at)),
        G::ParenG(g1) => elab_sym(env, g1, t),
        _ => {
            let (g1, t1) = infer_sym(env, g)?;
            cast_sym(env, g1, &t1, t)
        }
    })();
    nest(g.at, t, r)
}

fn cast_sym(env: &mut Env, g: Sym, t1: &Typ, t2: &Typ) -> A<Sym> {
    let at = g.at;
    let r = (|| {
        if env.equiv_typ(t1, t2)? {
            return Ok(g);
        }
        if env.equiv_typ(t2, &unit_t(t2.at))? {
            return Ok(ph(SeqG(vec![g]), at));
        }
        fail(at, Msg::NotTyps("symbol", t1.clone(), t2.clone()))
    })();
    nest(at, t2, r)
}

/// The productions of a fragment of a grammar, and its equations.
type Prods = (Vec<Prod>, Vec<Abbrev>);

fn elab_prod(env: &mut Env, outer: &Dims, fragment: &Id, p: &el::Prod, t: &Typ, out: &mut Prods) -> R<()> {
    let mut inner = env.clone();
    inner.pm = false;
    match &p.it {
        EProd::SynthP(g, e, prems) => {
            let (g1, _) = checkpoint(infer_sym(&mut inner, g))?;
            let unit = unit_t(e.at);
            let e1 = if inner.equiv_typ(t, &unit)? {
                // Nothing is made of an attribute that says nothing; it stays beside `()`.
                let (e1, _) = checkpoint(infer_exp(&mut inner, e))?;
                let blank = id("_", e.at);
                let pair = vec![(blank.clone(), e1.note.clone()), (blank, unit.clone())];
                let none = exp(TupE(vec![]), e.at, unit.clone());
                let both = exp(TupE(vec![e1, none]), e.at, ph(TupT(pair), e.at));
                exp(ProjE(both, 1), e.at, unit)
            } else {
                checkpoint(elab_exp(Rhs, &mut inner, e, t))?
            };
            let prems = elab_prems(&mut inner, prems)?;
            let (es, gs) = ([e1], [g1]);
            let parts = Parts { exps: &es, syms: &gs, prems: &prems, ..Parts::default() };
            let dims = dim::check(outer, parts)?;
            let (es, gs) = ([dim::annot_exp(&dims, &es[0])?], [dim::annot_sym(&dims, &gs[0])?]);
            let prems = dim::annot_prems(&dims, &prems)?;
            let det = all(&es, det::det_exp).plus(all(&gs, det::det_sym)).plus(all(&prems, det::det_prem));
            let parts = Parts { exps: &es, syms: &gs, prems: &prems, ..Parts::default() };
            let quants = infer_quants(env, &inner, &dims, &det, parts, p.at)?;
            let ([exp], [sym]) = (es, gs);
            let prod = Prod { fragment: fragment.clone(), quants, sym, exp, prems, at: p.at };
            let free = free_prod(&prod).minus(&inner.bound());
            if !free.is_empty() {
                let names = quoted(&free.var);
                return type_error(p.at, format!("indeterminate variable(s) {names} in a rule"));
            }
            out.0.push(prod);
        }
        EProd::RangeP(g1, e1, g2, e2) => {
            let t = nat_t(p.at);
            let h1 = checkpoint(elab_sym(env, g1, &t))?;
            let f1 = checkpoint(elab_exp(Rhs, env, e1, &t))?;
            let h2 = checkpoint(elab_sym(env, g2, &t))?;
            let f2 = checkpoint(elab_exp(Rhs, env, e2, &t))?;
            let (gs, es) = ([h1, h2], [f1, f2]);
            let parts = Parts { exps: &es, syms: &gs, ..Parts::default() };
            let dims = dim::check(outer, parts)?;
            let det = all(&es, det::det_exp).plus(all(&gs, det::det_sym));
            infer_no_quants(env, &dims, &det, parts, p.at)?;
            let (NumG(c1), NumG(c2)) = (&gs[0].it, &gs[1].it) else {
                return type_error(p.at, "the ends of a range are not numbers");
            };
            let (Some(n1), Some(n2)) = (nat_of(&es[0]), nat_of(&es[1])) else {
                return type_error(p.at, "the ends of a range are not numbers");
            };
            if c2 < c1 || (c2 - c1) as usize != n2.wrapping_sub(n1) {
                return type_error(p.at, "a range of another size than the one of its numbers");
            }
            for i in 0..=c2 - c1 {
                let end = if i == 0 { 0 } else { 1 };
                let n = NumE(Num::Nat(Z::from(n1 as i64 + i as i64)));
                out.0.push(Prod {
                    fragment: fragment.clone(),
                    quants: vec![],
                    sym: ph(NumG(c1 + i), gs[end].at),
                    exp: exp(n, es[end].at, es[end].note.clone()),
                    prems: vec![],
                    at: p.at,
                });
            }
            return Ok(());
        }
        EProd::EquivP(g1, g2, prems) => {
            let (h1, _) = checkpoint(infer_sym(&mut inner, g1))?;
            let (h2, _) = checkpoint(infer_sym(&mut inner, g2))?;
            let prems = elab_prems(&mut inner, prems)?;
            let gs = [h1, h2];
            let dims = dim::check(outer, Parts { syms: &gs, prems: &prems, ..Parts::default() })?;
            let gs = [dim::annot_sym(&dims, &gs[0])?, dim::annot_sym(&dims, &gs[1])?];
            let prems = dim::annot_prems(&dims, &prems)?;
            let det = all(&gs, det::det_sym).plus(all(&prems, det::det_prem));
            let parts = Parts { syms: &gs, prems: &prems, ..Parts::default() };
            let quants = infer_quants(env, &inner, &dims, &det, parts, p.at)?;
            let [left, right] = gs;
            let fragment = fragment.clone();
            out.1.push(Abbrev { fragment, quants, left, right, prems, at: p.at });
        }
    }
    if inner.pm {
        elab_prod(env, outer, fragment, &lower::prod(p), t, out)?;
    }
    Ok(())
}

fn nat_of(e: &Exp) -> Option<usize> {
    match &e.it {
        NumE(Num::Nat(n)) => n.to_usize(),
        _ => None,
    }
}

// Arguments and parameters.

fn elab_args(side: Side, env: &mut Env, args: &[el::Arg], ps: &[Param], at: Region) -> R<(Vec<Arg>, Subst)> {
    let mut s = Subst::default();
    let mut out = Vec::new();
    let mut args = args.iter();
    for p in ps {
        if matches!(p.it, TypP(_)) && p.at == NO_REGION {
            // An implicit parameter: the grammar after it tells which type it is.
            continue;
        }
        let Some(a) = args.next() else { return type_error(at, "too few arguments") };
        elab_arg(side, env, a, p, &mut s, &mut out)?;
    }
    match args.next() {
        Some(a) => type_error(a.at, "too many arguments"),
        None => Ok((out, s)),
    }
}

fn elab_arg(side: Side, env: &mut Env, a: &el::Arg, p: &Param, s: &mut Subst, out: &mut Vec<Arg>) -> R<()> {
    // An argument is read as an expression as long as nobody knows its parameter.
    let read = match (&*a.it.borrow(), &p.it) {
        (EA::ExpA(e), TypP(_)) => Some(EA::TypA(el::typ_of_exp(e)?)),
        (EA::ExpA(e), GramP(..)) => Some(EA::GramA(el::sym_of_exp(e)?)),
        (EA::ExpA(e), DefP(..)) => match &e.it {
            E::CallE(x, args) if args.is_empty() => Some(EA::DefA(x.clone())),
            _ => None,
        },
        _ => None,
    };
    if let Some(it) = read {
        *a.it.borrow_mut() = it;
    }
    let it = a.it.borrow().clone();
    let mismatch = || type_error(a.at, "an argument of another type than its parameter");
    let arg = match (&it, &s.param(p).it) {
        (EA::ExpA(e), ExpP(x, t)) => {
            let e1 = checkpoint(elab_exp(side, env, e, t))?;
            s.add_var(x, e1.clone());
            ExpA(e1)
        }
        (EA::TypA(t), TypP(x)) if side == Lhs => {
            let y = match &t.it {
                T::VarT(y, args) if args.is_empty() => strip_var_suffix(y),
                _ => return type_error(t.at, "misplaced syntax type"),
            };
            let t1 = ph(VarT(y.clone(), vec![]), y.at);
            env.bind_typ(&y, vec![], Kind::Opaque)?;
            if matches!(el::typ_of_varid(&y).it, T::VarT(..)) {
                env.bind_gvar(&strip_var_sub(&y), t1.clone())?;
            }
            s.add_typ(x, t1.clone());
            TypA(t1)
        }
        (EA::TypA(t), TypP(x)) => {
            let t1 = elab_typ(env, t)?;
            s.add_typ(x, t1.clone());
            TypA(t1)
        }
        (EA::GramA(g), GramP(..)) if side == Lhs => {
            return type_error(g.at, "misplaced grammar symbol");
        }
        (EA::GramA(g), GramP(y, ps, t)) if ps.is_empty() => {
            let (g1, t1) = checkpoint(infer_sym(env, g))?;
            let mut s1 = s.clone();
            subst_implicit(env, &mut s1, t, &t1);
            if !env.equiv_typ(&t1, &s1.typ(t))? {
                return mismatch();
            }
            out.extend(s1.typ.values().map(|t| ph(TypA(t.clone()), t.at)));
            s1.add_gram(y, g1.clone());
            *s = s1;
            GramA(g1)
        }
        (EA::GramA(g), GramP(..)) => {
            return type_error(g.at, "a grammar with parameters as an argument");
        }
        (EA::DefA(x), DefP(y, ps, t)) if side == Lhs => {
            env.bind_def(x, ps.clone(), t.clone())?;
            s.add_def(y, x.clone());
            DefA(x.clone())
        }
        (EA::DefA(x), DefP(y, ps, t)) => {
            let def = env.find_def(x)?;
            if !env.equiv_functyp((&def.params, &def.typ), (ps, t))? {
                return mismatch();
            }
            s.add_def(x, y.clone());
            DefA(x.clone())
        }
        _ => return mismatch(),
    };
    out.push(ph(arg, a.at));
    Ok(())
}

/// Finds the types that names in `t` stand for, for `u` to be an instance of `t`.
fn subst_implicit(env: &Env, s: &mut Subst, t: &Typ, u: &Typ) {
    match (&t.it, &u.it) {
        (VarT(x, args), _)
            if args.is_empty() && !env.typs.contains_key(&x.it) && !s.typ.contains_key(&x.it) =>
        {
            s.add_typ(x, u.clone());
        }
        (TupT(xts), TupT(yus)) => {
            for ((x, t), (y, u)) in xts.iter().zip(yus) {
                subst_implicit(env, s, t, u);
                s.add_var(y, var_e(x, t));
            }
        }
        (IterT(t1, _), IterT(u1, _)) => subst_implicit(env, s, t1, u1),
        _ => {}
    }
}

fn elab_params(env: &mut Env, ps: &[el::Param]) -> R<Vec<Param>> {
    let mut out = Vec::new();
    for p in ps {
        let it = match &p.it {
            EP::ExpP(x, t) => {
                let t1 = elab_typ(env, t)?;
                let base = strip_var_suffix(x);
                let shadows = "a local variable with another type than the one it shadows";
                if let Some((_, t2)) = env.gvars.get(&base.it)
                    && !env.sub_typ(&t1, t2)?
                {
                    return type_error(x.at, shadows);
                }
                match env.vars.get(&base.it) {
                    Some((_, t2)) if env.equiv_typ(&t1, t2)? => {}
                    Some(_) => return type_error(x.at, shadows),
                    None => env.bind_var(x, t1.clone())?,
                }
                ExpP(x.clone(), t1)
            }
            EP::TypP(x) => {
                env.bind_typ_param(x)?;
                TypP(x.clone())
            }
            EP::GramP(x, ps, t) => {
                let mut inner = env.clone();
                let ps = elab_params(&mut inner, ps)?;
                // Types that are not defined are implicit parameters.
                let mut names = BTreeSet::new();
                el::visit_typ(t, &mut |part| {
                    if let el::Part::Typ(y) = part {
                        names.insert(strip_var_suffix(y).it);
                    }
                });
                let mut implicit = Vec::new();
                for name in names {
                    if inner.typs.contains_key(&name) {
                        continue;
                    }
                    let y = Id { it: name, at: t.at };
                    env.bind_typ_param(&y)?;
                    inner.typs = env.typs.clone();
                    implicit.push(ph(TypP(y), NO_REGION));
                }
                out.extend(implicit.into_iter().rev());
                let t = elab_typ(&mut inner, t)?;
                env.bind_gram(x, vec![], t.clone())?;
                GramP(x.clone(), ps, t)
            }
            EP::DefP(x, ps, t) => {
                let mut inner = env.clone();
                let ps = elab_params(&mut inner, ps)?;
                let t = elab_typ(&mut inner, t)?;
                env.bind_def(x, ps.clone(), t.clone())?;
                DefP(x.clone(), ps, t)
            }
        };
        out.push(ph(it, p.at));
    }
    Ok(out)
}

// Definitions. First the types are declared, then types, relations and the heads of functions
// and grammars are elaborated, then rules, clauses and productions, and last each definition
// gets its parts.

/// Finds atoms that stand for a type of their own, as in `MUT?`, and types that are written as
/// notation but are plain types.
fn infer_typ_notation(env: &mut Env, con: &mut bool, t: &el::Typ) -> R<el::Typ> {
    let it = match &t.it {
        T::AtomT(_) => {
            *con = true;
            t.it.clone()
        }
        T::SeqT(ts) => {
            *con = true;
            T::SeqT(ts.iter().map(|t| infer_typ_notation(env, con, t)).collect::<R<_>>()?)
        }
        T::InfixT(t1, a, t2) => {
            *con = true;
            // The second part first, as the official tool does.
            let t2 = infer_typ_notation(env, con, t2)?;
            T::InfixT(infer_typ_notation(env, con, t1)?, a.clone(), t2)
        }
        T::BrackT(l, t1, r) => {
            *con = true;
            T::BrackT(l.clone(), infer_typ_notation(env, con, t1)?, r.clone())
        }
        T::StrT(d1, ts, tfs, d2) => T::StrT(*d1, ts.clone(), infer_typ_fields(env, con, tfs)?, *d2),
        T::CaseT(d1, ts, tcs, d2) => T::CaseT(*d1, ts.clone(), infer_typ_fields(env, con, tcs)?, *d2),
        T::ConT(c) => {
            let t1 = infer_typ_notation(env, con, &c.typ)?;
            if *con || !c.prems.is_empty() || !c.hints.is_empty() {
                T::ConT(el::TypCon { typ: t1, ..c.clone() })
            } else {
                t1.it.clone()
            }
        }
        T::IterT(t1, it) => {
            if let T::AtomT(a) = &t1.it {
                let x = id(a.it.name(), a.at);
                if !env.atoms.contains_key(&x.it) {
                    env.bind_typ(&x, vec![], Kind::Transp)?;
                    Rc::make_mut(&mut env.atoms).insert(x.it.clone(), a.clone());
                }
                T::IterT(ph(T::VarT(x, vec![]), a.at), it.clone())
            } else {
                T::IterT(infer_typ_notation(env, con, t1)?, it.clone())
            }
        }
        _ => t.it.clone(),
    };
    Ok(ph(it, t.at))
}

fn infer_typ_fields(env: &mut Env, con: &mut bool, tfs: &NlList<el::TypField>) -> R<NlList<el::TypField>> {
    let mut out = Vec::new();
    for tf in tfs {
        out.push(match tf {
            Nl::Nl => Nl::Nl,
            Nl::Elem(tf) => {
                let typ = infer_typ_notation(env, con, &tf.con.typ)?;
                let con = el::TypCon { typ, ..tf.con.clone() };
                Nl::Elem(el::TypField { atom: tf.atom.clone(), con })
            }
        });
    }
    Ok(out)
}

/// Declares the type or the variables of a definition.
fn infer_typdef(env: &mut Env, d: &el::Def) -> R<el::Def> {
    match &d.it {
        ED::FamD(x, ps, _) => {
            let params = elab_params(&mut env.clone(), ps)?;
            env.bind_typ(x, params, Kind::Family)?;
            // Only types without parameters double as variables.
            if ps.is_empty() {
                env.bind_gvar(&strip_var_sub(x), ph(VarT(x.clone(), vec![]), x.at))?;
            }
            Ok(d.clone())
        }
        ED::TypD(x, y, args, t, hints) => {
            let t = infer_typ_notation(env, &mut false, t)?;
            let extension = matches!(t.it, T::CaseT(Dots::Dots, ..) | T::StrT(Dots::Dots, ..));
            match env.typs.get(&x.it) {
                Some(entry) if entry.kind == Kind::Family || extension => {}
                Some(_) => return duplicate(x, "syntax type"),
                None => {
                    let ps = args.iter().map(el::param_of_arg).collect::<R<Vec<_>>>()?;
                    let params = elab_params(&mut env.clone(), &ps)?;
                    let kind = match t.it {
                        T::StrT(..) | T::CaseT(..) => Kind::Opaque,
                        _ => Kind::Transp,
                    };
                    env.bind_typ(x, params, kind)?;
                    if ps.is_empty() {
                        env.bind_gvar(&strip_var_sub(x), ph(VarT(x.clone(), vec![]), x.at))?;
                    }
                }
            }
            Ok(ph(ED::TypD(x.clone(), y.clone(), args.clone(), t, hints.clone()), d.at))
        }
        ED::VarD(x, t, _) => {
            let t = elab_typ(env, t)?;
            env.bind_gvar(x, t)?;
            Ok(d.clone())
        }
        _ => Ok(d.clone()),
    }
}

/// The definition of the type of an atom that is a type of its own.
fn implicit_typdef(name: &Name, a: &Atom) -> el::Def {
    let at = a.at;
    let hint = el::Hint { id: id("show", at), exp: ph(E::AtomE(a.clone()), at) };
    let typ = ph(T::AtomT(a.fresh()), at);
    let con = el::TypCon { typ, prems: vec![], hints: vec![] };
    let x = Id { it: name.clone(), at };
    ph(ED::TypD(x, id("", at), vec![], ph(T::ConT(con), at), vec![hint]), at)
}

fn elab_hintdef(sort: HintSort, x: &Id, hints: &[el::Hint], at: Region, out: &mut Vec<Def>) {
    if !hints.is_empty() {
        out.push(ph(HintD(sort, x.clone(), elab_hints(x, "", hints)), at));
    }
}

fn no_second_reading(env: &Env, at: Region) -> R<()> {
    if env.pm { type_error(at, "misplaced +- or -+") } else { Ok(()) }
}

fn elab_def_pass1(env: &mut Env, d: &el::Def, out: &mut Vec<Def>) -> R<()> {
    let mut inner = env.clone();
    inner.pm = false;
    let none = Sets::default();
    match &d.it {
        ED::FamD(x, ps, hints) => {
            let ps = elab_params(&mut inner, ps)?;
            no_second_reading(&inner, d.at)?;
            let dims = dim::check(&Dims::new(), Parts { params: &ps, ..Parts::default() })?;
            let ps = dim::annot_params(&dims, &ps)?;
            infer_no_quants(env, &dims, &none, Parts { params: &ps, ..Parts::default() }, d.at)?;
            let entry = TypEntry { at: x.at, params: ps.clone(), kind: Kind::Family, insts: vec![] };
            rebind(&mut env.typs, x, Rc::new(entry));
            out.push(ph(TypD(x.clone(), ps, vec![]), d.at));
            elab_hintdef(HintSort::Typ, x, hints, d.at, out);
        }
        ED::TypD(x, y, args, t, hints) => {
            let entry = env.find_typ(x)?;
            let (args, _) = elab_args(Lhs, &mut inner, args, &entry.params, d.at)?;
            let dims = dim::check(&Dims::new(), Parts { args: &args, ..Parts::default() })?;
            let (dots1, dt, dots2) = elab_typ_definition(&mut inner, &dims, x, t)?;
            let args = dim::annot_args(&dims, &args)?;
            let det = all(&args, det::det_arg);
            let parts = Parts { args: &args, ..Parts::default() };
            let quants = infer_quants(env, &inner, &dims, &det, parts, d.at)?;
            let inst = Inst { quants, args, typ: dt.clone(), at: d.at };
            let mut entry = TypEntry::clone(&entry);
            entry.at = x.at;
            let mut last = false;
            if entry.kind == Kind::Family {
                if (dots1, dots2) != (Dots::NoDots, Dots::NoDots) {
                    return type_error(x.at, "syntax type family cases are not extensible");
                }
                entry.insts.push(inst.clone());
            } else {
                let mut fragments = match &entry.kind {
                    Kind::Defined(_, Dots::NoDots) => {
                        return type_error(x.at, "extension of non-extensible syntax type");
                    }
                    Kind::Defined(fragments, _) => fragments.clone(),
                    _ if dots1 == Dots::Dots => {
                        return type_error(x.at, "extension of not yet defined syntax type");
                    }
                    _ => vec![],
                };
                if fragments.contains(&y.it) {
                    return type_error(d.at, format!("duplicate fragment `{}/{}`", x.it, y.it));
                }
                fragments.push(y.it.clone());
                entry.kind = Kind::Defined(fragments, dots2);
                let args = entry.params.iter().map(arg_of_param).collect();
                entry.insts = vec![Inst { quants: vec![], args, typ: dt.clone(), at: dt.at }];
                last = dots2 == Dots::NoDots;
            }
            if last {
                out.push(ph(TypD(x.clone(), entry.params.clone(), vec![inst]), d.at));
            }
            rebind(&mut env.typs, x, Rc::new(entry));
            elab_hintdef(HintSort::Typ, x, hints, d.at, out);
            if inner.pm {
                elab_def_pass1(env, &lower::def(d), out)?;
            }
        }
        ED::GramD(x, _, ps, t, _, _) => {
            if !env.grams.contains_key(&x.it) {
                let ps = elab_params(&mut inner, ps)?;
                let t = elab_typ(&mut inner, t)?;
                env.bind_gram(x, ps, t)?;
            }
        }
        ED::RelD(x, ps, t, hints) => {
            let ps = elab_params(&mut inner, ps)?;
            let mut parts = Vec::new();
            let op = Rc::new(elab_notation(&mut inner, x, t, &mut parts)?);
            no_second_reading(&inner, d.at)?;
            let ts: Vec<Typ> = parts.into_iter().map(|(_, t)| t).collect();
            let dims = dim::check(&Dims::new(), Parts { typs: &ts, ..Parts::default() })?;
            let ts = dim::annot_typs(&dims, &ts)?;
            let parts = Parts { typs: &ts, ..Parts::default() };
            infer_no_quants(&inner, &dims, &none, parts, d.at)?;
            let blanks: Vec<_> = ts.iter().map(|t| (id("_", d.at), t.clone())).collect();
            let typ = tup_typ(&ts, t.at);
            let entry = RelEntry {
                at: x.at,
                params: ps.clone(),
                typ: typ.clone(),
                rules: vec![],
                op: op.clone(),
                not: Rc::new(op.apply(&blanks)),
            };
            bind(&mut env.rels, "relation", x, Rc::new(entry))?;
            out.push(ph(RelD(x.clone(), ps, op, typ, vec![]), d.at));
            elab_hintdef(HintSort::Rel, x, hints, d.at, out);
        }
        ED::VarD(x, t, _) => {
            let t = elab_typ(&mut inner, t)?;
            no_second_reading(&inner, d.at)?;
            let ts = [t];
            let dims = dim::check(&Dims::new(), Parts { typs: &ts, ..Parts::default() })?;
            let ts = dim::annot_typs(&dims, &ts)?;
            let parts = Parts { typs: &ts, ..Parts::default() };
            infer_no_quants(&inner, &dims, &none, parts, d.at)?;
            let [t] = <[Typ; 1]>::try_from(ts).unwrap();
            rebind(&mut env.gvars, x, (x.at, t));
        }
        ED::DecD(x, ps, t, hints) => {
            let ps = elab_params(&mut inner, ps)?;
            let t = elab_typ(&mut inner, t)?;
            no_second_reading(&inner, d.at)?;
            let ts = [t.clone()];
            let parts = Parts { params: &ps, typs: &ts, ..Parts::default() };
            let dims = dim::check(&Dims::new(), parts)?;
            let ts = dim::annot_typs(&dims, &ts)?;
            let parts = Parts { params: &ps, typs: &ts, ..Parts::default() };
            infer_no_quants(env, &dims, &none, parts, d.at)?;
            env.bind_def(x, ps.clone(), ts[0].clone())?;
            out.push(ph(DecD(x.clone(), ps, t, vec![]), d.at));
            elab_hintdef(HintSort::Dec, x, hints, d.at, out);
        }
        ED::HintD(hd) => match &hd.it {
            EH::AtomH(x, a, _) => {
                elab_atom(a, x);
            }
            EH::TypH(x, _, hints) => elab_hintdef(HintSort::Typ, x, hints, hd.at, out),
            EH::RelH(x, hints) => elab_hintdef(HintSort::Rel, x, hints, hd.at, out),
            EH::DecH(x, hints) => elab_hintdef(HintSort::Dec, x, hints, hd.at, out),
            EH::GramH(x, _, hints) => elab_hintdef(HintSort::Gram, x, hints, hd.at, out),
            EH::RuleH(x, y, hints) => {
                elab_hintdef(HintSort::Rule(y.clone()), x, hints, hd.at, out);
            }
            EH::VarH(..) => {}
        },
        ED::RuleD(..) | ED::DefD(..) | ED::SepD => {}
    }
    Ok(())
}

fn elab_def_pass2(env: &mut Env, d: &el::Def, out: &mut Vec<Def>) -> R<()> {
    let mut inner = env.clone();
    inner.pm = false;
    match &d.it {
        ED::GramD(x, y, ps, t, gram, hints) => {
            let ps = elab_params(&mut inner, ps)?;
            let ts = [elab_typ(&mut inner, t)?];
            let parts = Parts { params: &ps, typs: &ts, ..Parts::default() };
            let dims = dim::check(&Dims::new(), parts)?;
            let outer = dim::restrict(&dims, &bound_params(&ps));
            let mut prods = Prods::default();
            for p in elems(&gram.prods) {
                elab_prod(&mut inner, &outer, y, p, &ts[0], &mut prods)?;
            }
            no_second_reading(&inner, d.at)?;
            let ts = dim::annot_typs(&dims, &ts)?;
            let parts = Parts { params: &ps, typs: &ts, ..Parts::default() };
            infer_no_quants(&inner, &outer, &Sets::default(), parts, d.at)?;
            let mut entry = GramEntry::clone(&*env.find_gram(x)?);
            match entry.dots {
                None if gram.dots1 == Dots::Dots => {
                    return type_error(x.at, "extension of not yet defined grammar");
                }
                None => {}
                Some(Dots::NoDots) => {
                    return type_error(x.at, "extension of non-extensible grammar");
                }
                Some(Dots::Dots) => {
                    if entry.fragments.contains(&y.it) {
                        let msg = format!("duplicate grammar fragment `{}/{}`", x.it, y.it);
                        return type_error(d.at, msg);
                    }
                    let same = ps.len() == entry.params.len()
                        && ps.iter().zip(&entry.params).all(|(p, q)| eq_param(p, q))
                        && inner.equiv_typ(&ts[0], &entry.typ)?;
                    if !same {
                        let msg = "parameters or type differ from the previous fragment";
                        return type_error(d.at, msg);
                    }
                }
            }
            entry.at = x.at;
            entry.params = ps.clone();
            entry.typ = ts[0].clone();
            entry.prods.extend(prods.0);
            entry.abbrevs.extend(prods.1);
            entry.fragments.push(y.it.clone());
            entry.dots = Some(gram.dots2);
            rebind(&mut env.grams, x, Rc::new(entry));
            if gram.dots2 == Dots::NoDots {
                let it = GramD(x.clone(), ps, ts[0].clone(), vec![], vec![]);
                out.push(ph(it, d.at));
            }
            elab_hintdef(HintSort::Gram, x, hints, d.at, out);
        }
        ED::RuleD(x, ps, y, e, prems, hints) => {
            let rel = env.find_rel(x)?;
            if rel.rules.iter().any(|r| r.id.it == y.it) {
                return type_error(d.at, format!("duplicate rule name `{}/{}`", x.it, y.it));
            }
            let ps = elab_params(&mut inner, ps)?;
            let same =
                ps.len() == rel.params.len() && ps.iter().zip(&rel.params).all(|(p, q)| eq_param(p, q));
            if !same {
                return type_error(d.at, "parameter list on rule differs from relation");
            }
            let parts = elab_exp_parts(Rhs, &mut inner, x, e, &rel.not);
            let (es, _) = checkpoint(nest(e.at, &rel.typ, parts))?;
            let prems = elab_prems(&mut inner, prems)?;
            let parts = Parts { exps: &es, prems: &prems, ..Parts::default() };
            let dims = dim::check(&Dims::new(), parts)?;
            let es = dim::annot_exps(&dims, &es)?;
            let prems = dim::annot_prems(&dims, &prems)?;
            let det = all(&es, det::det_exp).plus(all(&prems, det::det_prem));
            let parts = Parts { exps: &es, prems: &prems, ..Parts::default() };
            let quants = infer_quants(env, &inner, &dims, &det, parts, d.at)?;
            let e1 = exp(TupE(es), e.at, rel.typ.clone());
            let op = rel.op.clone();
            let rule = Rule { id: y.clone(), quants, op, exp: e1, prems, at: d.at };
            let mut rel = RelEntry::clone(&rel);
            rel.rules.push(rule);
            rebind(&mut env.rels, x, Rc::new(rel));
            if inner.pm {
                elab_def_pass2(env, &lower::def(d), out)?;
            }
            elab_hintdef(HintSort::Rule(y.clone()), x, hints, d.at, out);
        }
        ED::DefD(x, args, e, prems) => {
            let def = env.find_def(x)?;
            let (args, s) = elab_args(Lhs, &mut inner, args, &def.params, d.at)?;
            // The premises first: they can tell the type of a variable of the result.
            let prems = elab_prems(&mut inner, prems)?;
            let es = [checkpoint(elab_exp(Rhs, &mut inner, e, &s.typ(&def.typ)))?];
            let parts = Parts { args: &args, exps: &es, prems: &prems, ..Parts::default() };
            let dims = dim::check(&Dims::new(), parts)?;
            let args = dim::annot_args(&dims, &args)?;
            let es = [dim::annot_exp(&dims, &es[0])?];
            let prems = dim::annot_prems(&dims, &prems)?;
            let det = all(&args, det::det_arg).plus(det::det_exp(&es[0])).plus(all(&prems, det::det_prem));
            let parts = Parts { args: &args, exps: &es, prems: &prems, ..Parts::default() };
            let quants = infer_quants(env, &inner, &dims, &det, parts, d.at)?;
            let [e] = es;
            let mut def = DefEntry::clone(&def);
            def.clauses.push(Clause { quants, args, exp: e, prems, at: d.at });
            rebind(&mut env.defs, x, Rc::new(def));
            if inner.pm {
                elab_def_pass2(env, &lower::def(d), out)?;
            }
        }
        _ => {}
    }
    Ok(())
}

/// Every type and every grammar has its last part.
fn check_dots(env: &Env) -> R<()> {
    let missing =
        |x: &Name, at: Region, what: &str| type_error(at, format!("missing final extension to {what} `{x}`"));
    for (x, entry) in env.typs.iter() {
        match &entry.kind {
            Kind::Defined(_, Dots::NoDots) => {}
            Kind::Family if !entry.insts.is_empty() => {}
            _ => return missing(x, entry.at, "syntax type"),
        }
    }
    for (x, entry) in env.grams.iter() {
        if entry.dots != Some(Dots::NoDots) {
            return missing(x, entry.at, "grammar");
        }
    }
    Ok(())
}

fn populate_def(env: &Env, d: &Def) -> R<Def> {
    let it = match &d.it {
        TypD(x, ps, _) => {
            let entry = env.find_typ(x)?;
            if entry.kind != Kind::Family {
                return Ok(d.clone());
            }
            TypD(x.clone(), ps.clone(), entry.insts.clone())
        }
        RelD(x, ps, op, t, _) => {
            let rules = env.find_rel(x)?.rules.clone();
            RelD(x.clone(), ps.clone(), op.clone(), t.clone(), rules)
        }
        DecD(x, ps, t, _) => {
            let clauses = env.find_def(x)?.clauses.clone();
            DecD(x.clone(), ps.clone(), t.clone(), clauses)
        }
        GramD(x, ps, t, ..) => {
            let entry = env.find_gram(x)?;
            let (prods, abbrevs) = (entry.prods.clone(), entry.abbrevs.clone());
            GramD(x.clone(), ps.clone(), t.clone(), prods, abbrevs)
        }
        HintD(sort, x, _) => {
            match sort {
                HintSort::Typ => drop(env.find_typ(x)?),
                HintSort::Rel | HintSort::Rule(_) => drop(env.find_rel(x)?),
                HintSort::Dec => drop(env.find_def(x)?),
                HintSort::Gram => drop(env.find_gram(x)?),
            }
            return Ok(d.clone());
        }
        RecD(_) => unreachable!("a recursive group before the groups are made"),
    };
    Ok(ph(it, d.at))
}

/// The definitions of a script in the internal language, each after what it uses, and what is
/// known about each name.
pub fn script(ds: &[el::Def]) -> R<(Vec<Def>, Env)> {
    let mut env = Env::new();
    let ds = ds.iter().map(|d| infer_typdef(&mut env, d)).collect::<R<Vec<_>>>()?;
    let mut all: Vec<el::Def> = env.atoms.iter().map(|(x, a)| implicit_typdef(x, a)).collect();
    all.reverse();
    all.extend(ds);
    let mut out = Vec::new();
    for d in &all {
        elab_def_pass1(&mut env, d, &mut out)?;
    }
    for d in &all {
        elab_def_pass2(&mut env, d, &mut out)?;
    }
    check_dots(&env)?;
    let out = out.iter().map(|d| populate_def(&env, d)).collect::<R<Vec<_>>>()?;
    Ok((recursify(out)?, env))
}
