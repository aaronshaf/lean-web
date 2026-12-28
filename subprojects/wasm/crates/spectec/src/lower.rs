//! The second reading of a definition with `+-` or `-+`: it takes the lower signs, where the
//! first reading takes the upper ones.

use crate::el::*;
use ArgK::*;
use DefK::*;
use ExpK::*;
use ParamK::*;
use PathK::*;
use PremK::*;
use ProdK::*;
use SymK::*;
use TypK::*;

fn list<T>(xs: &[T], f: impl Fn(&T) -> T) -> Vec<T> {
    xs.iter().map(f).collect()
}

fn iter(it: &Iter) -> Iter {
    match it {
        Iter::ListN(e, x) => Iter::ListN(exp(e), x.clone()),
        _ => it.clone(),
    }
}

fn typ(t: &Typ) -> Typ {
    let fields =
        |tfs: &NlList<TypField>| map_nl(tfs, |tf| TypField { atom: tf.atom.fresh(), con: con(&tf.con) });
    let it = match &t.it {
        VarT(x, args) => VarT(x.clone(), list(args, arg)),
        BoolT | NumT(_) | TextT => t.it.clone(),
        ParenT(t1) => ParenT(typ(t1)),
        TupT(ts) => TupT(list(ts, typ)),
        IterT(t1, it) => IterT(typ(t1), iter(it)),
        StrT(d1, ts, tfs, d2) => StrT(*d1, map_nl(ts, typ), fields(tfs), *d2),
        CaseT(d1, ts, tcs, d2) => CaseT(*d1, map_nl(ts, typ), fields(tcs), *d2),
        ConT(c) => ConT(con(c)),
        RangeT(tes) => RangeT(map_nl(tes, |(e1, e2)| (exp(e1), e2.as_ref().map(exp)))),
        AtomT(a) => AtomT(a.fresh()),
        SeqT(ts) => SeqT(list(ts, typ)),
        InfixT(t1, a, t2) => InfixT(typ(t1), a.fresh(), typ(t2)),
        BrackT(l, t1, r) => BrackT(l.fresh(), typ(t1), r.fresh()),
    };
    ph(it, t.at)
}

fn con(c: &TypCon) -> TypCon {
    TypCon { typ: typ(&c.typ), prems: map_nl(&c.prems, prem), hints: list(&c.hints, hint) }
}

fn exp(e: &Exp) -> Exp {
    let it = match &e.it {
        VarE(x, args) => VarE(x.clone(), list(args, arg)),
        AtomE(a) => AtomE(a.fresh()),
        BoolE(_) | NumE(..) | TextE(_) | EpsE | SizeE(_) | HoleE(_) | LatexE(_) => e.it.clone(),
        CvtE(e1, t) => CvtE(exp(e1), *t),
        UnE(op, e1) => {
            let op = match op {
                UnOp::PlusMinus => UnOp::Minus,
                UnOp::MinusPlus => UnOp::Plus,
                op => *op,
            };
            UnE(op, exp(e1))
        }
        BinE(e1, op, e2) => BinE(exp(e1), *op, exp(e2)),
        CmpE(e1, op, e2) => CmpE(exp(e1), *op, exp(e2)),
        SeqE(es) => SeqE(list(es, exp)),
        ListE(es) => ListE(list(es, exp)),
        TupE(es) => TupE(list(es, exp)),
        IdxE(e1, e2) => IdxE(exp(e1), exp(e2)),
        SliceE(e1, e2, e3) => SliceE(exp(e1), exp(e2), exp(e3)),
        UpdE(e1, p, e2) => UpdE(exp(e1), path(p), exp(e2)),
        ExtE(e1, p, e2) => ExtE(exp(e1), path(p), exp(e2)),
        StrE(efs) => StrE(map_nl(efs, |(a, e)| (a.fresh(), exp(e)))),
        DotE(e1, a) => DotE(exp(e1), a.fresh()),
        CommaE(e1, e2) => CommaE(exp(e1), exp(e2)),
        CatE(e1, e2) => CatE(exp(e1), exp(e2)),
        MemE(e1, e2) => MemE(exp(e1), exp(e2)),
        LenE(e1) => LenE(exp(e1)),
        ParenE(e1) => ParenE(exp(e1)),
        InfixE(e1, a, e2) => InfixE(exp(e1), a.fresh(), exp(e2)),
        BrackE(l, e1, r) => BrackE(l.fresh(), exp(e1), r.fresh()),
        CallE(x, args) => CallE(x.clone(), list(args, arg)),
        IterE(e1, it) => IterE(exp(e1), iter(it)),
        TypE(e1, t) => TypE(exp(e1), typ(t)),
        ArithE(e1) => ArithE(exp(e1)),
        FuseE(e1, e2) => FuseE(exp(e1), exp(e2)),
        UnparenE(e1) => UnparenE(exp(e1)),
    };
    ph(it, e.at)
}

fn path(p: &Path) -> Path {
    let it = match &p.it {
        RootP => RootP,
        IdxP(p1, e) => IdxP(path(p1), exp(e)),
        SliceP(p1, e1, e2) => SliceP(path(p1), exp(e1), exp(e2)),
        DotP(p1, a) => DotP(path(p1), a.fresh()),
    };
    ph(it, p.at)
}

fn sym(g: &Sym) -> Sym {
    let it = match &g.it {
        VarG(x, args) => VarG(x.clone(), list(args, arg)),
        NumG(..) | TextG(_) | EpsG => g.it.clone(),
        SeqG(gs) => SeqG(map_nl(gs, sym)),
        AltG(gs) => AltG(map_nl(gs, sym)),
        RangeG(g1, g2) => RangeG(sym(g1), sym(g2)),
        ParenG(g1) => ParenG(sym(g1)),
        TupG(gs) => TupG(list(gs, sym)),
        IterG(g1, it) => IterG(sym(g1), iter(it)),
        ArithG(e) => ArithG(exp(e)),
        AttrG(e, g1) => AttrG(exp(e), sym(g1)),
        FuseG(g1, g2) => FuseG(sym(g1), sym(g2)),
        UnparenG(g1) => UnparenG(sym(g1)),
    };
    ph(it, g.at)
}

pub fn prod(p: &Prod) -> Prod {
    let it = match &p.it {
        SynthP(g, e, ps) => SynthP(sym(g), exp(e), map_nl(ps, prem)),
        RangeP(g1, e1, g2, e2) => RangeP(sym(g1), exp(e1), sym(g2), exp(e2)),
        EquivP(g1, g2, ps) => EquivP(sym(g1), sym(g2), map_nl(ps, prem)),
    };
    ph(it, p.at)
}

fn prem(p: &Prem) -> Prem {
    let it = match &p.it {
        VarPr(x, t) => VarPr(x.clone(), typ(t)),
        RulePr(x, args, e) => RulePr(x.clone(), list(args, arg), exp(e)),
        IfPr(e) => IfPr(exp(e)),
        ElsePr => ElsePr,
        IterPr(p1, it) => IterPr(prem(p1), iter(it)),
    };
    ph(it, p.at)
}

fn arg(a: &Arg) -> Arg {
    let it = match &*a.it.borrow() {
        ExpA(e) => ExpA(exp(e)),
        TypA(t) => TypA(typ(t)),
        GramA(g) => GramA(sym(g)),
        DefA(x) => DefA(x.clone()),
    };
    crate::el::arg(it, a.at)
}

fn param(p: &Param) -> Param {
    let it = match &p.it {
        ExpP(x, t) => ExpP(x.clone(), typ(t)),
        TypP(x) => TypP(x.clone()),
        GramP(x, ps, t) => GramP(x.clone(), list(ps, param), typ(t)),
        DefP(x, ps, t) => DefP(x.clone(), list(ps, param), typ(t)),
    };
    ph(it, p.at)
}

fn hint(h: &Hint) -> Hint {
    Hint { id: h.id.clone(), exp: exp(&h.exp) }
}

/// The second reading of a type, a rule or a clause; nothing else has one as a whole.
pub fn def(d: &Def) -> Def {
    let it = match &d.it {
        TypD(x, y, args, t, hs) => TypD(x.clone(), y.clone(), list(args, arg), typ(t), list(hs, hint)),
        RuleD(x, ps, y, e, prs, hs) => {
            RuleD(x.clone(), list(ps, param), y.clone(), exp(e), map_nl(prs, prem), list(hs, hint))
        }
        DefD(x, args, e, prs) => DefD(x.clone(), list(args, arg), exp(e), map_nl(prs, prem)),
        _ => unreachable!("a definition with one reading"),
    };
    ph(it, d.at)
}
