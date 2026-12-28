//! The dimension of each variable: the iterations it stands under. SpecTec leaves it out, as in
//! `(CONST t c)*` for two sequences `t*` and `c*`; here it is found and written into the
//! iterations.

use crate::il::*;
use crate::subst::retyp;
use std::rc::Rc;

/// The iterations around a variable, the innermost first.
pub type Ctx = Vec<Iter>;

pub type Dims = Map<(Region, Ctx)>;

/// Where an occurrence is from: a name for a part of a type, which only suggests a dimension;
/// written out; or found before.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    Impl,
    Expl,
    Outer,
}

/// What there is to check at once.
#[derive(Clone, Copy, Default)]
pub struct Parts<'a> {
    pub params: &'a [Param],
    pub args: &'a [Arg],
    pub typs: &'a [Typ],
    pub exps: &'a [Exp],
    pub syms: &'a [Sym],
    pub prems: &'a [Prem],
}

/// The dimensions of the variables of `parts` that are not in `outer`.
pub fn check(outer: &Dims, parts: Parts) -> Result<Dims, Error> {
    let mut c = Checker { dims: Map::new() };
    for (x, (at, ctx)) in outer {
        c.dims.insert(x.clone(), vec![(*at, ctx.clone(), Mode::Outer)]);
    }
    parts.params.iter().for_each(|p| c.param(p));
    parts.args.iter().for_each(|a| c.arg(&vec![], a));
    parts.typs.iter().for_each(|t| c.typ(&vec![], t));
    parts.exps.iter().for_each(|e| c.exp(&vec![], e));
    parts.syms.iter().for_each(|g| c.sym(&vec![], g));
    parts.prems.iter().for_each(|p| c.prem(&vec![], p));
    let mut out = Dims::new();
    for (x, occs) in c.dims {
        let dim = solve(&x, occs)?;
        if !outer.contains_key(&x) {
            out.insert(x, dim);
        }
    }
    Ok(out)
}

fn solve(x: &Name, mut occs: Vec<(Region, Ctx, Mode)>) -> Result<(Region, Ctx), Error> {
    if occs.iter().all(|o| o.2 == Mode::Impl) {
        occs.sort_by_key(|o| o.0);
    } else {
        occs.sort_by_key(|o| if o.2 == Mode::Outer { 0 } else { 1 + o.1.len() });
        let (at0, ctx0, mode0) = &occs[0];
        for (at, ctx, mode) in &occs[1..] {
            let prefix = ctx0.len() <= ctx.len() && ctx0.iter().zip(ctx).all(|(a, b)| eq_iter(a, b));
            if !prefix && (*mode0 != Mode::Impl || *mode != Mode::Impl) {
                let show = |ctx: &Ctx| -> String { ctx.iter().map(crate::print::iter).collect() };
                let msg = format!(
                    "dimension error: inconsistent variable context, {x}{} vs {x}{} (line {})",
                    show(ctx0),
                    show(ctx),
                    at0.left.line,
                );
                return error(*at, msg);
            }
        }
    }
    let (at, ctx, _) = occs.swap_remove(0);
    Ok((at, ctx))
}

struct Checker {
    dims: Map<Vec<(Region, Ctx, Mode)>>,
}

/// The iteration without the name of its index.
fn strip_index(it: &Iter) -> Iter {
    match it {
        Iter::ListN(e, Some(_)) => Iter::ListN(e.clone(), None),
        _ => it.clone(),
    }
}

/// `ctx` under one more iteration.
fn under(it: &Iter, ctx: &Ctx) -> Ctx {
    let mut out = vec![strip_index(it)];
    out.extend(ctx.iter().cloned());
    out
}

impl Checker {
    fn var(&mut self, ctx: &Ctx, mode: Mode, x: &Id) {
        // The latest occurrence is first.
        self.dims.entry(x.it.clone()).or_default().insert(0, (x.at, ctx.clone(), mode));
    }

    fn iter(&mut self, ctx: &Ctx, it: &Iter) {
        if let Iter::ListN(e, x) = it {
            self.exp(ctx, e);
            if let Some(x) = x {
                self.var(&vec![], Mode::Expl, x);
            }
        }
    }

    fn iterexp(&mut self, ctx: &Ctx, ite: &IterExp, body: impl FnOnce(&mut Self, &Ctx)) {
        self.iter(ctx, &ite.iter);
        for (x, e) in &ite.vars {
            self.var(&vec![], Mode::Expl, x);
            self.exp(ctx, e);
        }
        // An iteration with variables was looked at before.
        if ite.vars.is_empty() {
            body(self, &under(&ite.iter, ctx));
        }
        for (x, _) in &ite.vars {
            self.dims.remove(&x.it);
        }
        if let Iter::ListN(_, Some(x)) = &ite.iter {
            self.dims.remove(&x.it);
        }
    }

    fn typ(&mut self, ctx: &Ctx, t: &Typ) {
        match &t.it {
            VarT(_, args) => args.iter().for_each(|a| self.arg(ctx, a)),
            BoolT | NumT(_) | TextT => {}
            TupT(xts) => xts.iter().for_each(|(x, t)| {
                self.var(ctx, Mode::Impl, x);
                self.typ(ctx, t);
            }),
            IterT(t1, it) => {
                self.iter(ctx, it);
                self.typ(&under(it, ctx), t1);
            }
        }
    }

    fn exp(&mut self, ctx: &Ctx, e: &Exp) {
        match &e.it {
            VarE(x) => self.var(ctx, Mode::Expl, x),
            BoolE(_) | NumE(_) | TextE(_) | SizeE(_) | OptE(None) => {}
            CvtE(e1, _, _)
            | UnE(_, _, e1)
            | LenE(e1)
            | ProjE(e1, _)
            | TheE(e1)
            | LiftE(e1)
            | OptE(Some(e1))
            | DotE(e1, _)
            | CaseE(_, e1, _)
            | UncaseE(e1, _) => self.exp(ctx, e1),
            BinE(_, _, e1, e2)
            | CmpE(_, _, e1, e2)
            | IdxE(e1, e2)
            | CatE(e1, e2)
            | MemE(e1, e2)
            | CompE(e1, e2) => {
                self.exp(ctx, e1);
                self.exp(ctx, e2);
            }
            SliceE(e1, e2, e3) => [e1, e2, e3].into_iter().for_each(|e| self.exp(ctx, e)),
            UpdE(e1, p, e2) | ExtE(e1, p, e2) => {
                self.exp(ctx, e1);
                self.path(ctx, p);
                self.exp(ctx, e2);
            }
            ListE(es) | TupE(es) => es.iter().for_each(|e| self.exp(ctx, e)),
            StrE(efs, _) => efs.iter().for_each(|(_, e)| self.exp(ctx, e)),
            CallE(_, args) => args.iter().for_each(|a| self.arg(ctx, a)),
            IterE(e1, ite) => self.iterexp(ctx, ite, |c, ctx| c.exp(ctx, e1)),
            SubE(e1, t1, t2) => {
                self.exp(ctx, e1);
                self.typ(ctx, t1);
                self.typ(ctx, t2);
            }
        }
    }

    fn path(&mut self, ctx: &Ctx, p: &Path) {
        match &p.it {
            RootP => {}
            IdxP(p1, e) => {
                self.path(ctx, p1);
                self.exp(ctx, e);
            }
            SliceP(p1, e1, e2) => {
                self.path(ctx, p1);
                self.exp(ctx, e1);
                self.exp(ctx, e2);
            }
            DotP(p1, _) => self.path(ctx, p1),
        }
    }

    fn sym(&mut self, ctx: &Ctx, g: &Sym) {
        match &g.it {
            VarG(_, args) => args.iter().for_each(|a| self.arg(ctx, a)),
            NumG(_) | TextG(_) | EpsG => {}
            SeqG(gs) | AltG(gs) => gs.iter().for_each(|g| self.sym(ctx, g)),
            RangeG(g1, g2) => {
                self.sym(ctx, g1);
                self.sym(ctx, g2);
            }
            AttrG(e, g1) => {
                self.exp(ctx, e);
                self.sym(ctx, g1);
            }
            IterG(g1, ite) => self.iterexp(ctx, ite, |c, ctx| c.sym(ctx, g1)),
        }
    }

    fn prem(&mut self, ctx: &Ctx, p: &Prem) {
        match &p.it {
            RulePr(_, args, _, e) => {
                args.iter().for_each(|a| self.arg(ctx, a));
                self.exp(ctx, e);
            }
            IfPr(e) => self.exp(ctx, e),
            ElsePr => {}
            LetPr(qs, e1, e2) => {
                qs.iter().for_each(|q| self.param(q));
                self.exp(ctx, e1);
                self.exp(ctx, e2);
            }
            IterPr(p1, ite) => self.iterexp(ctx, ite, |c, ctx| c.prem(ctx, p1)),
        }
    }

    fn arg(&mut self, ctx: &Ctx, a: &Arg) {
        match &a.it {
            ExpA(e) => self.exp(ctx, e),
            TypA(t) => self.typ(ctx, t),
            GramA(g) => self.sym(ctx, g),
            DefA(_) => {}
        }
    }

    fn param(&mut self, p: &Param) {
        let none = vec![];
        match &p.it {
            ExpP(x, t) => {
                self.var(&none, Mode::Expl, x);
                self.typ(&none, t);
            }
            TypP(x) => self.var(&none, Mode::Impl, x),
            GramP(_, ps, t) | DefP(_, ps, t) => {
                ps.iter().for_each(|p| self.param(p));
                self.typ(&none, t);
            }
        }
    }
}

// Writing the dimensions into iterations.

/// The variables that occur, with their type and the iterations still to come around them.
type Occur = Map<(Typ, Ctx)>;

fn union(mut a: Occur, b: Occur) -> Occur {
    for (x, occ) in b {
        match a.get(&x) {
            Some(old) if old.1.len() < occ.1.len() => {}
            _ => {
                a.insert(x, occ);
            }
        }
    }
    a
}

/// The name of the sequence that the variable `x` ranges over, as in `x*`.
fn annot_name(x: &str, it: &Iter) -> Name {
    match it {
        Iter::Opt => format!("{x}?").into(),
        _ => format!("{x}*").into(),
    }
}

pub fn annot_varid(x: &Id, ctx: &[Iter]) -> Id {
    ctx.iter().fold(x.clone(), |x, it| Id { it: annot_name(&x.it, it), at: x.at })
}

/// Options stay, every other iteration is a list.
pub fn as_list(it: &Iter) -> Iter {
    match it {
        Iter::Opt => Iter::Opt,
        _ => Iter::List,
    }
}

/// Whether an iteration has to have variables: a pattern need not.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Side {
    Lhs,
    Rhs,
}

type A<T> = Result<(T, Occur), Error>;

struct Annot<'a> {
    dims: &'a Dims,
}

impl Annot<'_> {
    fn list<T>(&self, xs: &[T], f: impl Fn(&T) -> A<T>) -> A<Vec<T>> {
        let mut out = Vec::new();
        let mut occ = Occur::new();
        for x in xs {
            let (x, o) = f(x)?;
            out.push(x);
            occ = union(occ, o);
        }
        Ok((out, occ))
    }

    fn var(&self, x: &Id, t: &Typ) -> Occur {
        match self.dims.get(&x.it) {
            Some((_, ctx)) if &*x.it != "_" => [(x.it.clone(), (t.clone(), ctx.clone()))].into(),
            _ => Occur::new(),
        }
    }

    fn iter(&self, side: Side, it: &Iter) -> A<Iter> {
        match it {
            Iter::ListN(e, x) => {
                let (e, occ) = self.exp(side, e)?;
                Ok((Iter::ListN(e, x.clone()), occ))
            }
            _ => Ok((it.clone(), Occur::new())),
        }
    }

    /// The iteration around a body in which `body` occur.
    fn iterexp(&self, side: Side, body: Occur, ite: &IterExp, at: Region) -> A<IterExp> {
        assert!(ite.vars.is_empty(), "an iteration that has its variables already");
        let (iter, occ) = self.iter(side, &ite.iter)?;
        let mut vars = Vec::new();
        let mut outer = Occur::new();
        for (x, (t, ctx)) in body {
            let [it, rest @ ..] = ctx.as_slice() else { continue };
            let y = annot_name(&x, it);
            let t = ph(IterT(t, as_list(it)), at);
            let source = exp(VarE(Id { it: y.clone(), at }), at, t.clone());
            vars.push((Id { it: x, at }, source));
            outer.insert(y, (t, rest.to_vec()));
        }
        if side == Side::Rhs && vars.is_empty() && matches!(iter, Iter::List | Iter::List1) {
            return error(at, "dimension error: iteration does not contain iterable variable");
        }
        Ok((IterExp { iter, vars }, union(outer, occ)))
    }

    fn typ(&self, t: &Typ) -> A<Typ> {
        let (it, occ) = match &t.it {
            VarT(x, args) => {
                let (args, occ) = self.list(args, |a| self.arg(a))?;
                (VarT(x.clone(), args), occ)
            }
            BoolT | NumT(_) | TextT => (retyp(t), Occur::new()),
            TupT(xts) => {
                let (xts, occ) = self.list(xts, |(x, t)| {
                    let occ1 = self.var(x, t);
                    let (t, occ2) = self.typ(t)?;
                    Ok(((x.clone(), t), union(occ1, occ2)))
                })?;
                (TupT(xts), occ)
            }
            IterT(t1, it) => {
                let (t1, occ) = self.typ(t1)?;
                let ite = IterExp { iter: it.clone(), vars: vec![] };
                let (ite, occ) = self.iterexp(Side::Lhs, occ, &ite, t.at)?;
                (IterT(t1, ite.iter), occ)
            }
        };
        Ok((ph(it, t.at), occ))
    }

    fn exp(&self, side: Side, e: &Exp) -> A<Exp> {
        let one = |e: &Exp| self.exp(side, e);
        let two = |e1: &Exp, e2: &Exp| -> Result<(Exp, Exp, Occur), Error> {
            let (e1, o1) = self.exp(side, e1)?;
            let (e2, o2) = self.exp(side, e2)?;
            Ok((e1, e2, union(o1, o2)))
        };
        macro_rules! unary {
            ($e:expr, $f:expr) => {{
                let (e1, occ) = one($e)?;
                #[allow(clippy::redundant_closure_call)]
                ($f(e1), occ)
            }};
        }
        let (it, occ) = match &e.it {
            VarE(x) => (e.it.clone(), self.var(x, &e.note)),
            BoolE(_) | NumE(_) | TextE(_) | SizeE(_) | OptE(None) => (e.it.clone(), Occur::new()),
            UnE(op, t, e1) => unary!(e1, |e1| UnE(*op, *t, e1)),
            CvtE(e1, t1, t2) => unary!(e1, |e1| CvtE(e1, *t1, *t2)),
            DotE(e1, a) => unary!(e1, |e1| DotE(e1, a.clone())),
            LenE(e1) => unary!(e1, LenE),
            ProjE(e1, i) => unary!(e1, |e1| ProjE(e1, *i)),
            UncaseE(e1, op) => unary!(e1, |e1| UncaseE(e1, op.clone())),
            CaseE(op, e1, c) => unary!(e1, |e1| CaseE(op.clone(), e1, *c)),
            OptE(Some(e1)) => unary!(e1, |e1| OptE(Some(e1))),
            TheE(e1) => unary!(e1, TheE),
            LiftE(e1) => unary!(e1, LiftE),
            BinE(op, t, e1, e2) => {
                let (e1, e2, occ) = two(e1, e2)?;
                (BinE(*op, *t, e1, e2), occ)
            }
            CmpE(op, t, e1, e2) => {
                // An equation can define what is on either side.
                let side = if *op == CmpOp::Eq { Side::Lhs } else { side };
                let (e1, o1) = self.exp(side, e1)?;
                let (e2, o2) = self.exp(side, e2)?;
                (CmpE(*op, *t, e1, e2), union(o1, o2))
            }
            IdxE(e1, e2) => {
                let (e1, e2, occ) = two(e1, e2)?;
                (IdxE(e1, e2), occ)
            }
            CompE(e1, e2) => {
                let (e1, e2, occ) = two(e1, e2)?;
                (CompE(e1, e2), occ)
            }
            MemE(e1, e2) => {
                let (e1, e2, occ) = two(e1, e2)?;
                (MemE(e1, e2), occ)
            }
            CatE(e1, e2) => {
                let (e1, e2, occ) = two(e1, e2)?;
                (CatE(e1, e2), occ)
            }
            SliceE(e1, e2, e3) => {
                let (e1, e2, occ) = two(e1, e2)?;
                let (e3, o3) = one(e3)?;
                (SliceE(e1, e2, e3), union(occ, o3))
            }
            UpdE(e1, p, e2) | ExtE(e1, p, e2) => {
                let (e1, o1) = one(e1)?;
                let (p, o2) = self.path(p)?;
                let (e2, o3) = one(e2)?;
                let occ = union(union(o1, o2), o3);
                if matches!(e.it, UpdE(..)) { (UpdE(e1, p, e2), occ) } else { (ExtE(e1, p, e2), occ) }
            }
            StrE(efs, c) => {
                let (efs, occ) = self.list(efs, |(a, e)| {
                    let (e, occ) = one(e)?;
                    Ok(((a.clone(), e), occ))
                })?;
                (StrE(efs, *c), occ)
            }
            TupE(es) => {
                let (es, occ) = self.list(es, one)?;
                (TupE(es), occ)
            }
            ListE(es) => {
                let (es, occ) = self.list(es, one)?;
                (ListE(es), occ)
            }
            CallE(x, args) => {
                let (args, occ) = self.list(args, |a| self.arg(a))?;
                (CallE(x.clone(), args), occ)
            }
            IterE(e1, ite) => {
                let (e1, occ) = one(e1)?;
                let (ite, occ) = self.iterexp(side, occ, ite, e.at)?;
                (IterE(e1, ite), occ)
            }
            SubE(e1, t1, t2) => {
                let (e1, o1) = one(e1)?;
                let (t1, o2) = self.typ(t1)?;
                let (t2, o3) = self.typ(t2)?;
                (SubE(e1, t1, t2), union(o1, union(o2, o3)))
            }
        };
        Ok((exp(it, e.at, e.note.clone()), occ))
    }

    fn path(&self, p: &Path) -> A<Path> {
        let (it, occ) = match &p.it {
            RootP => (RootP, Occur::new()),
            IdxP(p1, e) => {
                let (p1, o1) = self.path(p1)?;
                let (e, o2) = self.exp(Side::Rhs, e)?;
                (IdxP(p1, e), union(o1, o2))
            }
            SliceP(p1, e1, e2) => {
                let (p1, o1) = self.path(p1)?;
                let (e1, o2) = self.exp(Side::Rhs, e1)?;
                let (e2, o3) = self.exp(Side::Rhs, e2)?;
                (SliceP(p1, e1, e2), union(o1, union(o2, o3)))
            }
            DotP(p1, a) => {
                let (p1, occ) = self.path(p1)?;
                (DotP(p1, a.clone()), occ)
            }
        };
        Ok((path(it, p.at, p.note.clone()), occ))
    }

    fn sym(&self, g: &Sym) -> A<Sym> {
        let (it, occ) = match &g.it {
            VarG(x, args) => {
                let (args, occ) = self.list(args, |a| self.arg(a))?;
                (VarG(x.clone(), args), occ)
            }
            NumG(n) => (NumG(*n), Occur::new()),
            TextG(s) => (TextG(s.clone()), Occur::new()),
            EpsG => (EpsG, Occur::new()),
            SeqG(gs) => {
                let (gs, occ) = self.list(gs, |g| self.sym(g))?;
                (SeqG(gs), occ)
            }
            AltG(gs) => {
                let (gs, occ) = self.list(gs, |g| self.sym(g))?;
                (AltG(gs), occ)
            }
            RangeG(g1, g2) => {
                let (g1, o1) = self.sym(g1)?;
                let (g2, o2) = self.sym(g2)?;
                (RangeG(g1, g2), union(o1, o2))
            }
            IterG(g1, ite) => {
                let (g1, occ) = self.sym(g1)?;
                let (ite, occ) = self.iterexp(Side::Lhs, occ, ite, g.at)?;
                (IterG(g1, ite), occ)
            }
            AttrG(e, g1) => {
                let (e, o1) = self.exp(Side::Lhs, e)?;
                let (g1, o2) = self.sym(g1)?;
                (AttrG(e, g1), union(o1, o2))
            }
        };
        Ok((ph(it, g.at), occ))
    }

    fn arg(&self, a: &Arg) -> A<Arg> {
        let (it, occ) = match &a.it {
            ExpA(e) => {
                let (e, occ) = self.exp(Side::Rhs, e)?;
                (ExpA(e), occ)
            }
            TypA(t) => {
                let (t, occ) = self.typ(t)?;
                (TypA(t), occ)
            }
            DefA(x) => (DefA(x.clone()), Occur::new()),
            GramA(g) => {
                let (g, occ) = self.sym(g)?;
                (GramA(g), occ)
            }
        };
        Ok((ph(it, a.at), occ))
    }

    fn param(&self, p: &Param) -> A<Param> {
        let (it, occ) = match &p.it {
            ExpP(x, t) => {
                let o1 = self.var(x, t);
                let (t, o2) = self.typ(t)?;
                (ExpP(x.clone(), t), union(o1, o2))
            }
            TypP(x) => (TypP(x.clone()), Occur::new()),
            DefP(x, ps, t) | GramP(x, ps, t) => {
                let (ps, o1) = self.list(ps, |p| self.param(p))?;
                let (t, o2) = self.typ(t)?;
                let occ = union(o2, o1);
                if matches!(p.it, DefP(..)) {
                    (DefP(x.clone(), ps, t), occ)
                } else {
                    (GramP(x.clone(), ps, t), occ)
                }
            }
        };
        Ok((ph(it, p.at), occ))
    }

    fn prem(&self, p: &Prem) -> A<Prem> {
        let (it, occ) = match &p.it {
            RulePr(x, args, op, e) => {
                let (args, o1) = self.list(args, |a| self.arg(a))?;
                let (e, o2) = self.exp(Side::Rhs, e)?;
                (RulePr(x.clone(), args, op.clone(), e), union(o2, o1))
            }
            IfPr(e) => {
                let (e, occ) = self.exp(Side::Rhs, e)?;
                (IfPr(e), occ)
            }
            LetPr(qs, e1, e2) => {
                let (qs, o1) = self.list(qs, |q| self.param(q))?;
                let (e1, o2) = self.exp(Side::Lhs, e1)?;
                let (e2, o3) = self.exp(Side::Rhs, e2)?;
                (LetPr(qs, e1, e2), union(union(o2, o3), o1))
            }
            ElsePr => (ElsePr, Occur::new()),
            IterPr(p1, ite) => {
                let (p1, occ) = self.prem(p1)?;
                let (ite, occ) = self.iterexp(Side::Rhs, occ, ite, p.at)?;
                (IterPr(p1, ite), occ)
            }
        };
        Ok((ph(it, p.at), occ))
    }
}

/// The result of an annotation outside of any iteration.
fn top<T>(r: A<T>) -> Result<T, Error> {
    let (x, occ) = r?;
    assert!(occ.values().all(|(_, ctx)| ctx.is_empty()), "a variable without its iterations");
    Ok(x)
}

fn tops<T>(xs: &[T], f: impl Fn(&T) -> A<T>) -> Result<Vec<T>, Error> {
    xs.iter().map(|x| top(f(x))).collect()
}

pub fn annot_exp(dims: &Dims, e: &Exp) -> Result<Exp, Error> {
    top(Annot { dims }.exp(Side::Rhs, e))
}

pub fn annot_exps(dims: &Dims, es: &[Exp]) -> Result<Vec<Exp>, Error> {
    tops(es, |e| Annot { dims }.exp(Side::Rhs, e))
}

pub fn annot_typs(dims: &Dims, ts: &[Typ]) -> Result<Vec<Typ>, Error> {
    tops(ts, |t| Annot { dims }.typ(t))
}

pub fn annot_sym(dims: &Dims, g: &Sym) -> Result<Sym, Error> {
    top(Annot { dims }.sym(g))
}

pub fn annot_prems(dims: &Dims, ps: &[Prem]) -> Result<Vec<Prem>, Error> {
    tops(ps, |p| Annot { dims }.prem(p))
}

pub fn annot_args(dims: &Dims, args: &[Arg]) -> Result<Vec<Arg>, Error> {
    tops(args, |a| Annot { dims }.arg(a))
}

pub fn annot_params(dims: &Dims, ps: &[Param]) -> Result<Vec<Param>, Error> {
    tops(ps, |p| Annot { dims }.param(p))
}

/// The dimensions of the names in `bound` only.
pub fn restrict(dims: &Dims, bound: &Sets) -> Dims {
    dims.iter().filter(|(x, _)| bound.var.contains(*x)).map(|(x, d)| (x.clone(), d.clone())).collect()
}

/// The type of a variable as deep as its iterations.
pub fn lift(t: &Typ, ctx: &[Iter]) -> Typ {
    ctx.iter().fold(Rc::clone(t), |t, it| {
        let at = t.at;
        ph(IterT(t, as_list(it)), at)
    })
}
