//! Substitution in the internal language. Names that an expression binds are renamed on the
//! way (`x#1`, `x#2`, ...), so that nothing is captured.

use crate::il::*;
use std::cell::RefCell;
use std::rc::Rc;

thread_local! {
    static FRESH: RefCell<Map<u32>> = const { RefCell::new(Map::new()) };
}

/// A new name for the variable `x`.
pub fn refresh(x: &Id) -> Id {
    if &*x.it == "_" {
        return x.clone();
    }
    let base = x.it.rsplit_once('#').map_or(&*x.it, |(base, _)| base);
    let n = FRESH.with_borrow_mut(|fresh| {
        let n = fresh.entry(base.into()).or_insert(0);
        *n += 1;
        *n
    });
    id(&format!("{base}#{n}"), x.at)
}

#[derive(Clone, Debug, Default)]
pub struct Subst {
    pub var: Map<Exp>,
    pub typ: Map<Typ>,
    pub def: Map<Id>,
    pub gram: Map<Sym>,
}

fn wild(x: &Id) -> bool {
    &*x.it == "_"
}

impl Subst {
    pub fn is_empty(&self) -> bool {
        self.var.is_empty() && self.typ.is_empty() && self.def.is_empty() && self.gram.is_empty()
    }

    pub fn add_var(&mut self, x: &Id, e: Exp) {
        if !wild(x) {
            self.var.insert(x.it.clone(), e);
        }
    }

    pub fn add_typ(&mut self, x: &Id, t: Typ) {
        if !wild(x) {
            self.typ.insert(x.it.clone(), t);
        }
    }

    pub fn add_def(&mut self, x: &Id, y: Id) {
        if !wild(x) {
            self.def.insert(x.it.clone(), y);
        }
    }

    pub fn add_gram(&mut self, x: &Id, g: Sym) {
        if !wild(x) {
            self.gram.insert(x.it.clone(), g);
        }
    }

    pub fn remove_var(&mut self, x: &Id) {
        self.var.remove(&x.it);
    }

    /// This substitution, or `o` where both have an answer.
    pub fn union(&self, o: &Subst) -> Subst {
        let mut s = self.clone();
        s.extend(o.clone());
        s
    }

    pub fn extend(&mut self, o: Subst) {
        self.var.extend(o.var);
        self.typ.extend(o.typ);
        self.def.extend(o.def);
        self.gram.extend(o.gram);
    }

    fn without(&self, bound: &Sets) -> Subst {
        let mut s = self.clone();
        bound.var.iter().for_each(|x| {
            s.var.remove(x);
        });
        s
    }

    fn defid(&self, x: &Id) -> Id {
        self.def.get(&x.it).unwrap_or(x).clone()
    }

    pub fn iter(&self, it: &Iter) -> Iter {
        match it {
            Iter::ListN(e, x) => Iter::ListN(self.exp(e), x.clone()),
            _ => it.clone(),
        }
    }

    fn iterexp<T>(&self, f: impl Fn(&Subst, &T) -> T, body: &T, ite: &IterExp) -> (T, IterExp) {
        let mut inner = self.clone();
        let iter = match &ite.iter {
            Iter::ListN(e, Some(x)) => {
                let y = refresh(x);
                inner.add_var(x, var_e(&y, &nat_t(x.at)));
                Iter::ListN(e.clone(), Some(y))
            }
            it => it.clone(),
        };
        let iter = self.iter(&iter);
        let mut vars = Vec::new();
        for (x, e) in &ite.vars {
            let (y, e) = (refresh(x), self.exp(e));
            inner.add_var(x, var_e(&y, &e.note));
            vars.push((y, e));
        }
        (f(&inner, body), IterExp { iter, vars })
    }

    pub fn typ(&self, t: &Typ) -> Typ {
        if self.is_empty() {
            return t.clone();
        }
        let it = match &t.it {
            VarT(x, args) => match self.typ.get(&x.it) {
                None => VarT(x.clone(), self.args(args)),
                Some(u) => {
                    assert!(args.is_empty(), "a type parameter with arguments");
                    return Rc::new(Ph { it: retyp(u), at: t.at });
                }
            },
            BoolT => BoolT,
            NumT(n) => NumT(*n),
            TextT => TextT,
            TupT(xts) => TupT(self.tup_typ(xts).0),
            IterT(t1, it) => IterT(self.typ(t1), self.iter(it)),
        };
        ph(it, t.at)
    }

    /// The type and the substitution for what comes after the names it binds.
    fn binding_typ(&self, t: &Typ) -> (Typ, Subst) {
        match &t.it {
            TupT(xts) => {
                let (xts, s) = self.tup_typ(xts);
                (ph(TupT(xts), t.at), s)
            }
            _ => (self.typ(t), self.clone()),
        }
    }

    fn tup_typ(&self, xts: &[(Id, Typ)]) -> (Vec<(Id, Typ)>, Subst) {
        let mut s = self.clone();
        let mut out = Vec::new();
        for (x, t) in xts {
            let (y, t) = (refresh(x), s.typ(t));
            s.add_var(x, var_e(&y, &t));
            out.push((y, t));
        }
        (out, s)
    }

    pub fn deftyp(&self, dt: &DefTyp) -> DefTyp {
        if self.is_empty() {
            return dt.clone();
        }
        let it = match &dt.it {
            AliasT(t) => AliasT(self.typ(t)),
            StructT(tfs) => {
                let field = |f: &TypField| TypField { con: self.content(&f.con), ..f.clone() };
                StructT(tfs.iter().map(field).collect())
            }
            VariantT(tcs) => VariantT(tcs.iter().map(|c| self.typcase(c)).collect()),
        };
        ph(it, dt.at)
    }

    pub fn typcase(&self, c: &TypCase) -> TypCase {
        TypCase { con: self.content(&c.con), ..c.clone() }
    }

    fn content(&self, c: &Content) -> Content {
        let (typ, s) = self.binding_typ(&c.typ);
        let (quants, s) = s.params(&c.quants);
        Content { typ, quants, prems: s.prems(&c.prems) }
    }

    pub fn exp(&self, e: &Exp) -> Exp {
        if self.is_empty() || e.done.get() {
            return e.clone();
        }
        if let VarE(x) = &e.it
            && let Some(d) = self.var.get(&x.it)
        {
            let out = exp(d.it.clone(), e.at, self.typ(&e.note));
            out.done.set(d.done.get());
            return out;
        }
        let f = |e: &Exp| self.exp(e);
        let fs = |es: &[Exp]| es.iter().map(f).collect::<Vec<_>>();
        let it = match &e.it {
            VarE(_) | BoolE(_) | NumE(_) | TextE(_) => e.it.clone(),
            SizeE(g) => SizeE(self.sym(g)),
            UnE(op, t, e1) => UnE(*op, *t, f(e1)),
            BinE(op, t, e1, e2) => BinE(*op, *t, f(e1), f(e2)),
            CmpE(op, t, e1, e2) => CmpE(*op, *t, f(e1), f(e2)),
            IdxE(e1, e2) => IdxE(f(e1), f(e2)),
            SliceE(e1, e2, e3) => SliceE(f(e1), f(e2), f(e3)),
            UpdE(e1, p, e2) => UpdE(f(e1), self.path(p), f(e2)),
            ExtE(e1, p, e2) => ExtE(f(e1), self.path(p), f(e2)),
            StrE(efs, c) => StrE(efs.iter().map(|(a, e)| (a.clone(), f(e))).collect(), *c),
            DotE(e1, a) => DotE(f(e1), a.clone()),
            CompE(e1, e2) => CompE(f(e1), f(e2)),
            MemE(e1, e2) => MemE(f(e1), f(e2)),
            LenE(e1) => LenE(f(e1)),
            TupE(es) => TupE(fs(es)),
            CallE(x, args) => CallE(self.defid(x), self.args(args)),
            IterE(e1, ite) => {
                let (e1, ite) = self.iterexp(|s, e| s.exp(e), e1, ite);
                IterE(e1, ite)
            }
            ProjE(e1, i) => ProjE(f(e1), *i),
            UncaseE(e1, op) => UncaseE(f(e1), op.clone()),
            OptE(eo) => OptE(eo.as_ref().map(f)),
            TheE(e1) => TheE(f(e1)),
            ListE(es) => ListE(fs(es)),
            LiftE(e1) => LiftE(f(e1)),
            CatE(e1, e2) => CatE(f(e1), f(e2)),
            CaseE(op, e1, c) => CaseE(op.clone(), f(e1), *c),
            CvtE(e1, t1, t2) => CvtE(f(e1), *t1, *t2),
            SubE(e1, t1, t2) => SubE(f(e1), self.typ(t1), self.typ(t2)),
        };
        exp(it, e.at, self.typ(&e.note))
    }

    pub fn path(&self, p: &Path) -> Path {
        let it = match &p.it {
            RootP => RootP,
            IdxP(p1, e) => IdxP(self.path(p1), self.exp(e)),
            SliceP(p1, e1, e2) => SliceP(self.path(p1), self.exp(e1), self.exp(e2)),
            DotP(p1, a) => DotP(self.path(p1), a.clone()),
        };
        path(it, p.at, self.typ(&p.note))
    }

    pub fn sym(&self, g: &Sym) -> Sym {
        if self.is_empty() {
            return g.clone();
        }
        let f = |g: &Sym| self.sym(g);
        let it = match &g.it {
            VarG(x, args) => match self.gram.get(&x.it) {
                None => VarG(x.clone(), self.args(args)),
                Some(h) if args.is_empty() => return ph(resym(h), g.at),
                Some(h) => match &h.it {
                    VarG(y, none) if none.is_empty() => VarG(y.clone(), self.args(args)),
                    _ => unreachable!("arguments for a grammar parameter that is no name"),
                },
            },
            NumG(n) => NumG(*n),
            TextG(s) => TextG(s.clone()),
            EpsG => EpsG,
            SeqG(gs) => SeqG(gs.iter().map(f).collect()),
            AltG(gs) => AltG(gs.iter().map(f).collect()),
            RangeG(g1, g2) => RangeG(f(g1), f(g2)),
            IterG(g1, ite) => {
                let (g1, ite) = self.iterexp(|s, g| s.sym(g), g1, ite);
                IterG(g1, ite)
            }
            AttrG(e, g1) => AttrG(self.exp(e), f(g1)),
        };
        ph(it, g.at)
    }

    pub fn prem(&self, p: &Prem) -> Prem {
        let it = match &p.it {
            RulePr(x, args, op, e) => RulePr(x.clone(), self.args(args), op.clone(), self.exp(e)),
            IfPr(e) => IfPr(self.exp(e)),
            ElsePr => ElsePr,
            IterPr(p1, ite) => {
                let (p1, ite) = self.iterexp(|s, p| s.prem(p), p1, ite);
                IterPr(p1, ite)
            }
            LetPr(qs, e1, e2) => {
                let s = self.without(&bound_params(qs));
                LetPr(qs.clone(), s.exp(e1), self.exp(e2))
            }
        };
        ph(it, p.at)
    }

    pub fn prems(&self, ps: &[Prem]) -> Vec<Prem> {
        if self.is_empty() {
            return ps.to_vec();
        }
        let mut s = self.clone();
        let mut out = Vec::new();
        for p in ps {
            out.push(s.prem(p));
            s = s.without(&bound_prem(p));
        }
        out
    }

    pub fn arg(&self, a: &Arg) -> Arg {
        let it = match &a.it {
            ExpA(e) => ExpA(self.exp(e)),
            TypA(t) => TypA(self.typ(t)),
            DefA(x) => DefA(self.defid(x)),
            GramA(g) => GramA(self.sym(g)),
        };
        ph(it, a.at)
    }

    pub fn args(&self, args: &[Arg]) -> Vec<Arg> {
        args.iter().map(|a| self.arg(a)).collect()
    }

    pub fn param(&self, p: &Param) -> Param {
        let it = match &p.it {
            ExpP(x, t) => ExpP(x.clone(), self.typ(t)),
            TypP(x) => TypP(x.clone()),
            DefP(x, ps, t) => {
                let (ps, s) = self.params(ps);
                DefP(x.clone(), ps, s.typ(t))
            }
            GramP(x, ps, t) => {
                let (ps, s) = self.params(ps);
                GramP(x.clone(), ps, s.typ(t))
            }
        };
        ph(it, p.at)
    }

    pub fn params(&self, ps: &[Param]) -> (Vec<Param>, Subst) {
        let mut s = self.clone();
        let mut out = Vec::new();
        for p in ps {
            out.push(s.param(p));
            s = s.without(&bound_param(p));
        }
        (out, s)
    }
}

/// The content of `t`, for a type with another region.
pub fn retyp(t: &Typ) -> TypK {
    match &t.it {
        VarT(x, args) => VarT(x.clone(), args.clone()),
        BoolT => BoolT,
        NumT(n) => NumT(*n),
        TextT => TextT,
        TupT(xts) => TupT(xts.clone()),
        IterT(t1, it) => IterT(t1.clone(), it.clone()),
    }
}

fn resym(g: &Sym) -> SymK {
    match &g.it {
        VarG(x, args) => VarG(x.clone(), args.clone()),
        NumG(n) => NumG(*n),
        TextG(s) => TextG(s.clone()),
        EpsG => EpsG,
        SeqG(gs) => SeqG(gs.clone()),
        AltG(gs) => AltG(gs.clone()),
        RangeG(g1, g2) => RangeG(g1.clone(), g2.clone()),
        IterG(g1, ite) => IterG(g1.clone(), ite.clone()),
        AttrG(e, g1) => AttrG(e.clone(), g1.clone()),
    }
}
