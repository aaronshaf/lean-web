//! The internal language: every notation resolved, every expression with its type.

pub use crate::atom::{Atom, Mix, Mixop};
use crate::el::Hint;
pub use crate::num::*;
pub use crate::source::*;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

#[derive(Clone, Debug)]
pub enum Iter {
    Opt,
    List,
    List1,
    ListN(Exp, Option<Id>),
}

pub type Typ = P<TypK>;

#[derive(Debug)]
pub enum TypK {
    VarT(Id, Vec<Arg>),
    BoolT,
    NumT(NumTyp),
    TextT,
    TupT(Vec<(Id, Typ)>),
    IterT(Typ, Iter),
}

pub type DefTyp = P<DefTypK>;

#[derive(Debug)]
pub enum DefTypK {
    AliasT(Typ),
    StructT(Vec<TypField>),
    VariantT(Vec<TypCase>),
}

/// The content of a field or a case: its type, which binds names, and what it must satisfy.
#[derive(Clone, Debug)]
pub struct Content {
    pub typ: Typ,
    pub quants: Vec<Param>,
    pub prems: Vec<Prem>,
}

#[derive(Clone, Debug)]
pub struct TypField {
    pub atom: Atom,
    pub con: Content,
    pub hints: Vec<Hint>,
}

#[derive(Clone, Debug)]
pub struct TypCase {
    pub op: Mixop,
    pub con: Content,
    pub hints: Vec<Hint>,
}

/// An expression with its type.
#[derive(Debug)]
pub struct ExpN {
    pub it: ExpK,
    pub at: Region,
    pub note: Typ,
    /// Whether the strict evaluator is done with it: it is a value, and nothing in it is to be replaced.
    pub done: Cell<bool>,
}

pub type Exp = Rc<ExpN>;

pub fn exp(it: ExpK, at: Region, note: Typ) -> Exp {
    // A literal is a value, whoever comes to it first: so the evaluator needs as many steps for it every time.
    let done = matches!(it, ExpK::BoolE(_) | ExpK::NumE(_) | ExpK::TextE(_));
    Rc::new(ExpN { it, at, note, done: Cell::new(done) })
}

/// `checked` in `CaseE` and `StrE`: whether the value is known to satisfy the premises of its
/// type.
#[derive(Clone, Debug)]
pub enum ExpK {
    VarE(Id),
    BoolE(bool),
    NumE(Num),
    TextE(Bytes),
    UnE(UnOp, OpTyp, Exp),
    BinE(BinOp, OpTyp, Exp, Exp),
    CmpE(CmpOp, OpTyp, Exp, Exp),
    TupE(Vec<Exp>),
    ProjE(Exp, usize),
    CaseE(Mixop, Exp, bool),
    UncaseE(Exp, Mixop),
    OptE(Option<Exp>),
    TheE(Exp),
    StrE(Vec<(Atom, Exp)>, bool),
    DotE(Exp, Atom),
    CompE(Exp, Exp),
    ListE(Vec<Exp>),
    LiftE(Exp),
    MemE(Exp, Exp),
    LenE(Exp),
    /// How many terminal symbols a symbol of the production derives. The official tool has no
    /// expression for it: it puts the number 0 in its place, and prints that.
    SizeE(Sym),
    CatE(Exp, Exp),
    IdxE(Exp, Exp),
    SliceE(Exp, Exp, Exp),
    UpdE(Exp, Path, Exp),
    ExtE(Exp, Path, Exp),
    CallE(Id, Vec<Arg>),
    IterE(Exp, IterExp),
    CvtE(Exp, NumTyp, NumTyp),
    SubE(Exp, Typ, Typ),
}

/// An iteration, with the variables of its body and the sequences they range over.
#[derive(Clone, Debug)]
pub struct IterExp {
    pub iter: Iter,
    pub vars: Vec<(Id, Exp)>,
}

#[derive(Debug)]
pub struct PathN {
    pub it: PathK,
    pub at: Region,
    pub note: Typ,
}

pub type Path = Rc<PathN>;

#[derive(Clone, Debug)]
pub enum PathK {
    RootP,
    IdxP(Path, Exp),
    SliceP(Path, Exp, Exp),
    DotP(Path, Atom),
}

pub fn path(it: PathK, at: Region, note: Typ) -> Path {
    Rc::new(PathN { it, at, note })
}

pub type Sym = P<SymK>;

#[derive(Debug)]
pub enum SymK {
    VarG(Id, Vec<Arg>),
    NumG(u32),
    TextG(Bytes),
    EpsG,
    SeqG(Vec<Sym>),
    AltG(Vec<Sym>),
    RangeG(Sym, Sym),
    IterG(Sym, IterExp),
    AttrG(Exp, Sym),
}

pub type Arg = P<ArgK>;

#[derive(Debug)]
pub enum ArgK {
    ExpA(Exp),
    TypA(Typ),
    DefA(Id),
    GramA(Sym),
}

/// A parameter, or a variable that a clause or a rule quantifies over.
pub type Param = P<ParamK>;

#[derive(Debug)]
pub enum ParamK {
    ExpP(Id, Typ),
    TypP(Id),
    DefP(Id, Vec<Param>, Typ),
    GramP(Id, Vec<Param>, Typ),
}

pub type Prem = P<PremK>;

#[derive(Debug)]
pub enum PremK {
    RulePr(Id, Vec<Arg>, Mixop, Exp),
    IfPr(Exp),
    LetPr(Vec<Param>, Exp, Exp),
    ElsePr,
    IterPr(Prem, IterExp),
}

#[derive(Clone, Debug)]
pub struct Inst {
    pub quants: Vec<Param>,
    pub args: Vec<Arg>,
    pub typ: DefTyp,
    pub at: Region,
}

#[derive(Clone, Debug)]
pub struct Rule {
    pub id: Id,
    pub quants: Vec<Param>,
    pub op: Mixop,
    pub exp: Exp,
    pub prems: Vec<Prem>,
    pub at: Region,
}

#[derive(Clone, Debug)]
pub struct Clause {
    pub quants: Vec<Param>,
    pub args: Vec<Arg>,
    pub exp: Exp,
    pub prems: Vec<Prem>,
    pub at: Region,
}

/// A production; `fragment` names the part of the grammar it was written in.
#[derive(Clone, Debug)]
pub struct Prod {
    pub fragment: Id,
    pub quants: Vec<Param>,
    pub sym: Sym,
    pub exp: Exp,
    pub prems: Vec<Prem>,
    pub at: Region,
}

/// An equation between two symbols of a grammar: the left one abbreviates the right one. The
/// official tool checks equations and then leaves them out of its internal language.
#[derive(Clone, Debug)]
pub struct Abbrev {
    pub fragment: Id,
    pub quants: Vec<Param>,
    pub left: Sym,
    pub right: Sym,
    pub prems: Vec<Prem>,
    pub at: Region,
}

pub type Def = P<DefK>;

#[derive(Debug)]
pub enum DefK {
    TypD(Id, Vec<Param>, Vec<Inst>),
    RelD(Id, Vec<Param>, Mixop, Typ, Vec<Rule>),
    DecD(Id, Vec<Param>, Typ, Vec<Clause>),
    GramD(Id, Vec<Param>, Typ, Vec<Prod>, Vec<Abbrev>),
    RecD(Vec<Def>),
    HintD(HintSort, Id, Vec<Hint>),
}

/// What a hint is about.
#[derive(Clone, Debug)]
pub enum HintSort {
    Typ,
    Rel,
    Dec,
    Gram,
    Rule(Id),
}

pub use ArgK::*;
pub use DefK::*;
pub use DefTypK::*;
pub use ExpK::*;
pub use ParamK::*;
pub use PathK::*;
pub use PremK::*;
pub use SymK::*;
pub use TypK::*;

pub fn nat_t(at: Region) -> Typ {
    ph(NumT(NumTyp::Nat), at)
}

pub fn bool_t(at: Region) -> Typ {
    ph(BoolT, at)
}

pub fn unit_t(at: Region) -> Typ {
    ph(TupT(vec![]), at)
}

pub fn var_e(x: &Id, t: &Typ) -> Exp {
    exp(VarE(x.clone()), x.at, t.clone())
}

// Equality, which looks neither at regions nor at the types of expressions.

fn eq_list<T>(xs: &[T], ys: &[T], eq: impl Fn(&T, &T) -> bool) -> bool {
    xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| eq(x, y))
}

pub fn eq_iter(a: &Iter, b: &Iter) -> bool {
    match (a, b) {
        (Iter::Opt, Iter::Opt) | (Iter::List, Iter::List) | (Iter::List1, Iter::List1) => true,
        (Iter::ListN(e1, x1), Iter::ListN(e2, x2)) => {
            eq_exp(e1, e2) && x1.as_ref().map(|x| &x.it) == x2.as_ref().map(|x| &x.it)
        }
        _ => false,
    }
}

pub fn eq_typ(a: &Typ, b: &Typ) -> bool {
    if Rc::ptr_eq(a, b) {
        return true;
    }
    match (&a.it, &b.it) {
        (VarT(x, xs), VarT(y, ys)) => x.it == y.it && eq_list(xs, ys, eq_arg),
        (BoolT, BoolT) | (TextT, TextT) => true,
        (NumT(m), NumT(n)) => m == n,
        (TupT(xs), TupT(ys)) => eq_list(xs, ys, |(x, t), (y, u)| x.it == y.it && eq_typ(t, u)),
        (IterT(t, i), IterT(u, j)) => eq_typ(t, u) && eq_iter(i, j),
        _ => false,
    }
}

fn eq_content(a: &Content, b: &Content) -> bool {
    eq_typ(&a.typ, &b.typ) && eq_list(&a.quants, &b.quants, eq_param) && eq_list(&a.prems, &b.prems, eq_prem)
}

pub fn eq_deftyp(a: &DefTyp, b: &DefTyp) -> bool {
    match (&a.it, &b.it) {
        (AliasT(t), AliasT(u)) => eq_typ(t, u),
        (StructT(xs), StructT(ys)) => {
            eq_list(xs, ys, |x, y| x.atom.it == y.atom.it && eq_content(&x.con, &y.con))
        }
        (VariantT(xs), VariantT(ys)) => {
            eq_list(xs, ys, |x, y| x.op.same(&y.op) && eq_content(&x.con, &y.con))
        }
        _ => false,
    }
}

pub fn eq_exp(a: &Exp, b: &Exp) -> bool {
    if Rc::ptr_eq(a, b) {
        return true;
    }
    match (&a.it, &b.it) {
        (VarE(x), VarE(y)) => x.it == y.it,
        (SizeE(g), SizeE(h)) => eq_sym(g, h),
        (BoolE(x), BoolE(y)) => x == y,
        (NumE(x), NumE(y)) => x == y,
        (TextE(x), TextE(y)) => x == y,
        (UnE(o, t, x), UnE(p, u, y)) => o == p && t == u && eq_exp(x, y),
        (BinE(o, t, x, v), BinE(p, u, y, w)) => o == p && t == u && eq_exp(x, y) && eq_exp(v, w),
        (CmpE(o, t, x, v), CmpE(p, u, y, w)) => o == p && t == u && eq_exp(x, y) && eq_exp(v, w),
        (LiftE(x), LiftE(y)) | (LenE(x), LenE(y)) | (TheE(x), TheE(y)) => eq_exp(x, y),
        (IdxE(x, v), IdxE(y, w))
        | (CompE(x, v), CompE(y, w))
        | (MemE(x, v), MemE(y, w))
        | (CatE(x, v), CatE(y, w)) => eq_exp(x, y) && eq_exp(v, w),
        (SliceE(x, v, m), SliceE(y, w, n)) => eq_exp(x, y) && eq_exp(v, w) && eq_exp(m, n),
        (UpdE(x, p, v), UpdE(y, q, w)) | (ExtE(x, p, v), ExtE(y, q, w)) => {
            eq_exp(x, y) && eq_path(p, q) && eq_exp(v, w)
        }
        (TupE(xs), TupE(ys)) | (ListE(xs), ListE(ys)) => eq_list(xs, ys, eq_exp),
        (StrE(xs, c), StrE(ys, d)) => {
            eq_list(xs, ys, |(a, x), (b, y)| a.it == b.it && eq_exp(x, y)) && c == d
        }
        (DotE(x, a), DotE(y, b)) => eq_exp(x, y) && a.it == b.it,
        (UncaseE(x, o), UncaseE(y, p)) => o.same(p) && eq_exp(x, y),
        (CallE(x, xs), CallE(y, ys)) => x.it == y.it && eq_list(xs, ys, eq_arg),
        (IterE(x, i), IterE(y, j)) => eq_exp(x, y) && eq_iterexp(i, j),
        (OptE(None), OptE(None)) => true,
        (OptE(Some(x)), OptE(Some(y))) => eq_exp(x, y),
        (ProjE(x, i), ProjE(y, j)) => eq_exp(x, y) && i == j,
        (CaseE(o, x, c), CaseE(p, y, d)) => o.same(p) && eq_exp(x, y) && c == d,
        (CvtE(x, t, v), CvtE(y, u, w)) => eq_exp(x, y) && t == u && v == w,
        (SubE(x, t, v), SubE(y, u, w)) => eq_exp(x, y) && eq_typ(t, u) && eq_typ(v, w),
        _ => false,
    }
}

fn eq_path(a: &Path, b: &Path) -> bool {
    match (&a.it, &b.it) {
        (RootP, RootP) => true,
        (IdxP(p, x), IdxP(q, y)) => eq_path(p, q) && eq_exp(x, y),
        (SliceP(p, x, v), SliceP(q, y, w)) => eq_path(p, q) && eq_exp(x, y) && eq_exp(v, w),
        (DotP(p, a), DotP(q, b)) => eq_path(p, q) && a.it == b.it,
        _ => false,
    }
}

fn eq_iterexp(a: &IterExp, b: &IterExp) -> bool {
    eq_iter(&a.iter, &b.iter) && eq_list(&a.vars, &b.vars, |(x, e), (y, f)| x.it == y.it && eq_exp(e, f))
}

pub fn eq_sym(a: &Sym, b: &Sym) -> bool {
    match (&a.it, &b.it) {
        (VarG(x, xs), VarG(y, ys)) => x.it == y.it && eq_list(xs, ys, eq_arg),
        (NumG(m), NumG(n)) => m == n,
        (TextG(s), TextG(t)) => s == t,
        (EpsG, EpsG) => true,
        (SeqG(xs), SeqG(ys)) | (AltG(xs), AltG(ys)) => eq_list(xs, ys, eq_sym),
        (RangeG(g, h), RangeG(k, l)) => eq_sym(g, k) && eq_sym(h, l),
        (IterG(g, i), IterG(h, j)) => eq_sym(g, h) && eq_iterexp(i, j),
        (AttrG(x, g), AttrG(y, h)) => eq_exp(x, y) && eq_sym(g, h),
        _ => false,
    }
}

pub fn eq_prem(a: &Prem, b: &Prem) -> bool {
    match (&a.it, &b.it) {
        (RulePr(x, xs, o, e), RulePr(y, ys, p, f)) => {
            x.it == y.it && eq_list(xs, ys, eq_arg) && o.same(p) && eq_exp(e, f)
        }
        (IfPr(e), IfPr(f)) => eq_exp(e, f),
        (IterPr(p, i), IterPr(q, j)) => eq_prem(p, q) && eq_iterexp(i, j),
        (LetPr(ps, x, v), LetPr(qs, y, w)) => eq_list(ps, qs, eq_param) && eq_exp(x, y) && eq_exp(v, w),
        (ElsePr, ElsePr) => true,
        _ => false,
    }
}

pub fn eq_arg(a: &Arg, b: &Arg) -> bool {
    match (&a.it, &b.it) {
        (ExpA(e), ExpA(f)) => eq_exp(e, f),
        (TypA(t), TypA(u)) => eq_typ(t, u),
        (DefA(x), DefA(y)) => x.it == y.it,
        (GramA(g), GramA(h)) => eq_sym(g, h),
        _ => false,
    }
}

pub fn eq_param(a: &Param, b: &Param) -> bool {
    match (&a.it, &b.it) {
        (ExpP(x, t), ExpP(y, u)) => x.it == y.it && eq_typ(t, u),
        (TypP(x), TypP(y)) => x.it == y.it,
        (DefP(x, ps, t), DefP(y, qs, u)) | (GramP(x, ps, t), GramP(y, qs, u)) => {
            x.it == y.it && eq_list(ps, qs, eq_param) && eq_typ(t, u)
        }
        _ => false,
    }
}

// Free names.

/// Names of each sort.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Sets {
    pub typ: BTreeSet<Name>,
    pub rel: BTreeSet<Name>,
    pub var: BTreeSet<Name>,
    pub def: BTreeSet<Name>,
    pub gram: BTreeSet<Name>,
}

impl Sets {
    fn zip(&mut self, o: Sets, f: impl Fn(&mut BTreeSet<Name>, BTreeSet<Name>)) {
        f(&mut self.typ, o.typ);
        f(&mut self.rel, o.rel);
        f(&mut self.var, o.var);
        f(&mut self.def, o.def);
        f(&mut self.gram, o.gram);
    }

    pub fn add(&mut self, o: Sets) {
        self.zip(o, |a, b| a.extend(b));
    }

    pub fn remove(&mut self, o: &Sets) {
        self.zip(o.clone(), |a, b| a.retain(|x| !b.contains(x)));
    }

    pub fn plus(mut self, o: Sets) -> Sets {
        self.add(o);
        self
    }

    pub fn minus(mut self, o: &Sets) -> Sets {
        self.remove(o);
        self
    }

    pub fn is_subset(&self, o: &Sets) -> bool {
        self.typ.is_subset(&o.typ)
            && self.rel.is_subset(&o.rel)
            && self.var.is_subset(&o.var)
            && self.def.is_subset(&o.def)
            && self.gram.is_subset(&o.gram)
    }

    pub fn is_disjoint(&self, o: &Sets) -> bool {
        self.typ.is_disjoint(&o.typ)
            && self.rel.is_disjoint(&o.rel)
            && self.var.is_disjoint(&o.var)
            && self.def.is_disjoint(&o.def)
            && self.gram.is_disjoint(&o.gram)
    }

    pub fn is_empty(&self) -> bool {
        *self == Sets::default()
    }

    /// The name `x` as a variable, unless it is the wildcard.
    pub fn bound_var(x: &Id) -> Sets {
        if &*x.it == "_" { Sets::default() } else { Sets::one_var(x) }
    }

    fn one_var(x: &Id) -> Sets {
        Sets { var: [x.it.clone()].into(), ..Sets::default() }
    }
}

/// The union of what `f` finds in each of `xs`.
pub fn all<'a, T: 'a>(xs: impl IntoIterator<Item = &'a T>, f: impl Fn(&T) -> Sets) -> Sets {
    xs.into_iter().fold(Sets::default(), |s, x| s.plus(f(x)))
}

/// Like `all`, where each element binds names in those after it.
pub fn all_dep<T>(xs: &[T], free: &dyn Fn(&T) -> Sets, bound: &dyn Fn(&T) -> Sets) -> Sets {
    match xs {
        [] => Sets::default(),
        [x, rest @ ..] => free(x).plus(all_dep(rest, free, bound).minus(&bound(x))),
    }
}

pub fn free_iter(it: &Iter) -> Sets {
    match it {
        Iter::ListN(e, _) => free_exp(e),
        _ => Sets::default(),
    }
}

pub fn bound_iter(it: &Iter) -> Sets {
    match it {
        Iter::ListN(_, Some(x)) => Sets::bound_var(x),
        _ => Sets::default(),
    }
}

pub fn free_typ(t: &Typ) -> Sets {
    match &t.it {
        VarT(x, args) => Sets { typ: [x.it.clone()].into(), ..Sets::default() }.plus(free_args(args)),
        BoolT | NumT(_) | TextT => Sets::default(),
        TupT(xts) => all_dep(xts, &|(_, t)| free_typ(t), &|(x, _)| Sets::bound_var(x)),
        IterT(t1, it) => free_typ(t1).plus(free_iter(it)),
    }
}

pub fn bound_typ(t: &Typ) -> Sets {
    match &t.it {
        TupT(xts) => all(xts, |(x, _)| Sets::bound_var(x)),
        _ => Sets::default(),
    }
}

fn free_content(c: &Content) -> Sets {
    let prems = free_prems(&c.prems).minus(&bound_params(&c.quants));
    free_typ(&c.typ).plus(free_params(&c.quants).plus(prems).minus(&bound_typ(&c.typ)))
}

pub fn free_deftyp(dt: &DefTyp) -> Sets {
    match &dt.it {
        AliasT(t) => free_typ(t),
        StructT(tfs) => all(tfs, |tf| free_content(&tf.con)),
        VariantT(tcs) => all(tcs, |tc| free_content(&tc.con)),
    }
}

pub fn free_exp(e: &Exp) -> Sets {
    match &e.it {
        VarE(x) => Sets::one_var(x),
        BoolE(_) | NumE(_) | TextE(_) => Sets::default(),
        SizeE(g) => free_sym(g),
        UnE(_, _, e1) | LiftE(e1) | LenE(e1) | ProjE(e1, _) | TheE(e1) => free_exp(e1),
        DotE(e1, _) | CaseE(_, e1, _) | UncaseE(e1, _) | CvtE(e1, _, _) => free_exp(e1),
        BinE(_, _, e1, e2) | CmpE(_, _, e1, e2) => free_exp(e1).plus(free_exp(e2)),
        IdxE(e1, e2) | CompE(e1, e2) | MemE(e1, e2) | CatE(e1, e2) => free_exp(e1).plus(free_exp(e2)),
        SliceE(e1, e2, e3) => free_exp(e1).plus(free_exp(e2)).plus(free_exp(e3)),
        OptE(eo) => all(eo, free_exp),
        TupE(es) | ListE(es) => all(es, free_exp),
        UpdE(e1, p, e2) | ExtE(e1, p, e2) => free_exp(e1).plus(free_path(p)).plus(free_exp(e2)),
        StrE(efs, _) => all(efs, |(_, e)| free_exp(e)),
        CallE(x, args) => Sets { def: [x.it.clone()].into(), ..Sets::default() }.plus(free_args(args)),
        IterE(e1, ite) => free_exp(e1).minus(&bound_iterexp(ite)).plus(free_iterexp(ite)),
        SubE(e1, t1, t2) => free_exp(e1).plus(free_typ(t1)).plus(free_typ(t2)),
    }
}

pub fn free_path(p: &Path) -> Sets {
    match &p.it {
        RootP => Sets::default(),
        IdxP(p1, e) => free_path(p1).plus(free_exp(e)),
        SliceP(p1, e1, e2) => free_path(p1).plus(free_exp(e1)).plus(free_exp(e2)),
        DotP(p1, _) => free_path(p1),
    }
}

pub fn free_iterexp(ite: &IterExp) -> Sets {
    free_iter(&ite.iter).plus(all(&ite.vars, |(_, e)| free_exp(e)))
}

pub fn bound_iterexp(ite: &IterExp) -> Sets {
    bound_iter(&ite.iter).plus(all(&ite.vars, |(x, _)| Sets::bound_var(x)))
}

pub fn free_sym(g: &Sym) -> Sets {
    match &g.it {
        VarG(x, args) => Sets { gram: [x.it.clone()].into(), ..Sets::default() }.plus(free_args(args)),
        NumG(_) | TextG(_) | EpsG => Sets::default(),
        SeqG(gs) | AltG(gs) => all(gs, free_sym),
        RangeG(g1, g2) => free_sym(g1).plus(free_sym(g2)),
        IterG(g1, ite) => free_sym(g1).minus(&bound_iterexp(ite)).plus(free_iterexp(ite)),
        AttrG(e, g1) => free_exp(e).plus(free_sym(g1)),
    }
}

pub fn free_prem(p: &Prem) -> Sets {
    match &p.it {
        RulePr(x, args, _, e) => {
            Sets { rel: [x.it.clone()].into(), ..Sets::default() }.plus(free_args(args)).plus(free_exp(e))
        }
        IfPr(e) => free_exp(e),
        LetPr(qs, e1, e2) => free_exp(e1).minus(&bound_params(qs)).plus(free_exp(e2)),
        ElsePr => Sets::default(),
        IterPr(p1, ite) => free_prem(p1).minus(&bound_iterexp(ite)).plus(free_iterexp(ite)),
    }
}

pub fn bound_prem(p: &Prem) -> Sets {
    match &p.it {
        LetPr(qs, _, _) => bound_params(qs),
        IterPr(p1, ite) => all(&bound_prem(p1).var, |x| match ite.vars.iter().find(|(y, _)| y.it == *x) {
            None => Sets { var: [x.clone()].into(), ..Sets::default() },
            Some((_, e)) => free_exp(e),
        }),
        _ => Sets::default(),
    }
}

pub fn free_prems(ps: &[Prem]) -> Sets {
    all_dep(ps, &free_prem, &bound_prem)
}

pub fn free_arg(a: &Arg) -> Sets {
    match &a.it {
        ExpA(e) => free_exp(e),
        TypA(t) => free_typ(t),
        DefA(x) => Sets { def: [x.it.clone()].into(), ..Sets::default() },
        GramA(g) => free_sym(g),
    }
}

pub fn free_args(args: &[Arg]) -> Sets {
    all(args, free_arg)
}

pub fn free_param(p: &Param) -> Sets {
    match &p.it {
        ExpP(_, t) => free_typ(t),
        TypP(_) => Sets::default(),
        DefP(_, ps, t) | GramP(_, ps, t) => free_params(ps).plus(free_typ(t).minus(&bound_params(ps))),
    }
}

pub fn bound_param(p: &Param) -> Sets {
    let one =
        |x: &Id| -> BTreeSet<Name> { if &*x.it == "_" { BTreeSet::new() } else { [x.it.clone()].into() } };
    match &p.it {
        ExpP(x, _) => Sets { var: one(x), ..Sets::default() },
        TypP(x) => Sets { typ: one(x), ..Sets::default() },
        DefP(x, ..) => Sets { def: one(x), ..Sets::default() },
        GramP(x, ..) => Sets { gram: one(x), ..Sets::default() },
    }
}

pub fn free_params(ps: &[Param]) -> Sets {
    all_dep(ps, &free_param, &bound_param)
}

pub fn bound_params(ps: &[Param]) -> Sets {
    all(ps, bound_param)
}

pub fn free_prod(p: &Prod) -> Sets {
    let body = free_sym(&p.sym).plus(free_exp(&p.exp)).plus(free_prems(&p.prems));
    free_params(&p.quants).plus(body.minus(&bound_params(&p.quants)))
}

pub fn free_def(d: &Def) -> Sets {
    match &d.it {
        TypD(_, ps, insts) => {
            let insts = all(insts, |i| {
                let body = free_args(&i.args).plus(free_deftyp(&i.typ));
                free_params(&i.quants).plus(body.minus(&bound_params(&i.quants)))
            });
            free_params(ps).plus(insts.minus(&bound_params(ps)))
        }
        RelD(_, ps, _, t, rules) => {
            let rules = all(rules, |r| {
                let body = free_exp(&r.exp).plus(free_prems(&r.prems));
                free_params(&r.quants).plus(body.minus(&bound_params(&r.quants)))
            });
            free_params(ps).plus(free_typ(t).plus(rules).minus(&bound_params(ps)))
        }
        DecD(_, ps, t, clauses) => {
            let clauses = all(clauses, |c| {
                let body = free_args(&c.args).plus(free_exp(&c.exp)).plus(free_prems(&c.prems));
                free_params(&c.quants).plus(body.minus(&bound_params(&c.quants)))
            });
            free_params(ps).plus(free_typ(t).plus(clauses).minus(&bound_params(ps)))
        }
        GramD(_, ps, t, prods, _) => {
            let prods = all(prods, free_prod);
            free_params(ps).plus(free_typ(t).plus(prods).minus(&bound_params(ps)))
        }
        RecD(ds) => all(ds, free_def),
        HintD(sort, x, _) => {
            let x: BTreeSet<Name> = [x.it.clone()].into();
            match sort {
                HintSort::Typ => Sets { typ: x, ..Sets::default() },
                HintSort::Rel | HintSort::Rule(_) => Sets { rel: x, ..Sets::default() },
                HintSort::Dec => Sets { def: x, ..Sets::default() },
                HintSort::Gram => Sets { gram: x, ..Sets::default() },
            }
        }
    }
}

/// The names a definition defines.
pub fn bound_def(d: &Def) -> Sets {
    let one = |x: &Id| -> BTreeSet<Name> { [x.it.clone()].into() };
    match &d.it {
        TypD(x, ..) => Sets { typ: one(x), ..Sets::default() },
        RelD(x, ..) => Sets { rel: one(x), ..Sets::default() },
        DecD(x, ..) => Sets { def: one(x), ..Sets::default() },
        GramD(x, ..) => Sets { gram: one(x), ..Sets::default() },
        RecD(ds) => all(ds, bound_def),
        HintD(..) => Sets::default(),
    }
}

pub type Map<T> = BTreeMap<Name, T>;
