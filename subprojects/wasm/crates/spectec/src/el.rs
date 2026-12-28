//! The external language: SpecTec as it is written, and the conversions between its classes.

pub use crate::atom::{Atom, AtomK};
use crate::int::Z;
pub use crate::num::*;
pub use crate::source::*;
use std::cell::RefCell;
use std::rc::Rc;

/// An element of a list that keeps the line breaks the author put between its elements.
#[derive(Clone, Debug)]
pub enum Nl<T> {
    Nl,
    Elem(T),
}

pub type NlList<T> = Vec<Nl<T>>;

pub fn elems<T>(xs: &[Nl<T>]) -> impl DoubleEndedIterator<Item = &T> {
    xs.iter().filter_map(|x| match x {
        Nl::Nl => None,
        Nl::Elem(x) => Some(x),
    })
}

pub fn map_nl<T, U>(xs: &[Nl<T>], mut f: impl FnMut(&T) -> U) -> NlList<U> {
    xs.iter()
        .map(|x| match x {
            Nl::Nl => Nl::Nl,
            Nl::Elem(x) => Nl::Elem(f(x)),
        })
        .collect()
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dots {
    Dots,
    NoDots,
}

#[derive(Clone, Debug)]
pub enum Iter {
    Opt,
    List,
    List1,
    ListN(Exp, Option<Id>),
}

pub type Typ = P<TypK>;

#[derive(Clone, Debug)]
pub enum TypK {
    VarT(Id, Vec<Arg>),
    BoolT,
    NumT(NumTyp),
    TextT,
    ParenT(Typ),
    TupT(Vec<Typ>),
    IterT(Typ, Iter),
    // The forms below are only allowed in type definitions.
    StrT(Dots, NlList<Typ>, NlList<TypField>, Dots),
    CaseT(Dots, NlList<Typ>, NlList<TypCase>, Dots),
    ConT(TypCon),
    RangeT(NlList<(Exp, Option<Exp>)>),
    AtomT(Atom),
    SeqT(Vec<Typ>),
    InfixT(Typ, Atom, Typ),
    BrackT(Atom, Typ, Atom),
}

/// A field of a record: its atom, its type and what it must satisfy.
#[derive(Clone, Debug)]
pub struct TypField {
    pub atom: Atom,
    pub con: TypCon,
}

/// A case of a variant, with the atom it is known by.
pub type TypCase = TypField;

#[derive(Clone, Debug)]
pub struct TypCon {
    pub typ: Typ,
    pub prems: NlList<Prem>,
    pub hints: Vec<Hint>,
}

/// How a number is written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NumOp {
    Dec,
    Hex,
    Char,
    Atom,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Hole {
    Num(usize),
    Next,
    Rest,
    None,
}

pub type Exp = P<ExpK>;

#[derive(Clone, Debug)]
pub enum ExpK {
    VarE(Id, Vec<Arg>),
    AtomE(Atom),
    BoolE(bool),
    NumE(NumOp, Z),
    TextE(Bytes),
    CvtE(Exp, NumTyp),
    UnE(UnOp, Exp),
    BinE(Exp, BinOp, Exp),
    CmpE(Exp, CmpOp, Exp),
    EpsE,
    SeqE(Vec<Exp>),
    ListE(Vec<Exp>),
    IdxE(Exp, Exp),
    SliceE(Exp, Exp, Exp),
    UpdE(Exp, Path, Exp),
    ExtE(Exp, Path, Exp),
    StrE(NlList<(Atom, Exp)>),
    DotE(Exp, Atom),
    CommaE(Exp, Exp),
    CatE(Exp, Exp),
    MemE(Exp, Exp),
    LenE(Exp),
    SizeE(Id),
    ParenE(Exp),
    TupE(Vec<Exp>),
    InfixE(Exp, Atom, Exp),
    BrackE(Atom, Exp, Atom),
    CallE(Id, Vec<Arg>),
    IterE(Exp, Iter),
    TypE(Exp, Typ),
    ArithE(Exp),
    HoleE(Hole),
    FuseE(Exp, Exp),
    UnparenE(Exp),
    LatexE(String),
}

pub type Path = P<PathK>;

#[derive(Clone, Debug)]
pub enum PathK {
    RootP,
    IdxP(Path, Exp),
    SliceP(Path, Exp, Exp),
    DotP(Path, Atom),
}

pub type Sym = P<SymK>;

#[derive(Clone, Debug)]
pub enum SymK {
    VarG(Id, Vec<Arg>),
    NumG(NumOp, Z),
    TextG(Bytes),
    EpsG,
    SeqG(NlList<Sym>),
    AltG(NlList<Sym>),
    RangeG(Sym, Sym),
    ParenG(Sym),
    TupG(Vec<Sym>),
    IterG(Sym, Iter),
    ArithG(Exp),
    AttrG(Exp, Sym),
    FuseG(Sym, Sym),
    UnparenG(Sym),
}

pub type Prod = P<ProdK>;

#[derive(Clone, Debug)]
pub enum ProdK {
    SynthP(Sym, Exp, NlList<Prem>),
    RangeP(Sym, Exp, Sym, Exp),
    EquivP(Sym, Sym, NlList<Prem>),
}

#[derive(Clone, Debug)]
pub struct Gram {
    pub dots1: Dots,
    pub prods: NlList<Prod>,
    pub dots2: Dots,
    pub at: Region,
}

pub type Param = P<ParamK>;

#[derive(Clone, Debug)]
pub enum ParamK {
    ExpP(Id, Typ),
    TypP(Id),
    GramP(Id, Vec<Param>, Typ),
    DefP(Id, Vec<Param>, Typ),
}

/// An argument. What sort it has can depend on the parameter it is for, so that elaboration
/// replaces its content.
#[derive(Debug)]
pub struct ArgN {
    pub it: RefCell<ArgK>,
    pub at: Region,
}

pub type Arg = Rc<ArgN>;

#[derive(Clone, Debug)]
pub enum ArgK {
    ExpA(Exp),
    TypA(Typ),
    GramA(Sym),
    DefA(Id),
}

pub type Prem = P<PremK>;

#[derive(Clone, Debug)]
pub enum PremK {
    VarPr(Id, Typ),
    RulePr(Id, Vec<Arg>, Exp),
    IfPr(Exp),
    ElsePr,
    IterPr(Prem, Iter),
}

pub type Def = P<DefK>;

#[derive(Clone, Debug)]
pub enum DefK {
    FamD(Id, Vec<Param>, Vec<Hint>),
    TypD(Id, Id, Vec<Arg>, Typ, Vec<Hint>),
    GramD(Id, Id, Vec<Param>, Typ, Gram, Vec<Hint>),
    RelD(Id, Vec<Param>, Typ, Vec<Hint>),
    RuleD(Id, Vec<Param>, Id, Exp, NlList<Prem>, Vec<Hint>),
    VarD(Id, Typ, Vec<Hint>),
    DecD(Id, Vec<Param>, Typ, Vec<Hint>),
    DefD(Id, Vec<Arg>, Exp, NlList<Prem>),
    SepD,
    HintD(HintDef),
}

pub type HintDef = P<HintDefK>;

#[derive(Clone, Debug)]
pub enum HintDefK {
    AtomH(Id, Atom, Vec<Hint>),
    TypH(Id, Id, Vec<Hint>),
    GramH(Id, Id, Vec<Hint>),
    RelH(Id, Vec<Hint>),
    RuleH(Id, Id, Vec<Hint>),
    VarH(Id, Vec<Hint>),
    DecH(Id, Vec<Hint>),
}

#[derive(Clone, Debug)]
pub struct Hint {
    pub id: Id,
    pub exp: Exp,
}

// Conversions.

use ArgK::*;
use ExpK::*;
use ParamK::*;
use SymK::*;
use TypK::*;

/// The name without what tells variables of one type apart: `x_1` and `x'` are variables like
/// `x`. Trailing underscores stay.
pub fn strip_var_suffix(x: &Id) -> Id {
    let s = &x.it;
    let cut = match (s.find('_'), s.find('\'')) {
        (None, None) => return x.clone(),
        (Some(n), None) if s[n..].bytes().all(|c| c == b'_') => return x.clone(),
        (a, b) => a.unwrap_or(s.len()).min(b.unwrap_or(s.len())),
    };
    id(&s[..cut], x.at)
}

pub fn strip_var_sub(x: &Id) -> Id {
    id(x.it.trim_end_matches('_'), x.at)
}

pub fn arg(it: ArgK, at: Region) -> Arg {
    Rc::new(ArgN { it: RefCell::new(it), at })
}

pub fn arg_of_exp(e: &Exp) -> Arg {
    arg(ExpA(e.clone()), e.at)
}

pub fn typ_of_varid(x: &Id) -> Typ {
    let t = match &*x.it {
        "bool" => BoolT,
        "nat" => NumT(NumTyp::Nat),
        "int" => NumT(NumTyp::Int),
        "rat" => NumT(NumTyp::Rat),
        "real" => NumT(NumTyp::Real),
        "text" => TextT,
        _ => VarT(x.clone(), vec![]),
    };
    ph(t, x.at)
}

pub fn varid_of_typ(t: &Typ) -> Id {
    match &t.it {
        VarT(x, args) if args.is_empty() => id(&x.it, t.at),
        BoolT => id("bool", t.at),
        NumT(n) => id(n.text(), t.at),
        TextT => id("text", t.at),
        ParenT(t1) => id(&varid_of_typ(t1).it, t.at),
        _ => id("_", t.at),
    }
}

/// `x(e)` read as a sequence, when nothing is between the name and the parenthesis.
fn as_application(es: &[Exp]) -> Option<(Id, Vec<Arg>)> {
    let [f, a] = es else { return None };
    if f.at.right != a.at.left {
        return None;
    }
    let x = match &f.it {
        VarE(x, args) if args.is_empty() => x.clone(),
        AtomE(a) => match &a.it {
            AtomK::Atom(s) => Id { it: s.clone(), at: a.at },
            _ => return None,
        },
        _ => return None,
    };
    match &a.it {
        ParenE(e) => Some((x, vec![arg_of_exp(e)])),
        TupE(es) => Some((x, es.iter().map(arg_of_exp).collect())),
        _ => None,
    }
}

pub fn typ_of_exp(e: &Exp) -> Result<Typ, Error> {
    let t = match &e.it {
        VarE(x, args) if args.is_empty() => return Ok(ph_like(typ_of_varid(x), e.at)),
        VarE(x, args) => VarT(x.clone(), args.clone()),
        ParenE(e1) => ParenT(typ_of_exp(e1)?),
        TupE(es) => TupT(es.iter().map(typ_of_exp).collect::<Result<_, _>>()?),
        IterE(e1, it) => IterT(typ_of_exp(e1)?, it.clone()),
        StrE(efs) => {
            let mut tfs = Vec::new();
            for ef in efs {
                tfs.push(match ef {
                    Nl::Nl => Nl::Nl,
                    Nl::Elem((atom, e)) => Nl::Elem(TypField {
                        atom: atom.clone(),
                        con: TypCon { typ: typ_of_exp(e)?, prems: vec![], hints: vec![] },
                    }),
                });
            }
            StrT(Dots::NoDots, vec![], tfs, Dots::NoDots)
        }
        AtomE(a) => AtomT(a.clone()),
        SeqE(es) => match as_application(es) {
            Some((x, args)) => VarT(x, args),
            None => SeqT(es.iter().map(typ_of_exp).collect::<Result<_, _>>()?),
        },
        InfixE(e1, a, e2) => InfixT(typ_of_exp(e1)?, a.clone(), typ_of_exp(e2)?),
        BrackE(l, e1, r) => BrackT(l.clone(), typ_of_exp(e1)?, r.clone()),
        _ => return error(e.at, "syntax error: malformed type"),
    };
    Ok(ph(t, e.at))
}

/// `t` with the region `at`.
fn ph_like(t: Typ, at: Region) -> Typ {
    match Rc::try_unwrap(t) {
        Ok(t) => ph(t.it, at),
        Err(_) => unreachable!("a type just made"),
    }
}

pub fn exp_of_typ(t: &Typ) -> Result<Exp, Error> {
    let e = match &t.it {
        VarT(x, args) => VarE(x.clone(), args.clone()),
        BoolT | NumT(_) | TextT => VarE(varid_of_typ(t), vec![]),
        ParenT(t1) => ParenE(exp_of_typ(t1)?),
        TupT(ts) => TupE(ts.iter().map(exp_of_typ).collect::<Result<_, _>>()?),
        IterT(t1, it) => IterE(exp_of_typ(t1)?, it.clone()),
        StrT(Dots::NoDots, ts, tfs, Dots::NoDots) if ts.is_empty() => {
            let mut efs = Vec::new();
            for tf in tfs {
                efs.push(match tf {
                    Nl::Nl => Nl::Nl,
                    Nl::Elem(tf) => Nl::Elem((tf.atom.clone(), exp_of_typ(&tf.con.typ)?)),
                });
            }
            StrE(efs)
        }
        AtomT(a) => AtomE(a.clone()),
        SeqT(ts) => SeqE(ts.iter().map(exp_of_typ).collect::<Result<_, _>>()?),
        InfixT(t1, a, t2) => InfixE(exp_of_typ(t1)?, a.clone(), exp_of_typ(t2)?),
        BrackT(l, t1, r) => BrackE(l.clone(), exp_of_typ(t1)?, r.clone()),
        StrT(..) | CaseT(..) | ConT(_) | RangeT(_) => {
            return error(t.at, "syntax error: malformed expression");
        }
    };
    Ok(ph(e, t.at))
}

pub fn sym_of_exp(e: &Exp) -> Result<Sym, Error> {
    let g = match &e.it {
        VarE(x, args) => VarG(x.clone(), args.clone()),
        AtomE(Atom { it: AtomK::Atom(s), .. }) => VarG(Id { it: s.clone(), at: e.at }, vec![]),
        NumE(op, n) => NumG(*op, n.clone()),
        TextE(s) => TextG(s.clone()),
        EpsE => EpsG,
        SeqE(es) => match as_application(es) {
            Some((x, args)) => VarG(x, args),
            None => {
                let gs = es.iter().map(|e| Ok(Nl::Elem(sym_of_exp(e)?)));
                SeqG(gs.collect::<Result<_, Error>>()?)
            }
        },
        ParenE(e1) => ParenG(sym_of_exp(e1)?),
        TupE(es) => TupG(es.iter().map(sym_of_exp).collect::<Result<_, _>>()?),
        IterE(e1, it) => IterG(sym_of_exp(e1)?, it.clone()),
        TypE(e1, t) => AttrG(e1.clone(), sym_of_exp(&exp_of_typ(t)?)?),
        FuseE(e1, e2) => FuseG(sym_of_exp(e1)?, sym_of_exp(e2)?),
        UnparenE(e1) => UnparenG(sym_of_exp(e1)?),
        ArithE(e1) => ArithG(e1.clone()),
        _ => ArithG(e.clone()),
    };
    Ok(ph(g, e.at))
}

pub fn exp_of_sym(g: &Sym) -> Result<Exp, Error> {
    let e = match &g.it {
        VarG(x, args) => VarE(x.clone(), args.clone()),
        NumG(op, n) => NumE(*op, n.clone()),
        TextG(s) => TextE(s.clone()),
        EpsG => EpsE,
        SeqG(gs) => SeqE(elems(gs).map(exp_of_sym).collect::<Result<_, _>>()?),
        ParenG(g1) => ParenE(exp_of_sym(g1)?),
        TupG(gs) => TupE(gs.iter().map(exp_of_sym).collect::<Result<_, _>>()?),
        IterG(g1, it) => IterE(exp_of_sym(g1)?, it.clone()),
        ArithG(e) => ArithE(e.clone()),
        AttrG(e, g2) => TypE(e.clone(), typ_of_exp(&exp_of_sym(g2)?)?),
        FuseG(g1, g2) => FuseE(exp_of_sym(g1)?, exp_of_sym(g2)?),
        UnparenG(g1) => UnparenE(exp_of_sym(g1)?),
        AltG(_) | RangeG(..) => return error(g.at, "syntax error: malformed expression"),
    };
    Ok(ph(e, g.at))
}

/// A parameter written like an argument, as in the declaration of a function.
pub fn param_of_arg(a: &Arg) -> Result<Param, Error> {
    let bare = |e: &Exp| match &e.it {
        VarE(x, args) if args.is_empty() => Some(x.clone()),
        _ => None,
    };
    let malformed = || error(a.at, "syntax error: malformed parameter");
    let p = match &*a.it.borrow() {
        ExpA(e) => match &e.it {
            VarE(x, args) => {
                let e1 = ph(VarE(strip_var_suffix(x), args.clone()), e.at);
                ExpP(x.clone(), typ_of_exp(&e1)?)
            }
            TypE(e1, t) => match (&e1.it, bare(e1)) {
                (_, Some(x)) => ExpP(x, t.clone()),
                (CallE(x, args), _) => {
                    let ps = args.iter().map(param_of_arg).collect::<Result<_, _>>()?;
                    DefP(x.clone(), ps, t.clone())
                }
                _ => ExpP(id("_", e.at), typ_of_exp(e)?),
            },
            _ => ExpP(id("_", e.at), typ_of_exp(e)?),
        },
        TypA(t) => match &t.it {
            VarT(x, args) if args.is_empty() => {
                if x.it != strip_var_suffix(x).it {
                    let msg = "syntax error: invalid identifier suffix in binding position";
                    return error(x.at, msg);
                }
                TypP(x.clone())
            }
            _ => return malformed(),
        },
        GramA(g) => match &g.it {
            AttrG(e, g) => match bare(e) {
                Some(x) => GramP(x, vec![], typ_of_exp(&exp_of_sym(g)?)?),
                None => return malformed(),
            },
            _ => return malformed(),
        },
        DefA(_) => return malformed(),
    };
    Ok(ph(p, a.at))
}

pub fn arg_of_param(p: &Param) -> Arg {
    let a = match &p.it {
        ExpP(x, _) => ExpA(ph(VarE(x.clone(), vec![]), x.at)),
        TypP(x) => TypA(ph(VarT(x.clone(), vec![]), x.at)),
        GramP(x, ..) => GramA(ph(VarG(x.clone(), vec![]), x.at)),
        DefP(x, ..) => DefA(x.clone()),
    };
    arg(a, p.at)
}

// The atoms and the names of types in a phrase, in order.

#[derive(Clone, Copy)]
pub enum Part<'a> {
    Atom(&'a Atom),
    Typ(&'a Id),
}

type Visit<'a> = &'a mut dyn FnMut(Part);

pub fn visit_exp(e: &Exp, f: Visit) {
    match &e.it {
        VarE(_, args) | CallE(_, args) => args.iter().for_each(|a| visit_arg(a, f)),
        BoolE(_) | NumE(..) | TextE(_) | EpsE | HoleE(_) | LatexE(_) | SizeE(_) => {}
        AtomE(a) => f(Part::Atom(a)),
        CvtE(e1, _) | UnE(_, e1) | LenE(e1) | ArithE(e1) | ParenE(e1) | UnparenE(e1) => {
            visit_exp(e1, f);
        }
        DotE(e1, a) => {
            visit_exp(e1, f);
            f(Part::Atom(a));
        }
        BinE(e1, _, e2) | CmpE(e1, _, e2) => {
            visit_exp(e1, f);
            visit_exp(e2, f);
        }
        IdxE(e1, e2) | CommaE(e1, e2) | CatE(e1, e2) | MemE(e1, e2) | FuseE(e1, e2) => {
            visit_exp(e1, f);
            visit_exp(e2, f);
        }
        SliceE(e1, e2, e3) => [e1, e2, e3].into_iter().for_each(|e| visit_exp(e, f)),
        SeqE(es) | ListE(es) | TupE(es) => es.iter().for_each(|e| visit_exp(e, f)),
        UpdE(e1, p, e2) | ExtE(e1, p, e2) => {
            visit_exp(e1, f);
            visit_path(p, f);
            visit_exp(e2, f);
        }
        StrE(efs) => elems(efs).for_each(|(a, e)| {
            f(Part::Atom(a));
            visit_exp(e, f);
        }),
        IterE(e1, it) => {
            visit_exp(e1, f);
            visit_iter(it, f);
        }
        TypE(e1, t) => {
            visit_exp(e1, f);
            visit_typ(t, f);
        }
        InfixE(e1, a, e2) => {
            visit_exp(e1, f);
            f(Part::Atom(a));
            visit_exp(e2, f);
        }
        BrackE(l, e1, r) => {
            f(Part::Atom(l));
            visit_exp(e1, f);
            f(Part::Atom(r));
        }
    }
}

fn visit_iter(it: &Iter, f: Visit) {
    if let Iter::ListN(e, _) = it {
        visit_exp(e, f);
    }
}

fn visit_path(p: &Path, f: Visit) {
    match &p.it {
        PathK::RootP => {}
        PathK::IdxP(p1, e) => {
            visit_path(p1, f);
            visit_exp(e, f);
        }
        PathK::SliceP(p1, e1, e2) => {
            visit_path(p1, f);
            visit_exp(e1, f);
            visit_exp(e2, f);
        }
        PathK::DotP(p1, a) => {
            visit_path(p1, f);
            f(Part::Atom(a));
        }
    }
}

fn visit_arg(a: &Arg, f: Visit) {
    match &*a.it.borrow() {
        ExpA(e) => visit_exp(e, f),
        TypA(t) => visit_typ(t, f),
        GramA(g) => visit_sym(g, f),
        DefA(_) => {}
    }
}

fn visit_sym(g: &Sym, f: Visit) {
    match &g.it {
        VarG(_, args) => args.iter().for_each(|a| visit_arg(a, f)),
        NumG(..) | TextG(_) | EpsG => {}
        SeqG(gs) | AltG(gs) => elems(gs).for_each(|g| visit_sym(g, f)),
        RangeG(g1, g2) | FuseG(g1, g2) => {
            visit_sym(g1, f);
            visit_sym(g2, f);
        }
        ParenG(g1) | UnparenG(g1) => visit_sym(g1, f),
        TupG(gs) => gs.iter().for_each(|g| visit_sym(g, f)),
        IterG(g1, it) => {
            visit_sym(g1, f);
            visit_iter(it, f);
        }
        ArithG(e) => visit_exp(e, f),
        AttrG(e, g1) => {
            visit_exp(e, f);
            visit_sym(g1, f);
        }
    }
}

fn visit_prem(p: &Prem, f: Visit) {
    match &p.it {
        PremK::VarPr(_, t) => visit_typ(t, f),
        PremK::RulePr(_, args, e) => {
            args.iter().for_each(|a| visit_arg(a, f));
            visit_exp(e, f);
        }
        PremK::IfPr(e) => visit_exp(e, f),
        PremK::ElsePr => {}
        PremK::IterPr(p1, it) => {
            visit_prem(p1, f);
            visit_iter(it, f);
        }
    }
}

pub fn visit_typ(t: &Typ, f: Visit) {
    let con = |c: &TypCon, f: Visit| {
        visit_typ(&c.typ, f);
        elems(&c.prems).for_each(|p| visit_prem(p, f));
    };
    match &t.it {
        VarT(x, args) => {
            f(Part::Typ(x));
            args.iter().for_each(|a| visit_arg(a, f));
        }
        BoolT | NumT(_) | TextT => {}
        ParenT(t1) => visit_typ(t1, f),
        TupT(ts) | SeqT(ts) => ts.iter().for_each(|t| visit_typ(t, f)),
        IterT(t1, it) => {
            visit_typ(t1, f);
            visit_iter(it, f);
        }
        StrT(_, ts, tfs, _) | CaseT(_, ts, tfs, _) => {
            elems(ts).for_each(|t| visit_typ(t, f));
            elems(tfs).for_each(|tf| {
                f(Part::Atom(&tf.atom));
                con(&tf.con, f);
            });
        }
        ConT(c) => con(c, f),
        RangeT(tes) => elems(tes).for_each(|(e1, e2)| {
            visit_exp(e1, f);
            e2.iter().for_each(|e| visit_exp(e, f));
        }),
        AtomT(a) => f(Part::Atom(a)),
        InfixT(t1, a, t2) => {
            visit_typ(t1, f);
            f(Part::Atom(a));
            visit_typ(t2, f);
        }
        BrackT(l, t1, r) => {
            f(Part::Atom(l));
            visit_typ(t1, f);
            f(Part::Atom(r));
        }
    }
}
