//! What is known about each name.

use crate::el::{Dots, strip_var_sub};
use crate::il::*;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::rc::Rc;

/// What is known about a syntax type.
#[derive(Clone, Debug, PartialEq)]
pub enum Kind {
    /// Declared further on: an alias or notation.
    Transp,
    /// Declared further on, a record or a variant; or a type parameter.
    Opaque,
    /// Defined by the fragments named, and whether more follow.
    Defined(Vec<Name>, Dots),
    /// A family of types, one for each pattern of arguments.
    Family,
}

#[derive(Clone, Debug)]
pub struct TypEntry {
    pub at: Region,
    pub params: Vec<Param>,
    pub kind: Kind,
    pub insts: Vec<Inst>,
}

#[derive(Clone, Debug)]
pub struct DefEntry {
    pub at: Region,
    pub params: Vec<Param>,
    pub typ: Typ,
    pub clauses: Vec<Clause>,
}

#[derive(Clone, Debug)]
pub struct GramEntry {
    pub at: Region,
    pub params: Vec<Param>,
    pub typ: Typ,
    pub prods: Vec<Prod>,
    pub abbrevs: Vec<Abbrev>,
    pub fragments: Vec<Name>,
    pub dots: Option<Dots>,
}

pub type Notation = Mix<(Id, Typ)>;

#[derive(Clone, Debug)]
pub struct RelEntry {
    pub at: Region,
    pub params: Vec<Param>,
    pub typ: Typ,
    pub rules: Vec<Rule>,
    pub op: Mixop,
    pub not: Rc<Notation>,
}

pub type VarMap = Rc<Map<(Region, Typ)>>;

#[derive(Clone, Debug, Default)]
pub struct Env {
    /// The types of variables by their names, for variables that are not bound.
    pub gvars: VarMap,
    pub vars: VarMap,
    pub typs: Rc<Map<Rc<TypEntry>>>,
    pub rels: Rc<Map<Rc<RelEntry>>>,
    pub defs: Rc<Map<Rc<DefEntry>>>,
    pub grams: Rc<Map<Rc<GramEntry>>>,
    /// Atoms that are types of their own, as in `MUT?`.
    pub atoms: Rc<Map<Atom>>,
    /// Whether `+-` or `-+` was seen.
    pub pm: bool,
    /// Whether the evaluator goes no further where an earlier clause may apply. Otherwise a later one that applies gives
    /// the result, as if the clauses always agreed (the official tool's `assume_coherent_matches`).
    pub strict: bool,
    /// What the evaluator does, where somebody asks.
    pub trace: Option<Rc<Trace>>,
}

/// What became of a clause whose patterns match.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub enum Outcome {
    #[default]
    Taken,
    /// Its conditions do not hold.
    False,
    /// Something in its conditions is undefined.
    Undefined,
}

/// A function and its arguments, with the result, which is undefined where the second part of that is `false`.
type Kept = (Name, Vec<Arg>, (Exp, bool));

/// What calls gave. A changed function only makes a difference to those that use it, so the others need not be computed again.
#[derive(Debug, Default)]
pub struct Memo {
    /// By a hash of the function and its arguments.
    calls: HashMap<u64, Vec<Kept>>,
    /// Whether calls are kept, and the functions that are not the same all the time, whose calls are not.
    pub is_on: bool,
    pub changed: Rc<BTreeSet<Name>>,
}

impl Memo {
    pub fn clear(&mut self) {
        self.calls.clear();
    }

    /// The place of a call, if it is one that is kept.
    pub(crate) fn place(&self, x: &Id, args: &[Arg]) -> Option<u64> {
        if !self.is_on || self.changed.contains(&x.it) {
            return None;
        }
        let mut hash = DefaultHasher::new();
        x.it.hash(&mut hash);
        for a in args {
            match &a.it {
                ExpA(e) if crate::eval::is_value(e) => hash_value(e, &mut hash),
                DefA(y) if !self.changed.contains(&y.it) => y.it.hash(&mut hash),
                TypA(_) => {}
                _ => return None,
            }
        }
        Some(hash.finish())
    }

    pub(crate) fn find(&self, place: u64, x: &Id, args: &[Arg]) -> Option<(Exp, bool)> {
        let same = |(y, others, _): &&Kept| {
            *y == x.it && others.len() == args.len() && others.iter().zip(args).all(|(a, b)| eq_arg(a, b))
        };
        self.calls.get(&place)?.iter().find(same).map(|(.., result)| result.clone())
    }

    pub(crate) fn keep(&mut self, place: u64, x: &Id, args: Vec<Arg>, result: (Exp, bool)) {
        self.calls.entry(place).or_default().push((x.it.clone(), args, result));
    }
}

/// What tells most values apart; `eq_exp` tells the others.
fn hash_value(e: &Exp, hash: &mut DefaultHasher) {
    match &e.it {
        BoolE(b) => b.hash(hash),
        NumE(n) => n.hash(hash),
        TextE(t) => t.hash(hash),
        ListE(es) | TupE(es) => {
            es.len().hash(hash);
            es.iter().for_each(|e| hash_value(e, hash));
        }
        OptE(e) => {
            e.is_some().hash(hash);
            e.iter().for_each(|e| hash_value(e, hash));
        }
        CaseE(_, e, _) | SubE(e, ..) => hash_value(e, hash),
        StrE(fields, _) => fields.iter().for_each(|(_, e)| hash_value(e, hash)),
        _ => {}
    }
}

/// What the evaluator did.
#[derive(Debug, Default)]
pub struct Trace {
    pub memo: RefCell<Memo>,
    /// How many expressions it reduced, and after how many it stops with an error, if not 0.
    pub steps: Cell<u64>,
    pub limit: Cell<u64>,
    /// The clauses that it came to, by the function and their places, and what became of them.
    pub outcomes: RefCell<BTreeSet<(Name, usize, Outcome)>>,
    /// Whether there was something that is too large to compute: then what is not a value is not undefined.
    pub too_large: Cell<bool>,
    /// The longest sequence that it computes, if not 0, where the official tool computes any.
    pub longest: Cell<usize>,
    /// Why the last premise failed.
    pub(crate) why: Cell<Outcome>,
    /// The values of constants that have no clauses, by their names: what the source leaves to whoever uses it.
    pub choices: RefCell<Map<Exp>>,
}

pub fn undeclared<T>(x: &Id, what: &str) -> Result<T, Error> {
    error(x.at, format!("type error: undeclared {what} `{}`", x.it))
}

pub fn duplicate<T>(x: &Id, what: &str) -> Result<T, Error> {
    error(x.at, format!("type error: duplicate declaration for {what} `{}`", x.it))
}

/// Adds a name that must be new; the wildcard is no name.
pub fn bind<T: Clone>(map: &mut Rc<Map<T>>, what: &str, x: &Id, t: T) -> Result<(), Error> {
    if &*x.it == "_" {
        return Ok(());
    }
    if map.contains_key(&x.it) {
        return duplicate(x, what);
    }
    Rc::make_mut(map).insert(x.it.clone(), t);
    Ok(())
}

pub fn rebind<T: Clone>(map: &mut Rc<Map<T>>, x: &Id, t: T) {
    let old = Rc::make_mut(map).insert(x.it.clone(), t);
    assert!(old.is_some(), "`{}` is not declared", x.it);
}

impl Env {
    pub fn new() -> Env {
        let mut env = Env::default();
        for (x, t) in [
            ("bool", BoolT),
            ("nat", NumT(NumTyp::Nat)),
            ("int", NumT(NumTyp::Int)),
            ("rat", NumT(NumTyp::Rat)),
            ("real", NumT(NumTyp::Real)),
            ("text", TextT),
        ] {
            let t = (NO_REGION, ph(t, NO_REGION));
            Rc::make_mut(&mut env.gvars).insert(x.into(), t);
        }
        env
    }

    /// Takes over what an attempt in `env` found out.
    pub fn promote(&mut self, env: Env) {
        self.gvars = env.gvars;
        self.vars = env.vars;
        self.typs = env.typs;
        self.defs = env.defs;
        self.pm = env.pm;
    }

    pub fn find_var(&self, x: &Id) -> Result<Typ, Error> {
        match self.vars.get(&x.it) {
            Some((_, t)) => Ok(t.clone()),
            None => undeclared(x, "variable"),
        }
    }

    pub fn find_gvar(&self, x: &Id) -> Result<Typ, Error> {
        match self.gvars.get(&x.it) {
            Some((_, t)) => Ok(t.clone()),
            None => undeclared(x, "variable"),
        }
    }

    pub fn find_typ(&self, x: &Id) -> Result<Rc<TypEntry>, Error> {
        self.typs.get(&x.it).cloned().map_or_else(|| undeclared(x, "syntax type"), Ok)
    }

    pub fn find_def(&self, x: &Id) -> Result<Rc<DefEntry>, Error> {
        self.defs.get(&x.it).cloned().map_or_else(|| undeclared(x, "definition"), Ok)
    }

    pub fn find_gram(&self, x: &Id) -> Result<Rc<GramEntry>, Error> {
        self.grams.get(&x.it).cloned().map_or_else(|| undeclared(x, "grammar"), Ok)
    }

    pub fn find_rel(&self, x: &Id) -> Result<Rc<RelEntry>, Error> {
        self.rels.get(&x.it).cloned().map_or_else(|| undeclared(x, "relation"), Ok)
    }

    pub fn bind_var(&mut self, x: &Id, t: Typ) -> Result<(), Error> {
        bind(&mut self.vars, "variable", x, (x.at, t))
    }

    pub fn bind_gvar(&mut self, x: &Id, t: Typ) -> Result<(), Error> {
        bind(&mut self.gvars, "variable", x, (x.at, t))
    }

    /// A type parameter, whose name is also the type of the variables called like it.
    pub fn bind_typ_param(&mut self, x: &Id) -> Result<(), Error> {
        self.bind_typ(x, vec![], Kind::Opaque)?;
        self.bind_gvar(&strip_var_sub(x), ph(VarT(x.clone(), vec![]), x.at))
    }

    pub fn bind_typ(&mut self, x: &Id, params: Vec<Param>, kind: Kind) -> Result<(), Error> {
        let entry = TypEntry { at: x.at, params, kind, insts: vec![] };
        bind(&mut self.typs, "syntax type", x, Rc::new(entry))
    }

    pub fn bind_def(&mut self, x: &Id, params: Vec<Param>, typ: Typ) -> Result<(), Error> {
        let entry = DefEntry { at: x.at, params, typ, clauses: vec![] };
        bind(&mut self.defs, "definition", x, Rc::new(entry))
    }

    pub fn bind_gram(&mut self, x: &Id, params: Vec<Param>, typ: Typ) -> Result<(), Error> {
        let entry = GramEntry {
            at: x.at,
            params,
            typ,
            prods: vec![],
            abbrevs: vec![],
            fragments: vec![],
            dots: None,
        };
        bind(&mut self.grams, "grammar", x, Rc::new(entry))
    }

    /// The names bound here.
    pub fn bound(&self) -> Sets {
        Sets {
            typ: self.typs.keys().cloned().collect(),
            rel: self.rels.keys().cloned().collect(),
            var: self.vars.keys().cloned().collect(),
            def: self.defs.keys().cloned().collect(),
            gram: self.grams.keys().cloned().collect(),
        }
    }
}

/// The parameter as an argument.
pub fn arg_of_param(p: &Param) -> Arg {
    let a = match &p.it {
        ExpP(x, t) => ExpA(var_e(x, t)),
        TypP(x) => TypA(ph(VarT(x.clone(), vec![]), x.at)),
        DefP(x, ..) => DefA(x.clone()),
        GramP(x, ..) => GramA(ph(VarG(x.clone(), vec![]), x.at)),
    };
    ph(a, p.at)
}
