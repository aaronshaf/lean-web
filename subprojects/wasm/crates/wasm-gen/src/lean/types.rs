//! What each type of the source is in Lean.

use anyhow::{Context, Result, anyhow, bail, ensure};
use spectec::env::Env;
use spectec::il::*;
use spectec::subst::Subst;

use super::names;

/// The types that Lean has: a value is made by a partial function of `Wasm.Base`, and read by one that is total.
pub struct Own {
    pub lean: &'static str,
    /// Gives an `Option`; nothing where every content is a value.
    pub make: Option<&'static str>,
    pub read: Option<&'static str>,
    /// Its definition in the source, as the official tool prints it, which `Wasm.Base` was written from.
    source: &'static str,
}

pub const OWN: &[(&str, Own)] = &[
    (
        "bit",
        Own {
            lean: "Bit",
            make: Some("Bit.mk?"),
            read: Some("toNat"),
            source: "`%`(i : nat,) -- if ((i = 0) \\/ (i = 1))",
        },
    ),
    (
        "byte",
        Own {
            lean: "Byte",
            make: Some("Byte.mk?"),
            read: Some("toNat"),
            source: "`%`(i : nat,) -- if ((i >= 0) /\\ (i <= 255))",
        },
    ),
    (
        "uN",
        Own {
            lean: "uN",
            make: Some("uN.mk?"),
            read: Some("toNat"),
            source: "`%`(i : nat,) -- if ((i >= 0) /\\ (i <= ((((2 ^ N) : nat <:> int) - (1 : nat <:> int)) : int <:> nat)))",
        },
    ),
    (
        "sN",
        Own {
            lean: "sN",
            make: Some("sN.mk?"),
            read: Some("toInt"),
            source: "`%`(i : int,) -- if ((((i >= - ((2 ^ (((N : nat <:> int) - (1 : nat <:> int)) : int <:> nat)) \
                     : nat <:> int)) /\\ (i <= - (1 : nat <:> int))) \\/ (i = (0 : nat <:> int))) \\/ ((i >= + (1 : nat \
                     <:> int)) /\\ (i <= (+ ((2 ^ (((N : nat <:> int) - (1 : nat <:> int)) : int <:> nat)) : nat <:> \
                     int) - (1 : nat <:> int)))))",
        },
    ),
    (
        "char",
        Own {
            lean: "Char",
            make: Some("Char.mk?"),
            read: Some("toNat"),
            source: "`%`(i : nat,) -- if (((i >= 0) /\\ (i <= 55295)) \\/ ((i >= 57344) /\\ (i <= 1114111)))",
        },
    ),
    // The bound of 2^32 on their lengths is not in the types.
    (
        "list",
        Own {
            lean: "List",
            make: None,
            read: None,
            source: "`%`(`X*` : X*,) -- if (|X*{X <- `X*`}| < (2 ^ 32))",
        },
    ),
    (
        "name",
        Own {
            lean: "Name",
            make: None,
            read: None,
            source: "`%`(`char*` : char*,) -- if (|$utf8(char*{char <- `char*`})| < (2 ^ 32))",
        },
    ),
];

pub fn own(x: &str) -> Option<&'static Own> {
    OWN.iter().find(|(name, _)| *name == x).map(|(_, own)| own)
}

pub enum Kind {
    /// Another name for a type that is only a letter: `syntax n = nat`. Lean's text has the type itself.
    Inline(Typ),
    Alias(Typ),
    Own(&'static Own),
    Struct(Vec<TypField>),
    Variant(Variant),
    /// A function from values to types.
    Family(Vec<Instance>),
}

pub struct Type {
    pub lean: String,
    pub params: Vec<Param>,
    pub kind: Kind,
}

/// An inductive type, or a structure if it has one case and is not recursive.
pub struct Variant {
    pub lean: String,
    /// What it depends on.
    pub params: Vec<Param>,
    pub cases: Vec<Case>,
    pub structure: bool,
}

pub struct Case {
    pub op: Mixop,
    pub lean: String,
    pub con: Content,
    /// The names of its fields.
    pub fields: Vec<String>,
}

impl Case {
    /// The parts of its content, with the names that later ones depend on.
    pub fn parts(&self) -> Vec<(Id, Typ)> {
        parts(&self.con)
    }

    /// Whether it carries a proof of its side condition.
    pub fn has_proof(&self) -> bool {
        !self.con.prems.is_empty()
    }
}

/// An instance of a family; an alias has no type of its own.
pub struct Instance {
    pub inst: Inst,
    pub variant: Option<Variant>,
}

fn parts(con: &Content) -> Vec<(Id, Typ)> {
    match &con.typ.it {
        TupT(xts) => xts.clone(),
        _ => vec![(Id { it: "_".into(), at: NO_REGION }, con.typ.clone())],
    }
}

/// A word for a value of the type.
fn word(t: &Typ) -> String {
    match &t.it {
        VarT(x, args) if &*x.it == "list" => match args.first().map(|a| &a.it) {
            Some(TypA(t)) => format!("{}s", word(t).trim_end_matches('_')),
            _ => "xs".to_string(),
        },
        VarT(x, _) => names::var(x.it.trim_end_matches('_')),
        IterT(t1, Iter::Opt) => format!("{}?", word(t1).trim_end_matches('_')),
        IterT(t1, _) => format!("{}s", word(t1).trim_end_matches('_')),
        _ => "a".to_string(),
    }
}

/// Names for the fields of a case: the ones it gives, or what their types are called.
fn fields(con: &Content) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for (x, t) in &parts(con) {
        let named = names::field(x).unwrap_or_else(|| word(t));
        let mut name = names::ident(&named);
        let mut n = 2;
        while out.contains(&name) {
            name = format!("{}_{n}", named);
            n += 1;
        }
        out.push(name);
    }
    out
}

fn variant(lean: &str, params: &[Param], tcs: &[TypCase], recursive: bool) -> Result<Variant> {
    let mut cases: Vec<Case> = Vec::new();
    for c in tcs {
        let name = names::case(&c.op);
        if cases.iter().any(|c| c.lean == name) {
            bail!("two cases `{name}` in {lean}");
        }
        cases.push(Case { op: c.op.clone(), lean: name, con: c.con.clone(), fields: fields(&c.con) });
    }
    Ok(Variant {
        lean: lean.to_string(),
        params: params.to_vec(),
        structure: cases.len() == 1 && !recursive,
        cases,
    })
}

/// The name of an instance's type, from the types of the variables that decide which one it is.
fn instance_name(lean: &str, inst: &Inst) -> String {
    let word = |q: &Param| match &q.it {
        ExpP(_, t) => match &t.it {
            VarT(x, _) if !super::hand::is_letter(x) => Some(names::typ(&x.it)),
            _ => None,
        },
        _ => None,
    };
    let words: Vec<String> = inst.quants.iter().filter_map(word).collect();
    if words.is_empty() { format!("{lean}.Only") } else { format!("{lean}.{}", words.join("_")) }
}

fn same_cases(a: &Variant, b: &Variant) -> bool {
    let same = |c: &Case, d: &Case| {
        c.op.same(&d.op) && !c.has_proof() && !d.has_proof() && eq_typ(&c.con.typ, &d.con.typ)
    };
    a.structure == b.structure
        && a.params.is_empty()
        && b.params.is_empty()
        && a.cases.len() == b.cases.len()
        && a.cases.iter().zip(&b.cases).all(|(c, d)| same(c, d))
}

fn plain(inst: &Inst) -> bool {
    let var = |a: &Arg| match &a.it {
        ExpA(e) => matches!(e.it, VarE(_)),
        TypA(t) => matches!(&t.it, VarT(_, args) if args.is_empty()),
        _ => false,
    };
    inst.args.iter().all(var)
}

fn classify(x: &Name, params: &[Param], insts: &[Inst], recursive: bool) -> Result<Type> {
    let lean = names::typ(x);
    if let Some(own) = own(x) {
        let [inst] = insts else { bail!("several definitions") };
        let source = spectec::print::deftyp(&inst.typ);
        let source = source.split_whitespace().collect::<Vec<_>>().join(" ");
        ensure!(source.strip_prefix("| ") == Some(own.source), "`{}` is not defined as {source}", own.lean);
        return Ok(Type { lean, params: params.to_vec(), kind: Kind::Own(own) });
    }
    if let [inst] = insts
        && plain(inst)
    {
        // Its definition calls the parameters by its own names.
        let params = inst.quants.clone();
        let kind = match &inst.typ.it {
            AliasT(t) if x.len() == 1 => Kind::Inline(t.clone()),
            AliasT(t) => Kind::Alias(t.clone()),
            StructT(tfs) => Kind::Struct(tfs.clone()),
            VariantT(tcs) => Kind::Variant(variant(&lean, &params, tcs, recursive)?),
        };
        return Ok(Type { lean, params, kind });
    }
    let mut instances = Vec::new();
    for inst in insts {
        let variant = match &inst.typ.it {
            AliasT(_) => None,
            VariantT(tcs) => Some(variant(&instance_name(&lean, inst), &inst.quants, tcs, recursive)?),
            StructT(_) => bail!("a family of records"),
        };
        instances.push(Instance { inst: inst.clone(), variant });
    }
    Ok(Type { lean, params: params.to_vec(), kind: Kind::Family(instances) })
}

/// Every type of the source.
pub struct Types {
    pub env: Env,
    pub all: Map<Type>,
}

impl Types {
    pub fn new(env: Env, defs: &[Def]) -> Result<Types> {
        let mut all: Map<Type> = Map::new();
        let mut order: Vec<Name> = Vec::new();
        let mut add = |d: &Def, recursive: bool| -> Result<()> {
            if let TypD(x, ps, insts) = &d.it {
                let mut t =
                    classify(&x.it, ps, insts, recursive).with_context(|| format!("the type {}", x.it))?;
                // Types with the same cases are one type to the source: the later is another name for the first.
                if let Kind::Variant(v) = &t.kind {
                    let first = order.iter().find(|y| matches!(&all.get(*y), Some(Type { kind: Kind::Variant(w), .. }) if same_cases(v, w)));
                    if let Some(y) = first {
                        t.kind =
                            Kind::Alias(ph(VarT(Id { it: y.clone(), at: NO_REGION }, vec![]), NO_REGION));
                    }
                }
                order.push(x.it.clone());
                all.insert(x.it.clone(), t);
            }
            Ok(())
        };
        for d in defs {
            match &d.it {
                RecD(ds) => ds.iter().try_for_each(|d| add(d, true))?,
                _ => add(d, false)?,
            }
        }
        Ok(Types { env, all })
    }

    pub fn get(&self, x: &Name) -> Result<&Type> {
        self.all.get(x).with_context(|| format!("no type {x}"))
    }

    /// The type with every alias and every instance of a family resolved.
    pub fn reduce(&self, t: &Typ) -> Result<Typ> {
        Ok(self.env.reduce_typ(t).map_err(|e| anyhow!("{e}"))?.0)
    }

    /// The arguments of a type, evaluated.
    pub fn reduce_args(&self, args: &[Arg]) -> Result<Vec<Arg>> {
        args.iter().map(|a| Ok(self.env.reduce_arg(true, a).map_err(|e| anyhow!("{e}"))?.0)).collect()
    }

    pub fn reduce_exp(&self, e: &Exp) -> Result<Exp> {
        Ok(self.env.reduce_exp(false, e).map_err(|e| anyhow!("{e}"))?.0)
    }

    /// Whether an argument, of which only parts are known, is what a clause asks for; `s` gets the clause's variables.
    pub fn fit(&self, pattern: &Arg, a: &Arg, s: &mut Subst) -> Result<bool> {
        match (&pattern.it, &a.it) {
            (ExpA(p), ExpA(e)) => self.fit_exp(p, e, s),
            _ => bail!("an argument that is no value"),
        }
    }

    fn fit_exp(&self, p: &Exp, e: &Exp, s: &mut Subst) -> Result<bool> {
        let undecided = || format!("whether {} is {}", spectec::print::exp(e), spectec::print::exp(p));
        Ok(match (&p.it, &e.it) {
            (VarE(x), _) if !s.var.contains_key(&x.it) => {
                s.add_var(x, e.clone());
                true
            }
            // `x*` is the sequence it ranges over.
            (IterE(..), _) => {
                let (x, e) = (ranged(p).with_context(undecided)?, ranged(e).unwrap_or_else(|| e.clone()));
                self.fit_exp(&x, &e, s)?
            }
            (CaseE(o1, p1, _), CaseE(o2, e1, _)) => o1.same(o2) && self.fit_exp(p1, e1, s)?,
            (CaseE(op, p1, _), _)
                if self.is_own(&self.reduce(&p.note)?).is_some_and(|own| own.read.is_none()) =>
            {
                let content = exp(UncaseE(e.clone(), op.clone()), e.at, p1.note.clone());
                let TupE(ps) = &p1.it else { bail!(undecided()) };
                self.fit_exp(&ps[0], &exp(ProjE(content, 0), e.at, ps[0].note.clone()), s)?
            }
            (TupE(ps), TupE(es)) if ps.len() == es.len() => {
                for (p, e) in ps.iter().zip(es) {
                    if !self.fit_exp(p, e, s)? {
                        return Ok(false);
                    }
                }
                true
            }
            (SubE(p1, small, _), CaseE(op, e1, known)) => {
                let small = self.reduce(small)?;
                if !self.variant(&small)?.0.cases.iter().any(|c| c.op.same(op)) {
                    return Ok(false);
                }
                self.fit_exp(p1, &exp(CaseE(op.clone(), e1.clone(), *known), e.at, small), s)?
            }
            (_, SubE(e1, ..)) if matches!(e1.it, CaseE(..)) => {
                let CaseE(op, e2, known) = &e1.it else { unreachable!() };
                self.fit_exp(p, &exp(CaseE(op.clone(), e2.clone(), *known), e.at, e.note.clone()), s)?
            }
            _ => bail!(undecided()),
        })
    }

    /// The first of the types that have the same cases as this one.
    pub fn first<'a>(&'a self, x: &'a Name) -> &'a Name {
        match self.all.get(x).map(|t| &t.kind) {
            Some(Kind::Alias(t)) => match &t.it {
                VarT(y, args) if args.is_empty() => self.first(&y.it),
                _ => x,
            },
            _ => x,
        }
    }

    /// The inductive type that a type in normal form is, and what stands for its parameters.
    pub fn variant(&self, t: &Typ) -> Result<(&Variant, Subst)> {
        let VarT(x, args) = &t.it else { bail!("{} is no variant", spectec::print::typ(t)) };
        if self.first(&x.it) != &x.it {
            return self.variant(&ph(VarT(Id { it: self.first(&x.it).clone(), at: x.at }, vec![]), t.at));
        }
        let fits = |patterns: &[Arg]| -> Result<Option<Subst>> {
            Ok(match self.env.match_args(args, patterns).map_err(|e| anyhow!("{e}"))? {
                (Some(s), true) => Some(s),
                _ => None,
            })
        };
        let missing = || format!("which variant is {}?", spectec::print::typ(t));
        match &self.get(&x.it)?.kind {
            Kind::Variant(v) => Ok((v, fits(&self.env.typs[&x.it].insts[0].args)?.with_context(missing)?)),
            Kind::Family(instances) => {
                for i in instances {
                    if let Some(v) = &i.variant
                        && let Some(s) = fits(&i.inst.args)?
                    {
                        return Ok((v, s));
                    }
                }
                bail!(missing())
            }
            _ => bail!("{} is no variant", spectec::print::typ(t)),
        }
    }

    pub fn is_own(&self, t: &Typ) -> Option<&'static Own> {
        match &t.it {
            VarT(x, _) => own(&x.it),
            _ => None,
        }
    }

    /// The type of the content of a type that Lean has.
    pub fn own_content(&self, t: &Typ) -> Result<Typ> {
        let dt = self.env.reduce_typdef(t).map_err(|e| anyhow!("{e}"))?.0;
        let VariantT(tcs) = &dt.it else { bail!("{} has no case", spectec::print::typ(t)) };
        Ok(parts(&tcs[0].con)[0].1.clone())
    }

    /// The fields of a record in normal form.
    pub fn fields(&self, t: &Typ) -> Result<&[TypField]> {
        match &t.it {
            VarT(x, _) => match &self.get(&x.it)?.kind {
                Kind::Struct(tfs) => Ok(tfs),
                _ => bail!("{} is no record", x.it),
            },
            _ => bail!("{} is no record", spectec::print::typ(t)),
        }
    }

    /// The cases of a type, if it has several and each is only a name.
    pub fn names_of(&self, t: &Typ) -> Result<Option<&Variant>> {
        let t = self.reduce(t)?;
        let VarT(x, _) = &t.it else { return Ok(None) };
        let variant = match self.all.get(self.first(&x.it)).map(|t| &t.kind) {
            Some(Kind::Variant(_)) => self.variant(&t)?.0,
            _ => return Ok(None),
        };
        Ok(variant.cases.iter().all(|c| c.parts().is_empty()).then_some(variant))
    }
}

/// The sequence that `x*` ranges over, if the expression is no more than that.
pub fn ranged(e: &Exp) -> Option<Exp> {
    let IterE(e1, ite) = &e.it else { return None };
    ranged_in(e1, ite)
}

pub fn ranged_in(e1: &Exp, ite: &IterExp) -> Option<Exp> {
    let [(x, source)] = ite.vars.as_slice() else { return None };
    let inner = match &e1.it {
        VarE(_) => e1.clone(),
        _ => ranged(e1)?,
    };
    matches!(&inner.it, VarE(y) if y.it == x.it).then(|| source.clone())
}

/// What says of the sequences in `e` how long they are, where `e` is under an iteration and nothing would look at it: `(x+)*`, and
/// `(x^n)**`. For `(x^n)*` something does. The source has none of these.
pub fn lost(e: &Exp) -> Option<String> {
    let IterE(e1, ite) = &e.it else { return None };
    let deeper = |e: &Exp| matches!(&e.it, IterE(_, ite) if matches!(ite.iter, Iter::ListN(..)));
    if matches!(ite.iter, Iter::List1) {
        return Some(spectec::print::exp(e));
    }
    if deeper(e1) { Some(spectec::print::exp(e1)) } else { lost(e1) }
}

/// The variable `x`, as an expression.
pub fn var(x: &str, t: &Typ) -> Exp {
    exp(VarE(Id { it: x.into(), at: NO_REGION }), NO_REGION, t.clone())
}

/// The type of the elements of a sequence, and whether it is an optional value.
pub fn element(t: &Typ) -> Result<(Typ, bool)> {
    match &t.it {
        IterT(t1, it) => Ok((t1.clone(), matches!(it, Iter::Opt))),
        _ => bail!("{} is no sequence", spectec::print::typ(t)),
    }
}

pub fn sequence(t: &Typ, it: Iter) -> Typ {
    ph(IterT(t.clone(), it), NO_REGION)
}

/// Every expression in `e`, from the outside in.
pub fn walk(e: &Exp, f: &mut dyn FnMut(&Exp)) {
    fn args(all: &[Arg], f: &mut dyn FnMut(&Exp)) {
        for a in all {
            if let ExpA(e) = &a.it {
                walk(e, f);
            }
        }
    }
    fn path(p: &Path, f: &mut dyn FnMut(&Exp)) {
        match &p.it {
            RootP => {}
            IdxP(p1, e) => {
                path(p1, f);
                walk(e, f);
            }
            SliceP(p1, e1, e2) => {
                path(p1, f);
                walk(e1, f);
                walk(e2, f);
            }
            DotP(p1, _) => path(p1, f),
        }
    }
    f(e);
    match &e.it {
        VarE(_) | BoolE(_) | NumE(_) | TextE(_) | SizeE(_) | OptE(None) => {}
        UnE(_, _, e1)
        | LiftE(e1)
        | LenE(e1)
        | ProjE(e1, _)
        | TheE(e1)
        | DotE(e1, _)
        | CaseE(_, e1, _)
        | UncaseE(e1, _)
        | CvtE(e1, _, _)
        | SubE(e1, _, _)
        | OptE(Some(e1)) => walk(e1, f),
        BinE(_, _, e1, e2)
        | CmpE(_, _, e1, e2)
        | IdxE(e1, e2)
        | CompE(e1, e2)
        | MemE(e1, e2)
        | CatE(e1, e2) => {
            walk(e1, f);
            walk(e2, f);
        }
        SliceE(e1, e2, e3) => [e1, e2, e3].into_iter().for_each(|e| walk(e, f)),
        TupE(es) | ListE(es) => es.iter().for_each(|e| walk(e, f)),
        StrE(efs, _) => efs.iter().for_each(|(_, e)| walk(e, f)),
        CallE(_, all) => args(all, f),
        IterE(e1, ite) => {
            walk(e1, f);
            if let Iter::ListN(n, _) = &ite.iter {
                walk(n, f);
            }
            ite.vars.iter().for_each(|(_, e)| walk(e, f));
        }
        UpdE(e1, p, e2) | ExtE(e1, p, e2) => {
            walk(e1, f);
            path(p, f);
            walk(e2, f);
        }
    }
}

/// The variables of an expression that nothing in it binds, with their types.
pub fn vars(e: &Exp) -> Vec<(Name, Typ)> {
    let mut out = Vec::new();
    vars_exp(e, &mut out);
    out
}

pub fn vars_of_typ(t: &Typ) -> Vec<(Name, Typ)> {
    let mut out = Vec::new();
    vars_typ(t, &mut out);
    out
}

pub fn vars_of_args(args: &[Arg]) -> Vec<(Name, Typ)> {
    let mut out = Vec::new();
    args.iter().for_each(|a| vars_arg(a, &mut out));
    out
}

type Vars = Vec<(Name, Typ)>;

fn add(x: &Name, t: &Typ, out: &mut Vars) {
    if &**x != "_" && !out.iter().any(|(y, _)| y == x) {
        out.push((x.clone(), t.clone()));
    }
}

fn vars_exp(e: &Exp, out: &mut Vars) {
    match &e.it {
        VarE(x) => add(&x.it, &e.note, out),
        BoolE(_) | NumE(_) | TextE(_) | SizeE(_) | OptE(None) => {}
        UnE(_, _, e1)
        | LiftE(e1)
        | LenE(e1)
        | ProjE(e1, _)
        | TheE(e1)
        | DotE(e1, _)
        | CaseE(_, e1, _)
        | UncaseE(e1, _)
        | CvtE(e1, _, _)
        | SubE(e1, _, _)
        | OptE(Some(e1)) => vars_exp(e1, out),
        BinE(_, _, e1, e2) | CmpE(_, _, e1, e2) => [e1, e2].into_iter().for_each(|e| vars_exp(e, out)),
        IdxE(e1, e2) | CompE(e1, e2) | MemE(e1, e2) | CatE(e1, e2) => {
            [e1, e2].into_iter().for_each(|e| vars_exp(e, out));
        }
        SliceE(e1, e2, e3) => [e1, e2, e3].into_iter().for_each(|e| vars_exp(e, out)),
        TupE(es) | ListE(es) => es.iter().for_each(|e| vars_exp(e, out)),
        StrE(efs, _) => efs.iter().for_each(|(_, e)| vars_exp(e, out)),
        CallE(_, args) => args.iter().for_each(|a| vars_arg(a, out)),
        IterE(e1, ite) => vars_iter(vars(e1), ite, out),
        UpdE(e1, p, e2) | ExtE(e1, p, e2) => {
            vars_exp(e1, out);
            vars_path(p, out);
            vars_exp(e2, out);
        }
    }
}

/// The variables of an iteration, from those of its body.
fn vars_iter(inner: Vars, ite: &IterExp, out: &mut Vars) {
    let mut index = None;
    if let Iter::ListN(n, x) = &ite.iter {
        vars_exp(n, out);
        index = x.as_ref().map(|x| x.it.clone());
    }
    ite.vars.iter().for_each(|(_, e)| vars_exp(e, out));
    for (y, t) in inner {
        if !ite.vars.iter().any(|(x, _)| x.it == y) && index.as_ref() != Some(&y) {
            add(&y, &t, out);
        }
    }
}

fn vars_path(p: &Path, out: &mut Vars) {
    match &p.it {
        RootP => {}
        IdxP(p1, e) => {
            vars_path(p1, out);
            vars_exp(e, out);
        }
        SliceP(p1, e1, e2) => {
            vars_path(p1, out);
            [e1, e2].into_iter().for_each(|e| vars_exp(e, out));
        }
        DotP(p1, _) => vars_path(p1, out),
    }
}

fn vars_arg(a: &Arg, out: &mut Vars) {
    match &a.it {
        ExpA(e) => vars_exp(e, out),
        TypA(t) => vars_typ(t, out),
        DefA(_) | GramA(_) => {}
    }
}

fn vars_typ(t: &Typ, out: &mut Vars) {
    match &t.it {
        VarT(_, args) => args.iter().for_each(|a| vars_arg(a, out)),
        TupT(xts) => xts.iter().for_each(|(_, t)| vars_typ(t, out)),
        IterT(t1, _) => vars_typ(t1, out),
        _ => {}
    }
}
