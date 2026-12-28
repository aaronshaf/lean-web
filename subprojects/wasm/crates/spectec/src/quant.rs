//! Quantifiers: the variables of a definition that nothing declares, in the order in which they occur
//! first.

use crate::dim::{self, Dims, Parts};
use crate::el::strip_var_suffix;
use crate::env::*;
use crate::il::*;
use std::collections::BTreeSet;
use std::rc::Rc;

pub fn quoted(names: &BTreeSet<Name>) -> String {
    names.iter().map(|x| format!("`{x}`")).collect::<Vec<_>>().join(", ")
}

/// `env` with each variable named and typed as the sequence it is outside of its iterations.
fn annot_env(env: &Env, dims: &Dims) -> Env {
    let mut vars = Map::new();
    for (x, (at, t)) in env.vars.iter() {
        let ctx = dims.get(x).map_or(&[][..], |(_, ctx)| ctx);
        let y = dim::annot_varid(&Id { it: x.clone(), at: *at }, ctx);
        vars.insert(y.it, (*at, dim::lift(t, ctx)));
    }
    Env { vars: Rc::new(vars), ..env.clone() }
}

struct Quants<'a> {
    env: Env,
    dims: &'a Dims,
    /// The names that are not quantified over yet.
    left: Sets,
    out: Vec<Param>,
}

impl Quants<'_> {
    fn typid(&mut self, x: &Id) {
        if self.left.typ.remove(&x.it) {
            self.out.push(ph(TypP(x.clone()), x.at));
        }
    }

    fn varid(&mut self, x: &Id) -> Result<(), Error> {
        if self.left.var.remove(&x.it) {
            let t = match self.env.vars.get(&x.it) {
                Some((_, t)) => t.clone(),
                None => self.env.find_gvar(&strip_var_suffix(x))?,
            };
            let ctx = self.dims.get(&x.it).map_or(&[][..], |(_, ctx)| ctx);
            self.out.push(ph(ExpP(dim::annot_varid(x, ctx), dim::lift(&t, ctx)), x.at));
        }
        Ok(())
    }

    fn gramid(&mut self, x: &Id) -> Result<(), Error> {
        if self.left.gram.contains(&x.it) {
            let gram = self.env.find_gram(x)?;
            let it = GramP(x.clone(), gram.params.clone(), gram.typ.clone());
            self.out.push(ph(it, x.at));
            // The official tool takes the variables for the grammars here.
            self.left.var = self.left.gram.clone();
            self.left.var.remove(&x.it);
        }
        Ok(())
    }

    fn defid(&mut self, x: &Id) -> Result<(), Error> {
        if self.left.def.remove(&x.it) {
            let def = self.env.find_def(x)?;
            let it = DefP(x.clone(), def.params.clone(), def.typ.clone());
            self.out.push(ph(it, x.at));
        }
        Ok(())
    }

    fn enter(&mut self, x: &Id, t: &Typ) {
        if &*x.it != "_" {
            Rc::make_mut(&mut self.env.vars).insert(x.it.clone(), (x.at, t.clone()));
        }
    }

    fn iterexp(
        &mut self,
        ite: &IterExp,
        body: impl FnOnce(&mut Self) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let index = match &ite.iter {
            Iter::ListN(_, Some(x)) => Some(x),
            _ => None,
        };
        let outer = self.env.vars.clone();
        index.iter().for_each(|x| self.enter(x, &nat_t(x.at)));
        ite.vars.iter().for_each(|(x, e)| self.enter(x, &e.note));
        body(self)?;
        for x in index.into_iter().chain(ite.vars.iter().map(|(x, _)| x)) {
            self.varid(x)?;
        }
        self.env.vars = outer;
        if let Iter::ListN(e, _) = &ite.iter {
            self.exp(e)?;
        }
        ite.vars.iter().try_for_each(|(_, e)| self.exp(e))
    }

    fn typ(&mut self, t: &Typ) -> Result<(), Error> {
        match &t.it {
            VarT(x, args) => {
                self.typid(x);
                self.args(args)
            }
            BoolT | NumT(_) | TextT => Ok(()),
            TupT(xts) => {
                let outer = self.env.vars.clone();
                for (x, t) in xts {
                    self.typ(t)?;
                    self.enter(x, t);
                    self.varid(x)?;
                }
                self.env.vars = outer;
                Ok(())
            }
            IterT(t1, _) => self.typ(t1),
        }
    }

    fn exps<'e>(&mut self, es: impl IntoIterator<Item = &'e Exp>) -> Result<(), Error> {
        es.into_iter().try_for_each(|e| self.exp(e))
    }

    fn exp(&mut self, e: &Exp) -> Result<(), Error> {
        match &e.it {
            VarE(x) => self.varid(x),
            BoolE(_) | NumE(_) | TextE(_) => Ok(()),
            SizeE(g) => self.sym(g),
            UnE(_, _, e1)
            | ProjE(e1, _)
            | TheE(e1)
            | LiftE(e1)
            | LenE(e1)
            | CaseE(_, e1, _)
            | UncaseE(e1, _)
            | DotE(e1, _)
            | CvtE(e1, _, _) => self.exp(e1),
            BinE(_, _, e1, e2)
            | CmpE(_, _, e1, e2)
            | CompE(e1, e2)
            | MemE(e1, e2)
            | CatE(e1, e2)
            | IdxE(e1, e2) => self.exps([e1, e2]),
            TupE(es) | ListE(es) => self.exps(es),
            OptE(eo) => self.exps(eo),
            StrE(efs, _) => self.exps(efs.iter().map(|(_, e)| e)),
            SliceE(e1, e2, e3) => self.exps([e1, e2, e3]),
            UpdE(e1, p, e2) | ExtE(e1, p, e2) => {
                self.exp(e1)?;
                self.path(p)?;
                self.exp(e2)
            }
            CallE(x, args) => {
                self.defid(x)?;
                self.args(args)
            }
            IterE(e1, ite) => self.iterexp(ite, |q| q.exp(e1)),
            SubE(e1, t1, t2) => {
                self.exp(e1)?;
                self.typ(t1)?;
                self.typ(t2)
            }
        }
    }

    fn path(&mut self, p: &Path) -> Result<(), Error> {
        match &p.it {
            RootP => Ok(()),
            IdxP(p1, e) => {
                self.path(p1)?;
                self.exp(e)
            }
            SliceP(p1, e1, e2) => {
                self.path(p1)?;
                self.exps([e1, e2])
            }
            DotP(p1, _) => self.path(p1),
        }
    }

    fn sym(&mut self, g: &Sym) -> Result<(), Error> {
        match &g.it {
            VarG(x, args) => {
                self.gramid(x)?;
                self.args(args)
            }
            NumG(_) | TextG(_) | EpsG => Ok(()),
            SeqG(gs) | AltG(gs) => gs.iter().try_for_each(|g| self.sym(g)),
            RangeG(g1, g2) => {
                self.sym(g1)?;
                self.sym(g2)
            }
            IterG(g1, ite) => self.iterexp(ite, |q| q.sym(g1)),
            AttrG(e, g1) => {
                self.exp(e)?;
                self.sym(g1)
            }
        }
    }

    fn prem(&mut self, p: &Prem) -> Result<(), Error> {
        match &p.it {
            RulePr(_, args, _, e) => {
                self.args(args)?;
                self.exp(e)
            }
            IfPr(e) => self.exp(e),
            ElsePr => Ok(()),
            IterPr(p1, ite) => self.iterexp(ite, |q| q.prem(p1)),
            LetPr(qs, e1, e2) => {
                self.params(qs)?;
                self.exps([e1, e2])
            }
        }
    }

    fn args(&mut self, args: &[Arg]) -> Result<(), Error> {
        args.iter().try_for_each(|a| match &a.it {
            ExpA(e) => self.exp(e),
            TypA(t) => self.typ(t),
            DefA(x) => self.defid(x),
            GramA(g) => self.sym(g),
        })
    }

    fn params(&mut self, ps: &[Param]) -> Result<(), Error> {
        for p in ps {
            let t = match &p.it {
                ExpP(x, t) => {
                    self.varid(x)?;
                    t
                }
                TypP(x) => {
                    self.typid(x);
                    continue;
                }
                DefP(x, ps, t) => {
                    self.defid(x)?;
                    self.params(ps)?;
                    t
                }
                GramP(x, ps, t) => {
                    self.gramid(x)?;
                    self.params(ps)?;
                    t
                }
            };
            self.typ(t)?;
        }
        Ok(())
    }
}

/// What to quantify over in `parts`, which are elaborated in `inner`, for the names in `det`
/// that `env` does not have.
pub fn infer_quants(
    env: &Env,
    inner: &Env,
    dims: &Dims,
    det: &Sets,
    parts: Parts,
    at: Region,
) -> Result<Vec<Param>, Error> {
    let bound = env.bound();
    let free = all(parts.params, free_param)
        .plus(all(parts.args, free_arg))
        .plus(all(parts.typs, free_typ))
        .plus(all(parts.exps, free_exp))
        .plus(all(parts.syms, free_sym))
        .plus(all(parts.prems, free_prem))
        .minus(&bound)
        .minus(&bound_params(parts.params))
        .minus(det);
    if !free.is_empty() {
        let names = quoted(&free.var);
        return error(at, format!("type error: definition contains indeterminate variable(s) {names}"));
    }

    let mut q =
        Quants { env: annot_env(inner, dims), dims, left: det.clone().minus(&bound), out: Vec::new() };
    q.params(parts.params)?;
    q.args(parts.args)?;
    parts.typs.iter().try_for_each(|t| q.typ(t))?;
    parts.exps.iter().try_for_each(|e| q.exp(e))?;
    parts.syms.iter().try_for_each(|g| q.sym(g))?;
    parts.prems.iter().try_for_each(|p| q.prem(p))?;

    // Each after what its type depends on.
    let mut ok = bound;
    let mut out = Vec::new();
    let mut rest = q.out;
    while !rest.is_empty() {
        let n = rest.len();
        let mut later = Vec::new();
        for q in rest {
            if free_param(&q).is_subset(&ok) {
                ok.add(bound_param(&q));
                out.push(q);
            } else {
                later.push(q);
            }
        }
        if later.len() == n {
            let q = &later[0];
            let msg =
                format!("type error: the type of `{}` depends on what comes later", crate::print::param(q));
            return error(q.at, msg);
        }
        rest = later;
    }
    Ok(out)
}

pub fn infer_no_quants(env: &Env, dims: &Dims, det: &Sets, parts: Parts, at: Region) -> Result<(), Error> {
    let qs = infer_quants(env, env, dims, det, parts, at)?;
    if qs.is_empty() {
        return Ok(());
    }
    let names = quoted(&bound_params(&qs).var);
    error(at, format!("type error: definition contains free variable(s) {names}"))
}
