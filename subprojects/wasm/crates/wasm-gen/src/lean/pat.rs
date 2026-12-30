//! Patterns: what stands to the left of `=` in a clause, or in an equation that defines variables.

use anyhow::{Context, Result, bail, ensure};
use spectec::il::*;
use spectec::int::Z;
use spectec::subst::Subst;

use super::code::optional;
use super::exp::{Cx, Step, Var, app, hint, identifiers, lengths, paren, projection, strip};
use super::names;
use super::types::*;

#[derive(Clone, Debug)]
pub enum Pat {
    Any,
    Var(String),
    Literal(String),
    /// A constructor, with every constructor of its type and how many arguments each has.
    Con {
        name: String,
        args: Vec<Pat>,
        all: Vec<(String, usize)>,
    },
    Tuple(Vec<Pat>),
}

fn con(name: &str, args: Vec<Pat>, all: &[(&str, usize)]) -> Pat {
    Pat::Con { name: name.into(), args, all: all.iter().map(|(x, n)| (x.to_string(), *n)).collect() }
}

const LIST: &[(&str, usize)] = &[("[]", 0), ("::", 2)];

fn cons(x: Pat, xs: Pat) -> Pat {
    con("::", vec![x, xs], LIST)
}

impl Pat {
    pub fn show(&self) -> String {
        match self {
            Pat::Any => "_".into(),
            Pat::Var(x) | Pat::Literal(x) => x.clone(),
            Pat::Con { name, args, .. } if name == "::" => {
                // A list whose end is known is written with its elements.
                let mut elements = vec![args[0].clone()];
                let mut rest = &args[1];
                while let Pat::Con { name, args, .. } = rest
                    && name == "::"
                {
                    elements.push(args[0].clone());
                    rest = &args[1];
                }
                if matches!(rest, Pat::Con { .. }) {
                    return format!("[{}]", elements.iter().map(Pat::show).collect::<Vec<_>>().join(", "));
                }
                elements.push(rest.clone());
                elements.iter().map(Pat::argument).collect::<Vec<_>>().join(" :: ")
            }
            Pat::Con { name, args, .. } => app(name, &args.iter().map(Pat::argument).collect::<Vec<_>>()),
            Pat::Tuple(ps) => format!("({})", ps.iter().map(Pat::show).collect::<Vec<_>>().join(", ")),
        }
    }

    fn argument(&self) -> String {
        paren(&self.show())
    }

    /// The pattern without the names of its variables.
    pub fn shape(&self) -> String {
        let all = |ps: &[Pat]| ps.iter().map(Pat::shape).collect::<Vec<_>>().join(" ");
        match self {
            Pat::Any | Pat::Var(_) => "_".into(),
            Pat::Literal(x) => x.clone(),
            Pat::Con { name, args, .. } => format!("({name} {})", all(args)),
            Pat::Tuple(ps) => format!("({})", all(ps)),
        }
    }

    /// The names of the variables, in order, with `_` where a value has none.
    pub fn names(&self, out: &mut Vec<String>) {
        match self {
            Pat::Var(x) => out.push(x.clone()),
            Pat::Any => out.push("_".into()),
            Pat::Literal(_) => {}
            Pat::Con { args, .. } | Pat::Tuple(args) => args.iter().for_each(|p| p.names(out)),
        }
    }

    /// Whether every value matches.
    pub fn is_sure(&self) -> bool {
        match self {
            Pat::Any | Pat::Var(_) => true,
            Pat::Literal(_) => false,
            Pat::Con { args, all, .. } => all.len() == 1 && args.iter().all(Pat::is_sure),
            Pat::Tuple(ps) => ps.iter().all(Pat::is_sure),
        }
    }
}

/// A row of patterns that matches a value which none of `rows` matches, if there is one that `row` matches.
/// The algorithm is Maranget's (Warnings for pattern matching, 2007).
pub fn missing(rows: &[Vec<Pat>], row: &[Pat]) -> Option<Vec<Pat>> {
    let Some((first, rest)) = row.split_first() else {
        return rows.is_empty().then(Vec::new);
    };
    // The rows for values made by the constructor `name`, with its arguments in front.
    let under = |name: &str, n: usize| -> Vec<Vec<Pat>> {
        let mut out = Vec::new();
        for r in rows {
            let front = match &r[0] {
                Pat::Con { name: x, args, .. } if x == name => args.clone(),
                Pat::Tuple(ps) => ps.clone(),
                Pat::Any | Pat::Var(_) => vec![Pat::Any; n],
                _ => continue,
            };
            out.push([front, r[1..].to_vec()].concat());
        }
        out
    };
    let split = |found: Vec<Pat>, n: usize| (found[..n].to_vec(), found[n..].to_vec());
    match first {
        Pat::Con { name, args, all } => {
            let inner = [args.clone(), rest.to_vec()].concat();
            let (args, rest) = split(missing(&under(name, args.len()), &inner)?, args.len());
            Some([vec![Pat::Con { name: name.clone(), args, all: all.clone() }], rest].concat())
        }
        Pat::Tuple(ps) => {
            let inner = [ps.clone(), rest.to_vec()].concat();
            let (ps, rest) = split(missing(&under("", ps.len()), &inner)?, ps.len());
            Some([vec![Pat::Tuple(ps)], rest].concat())
        }
        Pat::Literal(x) => {
            let same = |r: &&Vec<Pat>| match &r[0] {
                Pat::Literal(y) => x == y,
                _ => true,
            };
            let rows: Vec<Vec<Pat>> = rows.iter().filter(same).map(|r| r[1..].to_vec()).collect();
            Some([vec![first.clone()], missing(&rows, rest)?].concat())
        }
        Pat::Any | Pat::Var(_) => {
            // What the column is made of decides which values there are.
            for r in rows {
                match &r[0] {
                    Pat::Con { all, .. } => {
                        return all.iter().find_map(|(name, n)| {
                            let args = vec![Pat::Any; *n];
                            let row = [
                                vec![Pat::Con { name: name.clone(), args, all: all.clone() }],
                                rest.to_vec(),
                            ];
                            missing(rows, &row.concat())
                        });
                    }
                    Pat::Tuple(ps) => {
                        return missing(
                            rows,
                            &[vec![Pat::Tuple(vec![Pat::Any; ps.len()])], rest.to_vec()].concat(),
                        );
                    }
                    _ => {}
                }
            }
            // Literals never have every value.
            let open = |r: &&Vec<Pat>| matches!(r[0], Pat::Any | Pat::Var(_));
            let rows: Vec<Vec<Pat>> = rows.iter().filter(open).map(|r| r[1..].to_vec()).collect();
            Some([vec![Pat::Any], missing(&rows, rest)?].concat())
        }
    }
}

/// Names for the variables of a pattern, if they are to be those of another, and what is left to compare.
#[derive(Default)]
pub struct Supply {
    pub names: std::vec::IntoIter<String>,
    /// A value, its type and the expression it has to be.
    later: Vec<(String, Typ, Exp)>,
    /// Sequences whose elements are sequences of a length.
    lengths: Vec<(String, Exp)>,
}

impl Supply {
    pub fn with(names: Vec<String>) -> Supply {
        Supply { names: names.into_iter(), ..Supply::default() }
    }
}

/// The variables that a pattern takes as values of a larger type: a clause is split by their cases.
pub fn coerced(e: &Exp, out: &mut Vec<(Id, Typ)>) {
    match &e.it {
        SubE(e1, s, _) => match &e1.it {
            VarE(x) if !out.iter().any(|(y, _)| y.it == x.it) => out.push((x.clone(), s.clone())),
            _ => coerced(e1, out),
        },
        CaseE(_, e1, _) | OptE(Some(e1)) => coerced(e1, out),
        TupE(es) | ListE(es) => es.iter().for_each(|e| coerced(e, out)),
        CatE(e1, e2) => [e1, e2].into_iter().for_each(|e| coerced(e, out)),
        _ => {}
    }
}

impl Cx<'_> {
    /// Every way to replace the variables `xs` by cases of their types.
    pub fn splits(&self, xs: &[(Id, Typ)]) -> Result<Vec<Subst>> {
        let mut out = vec![Subst::default()];
        for (x, t) in xs {
            let r = self.lang.types.reduce(t)?;
            let (v, params) = self.lang.types.variant(&r)?;
            let mut next = Vec::new();
            for s in &out {
                for case in &v.cases {
                    let mut inst = params.clone();
                    let mut es = Vec::new();
                    for ((y, t), field) in case.parts().iter().zip(&case.fields) {
                        let e = var(&format!("{}_{}", field, x.it), &inst.typ(t));
                        inst.add_var(y, e.clone());
                        es.push(e);
                    }
                    let content = match &case.con.typ.it {
                        TupT(_) => exp(TupE(es), x.at, inst.typ(&case.con.typ)),
                        _ => es[0].clone(),
                    };
                    let mut s = s.clone();
                    s.add_var(x, exp(CaseE(case.op.clone(), content, true), x.at, r.clone()));
                    next.push(s);
                }
            }
            out = next;
        }
        Ok(out)
    }

    fn pattern_name(&mut self, supply: &mut Supply, hint: &str) -> String {
        match supply.names.next() {
            // It can be more than a name, where this row is for more values than its patterns are written for.
            Some(x) if x != "_" => {
                self.used.extend(identifiers(&x));
                x
            }
            // A row that this one is put into has no name for the value.
            Some(_) => "_".to_string(),
            None => self.fresh(hint),
        }
    }

    /// The pattern for `e`, against a value of the type `t`. Its variables are bound; what Lean's patterns cannot
    /// say is left in `supply`.
    pub fn pattern(&mut self, e: &Exp, t: &Typ, supply: &mut Supply) -> Result<Pat> {
        let types = &self.lang.types;
        let elements = |t: &Typ| -> Result<Typ> { Ok(element(&types.reduce(t)?)?.0) };
        Ok(match &e.it {
            VarE(x) if &*x.it == "_" => {
                supply.names.next();
                Pat::Any
            }
            VarE(x) if !self.vars.contains_key(&x.it) => {
                let name = self.pattern_name(supply, &x.it);
                self.vars.insert(x.it.clone(), Var { term: name.clone(), typ: t.clone() });
                Pat::Var(name)
            }
            BoolE(b) => con(&b.to_string(), vec![], &[("true", 0), ("false", 0)]),
            NumE(Num::Nat(n)) => Pat::Literal(n.to_string()),
            TextE(s) => Pat::Literal(format!("{:?}", std::str::from_utf8(s)?)),
            TupE(es) => {
                let r = types.reduce(t)?;
                let TupT(xts) = &r.it else { bail!("a tuple as a pattern for what is none") };
                let ps = es.iter().zip(xts).map(|(e, (_, t))| self.pattern(e, t, supply));
                Pat::Tuple(ps.collect::<Result<_>>()?)
            }
            OptE(eo) => {
                let all = &[("none", 0), ("some", 1)];
                match eo {
                    None => con("none", vec![], all),
                    Some(e1) => con("some", vec![self.pattern(e1, &elements(t)?, supply)?], all),
                }
            }
            ListE(es) => {
                let t1 = elements(t)?;
                let ps = es.iter().map(|e| self.pattern(e, &t1, supply)).collect::<Result<Vec<_>>>()?;
                ps.into_iter().rev().fold(con("[]", vec![], LIST), |xs, x| cons(x, xs))
            }
            CatE(e1, e2) if matches!(e1.it, ListE(_)) => {
                let ListE(es) = &e1.it else { unreachable!() };
                let t1 = elements(t)?;
                let ps = es.iter().map(|e| self.pattern(e, &t1, supply)).collect::<Result<Vec<_>>>()?;
                let rest = self.pattern(e2, t, supply)?;
                ps.into_iter().rev().fold(rest, |xs, x| cons(x, xs))
            }
            // `xs ++ [x]` is `x :: ys`, where `ys` is `xs` from its end.
            CatE(e1, e2) if self.reversed.is_some() && matches!(e2.it, ListE(_)) => {
                let (ListE(es), IterE(_, ite)) = (&e2.it, &e1.it) else {
                    bail!("a pattern for the end of a list")
                };
                let [(_, source)] = ite.vars.as_slice() else { bail!("a pattern for the end of a list") };
                let VarE(xs) = &source.it else { bail!("a pattern for the end of a list") };
                let t1 = elements(t)?;
                let ps = es.iter().rev().map(|e| self.pattern(e, &t1, supply)).collect::<Result<Vec<_>>>()?;
                let name = self.pattern_name(supply, &xs.it);
                self.vars.insert(xs.it.clone(), Var { term: format!("{name}.reverse"), typ: t.clone() });
                ps.into_iter().rev().fold(Pat::Var(name), |xs, x| cons(x, xs))
            }
            CaseE(op, e1, _) => self.case_pattern(op, e1, t, supply)?,
            SubE(e1, _, _) if matches!(e1.it, CaseE(..)) => {
                let CaseE(op, e2, _) = &e1.it else { unreachable!() };
                self.case_pattern(op, e2, t, supply)?
            }
            IterE(e1, ite) => self.iter_pattern(e1, ite, t, supply)?,
            // Anything else is compared, once its variables are known.
            CatE(..) => bail!("a list in two parts: {}", spectec::print::exp(e)),
            _ => {
                let name = self.pattern_name(supply, "v");
                supply.later.push((name.clone(), t.clone(), e.clone()));
                Pat::Var(name)
            }
        })
    }

    fn case_pattern(&mut self, op: &Mixop, e: &Exp, t: &Typ, supply: &mut Supply) -> Result<Pat> {
        let types = &self.lang.types;
        let r = types.reduce(t)?;
        if let Some(own) = types.is_own(&r) {
            let TupE(es) = &e.it else { bail!("a pattern for the content of {}", own.lean) };
            let t1 = types.own_content(&r)?;
            let Some(read) = own.read else { return self.pattern(&es[0], &t1, supply) };
            let content = strip(&es[0]);
            let hint = if let VarE(x) = &content.it { x.it.to_string() } else { "i".into() };
            let name = self.pattern_name(supply, &hint);
            let term = format!("{name}.{read}");
            match &content.it {
                VarE(x) if !self.vars.contains_key(&x.it) => {
                    self.reads.push((term.clone(), name.clone(), r.clone()));
                    self.vars.insert(x.it.clone(), Var { term, typ: t1 });
                }
                _ => supply.later.push((term, t1, es[0].clone())),
            }
            return Ok(Pat::Var(name));
        }
        let (v, mut s) = types.variant(&r)?;
        let case =
            v.cases.iter().find(|c| c.op.same(op)).with_context(|| format!("no case {}", op.text()))?;
        let parts = case.parts();
        let es: Vec<Exp> = match (&case.con.typ.it, &e.it) {
            (TupT(_), TupE(es)) => es.clone(),
            (TupT(_), _) => bail!("a pattern for the content of {}", case.lean),
            _ => vec![e.clone()],
        };
        ensure!(es.len() == parts.len(), "a pattern for each part of {}", case.lean);
        let mut args = Vec::new();
        for ((x, t), e) in parts.iter().zip(&es) {
            args.push(self.pattern(e, &s.typ(t), supply)?);
            s.add_var(x, e.clone());
        }
        if case.has_proof() {
            // The proof is there for values of the same parts.
            let mut params = self.inner().variant_args(v, &s).unwrap_or_default();
            let mut known = Vec::new();
            args.iter().for_each(|p| p.names(&mut known));
            if known.iter().any(|x| x == "_") {
                supply.names.next();
                args.push(Pat::Any);
            } else {
                let h = self.pattern_name(supply, "h");
                params.extend(args.iter().map(Pat::show));
                self.proofs.push((app(&format!("{}.{}_ok", v.lean, case.lean), &params), h.clone()));
                args.push(Pat::Var(h));
            }
        }
        let all = v
            .cases
            .iter()
            .map(|c| (format!("{}.{}", v.lean, c.lean), c.fields.len() + usize::from(c.has_proof())));
        Ok(Pat::Con { name: format!("{}.{}", v.lean, case.lean), args, all: all.collect() })
    }

    fn iter_pattern(&mut self, e: &Exp, ite: &IterExp, t: &Typ, supply: &mut Supply) -> Result<Pat> {
        ensure!(!matches!(ite.iter, Iter::List1), "the length of {}+ in a pattern", spectec::print::exp(e));
        // `x^n*`: sequences of the length n.
        let mut lengths = Vec::new();
        let mut inner = e.clone();
        let mut name = match ite.vars.as_slice() {
            [(x, _)] => x.clone(),
            _ => return self.compared(e, ite, t, supply),
        };
        while let IterE(e2, ite2) = &inner.clone().it {
            ensure!(
                !matches!(ite2.iter, Iter::List1),
                "the length of {} in a pattern",
                spectec::print::exp(&inner)
            );
            match ite2.vars.as_slice() {
                [(y, source)] if matches!(&source.it, VarE(z) if z.it == name.it) => {
                    if let Iter::ListN(n, _) = &ite2.iter {
                        lengths.push(n.clone());
                    }
                    name = y.clone();
                }
                _ => return self.compared(e, ite, t, supply),
            }
            inner = e2.clone();
        }
        if !matches!(&inner.it, VarE(z) if z.it == name.it) {
            return self.compared(e, ite, t, supply);
        }
        let p = self.pattern(&ite.vars[0].1, t, supply)?;
        let Pat::Var(xs) = &p else {
            ensure!(!matches!(ite.iter, Iter::ListN(..)) && lengths.is_empty(), "the length of a pattern");
            return Ok(p);
        };
        if let Iter::ListN(n, _) = &ite.iter {
            let len = format!("{xs}.length");
            match &strip(n).it {
                VarE(x) if !self.vars.contains_key(&x.it) => {
                    self.vars.insert(x.it.clone(), Var { term: len, typ: nat_t(n.at) });
                }
                _ => supply.later.push((len, nat_t(n.at), n.clone())),
            }
        }
        supply.lengths.extend(lengths.into_iter().map(|n| (xs.clone(), n)));
        Ok(p)
    }

    /// An iteration that is no pattern by itself: its elements are taken apart later.
    fn compared(&mut self, e: &Exp, ite: &IterExp, t: &Typ, supply: &mut Supply) -> Result<Pat> {
        let name = self.pattern_name(supply, &hint(t));
        let whole = exp(IterE(e.clone(), ite.clone()), e.at, t.clone());
        supply.later.push((name.clone(), t.clone(), whole));
        Ok(Pat::Var(name))
    }

    /// The equations that a pattern left.
    pub fn settle(&mut self, supply: Supply) -> Result<()> {
        for (term, t, e) in supply.later {
            self.define(&e, &term, &t)?;
        }
        for (xss, n) in supply.lengths {
            let n = self.exp_nat(&n)?;
            self.cond(lengths(&xss, &n));
        }
        Ok(())
    }

    fn unknown(&self, e: &Exp) -> bool {
        vars(e).iter().any(|(x, _)| !self.vars.contains_key(x))
    }

    /// Makes `p` equal to a known term: its unknown variables are defined, and the rest is a condition.
    pub fn define(&mut self, p: &Exp, term: &str, t: &Typ) -> Result<()> {
        if !self.unknown(p) {
            // A variable of its own stands for the term.
            self.vars.insert("#".into(), Var { term: term.to_string(), typ: t.clone() });
            let mut it = CmpE(CmpOp::Eq, OpTyp::Bool, var("#", t), p.clone());
            if let CvtE(..) = &p.it {
                it = CmpE(CmpOp::Eq, OpTyp::Bool, p.clone(), var("#", t));
            }
            let prop = self.prop(&exp(it, p.at, bool_t(p.at)))?;
            self.vars.remove("#");
            self.cond(prop);
            return Ok(());
        }
        let types = &self.lang.types;
        let r = types.reduce(t)?;
        match &p.it {
            VarE(x) => {
                self.vars.insert(x.it.clone(), Var { term: term.to_string(), typ: t.clone() });
            }
            // A number is the same one in another type, if it is one of it.
            CvtE(e1, _, _) => {
                let (from, to) = (types.reduce(t)?, types.reduce(&e1.note)?);
                let (NumT(a), NumT(b)) = (&from.it, &to.it) else {
                    bail!("a conversion of what is no number")
                };
                let term = self.convert_term(term, *a, *b)?;
                self.define(e1, &term, &e1.note)?;
            }
            ProjE(e1, 0) if matches!(e1.it, UncaseE(..)) => {
                let UncaseE(e2, op) = &e1.it else { unreachable!() };
                let r2 = types.reduce(&e2.note)?;
                ensure!(types.is_own(&r2).is_some(), "a value from its content");
                self.vars.insert("#".into(), Var { term: term.to_string(), typ: t.clone() });
                let content = exp(TupE(vec![var("#", t)]), p.at, e1.note.clone());
                let made = self.exp(&exp(CaseE(op.clone(), content, false), p.at, r2.clone()))?.0;
                self.vars.remove("#");
                self.define(e2, &made, &r2)?;
            }
            TupE(es) => {
                let TupT(xts) = &r.it else { bail!("a tuple as a pattern for what is none") };
                let term = self.shared(term, es.len());
                for (i, (e, (_, t))) in es.iter().zip(xts).enumerate() {
                    self.define(e, &format!("{}{}", paren(&term), projection(i, xts.len())), t)?;
                }
            }
            StrE(efs, _) => {
                let term = self.shared(term, efs.len());
                for ((a, e), tf) in efs.iter().zip(types.fields(&r)?) {
                    self.define(e, &format!("{}.{}", paren(&term), names::atom(a)), &tf.con.typ)?;
                }
            }
            CaseE(op, e1, _) if types.is_own(&r).is_none() && types.variant(&r)?.0.structure => {
                let (v, mut s) = types.variant(&r)?;
                let case = &v.cases[0];
                ensure!(case.op.same(op), "another case");
                let es: Vec<Exp> = match (&case.con.typ.it, &e1.it) {
                    (TupT(_), TupE(es)) => es.clone(),
                    (TupT(_), _) => bail!("a pattern for the content of {}", case.lean),
                    _ => vec![e1.clone()],
                };
                let term = self.shared(term, es.len());
                for (((x, t), e), field) in case.parts().iter().zip(&es).zip(&case.fields) {
                    self.define(e, &format!("{}.{field}", paren(&term)), &s.typ(t))?;
                    s.add_var(x, e.clone());
                }
            }
            CaseE(_, e1, _) if types.is_own(&r).is_some_and(|own| own.read.is_none()) => {
                let TupE(es) = &e1.it else { bail!("a pattern for the content of a sequence") };
                self.define(&es[0], term, &types.own_content(&r)?)?;
            }
            // A value of the larger type that is one of the smaller.
            SubE(e1, _, _) if matches!(e1.it, VarE(_)) => {
                let small = types.reduce(&e1.note)?;
                let (VarT(x, _), VarT(y, _)) = (&r.it, &small.it) else { bail!("a coercion") };
                let f = self.inverse(&x.it, &y.it)?;
                let value = self.step(&small, app(&f, &[term.to_string()]));
                self.define(e1, &value, &small)?;
            }
            IterE(_, ite) if matches!(ite.iter, Iter::List1) => {
                bail!("an equation for {}", spectec::print::exp(p))
            }
            IterE(e1, ite) if ranged_in(e1, ite).is_some() && !counted(p) => {
                let source = ranged_in(e1, ite).context("a sequence")?;
                self.define(&source, term, t)?;
            }
            IterE(e1, ite) => self.define_iteration(e1, ite, term, t)?,
            CallE(x, args) => self.define_inverse(x, args, term, t)?,
            CatE(e1, e2)
                if !matches!(e1.it, ListE(_))
                    || matches!(&e2.it, CatE(e3, _) if !matches!(e3.it, ListE(_))) =>
            {
                let n = self
                    .known_length(e1)
                    .with_context(|| format!("a list in two parts: {}", spectec::print::exp(p)))?;
                let n = paren(&self.exp_nat(&n)?);
                let term = paren(&self.shared(term, 2));
                self.define(e1, &format!("{term}.take {n}"), t)?;
                self.define(e2, &format!("{term}.drop {n}"), t)?;
            }
            CaseE(..) | OptE(_) | ListE(_) | CatE(..) | SubE(..) | BoolE(_) => {
                let mut supply = Supply::default();
                let at = self.steps.len();
                let pat = self.pattern(p, t, &mut supply)?;
                let step = Step::Match { pat: pat.show(), sure: pat.is_sure(), term: term.to_string() };
                self.steps.insert(at, step);
                self.settle(supply)?;
            }
            _ => bail!("an equation for {}", spectec::print::exp(p)),
        }
        Ok(())
    }

    /// The length of a sequence, if a pattern says it with what is known.
    pub fn known_length(&self, e: &Exp) -> Option<Exp> {
        let n = match &e.it {
            ListE(es) => exp(NumE(Num::Nat(Z::from(es.len() as i64))), e.at, nat_t(e.at)),
            IterE(_, IterExp { iter: Iter::ListN(n, _), .. }) => n.clone(),
            CatE(e1, e2) => {
                let sum =
                    BinE(BinOp::Add, OpTyp::Num(NumTyp::Nat), self.known_length(e1)?, self.known_length(e2)?);
                exp(sum, e.at, nat_t(e.at))
            }
            _ => return None,
        };
        (!self.unknown(&n)).then_some(n)
    }

    /// A term that is used `n` times, under a name if it is long.
    fn shared(&mut self, term: &str, n: usize) -> String {
        if n <= 1 || paren(term) == term && !term.starts_with(['(', '[', '{']) {
            return term.to_string();
        }
        let var = self.fresh("v");
        self.steps.push(Step::Def { var: var.clone(), term: term.to_string() });
        var
    }

    /// `e* = xs`: every sequence that `e` ranges over is what the elements of `xs` say.
    fn define_iteration(&mut self, e: &Exp, ite: &IterExp, term: &str, t: &Typ) -> Result<()> {
        let (t1, opt) = element(&self.lang.types.reduce(t)?)?;
        // `x*` itself.
        if let [(x, source)] = ite.vars.as_slice()
            && matches!(&e.it, VarE(y) if y.it == x.it)
        {
            if let Iter::ListN(n, _) = &ite.iter {
                self.define(n, &format!("{}.length", paren(term)), &nat_t(n.at))?;
            }
            return self.define(source, term, t);
        }
        let term = self.shared(term, ite.vars.len() + 1);
        if let Iter::ListN(n, x) = &ite.iter {
            ensure!(x.is_none(), "an equation for an iteration with an index");
            self.define(n, &format!("{}.length", paren(&term)), &nat_t(n.at))?;
        }
        // Each element is taken apart alone; the variables of the iteration are new for it.
        let mut inner = self.inner();
        ite.vars.iter().for_each(|(x, _)| {
            inner.vars.remove(&x.it);
        });
        let one = inner.fresh(&hint(&t1));
        inner.define(e, &one, &t1)?;
        self.leave(&inner);
        let maps = |inner: &Cx, source: &str, body: &str| -> Result<(String, bool)> {
            if inner.steps.is_empty() {
                return Ok((format!("{source}.map fun {one} => {body}"), false));
            }
            Ok((format!("{source}.mapM fun {one} => {}", optional(&inner.steps, body)?), true))
        };
        let out = if opt { Iter::Opt } else { Iter::List };
        for (x, source) in &ite.vars {
            let v =
                inner.vars.get(&x.it).with_context(|| format!("the variable `{}` in {e:?}", x.it))?.clone();
            let (whole, partial) = maps(&inner, &paren(&term), &v.term)?;
            let whole = if partial { self.step(&sequence(&v.typ, out.clone()), whole) } else { whole };
            self.define(source, &whole, &sequence(&v.typ, out.clone()))?;
        }
        Ok(())
    }

    /// `f(args) = term`, where the source names the inverse of `f`, or `f` joins sequences.
    fn define_inverse(&mut self, x: &Id, args: &[Arg], term: &str, t: &Typ) -> Result<()> {
        let (Some((last, before)), Some(g)) = (args.split_last(), self.lang.inverse_of(&x.it)) else {
            bail!("an equation for ${}(…)", x.it)
        };
        let ExpA(e) = &last.it else { bail!("an equation for ${}(…)", x.it) };
        // `[x y]* = …` by two at a time.
        if let IterE(e1, ite) = &e.it
            && let ListE(es) = &e1.it
            && &*x.it == "concat_"
        {
            let [_, ..] = es.as_slice() else { bail!("sequences without elements") };
            let t1 = element(&self.lang.types.reduce(t)?)?.0;
            let typ = sequence(&sequence(&t1, Iter::List), Iter::List);
            let text = self.typ(&typ)?;
            let chunks = self.step_of("chunks", format!("chunks? {} {}", es.len(), paren(term)), text);
            return self.define_iteration(e1, ite, &chunks, &typ);
        }
        self.vars.insert("#".into(), Var { term: term.to_string(), typ: t.clone() });
        let args: Vec<Arg> = before.iter().cloned().chain([ph(ExpA(var("#", t)), last.at)]).collect();
        let (term, t) = self.exp(&exp(CallE(g, args), e.at, e.note.clone()))?;
        self.vars.remove("#");
        self.define(e, &term, &t)
    }
}

/// Whether some iteration in `x**` says how long it is.
fn counted(e: &Exp) -> bool {
    match &e.it {
        IterE(e1, ite) => matches!(ite.iter, Iter::ListN(..)) || counted(e1),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR1: a function is total when its patterns cover every value, and only then.
    #[test]
    fn patterns_cover_their_type() {
        let bit = |x: &str, args: Vec<Pat>| con(x, args, &[("zero", 0), ("succ", 1)]);
        let any = Pat::Any;
        let rows = vec![
            vec![bit("zero", vec![]), any.clone()],
            vec![bit("succ", vec![any.clone()]), Pat::Literal("0".into())],
        ];
        let found = missing(&rows, &[any.clone(), any.clone()]).unwrap();
        assert_eq!(found[0].shape(), "(succ _)");
        let mut all = rows.clone();
        all.push(vec![any.clone(), Pat::Var("n".into())]);
        assert!(missing(&all, &[any.clone(), any.clone()]).is_none());
        assert!(missing(&rows, &[bit("zero", vec![]), any]).is_none());
    }
}
