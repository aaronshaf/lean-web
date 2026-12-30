//! The constructors of inductive propositions: for the rules of a relation, the clauses of a function that cannot
//! be computed, and the productions of a grammar.
//!
//! Everything that is undefined in part is a premise: `C.LOCALS[x]` is an `lct` with `C.LOCALS[x]? = some lct`.

use std::collections::BTreeSet;

use anyhow::{Context, Result, bail, ensure};
use spectec::il::*;
use spectec::subst::Subst;

use super::exp::{Cx, Lang, Step, Var, app, exists, operand, strip};
use super::names;
use super::types::*;

/// What stands before the conclusion of a constructor.
pub enum Item {
    Binder(String, String),
    Proof(String, String),
    Premise(String),
}

/// A constructor of an inductive proposition.
pub struct Con {
    pub name: String,
    pub items: Vec<Item>,
    pub conclusion: String,
}

/// How long a line of the generated text gets.
const WIDTH: usize = 120;

impl Con {
    pub fn text(&self) -> String {
        // Variables of one type that follow each other are written together.
        let mut binders: Vec<(Vec<&str>, &str)> = Vec::new();
        let mut words: Vec<String> = Vec::new();
        let flush = |binders: &mut Vec<(Vec<&str>, &str)>, words: &mut Vec<String>| {
            words.extend(binders.drain(..).map(|(xs, t)| format!("{{{} : {t}}}", xs.join(" "))));
        };
        for i in &self.items {
            match i {
                Item::Binder(x, t) => match binders.last_mut() {
                    Some((xs, u)) if u == t => xs.push(x),
                    _ => binders.push((vec![x], t)),
                },
                Item::Proof(h, p) => {
                    flush(&mut binders, &mut words);
                    words.push(format!("({h} : {p})"));
                }
                Item::Premise(_) => {}
            }
        }
        flush(&mut binders, &mut words);
        let mut out = String::new();
        let mut line = format!("  | {}", self.name);
        for w in words {
            if line.chars().count() + w.chars().count() > WIDTH {
                out += &format!("{line}\n");
                line = "     ".into();
            }
            line += &format!(" {w}");
        }
        out += &format!("{line} :\n");
        for i in &self.items {
            if let Item::Premise(p) = i {
                out += &format!("      {} →\n", operand(p, 25));
            }
        }
        out + &format!("      {}\n", self.conclusion)
    }
}

/// The numbers that are the content of values of Lean's own types: such a variable is the value, and is read where
/// the source has the number.
pub type Contents = Map<Typ>;

/// Builds a constructor.
pub struct Builder<'l> {
    pub cx: Cx<'l>,
    pub items: Vec<Item>,
}

impl<'l> Builder<'l> {
    pub fn new(lang: &'l Lang) -> Builder<'l> {
        Builder { cx: Cx::new(lang), items: Vec::new() }
    }

    /// What has come up so far, in its order.
    pub fn drain(&mut self) -> Result<()> {
        for s in std::mem::take(&mut self.cx.steps) {
            match s {
                Step::Let { var, term, typ } => {
                    let premise = format!("{} = some {var}", operand(&term, 50));
                    self.items.extend([Item::Binder(var, typ), Item::Premise(premise)]);
                }
                Step::Need { name: Some(h), prop } => self.items.push(Item::Proof(h, prop)),
                Step::Need { name: None, prop } | Step::Cond(prop) => self.items.push(Item::Premise(prop)),
                Step::Graph { var, typ, prop } => {
                    let premise = app(&prop, std::slice::from_ref(&var));
                    self.items.extend([Item::Binder(var, typ), Item::Premise(premise)]);
                }
                Step::Any { var, typ } => self.items.push(Item::Binder(var, typ)),
                Step::Def { .. } | Step::Match { .. } => bail!("a pattern in a rule"),
            }
        }
        Ok(())
    }

    /// Binds the variables that a rule quantifies over.
    pub fn quantify(&mut self, quants: &[Param], contents: &Contents) -> Result<()> {
        for q in quants {
            match &q.it {
                ExpP(x, t) => {
                    match contents.get(&x.it).filter(|_| matches!(self.cx.number_type(t), Ok(Some(_)))) {
                        Some(own) => {
                            let read =
                                self.cx.lang.types.is_own(own).and_then(|o| o.read).context("a content")?;
                            let name = self.cx.fresh(&x.it);
                            self.bind(&name, own)?;
                            let term = format!("{name}.{read}");
                            self.cx.reads.push((term.clone(), name, own.clone()));
                            self.cx.vars.insert(x.it.clone(), Var { term, typ: t.clone() });
                        }
                        None => {
                            let name = self.cx.bind(&x.it, t);
                            self.bind(&name, t)?;
                        }
                    }
                }
                TypP(_) => {}
                _ => bail!("a rule over a function"),
            }
        }
        Ok(())
    }

    /// A type can need a proof, as `lane_($lanetype(I8 X M))` does.
    fn bind(&mut self, name: &str, t: &Typ) -> Result<()> {
        self.prepare(t)?;
        self.drain()?;
        self.items.push(Item::Binder(name.to_string(), self.cx.typ(t)?));
        Ok(())
    }

    fn prepare(&mut self, t: &Typ) -> Result<()> {
        match &t.it {
            VarT(_, args) => {
                for a in args {
                    match &a.it {
                        ExpA(e) => {
                            self.cx.exp(e)?;
                        }
                        TypA(t) => self.prepare(t)?,
                        _ => {}
                    }
                }
                Ok(())
            }
            IterT(t1, _) => self.prepare(t1),
            TupT(xts) => xts.iter().try_for_each(|(_, t)| self.prepare(t)),
            _ => Ok(()),
        }
    }

    /// Values, each of its type, which can depend on the ones before it; those of `s` come before all.
    pub fn values(&mut self, parts: &[(Id, Typ)], es: &[Exp], s: &mut Subst) -> Result<Vec<String>> {
        let terms = self.cx.values(parts, es, s)?;
        self.drain()?;
        Ok(terms)
    }

    pub fn premises(&mut self, prems: &[Prem]) -> Result<()> {
        for p in prems.iter().filter(|p| !matches!(p.it, ElsePr)) {
            self.cx.state(p)?;
            self.drain()?;
        }
        Ok(())
    }

    pub fn premise(&mut self, p: String) {
        self.items.push(Item::Premise(p));
    }

    pub fn finish(mut self, name: &str, conclusion: String) -> Con {
        // What a rule says twice is said once.
        let mut seen = BTreeSet::new();
        self.items.retain(|i| match i {
            Item::Premise(p) => p != "True" && seen.insert(p.clone()),
            _ => true,
        });
        Con { name: name.to_string(), items: self.items, conclusion }
    }
}

/// Adds the variables of `e` that are the whole content of a value of one of Lean's own types.
pub fn contents(types: &Types, e: &Exp, out: &mut Contents) {
    walk(e, &mut |e| {
        if let CaseE(_, e1, _) = &e.it
            && let TupE(es) = &e1.it
            && let [content] = es.as_slice()
            && let VarE(x) = &strip(content).it
            && let Ok(t) = types.reduce(&e.note)
            && types.is_own(&t).is_some_and(|own| own.read.is_some())
        {
            out.entry(x.it.clone()).or_insert(t);
        }
    });
}

impl Cx<'_> {
    /// Adds what a premise says to the steps.
    pub fn state(&mut self, p: &Prem) -> Result<()> {
        match &p.it {
            IfPr(e) => {
                if let BinE(BinOp::And, _, e1, e2) = &e.it {
                    return [e1, e2].into_iter().try_for_each(|e| self.state(&ph(IfPr(e.clone()), p.at)));
                }
                let prop = self.prop(e)?;
                self.cond(prop);
            }
            LetPr(_, e1, e2) => {
                let e = exp(CmpE(CmpOp::Eq, OpTyp::Bool, e1.clone(), e2.clone()), p.at, bool_t(p.at));
                let prop = self.prop(&e)?;
                self.cond(prop);
            }
            RulePr(x, args, _, e) => {
                ensure!(args.is_empty(), "a relation with parameters");
                let prop = self.holds(x, e)?;
                self.cond(prop);
            }
            ElsePr => bail!("an `otherwise` for each element"),
            IterPr(p1, ite) => {
                let mut inner = self.inner();
                let Some((source, pattern)) = self.sources(ite, &mut inner)? else {
                    bail!("a premise for each of nothing")
                };
                inner.state(p1)?;
                self.leave(&inner);
                let steps = std::mem::take(&mut inner.steps);
                let single = !pattern.starts_with('(');
                let each = |body: &str| match source.strip_prefix("List.range ") {
                    Some(n) if single => format!("∀ {pattern} < {n}, {body}"),
                    _ if single => format!("∀ {pattern} ∈ {}, {body}", operand(&source, 50)),
                    _ => {
                        let names = pattern.trim_matches(['(', ')']).replace(',', "");
                        format!("∀ {names}, {pattern} ∈ {} → {body}", operand(&source, 50))
                    }
                };
                if !is_relation(p1) {
                    let body = exists(&steps, "True")?;
                    self.cond(each(&body));
                    return Ok(());
                }
                // The relation may be the one that is defined, which cannot stand under `∃`: that everything it
                // needs is defined is one premise, and that it holds of what is defined another.
                let (last, before) = steps.split_last().context("a premise")?;
                let Step::Cond(prop) = last else { bail!("a premise that ends in {last:?}") };
                if !before.is_empty() {
                    self.cond(each(&exists(before, "True")?));
                }
                let mut body = prop.clone();
                for s in before.iter().rev() {
                    body = match s {
                        Step::Let { var, term, .. } => {
                            format!("∀ {var}, {} = some {var} → {body}", operand(term, 50))
                        }
                        Step::Need { name: Some(h), prop } => format!("∀ {h} : {prop}, {body}"),
                        Step::Need { .. } | Step::Cond(_) => body,
                        _ => bail!("a relation of what a relation gives"),
                    };
                }
                self.cond(each(&body));
            }
        }
        Ok(())
    }

    /// That the relation holds of the parts of `e`.
    fn holds(&mut self, x: &Id, e: &Exp) -> Result<String> {
        let rel = self.lang.types.env.rels.get(&x.it).context("a relation")?.clone();
        let mut terms = Vec::new();
        if let Some(open) = self.lang.open.borrow().get(&key(&x.it)) {
            self.open.extend(open);
            terms.extend(open.iter().map(|p| p.to_string()));
        }
        terms.extend(self.values(&parts(&rel.typ), &components(e), &mut Subst::default())?);
        Ok(app(&format!("Spec.{}", names::def(&x.it)), &terms))
    }

    fn values(&mut self, parts: &[(Id, Typ)], es: &[Exp], s: &mut Subst) -> Result<Vec<String>> {
        ensure!(parts.len() == es.len(), "{} values for {} parts", es.len(), parts.len());
        let mut out = Vec::new();
        for ((x, t), e) in parts.iter().zip(es) {
            out.push(self.exp_as(e, &s.typ(t))?);
            s.add_var(x, e.clone());
        }
        Ok(out)
    }
}

fn is_relation(p: &Prem) -> bool {
    match &p.it {
        RulePr(..) => true,
        IterPr(p1, _) => is_relation(p1),
        _ => false,
    }
}

/// The parts of what a relation is over.
pub fn parts(t: &Typ) -> Vec<(Id, Typ)> {
    match &t.it {
        TupT(xts) => xts.clone(),
        _ => vec![(id("_", t.at), t.clone())],
    }
}

pub fn components(e: &Exp) -> Vec<Exp> {
    if let TupE(es) = &e.it { es.clone() } else { vec![e.clone()] }
}

/// Relations and functions can have one name; the parameters of a relation are kept under this.
pub fn key(x: &str) -> Name {
    format!("rel {x}").into()
}
