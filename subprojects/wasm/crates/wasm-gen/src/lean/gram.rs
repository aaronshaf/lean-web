//! Grammars as inductive propositions: `G s v` if the string `s` stands for the value `v`, with a constructor for
//! each production. A grammar whose values are all the same, `()`, is a proposition over the string alone.
//!
//! A constructor has a variable for the string of each symbol that is a grammar. Under an iteration it is a list of
//! strings, and so is every value that is not written down: nothing is hidden behind an `∃`, under which the grammar
//! that is being defined could not stand.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, anyhow, bail, ensure};
use spectec::il::*;
use spectec::subst::Subst;

use super::con::{Builder, Contents, Item, contents};
use super::exp::{Cx, Lang, app, hint, identifiers, infix, operand, paren, strip};
use super::names;
use super::types::*;

/// What the strings are made of.
const LETTER: &str = "byte";

pub struct Gram<'a> {
    pub id: &'a Id,
    pub params: &'a [Param],
    pub typ: &'a Typ,
    pub prods: &'a [Prod],
}

/// A list, and the name for one of its elements.
struct Source {
    element: String,
    list: String,
}

fn is_unit(t: &Typ) -> bool {
    matches!(&t.it, TupT(xts) if xts.is_empty())
}

/// `∀ x y, (x, y) ∈ List.zip xs ys → body`, over the lists whose elements `body` has.
fn each(sources: &[Source], opt: bool, body: &str) -> Result<String> {
    let (pattern, all) = zipped(sources, opt, body).with_context(|| format!("{body} under an iteration"))?;
    Ok(match pattern.strip_prefix('(') {
        None => format!("∀ {pattern} ∈ {}, {body}", operand(&all, 50)),
        Some(names) => {
            let names = names.trim_end_matches(')').replace(',', "");
            format!("∀ {names}, {pattern} ∈ {} → {}", operand(&all, 50), operand(body, 25))
        }
    })
}

/// The lists whose elements a term has, as one list with a pattern for its elements.
fn zipped(sources: &[Source], opt: bool, term: &str) -> Option<(String, String)> {
    let words = identifiers(term);
    let used: Vec<&Source> = sources.iter().filter(|s| words.contains(&s.element)).collect();
    let (last, before) = used.split_last()?;
    let zip = if opt { "zip?" } else { "List.zip" };
    let all = before
        .iter()
        .rev()
        .fold(last.list.clone(), |all, s| format!("{zip} {} {}", paren(&s.list), paren(&all)));
    let names: Vec<&str> = used.iter().map(|s| s.element.as_str()).collect();
    Some((if let [x] = names[..] { x.to_string() } else { format!("({})", names.join(", ")) }, all))
}

/// Translates the symbols of a production.
struct Symbols<'b, 'l> {
    b: &'b mut Builder<'l>,
    /// The parameters that are grammars, with the types of their values.
    local: &'b Map<(String, Typ)>,
}

impl<'l> Symbols<'_, 'l> {
    fn lang(&self) -> &'l Lang {
        self.b.cx.lang
    }

    /// A grammar as a proposition over a string and a value, and the type of the value.
    fn grammar(&mut self, x: &Id, args: &[Arg]) -> Result<(String, Typ)> {
        if let Some((name, t)) = self.local.get(&x.it) {
            ensure!(args.is_empty(), "arguments of the parameter {}", x.it);
            return Ok((name.clone(), t.clone()));
        }
        let g = self.lang().types.env.find_gram(x).map_err(|e| anyhow!("{e}"))?;
        let mut s = Subst::default();
        // Grammars come first, and types are found from them.
        let (mut front, mut back) = (Vec::new(), Vec::new());
        for (p, a) in g.params.iter().zip(args) {
            match (&p.it, &a.it) {
                (ExpP(x, t), ExpA(e)) => {
                    back.push(self.b.cx.exp_as(e, &s.typ(t))?);
                    s.add_var(x, e.clone());
                }
                (TypP(x), TypA(t)) => s.add_typ(x, t.clone()),
                (GramP(x, ps, _), GramA(g)) => {
                    let VarG(y, args) = &g.it else {
                        bail!("the grammar {} as an argument", spectec::print::sym(g))
                    };
                    ensure!(ps.is_empty(), "a parameter with parameters");
                    front.push(self.grammar(y, args)?.0);
                    s.add_gram(x, g.clone());
                }
                _ => bail!("an argument of the grammar {}", x.it),
            }
        }
        front.append(&mut back);
        Ok((app(&format!("Spec.{}", names::def(&x.it)), &front), s.typ(&g.typ)))
    }

    /// The type of the values of a symbol.
    fn typ(&mut self, g: &Sym) -> Result<Typ> {
        Ok(match &g.it {
            VarG(x, args) => {
                let mark = self.b.cx.steps.len();
                let t = self.grammar(x, args)?.1;
                self.b.cx.steps.truncate(mark);
                t
            }
            NumG(_) | RangeG(..) => nat_t(g.at),
            IterG(g1, ite) => {
                let mut b = Builder { cx: self.b.cx.inner(), items: vec![] };
                self.elements(ite, &mut b.cx)?;
                let t = Symbols { b: &mut b, local: self.local }.typ(g1)?;
                sequence(&t, if matches!(ite.iter, Iter::Opt) { Iter::Opt } else { Iter::List })
            }
            AttrG(_, g1) => self.typ(g1)?,
            EpsG | SeqG(_) => unit_t(g.at),
            TextG(_) | AltG(_) => bail!("the type of {}", spectec::print::sym(g)),
        })
    }

    /// The variables that an iteration names, bound in `inner` to the elements of their sequences.
    fn elements(&mut self, ite: &IterExp, inner: &mut Cx<'l>) -> Result<Vec<Source>> {
        let mut out = Vec::new();
        for (x, source) in &ite.vars {
            let (list, t) = self.b.cx.exp(source)?;
            let t1 = element(&self.lang().types.reduce(&t)?)?.0;
            out.push(Source { element: inner.bind(&x.it, &t1), list });
        }
        Ok(out)
    }

    /// The string that a symbol derives, with everything that has to hold of it. `value` is the value it has to have.
    fn symbol(&mut self, g: &Sym, value: Option<String>) -> Result<String> {
        Ok(match &g.it {
            EpsG => "[]".into(),
            NumG(n) => {
                if let Some(v) = value {
                    self.b.premise(infix(&v, "=", &n.to_string(), 50, true));
                }
                format!("[0x{n:02X}]")
            }
            SeqG(gs) => {
                let mut all: Vec<String> = Vec::new();
                for g in gs {
                    let s = self.symbol(g, None)?;
                    match (all.last_mut(), s.strip_prefix('[')) {
                        _ if s == "[]" => {}
                        // Letters that follow each other are one list.
                        (Some(last), Some(rest)) if last.starts_with('[') => {
                            *last = format!("{}, {rest}", last.trim_end_matches(']'));
                        }
                        _ => all.push(s),
                    }
                }
                let sum = |a: String, b: String| infix(&a, "++", &b, 65, true);
                all.into_iter().reduce(sum).unwrap_or_else(|| "[]".into())
            }
            RangeG(a, b) => {
                let (NumG(a), NumG(b)) = (&a.it, &b.it) else { bail!("a range of what is no letter") };
                let letter = ph(VarT(id(LETTER, g.at), vec![]), g.at);
                // A value that is read from a letter says which one it is.
                let known =
                    self.b.cx.reads.iter().find(|(t, _, u)| Some(t) == value.as_ref() && eq_typ(u, &letter));
                let x = match known {
                    Some((_, x, _)) => x.clone(),
                    None => {
                        let x = self.b.cx.fresh("b");
                        self.b.items.push(Item::Binder(x.clone(), self.b.cx.typ(&letter)?));
                        if let Some(v) = value {
                            self.b.premise(format!("{x}.toNat = {}", operand(&v, 50)));
                        }
                        x
                    }
                };
                if *a > 0 {
                    self.b.premise(format!("0x{a:02X} ≤ {x}"));
                }
                if *b < 0xFF {
                    self.b.premise(format!("{x} ≤ 0x{b:02X}"));
                }
                format!("[{x}]")
            }
            VarG(x, args) => {
                let (f, t) = self.grammar(x, args)?;
                self.b.drain()?;
                let s = self.b.cx.fresh("bs");
                self.b.items.push(Item::Binder(s.clone(), format!("List {}", self.b.cx.typ(&letter(g))?)));
                let mut all = vec![s.clone()];
                if !is_unit(&t) {
                    all.push(match value {
                        Some(v) => v,
                        None => {
                            let v = self.b.cx.fresh(&hint(&t));
                            self.b.items.push(Item::Binder(v.clone(), self.b.cx.typ(&t)?));
                            v
                        }
                    });
                }
                self.b.premise(app(&f, &all));
                self.b.cx.sizes.push((spectec::print::sym(g), s.clone()));
                s
            }
            AttrG(e, g1) => {
                let t = self.typ(g1)?;
                let v = self.b.cx.exp_as(e, &t)?;
                self.b.drain()?;
                self.symbol(g1, Some(v))?
            }
            IterG(g1, ite) => self.iteration(g1, ite, value)?,
            TextG(_) | AltG(_) => bail!("the symbol {}", spectec::print::sym(g)),
        })
    }

    fn iteration(&mut self, g: &Sym, ite: &IterExp, value: Option<String>) -> Result<String> {
        let opt = matches!(ite.iter, Iter::Opt);
        let mut inner = Builder { cx: self.b.cx.inner(), items: vec![] };
        let mut sources = self.elements(ite, &mut inner.cx)?;
        self.b.drain()?;
        // The value is a sequence, with a value for each string.
        let one = match value {
            Some(list) => {
                let t = Symbols { b: &mut inner, local: self.local }.typ(g)?;
                let element = inner.cx.fresh(&hint(&t));
                sources.push(Source { element: element.clone(), list });
                Some(element)
            }
            None => None,
        };
        let s = Symbols { b: &mut inner, local: self.local }.symbol(g, one)?;
        self.b.cx.leave(&inner.cx);
        // What is new for each element is a list outside.
        let mut premises = Vec::new();
        for item in inner.items {
            match item {
                Item::Binder(x, t) => {
                    let list = self.b.cx.fresh(&format!("{x}{}", if opt { "?" } else { "*" }));
                    let t = app(if opt { "Option" } else { "List" }, &[t]);
                    self.b.items.push(Item::Binder(list.clone(), t));
                    sources.push(Source { element: x, list });
                }
                Item::Premise(p) => premises.push(p),
                Item::Proof(..) => bail!("a proof for each element"),
            }
        }
        let first = sources.first().context("an iteration of what has no variable")?.list.clone();
        match &ite.iter {
            Iter::ListN(n, x) => {
                ensure!(x.is_none(), "an iteration of a symbol with an index");
                let n = self.b.cx.exp_nat(n)?;
                self.b.drain()?;
                self.b.premise(format!("{}.length = {n}", paren(&first)));
            }
            Iter::List1 => self.b.premise(format!("{} ≠ []", operand(&first, 50))),
            Iter::Opt | Iter::List => {}
        }
        let measure = |xs: &str| format!("{}.{}", paren(xs), if opt { "isSome" } else { "length" });
        for other in &sources[1..] {
            self.b.premise(format!("{} = {}", measure(&first), measure(&other.list)));
        }
        for p in premises {
            self.b.premise(each(&sources, opt, &p)?);
        }
        let (pattern, all) = zipped(&sources, opt, &s).context("an iteration of one string")?;
        let strings = if pattern == s { all } else { format!("{}.map fun {pattern} => {s}", paren(&all)) };
        Ok(format!("{}.{}", paren(&strings), if opt { "getD []" } else { "flatten" }))
    }
}

fn letter(g: &Sym) -> Typ {
    ph(VarT(id(LETTER, g.at), vec![]), g.at)
}

/// The variables that a symbol reads as numbers from values of Lean's own types.
pub fn read(types: &Types, g: &Sym, out: &mut Contents) {
    match &g.it {
        AttrG(e, g1) => {
            if let (VarE(x), RangeG(..)) = (&strip(e).it, &g1.it) {
                out.insert(x.it.clone(), letter(g));
            }
            contents(types, e, out);
            read(types, g1, out);
        }
        SeqG(gs) | AltG(gs) => gs.iter().for_each(|g| read(types, g, out)),
        IterG(g1, _) => read(types, g1, out),
        _ => {}
    }
}

/// The words of a value that tell which production it comes from: its cases and its numbers, from the outside in.
fn words(e: &Exp, out: &mut Vec<String>) {
    match &e.it {
        CaseE(op, e1, _) => {
            let name = names::case(op);
            if name != "mk" {
                out.push(name);
            }
            words(e1, out);
        }
        NumE(Num::Nat(n)) => out.push(n.to_string()),
        SubE(e1, ..) | OptE(Some(e1)) | CvtE(e1, ..) | IterE(e1, _) => words(e1, out),
        TupE(es) | ListE(es) => es.iter().for_each(|e| words(e, out)),
        CatE(e1, e2) => [e1, e2].into_iter().for_each(|e| words(e, out)),
        _ => {}
    }
}

/// The last grammar that a symbol has in it.
fn last_grammar(g: &Sym) -> Option<&Id> {
    match &g.it {
        VarG(x, _) => Some(x),
        SeqG(gs) => gs.iter().rev().find_map(last_grammar),
        AttrG(_, g1) | IterG(g1, _) => last_grammar(g1),
        _ => None,
    }
}

/// A name for a production, from its value or from what it is made of.
fn production(p: &Prod, single: bool) -> String {
    let mut all = Vec::new();
    words(&p.exp, &mut all);
    all.retain(|w| w.starts_with(|c: char| c.is_ascii_alphanumeric()));
    let name = all.join("_");
    if single {
        "mk".into()
    } else if name.starts_with(|c: char| c.is_ascii_alphabetic()) {
        names::rule(&name)
    } else {
        // The grammar's name without the letter for its format.
        last_grammar(&p.sym)
            .map_or("mk".into(), |x| names::rule(x.it.trim_end_matches('_').get(1..).unwrap_or("mk")))
    }
}

/// Grammars that need each other, or one.
pub fn grammars(lang: &Lang, grams: &[Gram]) -> Result<Vec<String>> {
    let mut out = Vec::new();
    for g in grams {
        out.push(inductive(lang, g).with_context(|| g.id.it.to_string())?);
    }
    Ok(vec![if out.len() == 1 { out.remove(0) } else { format!("mutual\n{}end\n", out.join("\n")) }])
}

fn inductive(lang: &Lang, g: &Gram) -> Result<String> {
    let name = format!("Spec.{}", names::def(&g.id.it));
    let mut local: Map<(String, Typ)> = Map::new();
    let mut cx = Cx::new(lang);
    let bytes = "List Byte";
    // Types and grammars stay the same in a recursion, and values need not.
    let (mut head, mut from) = (String::new(), String::new());
    let mut fixed: Vec<String> = Vec::new();
    for p in g.params {
        match &p.it {
            TypP(x) => head += &format!(" {{{} : Type}}", names::ident(&x.it)),
            GramP(x, ps, t) => {
                ensure!(ps.is_empty(), "a parameter with parameters");
                let name = names::def(&x.it);
                head += &format!(" ({name} : {bytes} → {} → Prop)", operand(&cx.typ(t)?, 25));
                local.insert(x.it.clone(), (name.clone(), t.clone()));
                fixed.push(name);
            }
            ExpP(x, t) => {
                let typ = cx.typ(t)?;
                from += &format!("({} : {typ}) → ", cx.bind(&x.it, t));
            }
            DefP(..) => bail!("a grammar over a function"),
        }
    }
    let result =
        if is_unit(g.typ) { String::new() } else { format!("{} → ", operand(&cx.typ(g.typ)?, 25)) };
    let mut out =
        format!("/-- `{}` -/\ninductive {name}{head} : {from}{bytes} → {result}Prop where\n", g.id.it);
    let mut taken: BTreeMap<String, usize> = BTreeMap::new();
    let all: BTreeSet<String> = g.prods.iter().map(|p| production(p, false)).collect();
    for p in g.prods {
        let base = production(p, g.prods.len() == 1);
        let n = taken.entry(base.clone()).and_modify(|n| *n += 1).or_insert(1);
        while *n > 1 && all.contains(&format!("{}_{n}", base)) {
            *n += 1;
        }
        let con = if *n == 1 { base.clone() } else { format!("{}_{n}", base) };
        let here = || format!("line {}, {con}", p.at.left.line);
        let mut b = Builder::new(lang);
        let exps: Vec<Param> = g.params.iter().filter(|p| matches!(p.it, ExpP(..))).cloned().collect();
        b.quantify(&exps, &Contents::new())?;
        let mut args = fixed.clone();
        for p in &exps {
            if let ExpP(x, _) = &p.it {
                args.push(b.cx.vars[&x.it].term.clone());
            }
        }
        let mut numbers = Contents::new();
        read(&lang.types, &p.sym, &mut numbers);
        b.quantify(&p.quants, &numbers).with_context(here)?;
        let s = Symbols { b: &mut b, local: &local }.symbol(&p.sym, None).with_context(here)?;
        b.premises(&p.prems).with_context(here)?;
        args.push(s);
        if !is_unit(g.typ) {
            let v = b.cx.exp_as(&p.exp, g.typ).with_context(here)?;
            b.drain()?;
            args.push(v);
        }
        out += &b.finish(&con, app(&name, &args)).text();
    }
    Ok(out)
}
