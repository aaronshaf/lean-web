//! Prints the internal language the way the official tool does (`--print-il`).

use crate::il::*;

fn word(s: &str) -> String {
    let plain = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '\'' | '#');
    if s.chars().all(plain) { s.to_string() } else { format!("`{s}`") }
}

fn list<T>(xs: &[T], sep: &str, f: impl Fn(&T) -> String) -> String {
    xs.iter().map(f).collect::<Vec<_>>().join(sep)
}

fn mixop(op: &Mixop) -> String {
    word(&op.text())
}

fn atom(a: &Atom) -> String {
    word(a.it.text())
}

/// A text literal with OCaml's escapes.
fn text(s: &[u8]) -> String {
    let mut out = String::from("\"");
    for &c in s {
        match c {
            b'"' => out += "\\\"",
            b'\\' => out += "\\\\",
            b'\n' => out += "\\n",
            b'\t' => out += "\\t",
            b'\r' => out += "\\r",
            8 => out += "\\b",
            b' '..=b'~' => out.push(c as char),
            _ => out += &format!("\\{c:03}"),
        }
    }
    out + "\""
}

pub fn iter(it: &Iter) -> String {
    match it {
        Iter::Opt => "?".into(),
        Iter::List => "*".into(),
        Iter::List1 => "+".into(),
        Iter::ListN(e, None) => format!("^{}", exp(e)),
        Iter::ListN(e, Some(x)) => format!("^({}<{})", word(&x.it), exp(e)),
    }
}

pub fn typ(t: &Typ) -> String {
    match &t.it {
        VarT(x, a) => word(&x.it) + &args(a),
        BoolT => "bool".into(),
        NumT(n) => n.text().into(),
        TextT => "text".into(),
        TupT(xts) if xts.len() == 1 => format!("({},)", typbind(&xts[0])),
        TupT(xts) => format!("({})", list(xts, ", ", typbind)),
        IterT(t1, it) => typ(t1) + &iter(it),
    }
}

fn typbind((x, t): &(Id, Typ)) -> String {
    if &*x.it == "_" { typ(t) } else { format!("{} : {}", word(&x.it), typ(t)) }
}

/// The name of the type of an expression.
fn typ_name(t: &Typ) -> String {
    match &t.it {
        VarT(x, _) => word(&x.it),
        _ => unreachable!("notation of the type {}", typ(t)),
    }
}

fn typ_args(t: &Typ) -> String {
    match &t.it {
        TupT(xts) if xts.is_empty() => String::new(),
        TupT(_) => typ(t),
        _ => format!("({})", typ(t)),
    }
}

/// What a type is defined as, with the space or the line break before it.
pub fn deftyp(dt: &DefTyp) -> String {
    let con = |c: &Content| {
        let mut out = String::new();
        if !c.prems.is_empty() {
            if !c.quants.is_empty() {
                out += &format!(" {}", quants(&c.quants));
            }
            c.prems.iter().for_each(|p| out += &format!("\n    -- {}", prem(p)));
        }
        out
    };
    match &dt.it {
        AliasT(t) => format!(" {}", typ(t)),
        StructT(tfs) => {
            let field = |f: &TypField| atom(&f.atom) + " " + &typ(&f.con.typ) + &con(&f.con);
            format!("\n{{\n  {}\n}}", list(tfs, ",\n  ", field))
        }
        VariantT(tcs) => {
            let case = |c: &TypCase| mixop(&c.op) + &typ_args(&c.con.typ) + &con(&c.con);
            format!("\n  | {}", list(tcs, "\n  | ", case))
        }
    }
}

pub fn exp(e: &Exp) -> String {
    let field = |(a, e): &(Atom, Exp)| atom(a) + " " + &exp(e);
    match &e.it {
        VarE(x) => word(&x.it),
        BoolE(b) => b.to_string(),
        NumE(n) => n.text(),
        TextE(s) => text(s),
        UnE(op, _, e1) => format!("{} {}", op.text(), exp(e1)),
        BinE(op, _, e1, e2) => format!("({} {} {})", exp(e1), op.text(), exp(e2)),
        CmpE(op, _, e1, e2) => format!("({} {} {})", exp(e1), op.text(), exp(e2)),
        IdxE(e1, e2) => format!("{}[{}]", exp(e1), exp(e2)),
        SliceE(e1, e2, e3) => format!("{}[{} : {}]", exp(e1), exp(e2), exp(e3)),
        UpdE(e1, p, e2) => format!("{}[{} = {}]", exp(e1), path(p), exp(e2)),
        ExtE(e1, p, e2) => format!("{}[{} =++ {}]", exp(e1), path(p), exp(e2)),
        StrE(efs, _) => format!("{{{}}}", list(efs, ", ", field)),
        DotE(e1, a) => format!("{}.{}_{}", exp(e1), atom(a), typ_name(&e1.note)),
        CompE(e1, e2) => format!("{} +++ {}", exp(e1), exp(e2)),
        MemE(e1, e2) => format!("({} <- {})", exp(e1), exp(e2)),
        LenE(e1) => format!("|{}|", exp(e1)),
        SizeE(_) => "0".into(),
        TupE(es) if es.len() == 1 => format!("({},)", exp(&es[0])),
        TupE(es) => format!("({})", list(es, ", ", exp)),
        CallE(x, a) => format!("${}{}", word(&x.it), args(a)),
        IterE(e1, ite) => exp(e1) + &iterexp(ite),
        ProjE(e1, i) => format!("{}.{i}", exp(e1)),
        UncaseE(e1, op) => format!("{}!{}_{}", exp(e1), mixop(op), typ_name(&e1.note)),
        OptE(eo) => format!("?({})", eo.as_ref().map(exp).unwrap_or_default()),
        TheE(e1) => format!("!({})", exp(e1)),
        ListE(es) => format!("[{}]", list(es, " ", exp)),
        LiftE(e1) => format!("lift({})", exp(e1)),
        CatE(e1, e2) => format!("{} ++ {}", exp(e1), exp(e2)),
        CaseE(op, e1, _) => format!("{}_{}{}", mixop(op), typ_name(&e.note), exp_args(e1)),
        CvtE(e1, n1, n2) => format!("({} : {} <:> {})", exp(e1), n1.text(), n2.text()),
        SubE(e1, t1, t2) => format!("({} : {} <: {})", exp(e1), typ(t1), typ(t2)),
    }
}

fn exp_args(e: &Exp) -> String {
    match &e.it {
        TupE(es) if es.is_empty() => String::new(),
        TupE(_) | SubE(..) | BinE(..) | CmpE(..) => exp(e),
        _ => format!("({})", exp(e)),
    }
}

pub fn path(p: &Path) -> String {
    match &p.it {
        RootP => String::new(),
        IdxP(p1, e) => format!("{}[{}]", path(p1), exp(e)),
        SliceP(p1, e1, e2) => format!("{}[{} : {}]", path(p1), exp(e1), exp(e2)),
        DotP(p1, a) => {
            let dot = if matches!(p1.it, RootP) { "" } else { "." };
            format!("{}{dot}{}_{}", path(p1), atom(a), typ_name(&p1.note))
        }
    }
}

fn iterexp(ite: &IterExp) -> String {
    let var = |(x, e): &(Id, Exp)| format!("{} <- {}", word(&x.it), exp(e));
    format!("{}{{{}}}", iter(&ite.iter), list(&ite.vars, ", ", var))
}

pub fn sym(g: &Sym) -> String {
    match &g.it {
        VarG(x, a) => word(&x.it) + &args(a),
        NumG(n) => format!("0x{n:02X}"),
        TextG(s) => text(s),
        EpsG => "eps".into(),
        SeqG(gs) => format!("{{{}}}", list(gs, " ", sym)),
        AltG(gs) => format!("({})", list(gs, " | ", sym)),
        RangeG(g1, g2) => format!("({} | ... | {})", sym(g1), sym(g2)),
        IterG(g1, ite) => sym(g1) + &iterexp(ite),
        AttrG(e, g1) => format!("{}:{}", exp(e), sym(g1)),
    }
}

pub fn prem(p: &Prem) -> String {
    match &p.it {
        RulePr(x, a, op, e) => {
            format!("{}{}: {}{}", word(&x.it), args(a), mixop(op), exp_args(e))
        }
        IfPr(e) => format!("if {}", exp(e)),
        LetPr(qs, e1, e2) => format!("let{} {} = {}", quants(qs), exp(e1), exp(e2)),
        ElsePr => "otherwise".into(),
        IterPr(p1, ite) if matches!(p1.it, IterPr(..)) => prem(p1) + &iterexp(ite),
        IterPr(p1, ite) => format!("({}){}", prem(p1), iterexp(ite)),
    }
}

pub fn arg(a: &Arg) -> String {
    match &a.it {
        ExpA(e) => exp(e),
        TypA(t) => format!("syntax {}", typ(t)),
        DefA(x) => format!("def ${}", word(&x.it)),
        GramA(g) => format!("grammar {}", sym(g)),
    }
}

fn args(a: &[Arg]) -> String {
    if a.is_empty() { String::new() } else { format!("({})", list(a, ", ", arg)) }
}

pub fn param(p: &Param) -> String {
    match &p.it {
        ExpP(x, t) => typbind(&(x.clone(), t.clone())),
        TypP(x) => format!("syntax {}", word(&x.it)),
        DefP(x, ps, t) => format!("def ${}{} : {}", word(&x.it), params(ps), typ(t)),
        GramP(x, ps, t) => format!("grammar {}{} : {}", word(&x.it), params(ps), typ(t)),
    }
}

fn params(ps: &[Param]) -> String {
    if ps.is_empty() { String::new() } else { format!("({})", list(ps, ", ", param)) }
}

fn quants(qs: &[Param]) -> String {
    if qs.is_empty() { String::new() } else { format!("{{{}}}", list(qs, ", ", param)) }
}

/// Definitions, each after the file it is from; inside `rec` also after its place there.
pub struct Printer<'a> {
    pub files: &'a Files,
}

impl Printer<'_> {
    fn comment(&self, full: bool, indent: &str, at: Region) -> String {
        if at == NO_REGION {
            return String::new();
        }
        let s = if full { self.files.region(at) } else { self.files.0[at.left.file as usize].clone() };
        format!("{indent};; {s}\n")
    }

    pub fn script(&self, ds: &[Def]) -> String {
        ds.iter().map(|d| self.def(d, false)).collect()
    }

    fn def(&self, d: &Def, full: bool) -> String {
        let pre = format!("\n{}", self.comment(full, "", d.at));
        let prems = |ps: &[Prem]| -> String { ps.iter().map(|p| format!("\n    -- {}", prem(p))).collect() };
        match &d.it {
            TypD(x, _, insts) if insts.len() == 1 => {
                let i = &insts[0];
                let head = word(&x.it) + &quants(&i.quants) + &args(&i.args);
                format!("{pre}syntax {head} ={}\n", deftyp(&i.typ))
            }
            TypD(x, ps, insts) => {
                let inst = |i: &Inst| {
                    let head = word(&x.it) + &quants(&i.quants) + &args(&i.args);
                    let at = self.comment(full, "  ", i.at);
                    format!("\n{at}  syntax {head} ={}\n", deftyp(&i.typ))
                };
                format!("{pre}syntax {}{}{}\n", word(&x.it), params(ps), list(insts, "\n", inst))
            }
            RelD(x, ps, op, t, rules) => {
                let rule = |r: &Rule| {
                    let name = if r.id.it.is_empty() { "_".into() } else { word(&r.id.it) };
                    let at = self.comment(full, "  ", r.at);
                    let head = mixop(&r.op) + &exp_args(&r.exp) + &prems(&r.prems);
                    format!("\n{at}  rule {name}{}:\n    {head}", quants(&r.quants))
                };
                let head = word(&x.it) + &params(ps) + ": " + &mixop(op) + &typ_args(t);
                format!("{pre}relation {head}{}\n", list(rules, "\n", rule))
            }
            DecD(x, ps, t, clauses) => {
                let clause = |c: &Clause| {
                    let head = word(&x.it) + &quants(&c.quants) + &args(&c.args);
                    let at = self.comment(full, "  ", c.at);
                    format!("\n{at}  def ${head} = {}{}", exp(&c.exp), prems(&c.prems))
                };
                let head = word(&x.it) + &params(ps) + " : " + &typ(t);
                format!("{pre}def ${head}{}\n", list(clauses, "", clause))
            }
            GramD(x, ps, t, prods, _) => {
                let prod = |p: &Prod| {
                    let head = quants(&p.quants) + " " + &sym(&p.sym) + " => " + &exp(&p.exp);
                    let at = self.comment(full, "  ", p.at);
                    format!("\n{at}  prod{head}{}", prems(&p.prems))
                };
                let head = word(&x.it) + &params(ps) + " : " + &typ(t);
                format!("{pre}grammar {head}{}\n", list(prods, "", prod))
            }
            RecD(ds) => {
                let ds: String = ds.iter().map(|d| self.def(d, true)).collect();
                format!("{pre}rec {{\n{ds}}}\n")
            }
            HintD(..) => String::new(),
        }
    }
}
