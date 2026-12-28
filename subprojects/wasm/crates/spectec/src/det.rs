//! Which variables something determines: those that matching finds. Every variable of a rule
//! has to be determined somewhere in it.

use crate::il::*;

/// The sources of an iteration over the variables that the body determines.
fn sources(body: &Sets, ite: &IterExp) -> Sets {
    all(&ite.vars, |(x, e)| if body.var.contains(&x.it) { det_exp(e) } else { Sets::default() })
}

fn bound_vars(ite: &IterExp) -> Sets {
    all(&ite.vars, |(x, _)| Sets::bound_var(x))
}

fn det_iter(it: &Iter) -> Sets {
    match it {
        Iter::ListN(e, _) => det_exp(e),
        _ => Sets::default(),
    }
}

fn det_iterexp(body: Sets, ite: &IterExp) -> Sets {
    let sources = sources(&body, ite);
    body.minus(&bound_iter(&ite.iter)).minus(&bound_vars(ite)).plus(det_iter(&ite.iter)).plus(sources)
}

pub fn det_typ(t: &Typ) -> Sets {
    match &t.it {
        VarT(_, args) => all(args, det_arg),
        BoolT | NumT(_) | TextT => Sets::default(),
        TupT(xts) => all_dep(xts, &|(_, t)| det_typ(t), &|(x, _)| Sets::bound_var(x)),
        IterT(t1, it) => det_typ(t1).plus(det_iter(it)),
    }
}

/// Arithmetic counts as determining its operands: formulas are sometimes inverted. So does the
/// last argument of a function, which is then taken to be a bijection in it.
pub fn det_exp(e: &Exp) -> Sets {
    match &e.it {
        VarE(x) => Sets::bound_var(x),
        BoolE(_) | NumE(_) | TextE(_) | SizeE(_) => Sets::default(),
        CvtE(e1, _, _) | TheE(e1) | LiftE(e1) | SubE(e1, _, _) => det_exp(e1),
        UnE(op, _, e1) if *op != UnOp::Not => det_exp(e1),
        BinE(op, _, e1, e2) if !op.is_bool() => det_exp(e1).plus(det_exp(e2)),
        CatE(e1, e2) => det_exp(e1).plus(det_exp(e2)),
        OptE(eo) => all(eo, det_exp),
        ListE(es) | TupE(es) => all(es, det_exp),
        CaseE(_, e1, _) | UncaseE(e1, _) => det_exp(e1),
        StrE(efs, _) => all(efs, |(_, e)| det_exp(e)),
        IterE(e1, ite) => det_iterexp(det_exp(e1), ite),
        CallE(_, args) => match args.last() {
            None => Sets::default(),
            Some(last) => all(args, det_idx_arg).plus(det_arg(last)),
        },
        _ => det_idx_exp(e),
    }
}

fn det_cond_exp(e: &Exp) -> Sets {
    match &e.it {
        UnE(UnOp::Not, _, e1) => det_cond_exp(e1),
        BinE(op, _, e1, e2) if op.is_bool() => det_cond_exp(e1).plus(det_cond_exp(e2)),
        CmpE(CmpOp::Eq, _, e1, e2) => det_exp(e1).plus(det_exp(e2)),
        MemE(e1, e2) => det_exp(e1).plus(det_quant_exp(e2)),
        _ => det_quant_exp(e),
    }
}

fn det_idx_exp(e: &Exp) -> Sets {
    match &e.it {
        VarE(_) => Sets::default(),
        LiftE(e1) | SubE(e1, _, _) | CaseE(_, e1, _) => det_idx_exp(e1),
        OptE(eo) => all(eo, det_idx_exp),
        ListE(es) | TupE(es) => all(es, det_idx_exp),
        StrE(efs, _) => all(efs, |(_, e)| det_idx_exp(e)),
        IterE(e1, ite) => {
            let body = det_idx_exp(e1);
            let sources = sources(&body, ite);
            let iter = match &ite.iter {
                Iter::ListN(e, x) => det_idx_exp(e).plus(all(x, Sets::bound_var)),
                _ => Sets::default(),
            };
            body.minus(&bound_vars(ite)).plus(iter).plus(sources)
        }
        CallE(_, args) => all(args, det_idx_arg),
        IdxE(e1, e2) => det_quant_exp(e1).plus(det_exp(e2)),
        _ => det_quant_exp(e),
    }
}

fn det_quant_exp(e: &Exp) -> Sets {
    match &e.it {
        VarE(x) => Sets::bound_var(x),
        BoolE(_) | NumE(_) | TextE(_) | SizeE(_) => Sets::default(),
        UnE(_, _, e1) | ProjE(e1, _) | TheE(e1) | LiftE(e1) | LenE(e1) => det_quant_exp(e1),
        CvtE(e1, _, _) | SubE(e1, _, _) => det_quant_exp(e1),
        DotE(e1, _) | CaseE(_, e1, _) | UncaseE(e1, _) => det_quant_exp(e1),
        BinE(_, _, e1, e2)
        | CmpE(_, _, e1, e2)
        | IdxE(e1, e2)
        | MemE(e1, e2)
        | CatE(e1, e2)
        | CompE(e1, e2) => det_quant_exp(e1).plus(det_quant_exp(e2)),
        SliceE(e1, e2, e3) => det_quant_exp(e1).plus(det_quant_exp(e2)).plus(det_quant_exp(e3)),
        UpdE(e1, p, e2) | ExtE(e1, p, e2) => {
            det_quant_exp(e1).plus(det_quant_path(p)).plus(det_quant_exp(e2))
        }
        OptE(eo) => all(eo, det_quant_exp),
        ListE(es) | TupE(es) => all(es, det_quant_exp),
        StrE(efs, _) => all(efs, |(_, e)| det_quant_exp(e)),
        IterE(e1, ite) => {
            let body = det_quant_exp(e1);
            let sources = sources(&body, ite);
            let iter = match &ite.iter {
                Iter::ListN(e, _) => det_quant_exp(e),
                _ => Sets::default(),
            };
            body.minus(&bound_iter(&ite.iter)).minus(&bound_vars(ite)).plus(iter).plus(sources)
        }
        CallE(_, args) => all(args, |a| match &a.it {
            ExpA(e) => det_quant_exp(e),
            _ => Sets::default(),
        }),
    }
}

fn det_quant_path(p: &Path) -> Sets {
    match &p.it {
        RootP => Sets::default(),
        IdxP(p1, e) => det_quant_path(p1).plus(det_quant_exp(e)),
        SliceP(p1, e1, e2) => det_quant_path(p1).plus(det_quant_exp(e1)).plus(det_quant_exp(e2)),
        DotP(p1, _) => det_quant_path(p1),
    }
}

pub fn det_sym(g: &Sym) -> Sets {
    match &g.it {
        VarG(_, args) => all(args, det_arg),
        NumG(_) | TextG(_) | EpsG => Sets::default(),
        SeqG(gs) | AltG(gs) => all(gs, det_sym),
        RangeG(g1, g2) => det_sym(g1).plus(det_sym(g2)),
        IterG(g1, ite) => det_iterexp(det_sym(g1), ite),
        AttrG(e, g1) => det_exp(e).plus(det_sym(g1)),
    }
}

pub fn det_prem(p: &Prem) -> Sets {
    match &p.it {
        RulePr(_, _, _, e) => det_exp(e),
        IfPr(e) => det_cond_exp(e),
        LetPr(_, e1, _) => det_exp(e1),
        ElsePr => Sets::default(),
        IterPr(p1, ite) => det_iterexp(det_prem(p1), ite),
    }
}

pub fn det_arg(a: &Arg) -> Sets {
    match &a.it {
        ExpA(e) => det_exp(e),
        // These have to be names.
        TypA(t) => free_typ(t),
        GramA(g) => free_sym(g),
        DefA(x) => Sets { def: [x.it.clone()].into(), ..Sets::default() },
    }
}

fn det_idx_arg(a: &Arg) -> Sets {
    match &a.it {
        ExpA(e) => det_idx_exp(e),
        _ => Sets::default(),
    }
}
