//! The grammar of SpecTec.
//!
//! The official grammar is an LR one with precedences; this parser goes down it by hand, with
//! precedence climbing where the grammar has a table of precedences.

use crate::el::*;
use crate::lex::{IdTok, T, Tok, lex};
use std::collections::BTreeSet;
use std::rc::Rc;

use ArgK::*;
use DefK::*;
use ExpK::*;
use ParamK::*;
use PathK::*;
use PremK::*;
use ProdK::*;
use SymK::*;
use TypK::*;

type R<X> = Result<X, Error>;

/// The names in capitals that are variables, not atoms: those declared so far.
#[derive(Clone, Debug, Default)]
pub struct Vars {
    vars: BTreeSet<Name>,
    scopes: Vec<BTreeSet<Name>>,
}

pub fn script(file: u16, text: &str, vars: &mut Vars) -> R<Vec<Def>> {
    let mut p = Parser { toks: lex(file, text)?, i: 0, vars };
    while p.eat(&T::NlNl) {}
    let mut out = Vec::new();
    while *p.peek() != T::Eof {
        out.push(p.def()?);
        while p.eat(&T::NlNl) {}
    }
    Ok(out)
}

struct Parser<'a> {
    toks: Vec<Tok>,
    i: usize,
    vars: &'a mut Vars,
}

/// The classes of identifiers: atoms, variables, each with a subscript to follow or directly
/// before a parenthesis.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Class {
    Up,
    UpSub,
    UpParen,
    Lo,
    LoSub,
    LoParen,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Assoc {
    Left,
    Right,
    Non,
}

fn prec(t: &T) -> (u8, Assoc) {
    use Assoc::*;
    match t {
        T::Arrow2 | T::Arrow2Sub | T::Impl | T::Dimpl => (1, Right),
        T::Or => (2, Left),
        T::And => (3, Left),
        T::Turnstile | T::TurnstileSub => (4, Non),
        T::Tilesturn | T::TilesturnSub => (5, Non),
        T::SqArrow | T::SqArrowSub | T::SqArrowStar | T::SqArrowStarSub => (6, Right),
        T::Prec | T::Succ | T::PrecSub | T::SuccSub => (6, Right),
        T::BigAnd | T::BigOr | T::BigForall | T::BigExists => (6, Right),
        T::BigAdd | T::BigMul | T::BigCat => (6, Right),
        T::Colon | T::Sub | T::Sup | T::Assign | T::Equiv | T::Approx | T::Sim => (7, Left),
        T::ColonSub | T::EquivSub | T::ApproxSub | T::SimSub => (7, Left),
        T::Comma | T::CommaNl => (8, Left),
        T::Eq | T::Ne | T::Lt | T::Gt | T::Le | T::Ge => (9, Right),
        T::Mem | T::NotMem | T::EqSub => (9, Right),
        T::Arrow | T::ArrowSub => (10, Right),
        T::Semicolon => (11, Left),
        T::Dot | T::Dot2 | T::Dot3 => (12, Left),
        T::Plus | T::Minus | T::Cat => (13, Left),
        T::Star | T::Slash | T::Backslash => (14, Left),
        _ => unreachable!("no precedence for {t:?}"),
    }
}

/// The least precedence an operator needs to be part of the right operand of `t`.
fn operand(t: &T) -> u8 {
    match prec(t) {
        (p, Assoc::Right) => p,
        (p, _) => p + 1,
    }
}

fn infixop(t: &T) -> Option<AtomK> {
    Some(match t {
        T::Dot => AtomK::Dot,
        T::Dot2 => AtomK::Dot2,
        T::Dot3 => AtomK::Dot3,
        T::Semicolon => AtomK::Semicolon,
        T::Slash => AtomK::Slash,
        T::Backslash => AtomK::Backslash,
        T::Arrow => AtomK::Arrow,
        T::Arrow2 => AtomK::Arrow2,
        T::BigAnd => AtomK::BigAnd,
        T::BigOr => AtomK::BigOr,
        T::BigForall => AtomK::BigForall,
        T::BigExists => AtomK::BigExists,
        T::BigAdd => AtomK::BigAdd,
        T::BigMul => AtomK::BigMul,
        T::BigCat => AtomK::BigCat,
        _ => return None,
    })
}

fn infixop_sub(t: &T) -> Option<AtomK> {
    Some(match t {
        T::ArrowSub => AtomK::ArrowSub,
        T::Arrow2Sub => AtomK::Arrow2Sub,
        _ => return None,
    })
}

fn relop_prefix(t: &T) -> Option<AtomK> {
    Some(match t {
        T::Colon => AtomK::Colon,
        T::Sub => AtomK::Sub,
        T::Sup => AtomK::Sup,
        T::Assign => AtomK::Assign,
        T::Equiv => AtomK::Equiv,
        T::Approx => AtomK::Approx,
        T::SqArrow => AtomK::SqArrow,
        T::SqArrowStar => AtomK::SqArrowStar,
        T::Prec => AtomK::Prec,
        T::Succ => AtomK::Succ,
        T::Tilesturn => AtomK::Tilesturn,
        T::Turnstile => AtomK::Turnstile,
        _ => return None,
    })
}

fn relop(t: &T) -> Option<AtomK> {
    if *t == T::Sim { Some(AtomK::Sim) } else { relop_prefix(t) }
}

fn relop_sub_prefix(t: &T) -> Option<AtomK> {
    Some(match t {
        T::EqSub => AtomK::EqualSub,
        T::ColonSub => AtomK::ColonSub,
        T::EquivSub => AtomK::EquivSub,
        T::ApproxSub => AtomK::ApproxSub,
        T::SqArrowSub => AtomK::SqArrowSub,
        T::SqArrowStarSub => AtomK::SqArrowStarSub,
        T::PrecSub => AtomK::PrecSub,
        T::SuccSub => AtomK::SuccSub,
        T::TilesturnSub => AtomK::TilesturnSub,
        T::TurnstileSub => AtomK::TurnstileSub,
        _ => return None,
    })
}

fn relop_sub(t: &T) -> Option<AtomK> {
    if *t == T::SimSub { Some(AtomK::SimSub) } else { relop_sub_prefix(t) }
}

/// What an operator is as an atom, after a backquote.
fn escaped(t: &T) -> Option<AtomK> {
    Some(match t {
        T::Eq => AtomK::Equal,
        T::Ne => AtomK::NotEqual,
        T::Lt => AtomK::Less,
        T::Gt => AtomK::Greater,
        T::Le => AtomK::LessEqual,
        T::Ge => AtomK::GreaterEqual,
        T::Mem => AtomK::Mem,
        T::NotMem => AtomK::NotMem,
        T::Plus => AtomK::Plus,
        T::Minus => AtomK::Minus,
        T::PlusMinus => AtomK::PlusMinus,
        T::MinusPlus => AtomK::MinusPlus,
        T::Star => AtomK::Times,
        T::Sim => AtomK::Not,
        T::And => AtomK::And,
        T::Or => AtomK::Or,
        T::Impl => AtomK::Arrow2,
        T::Dimpl => AtomK::Equiv,
        T::Bar => AtomK::Bar,
        T::Cat => AtomK::Cat,
        T::Comma => AtomK::Comma,
        _ => return infixop(t).or_else(|| relop_prefix(t)),
    })
}

fn cmpop(t: &T) -> Option<CmpOp> {
    Some(match t {
        T::Eq => CmpOp::Eq,
        T::Ne => CmpOp::Ne,
        T::Lt => CmpOp::Lt,
        T::Gt => CmpOp::Gt,
        T::Le => CmpOp::Le,
        T::Ge => CmpOp::Ge,
        _ => return None,
    })
}

fn boolop(t: &T) -> Option<BinOp> {
    Some(match t {
        T::And => BinOp::And,
        T::Or => BinOp::Or,
        T::Impl => BinOp::Impl,
        T::Dimpl => BinOp::Equiv,
        _ => return None,
    })
}

fn binop(t: &T) -> Option<BinOp> {
    Some(match t {
        T::Plus => BinOp::Add,
        T::Minus => BinOp::Sub,
        T::Star => BinOp::Mul,
        T::Slash => BinOp::Div,
        T::Backslash => BinOp::Mod,
        _ => return None,
    })
}

fn unop(t: &T) -> Option<UnOp> {
    Some(match t {
        T::Sim => UnOp::Not,
        T::Plus => UnOp::Plus,
        T::Minus => UnOp::Minus,
        T::PlusMinus => UnOp::PlusMinus,
        T::MinusPlus => UnOp::MinusPlus,
        _ => return None,
    })
}

fn numtyp(t: &T) -> Option<NumTyp> {
    Some(match t {
        T::KNat => NumTyp::Nat,
        T::KInt => NumTyp::Int,
        T::KRat => NumTyp::Rat,
        T::KReal => NumTyp::Real,
        _ => return None,
    })
}

fn is_bar(t: &T) -> bool {
    matches!(t, T::Bar | T::NlBar)
}

fn as_seq_typ(t: Typ) -> Vec<Typ> {
    match &t.it {
        SeqT(ts) if ts.len() >= 2 => ts.clone(),
        _ => vec![t],
    }
}

fn as_seq_exp(e: Exp) -> Vec<Exp> {
    match &e.it {
        SeqE(es) if es.len() >= 2 => es.clone(),
        _ => vec![e],
    }
}

fn as_seq_sym(g: Sym) -> NlList<Sym> {
    match &g.it {
        SeqG(gs) if gs.len() >= 2 => gs.clone(),
        _ => vec![Nl::Elem(g)],
    }
}

fn as_alt_sym(g: Sym) -> NlList<Sym> {
    match &g.it {
        AltG(gs) if gs.len() >= 2 => gs.clone(),
        _ => vec![Nl::Elem(g)],
    }
}

/// The argument of a subscript operator and what follows it, as one sequence.
fn cat_seq_typ(t1: Typ, t2: Typ) -> Typ {
    let at = over([t1.at, t2.at]);
    let mut ts = vec![t1];
    match &t2.it {
        SeqT(rest) => ts.extend(rest.iter().cloned()),
        _ => ts.push(t2),
    }
    ph(SeqT(ts), at)
}

fn cat_seq_exp(e1: Exp, e2: Exp) -> Exp {
    let at = over([e1.at, e2.at]);
    let mut es = vec![e1];
    match &e2.it {
        SeqE(rest) => es.extend(rest.iter().cloned()),
        _ => es.push(e2),
    }
    ph(SeqE(es), at)
}

/// Whether an iteration can follow directly, in arithmetic.
fn is_post_exp(e: &Exp) -> bool {
    matches!(
        e.it,
        VarE(..)
            | AtomE(_)
            | BoolE(_)
            | NumE(..)
            | EpsE
            | ParenE(_)
            | TupE(_)
            | BrackE(..)
            | ListE(_)
            | IdxE(..)
            | SliceE(..)
            | ExtE(..)
            | StrE(_)
            | DotE(..)
            | IterE(..)
            | CvtE(..)
            | CallE(..)
            | HoleE(_)
    )
}

fn is_typfield(t: &Typ) -> bool {
    matches!(&t.it, SeqT(ts) if ts.len() == 2 && matches!(ts[0].it, AtomT(_)))
}

fn is_typcase(t: &Typ) -> bool {
    match &t.it {
        AtomT(_) | InfixT(..) | BrackT(..) => true,
        SeqT(ts) => ts.first().is_some_and(is_typcase),
        _ => false,
    }
}

fn is_typcon(t: &Typ) -> bool {
    match &t.it {
        AtomT(_) | InfixT(..) | BrackT(..) | SeqT(_) => true,
        IterT(t1, _) => is_typcon(t1),
        _ => false,
    }
}

impl Parser<'_> {
    // Tokens.

    fn peek(&self) -> &T {
        &self.toks[self.i].t
    }

    fn peek_at(&self, n: usize) -> &T {
        &self.toks[(self.i + n).min(self.toks.len() - 1)].t
    }

    fn start(&self) -> Pos {
        self.toks[self.i].at.left
    }

    /// The end of what was read last.
    fn end(&self) -> Pos {
        if self.i == 0 { self.start() } else { self.toks[self.i - 1].at.right }
    }

    fn from(&self, left: Pos) -> Region {
        Region { left, right: self.end() }
    }

    fn here(&self) -> Region {
        self.toks[self.i].at
    }

    fn last(&self) -> Region {
        self.toks[self.i - 1].at
    }

    fn next(&mut self) -> T {
        let t = self.peek().clone();
        self.i += 1;
        t
    }

    fn eat(&mut self, t: &T) -> bool {
        let yes = self.peek() == t;
        self.i += yes as usize;
        yes
    }

    fn unexpected<X>(&self, wanted: &str) -> R<X> {
        let msg = format!("syntax error: expected {wanted}, found {:?}", self.peek());
        error(self.here(), msg)
    }

    fn expect(&mut self, t: &T) -> R<()> {
        if self.eat(t) { Ok(()) } else { self.unexpected(&format!("{t:?}")) }
    }

    /// `|`, with the line break before it if there is one.
    fn bar<X>(&mut self) -> Option<NlList<X>> {
        match self.peek() {
            T::Bar => {
                self.i += 1;
                Some(vec![])
            }
            T::NlBar => {
                self.i += 1;
                Some(vec![Nl::Nl])
            }
            _ => None,
        }
    }

    fn expect_bar(&mut self) -> R<()> {
        match self.bar::<()>() {
            Some(_) => Ok(()),
            None => self.unexpected("`|`"),
        }
    }

    fn comma<X>(&mut self) -> Option<NlList<X>> {
        match self.peek() {
            T::Comma => {
                self.i += 1;
                Some(vec![])
            }
            T::CommaNl => {
                self.i += 1;
                Some(vec![Nl::Nl])
            }
            _ => None,
        }
    }

    /// Phrases separated by commas, up to `close`, which is read too.
    fn comma_list<X>(&mut self, close: &T, f: fn(&mut Self) -> R<X>) -> R<Vec<X>> {
        Ok(elems_of(self.comma_nl_list(close, f)?))
    }

    fn comma_nl_list<X>(&mut self, close: &T, f: fn(&mut Self) -> R<X>) -> R<NlList<X>> {
        let mut out = Vec::new();
        while !self.eat(close) {
            out.push(Nl::Elem(f(self)?));
            match self.comma() {
                Some(nl) => out.extend(nl),
                None => {
                    self.expect(close)?;
                    break;
                }
            }
        }
        Ok(out)
    }

    // Identifiers.

    fn class_of(&self, x: &IdTok) -> Class {
        let var = if x.tick {
            x.upper
        } else {
            !x.upper || self.vars.vars.contains(&strip_var_suffix(&id(&x.name, NO_REGION)).it)
        };
        match (var, x.lparen, x.sub && !x.tick) {
            (true, true, _) => Class::LoParen,
            (false, true, _) => Class::UpParen,
            (true, _, true) => Class::LoSub,
            (false, _, true) => Class::UpSub,
            (true, _, false) => Class::Lo,
            (false, _, false) => Class::Up,
        }
    }

    fn class(&self) -> Option<Class> {
        match self.peek() {
            T::Id(x) => Some(self.class_of(x)),
            _ => None,
        }
    }

    fn name(&mut self) -> Name {
        match self.next() {
            T::Id(x) => x.name,
            t => unreachable!("{t:?} is not an identifier"),
        }
    }

    /// An identifier of any class but one before a parenthesis.
    fn any_id(&mut self) -> R<Id> {
        match self.peek() {
            T::Id(x) if !x.lparen => {
                let it = self.name();
                Ok(Id { it, at: self.last() })
            }
            _ => self.unexpected("an identifier"),
        }
    }

    fn make_var(&mut self, x: &Name) {
        self.vars.vars.insert(x.clone());
    }

    fn enter_scope(&mut self) {
        self.vars.scopes.push(self.vars.vars.clone());
    }

    fn exit_scope(&mut self) {
        self.vars.vars = self.vars.scopes.pop().expect("a scope to leave");
    }

    /// A variable where it is declared; one in capitals is a variable from here on.
    fn varid_bind_with_suffix(&mut self) -> R<Id> {
        match self.class() {
            Some(Class::Lo | Class::LoSub) => self.any_id(),
            Some(Class::Up | Class::UpSub) => {
                let x = self.any_id()?;
                self.make_var(&x.it);
                Ok(x)
            }
            _ => self.unexpected("a variable"),
        }
    }

    fn check_bind(x: Id) -> R<Id> {
        if x.it == strip_var_suffix(&x).it {
            Ok(x)
        } else {
            error(x.at, "syntax error: invalid identifier suffix in binding position")
        }
    }

    fn varid_bind(&mut self) -> R<Id> {
        Self::check_bind(self.varid_bind_with_suffix()?)
    }

    fn varid_bind_lparen(&mut self) -> R<Id> {
        let class = self.class();
        let x = Id { it: self.name(), at: self.last() };
        if class == Some(Class::UpParen) {
            self.make_var(&x.it);
        }
        Self::check_bind(x)
    }

    fn at_lparen_id(&self) -> bool {
        matches!(self.peek(), T::Id(x) if x.lparen)
    }

    fn defid(&mut self) -> R<Id> {
        if self.eat(&T::KIf) {
            return Ok(id("if", self.last()));
        }
        self.any_id()
    }

    /// The name of a rule or a fragment: words, numbers and keywords.
    fn ruleid(&mut self) -> R<String> {
        let mut s = match self.next() {
            T::Id(x) if !x.lparen => x.name.to_string(),
            T::NatLit(n) => n.to_string(),
            T::BoolLit(b) => b.to_string(),
            T::KInfinity => "infinity".into(),
            T::KEps => "eps".into(),
            T::KBool => "bool".into(),
            T::KNat => "nat".into(),
            T::KInt => "int".into(),
            T::KRat => "rat".into(),
            T::KReal => "real".into(),
            T::KText => "text".into(),
            T::KIf => "if".into(),
            T::KVar => "var".into(),
            T::KDef => "def".into(),
            T::KRule => "rule".into(),
            T::KRelation => "relation".into(),
            T::KSyntax => "syntax".into(),
            T::KGrammar => "grammar".into(),
            _ => {
                self.i -= 1;
                return self.unexpected("the name of a rule");
            }
        };
        while let T::DotId(x) = self.peek() {
            s += &format!(".{x}");
            self.i += 1;
        }
        Ok(s)
    }

    fn ruleid_list(&mut self) -> R<Id> {
        let end = self.end();
        let start = self.start();
        let mut s = String::new();
        loop {
            match self.peek() {
                T::Slash => s.push('/'),
                T::Minus => s.push('-'),
                _ => break,
            }
            self.i += 1;
            s += &self.ruleid()?;
        }
        if s.is_empty() {
            return Ok(id("", Region { left: end, right: end }));
        }
        Ok(id(&s[1..], self.from(start)))
    }

    // Atoms.

    /// Whether an atom with a subscript to follow is next.
    fn at_atom_sub(&self) -> bool {
        match self.peek() {
            T::Id(x) => match self.class_of(x) {
                Class::UpSub => true,
                Class::Up => {
                    let mut n = 1;
                    while matches!(self.peek_at(n), T::DotId(_)) {
                        n += 1;
                    }
                    matches!(self.peek_at(n), T::DotIdSub(_))
                }
                _ => false,
            },
            T::Tick => {
                let t = self.peek_at(1);
                infixop_sub(t).is_some() || relop_sub(t).is_some()
            }
            _ => false,
        }
    }

    fn at_atom(&self) -> bool {
        match self.peek() {
            T::Id(x) => self.class_of(x) == Class::Up && !self.at_atom_sub(),
            T::Tick => *self.peek_at(1) == T::Up || escaped(self.peek_at(1)).is_some(),
            T::Bot | T::Top | T::KInfinity => true,
            _ => false,
        }
    }

    fn atom_escape(&mut self) -> R<Atom> {
        let start = self.start();
        let it = match self.next() {
            T::Bot => AtomK::Bot,
            T::Top => AtomK::Top,
            T::KInfinity => AtomK::Infinity,
            T::Tick => match self.next() {
                T::Up => match self.next() {
                    T::Quest => AtomK::Quest,
                    T::Star => AtomK::Star,
                    T::Plus => AtomK::Iter,
                    _ => {
                        self.i -= 1;
                        return self.unexpected("an iteration");
                    }
                },
                t => match escaped(&t).or(infixop_sub(&t)).or(relop_sub(&t)) {
                    Some(it) => it,
                    None => {
                        self.i -= 1;
                        return self.unexpected("an operator");
                    }
                },
            },
            _ => {
                self.i -= 1;
                return self.unexpected("an atom");
            }
        };
        Ok(Atom::new(it, self.from(start)))
    }

    /// An atom, with or without a subscript to follow.
    fn atom(&mut self) -> R<Atom> {
        if !matches!(self.class(), Some(Class::Up | Class::UpSub)) {
            return self.atom_escape();
        }
        let start = self.start();
        let mut name = self.name().to_string();
        if !name.ends_with('_') || name == "_" {
            while let T::DotId(x) | T::DotIdSub(x) = self.peek() {
                let sub = matches!(self.peek(), T::DotIdSub(_));
                name += &format!(".{x}");
                self.i += 1;
                if sub {
                    break;
                }
            }
        }
        Ok(Atom::new(AtomK::Atom(name.into()), self.from(start)))
    }

    fn fieldid(&mut self) -> R<Atom> {
        if self.class() == Some(Class::Up) {
            let it = AtomK::Atom(self.name());
            return Ok(Atom::new(it, self.last()));
        }
        self.atom_escape()
    }

    /// `.x` after an expression.
    fn dotid(&mut self) -> Option<Atom> {
        let x = match self.peek() {
            T::DotId(x) | T::DotIdSub(x) => x.clone(),
            _ => return None,
        };
        self.i += 1;
        Some(Atom::new(AtomK::Atom(x), self.last()))
    }

    // Iterations.

    fn iter(&mut self) -> R<Option<Iter>> {
        let it = match self.peek() {
            T::Quest => Iter::Opt,
            T::Plus => Iter::List1,
            T::Star => Iter::List,
            T::Up => {
                self.i += 1;
                let e = self.arith_prim()?;
                if let ParenE(e1) = &e.it
                    && let CmpE(x, CmpOp::Lt, n) = &e1.it
                    && let VarE(x, args) = &x.it
                    && args.is_empty()
                {
                    return Ok(Some(Iter::ListN(n.clone(), Some(x.clone()))));
                }
                return Ok(Some(Iter::ListN(e, None)));
            }
            _ => return Ok(None),
        };
        self.i += 1;
        Ok(Some(it))
    }
}

fn elems_of<X>(xs: NlList<X>) -> Vec<X> {
    xs.into_iter()
        .filter_map(|x| match x {
            Nl::Nl => None,
            Nl::Elem(x) => Some(x),
        })
        .collect()
}

// Types.

impl Parser<'_> {
    fn typ_prim(&mut self) -> R<Option<TypK>> {
        if let Some(n) = numtyp(self.peek()) {
            self.i += 1;
            return Ok(Some(NumT(n)));
        }
        let t = match self.peek() {
            T::KBool => BoolT,
            T::KText => TextT,
            _ => match self.class() {
                Some(Class::Lo | Class::LoSub) => return Ok(Some(VarT(self.any_id()?, vec![]))),
                Some(Class::LoParen) => {
                    let x = Id { it: self.name(), at: self.last() };
                    return Ok(Some(VarT(x, self.comma_list(&T::RParen, Self::arg)?)));
                }
                _ => return Ok(None),
            },
        };
        self.i += 1;
        Ok(Some(t))
    }

    /// The rest of a type in parentheses.
    fn typ_paren(&mut self, start: Pos) -> R<TypK> {
        let mut ts = self.comma_list(&T::RParen, Self::typ)?;
        Ok(match ts.len() {
            0 => ParenT(ph(SeqT(vec![]), self.from(start))),
            1 => ParenT(ts.pop().unwrap()),
            _ => TupT(ts),
        })
    }

    fn typ(&mut self) -> R<Typ> {
        let start = self.start();
        let t = match self.typ_prim()? {
            Some(t) => t,
            None if self.eat(&T::LParen) => self.typ_paren(start)?,
            None => return self.unexpected("a type"),
        };
        self.typ_iters(ph(t, self.from(start)))
    }

    fn typ_iters(&mut self, mut t: Typ) -> R<Typ> {
        while let Some(it) = self.iter()? {
            let at = self.from(t.at.left);
            t = ph(IterT(t, it), at);
        }
        Ok(t)
    }

    fn at_nottyp(&self) -> bool {
        match self.peek() {
            T::Id(_) | T::KBool | T::KText | T::LParen => true,
            T::Tick => {
                self.at_atom()
                    || self.at_atom_sub()
                    || matches!(self.peek_at(1), T::LParen | T::LBrack | T::LBrace)
            }
            t => numtyp(t).is_some() || self.at_atom(),
        }
    }

    /// The bracket after a backquote, with the token that closes it and both as atoms.
    fn bracket(&self) -> Option<(T, AtomK, AtomK)> {
        if *self.peek() != T::Tick {
            return None;
        }
        match self.peek_at(1) {
            T::LParen => Some((T::RParen, AtomK::LParen, AtomK::RParen)),
            T::LBrack => Some((T::RBrack, AtomK::LBrack, AtomK::RBrack)),
            T::LBrace => Some((T::RBrace, AtomK::LBrace, AtomK::RBrace)),
            _ => None,
        }
    }

    fn nottyp_prim(&mut self) -> R<Typ> {
        let start = self.start();
        if let Some((close, l, r)) = self.bracket() {
            self.i += 2;
            let l = Atom::new(l, self.last());
            let t = if *self.peek() == close { ph(SeqT(vec![]), self.here()) } else { self.nottyp()? };
            self.expect(&close)?;
            let r = Atom::new(r, self.last());
            return Ok(ph(BrackT(l, t, r), self.from(start)));
        }
        if let Some(t) = self.typ_prim()? {
            return Ok(ph(t, self.from(start)));
        }
        if self.eat(&T::LParen) {
            let t = self.typ_paren(start)?;
            return Ok(ph(t, self.from(start)));
        }
        if self.class() == Some(Class::UpParen) {
            let a = Atom::new(AtomK::Atom(self.name()), self.last());
            let at = a.at;
            let t = self.nottyp()?;
            self.expect(&T::RParen)?;
            let ts = vec![ph(AtomT(a), at), ph(ParenT(t.clone()), t.at)];
            return Ok(ph(SeqT(ts), self.from(start)));
        }
        let a = self.atom()?;
        Ok(ph(AtomT(a), self.from(start)))
    }

    fn nottyp_seq(&mut self) -> R<Typ> {
        let start = self.start();
        let mut ts = Vec::new();
        if self.at_atom_sub() {
            let a = self.atom()?;
            let at = a.at;
            ts.push(ph(AtomT(a), at));
            ts.push(self.nottyp_prim()?);
        } else {
            let t = self.nottyp_prim()?;
            let t = self.typ_iters(t)?;
            if !self.at_nottyp() {
                return Ok(t);
            }
            ts.push(t);
        }
        ts.extend(as_seq_typ(self.nottyp_seq()?));
        Ok(ph(SeqT(ts), self.from(start)))
    }

    /// The operand of a prefix operator that is not there.
    fn no_typ(at: Region) -> Typ {
        ph(SeqT(vec![]), at)
    }

    fn nottyp_un(&mut self) -> R<Typ> {
        let start = self.start();
        let at = self.here();
        if let Some(op) = infixop(self.peek()) {
            self.i += 1;
            let t = self.nottyp_un()?;
            return Ok(ph(InfixT(Self::no_typ(at), Atom::new(op, at), t), self.from(start)));
        }
        if let Some(op) = infixop_sub(self.peek()) {
            self.i += 1;
            let t1 = self.nottyp_prim()?;
            let t = cat_seq_typ(t1, self.nottyp_un()?);
            return Ok(ph(InfixT(Self::no_typ(at), Atom::new(op, at), t), self.from(start)));
        }
        self.nottyp_seq()
    }

    fn nottyp_bin(&mut self, min: u8) -> R<Typ> {
        let mut left = self.nottyp_un()?;
        loop {
            let t = self.peek().clone();
            let (op, sub) = match (infixop(&t), infixop_sub(&t)) {
                (Some(op), _) => (op, false),
                (_, Some(op)) => (op, true),
                _ => return Ok(left),
            };
            if prec(&t).0 < min {
                return Ok(left);
            }
            left = self.infix_typ(left, op, sub, |p| p.nottyp_bin(operand(&t)))?;
        }
    }

    fn infix_typ(
        &mut self,
        left: Typ,
        op: AtomK,
        sub: bool,
        right: impl FnOnce(&mut Self) -> R<Typ>,
    ) -> R<Typ> {
        let atom = Atom::new(op, self.here());
        self.i += 1;
        let t = if sub {
            let t1 = self.nottyp_prim()?;
            cat_seq_typ(t1, right(self)?)
        } else {
            right(self)?
        };
        let at = self.from(left.at.left);
        Ok(ph(InfixT(left, atom, t), at))
    }

    fn nottyp_rel(&mut self, min: u8) -> R<Typ> {
        let t = self.peek().clone();
        let mut left = match (relop_prefix(&t), relop_sub_prefix(&t)) {
            (None, None) => self.nottyp_bin(0)?,
            (op, op_sub) => {
                let sub = op.is_none();
                let none = Self::no_typ(self.here());
                let op = op.or(op_sub).unwrap();
                self.infix_typ(none, op, sub, |p| p.nottyp_rel(operand(&t)))?
            }
        };
        loop {
            let t = self.peek().clone();
            let (op, sub) = match (relop(&t), relop_sub(&t)) {
                (Some(op), _) => (op, false),
                (_, Some(op)) => (op, true),
                _ => return Ok(left),
            };
            if prec(&t).0 < min {
                return Ok(left);
            }
            left = self.infix_typ(left, op, sub, |p| p.nottyp_rel(operand(&t)))?;
        }
    }

    fn nottyp(&mut self) -> R<Typ> {
        self.nottyp_rel(0)
    }

    fn hints(&mut self) -> R<Vec<Hint>> {
        let mut out = Vec::new();
        while self.eat(&T::HintLParen) {
            let x = self.any_id()?;
            let exp = if *self.peek() == T::RParen { ph(SeqE(vec![]), x.at) } else { self.exp()? };
            self.expect(&T::RParen)?;
            out.push(Hint { id: x, exp });
        }
        Ok(out)
    }

    fn typcon(&mut self, prem: fn(&mut Self) -> R<Prem>) -> R<TypCon> {
        let typ = self.nottyp()?;
        let hints = self.hints()?;
        Ok(TypCon { typ, prems: self.prem_list(prem)?, hints })
    }

    fn deftyp(&mut self) -> R<Typ> {
        let start = self.start();
        let none = self.i;
        let t = match self.peek() {
            T::LBrace => self.record()?,
            T::BoolLit(_)
            | T::NatLit(_)
            | T::HexLit(_)
            | T::CharLit(_)
            | T::TextLit(_)
            | T::Plus
            | T::Minus
            | T::Dollar => self.range()?,
            T::Tick if matches!(self.peek_at(1), T::NatLit(_)) => self.range()?,
            _ => self.variant()?,
        };
        let start = if self.i == none { self.end() } else { start };
        Ok(ph(t, self.from(start)))
    }

    /// The dots before the parts of a type, the parts, and the dots after them.
    fn dotted<X>(
        &mut self,
        close: Option<&T>,
        sep: fn(&mut Self) -> Option<NlList<X>>,
        f: impl Fn(&mut Self) -> R<X>,
    ) -> R<(Dots, NlList<X>, Dots)> {
        let (mut dots1, mut out) = (Dots::NoDots, Vec::new());
        if *self.peek() == T::Dot3 {
            self.i += 1;
            match sep(self) {
                Some(nl) => out.extend(nl),
                None => return Ok((Dots::NoDots, out, Dots::Dots)),
            }
            dots1 = Dots::Dots;
        }
        loop {
            if self.eat(&T::Dot3) {
                return Ok((dots1, out, Dots::Dots));
            }
            let end = match close {
                Some(t) => self.peek() == t,
                None => {
                    !self.at_nottyp() && infixop(self.peek()).is_none() && relop_prefix(self.peek()).is_none()
                }
            };
            if end {
                return Ok((dots1, out, Dots::NoDots));
            }
            out.push(Nl::Elem(f(self)?));
            match sep(self) {
                Some(nl) => out.extend(nl),
                None => return Ok((dots1, out, Dots::NoDots)),
            }
        }
    }

    fn record(&mut self) -> R<TypK> {
        self.expect(&T::LBrace)?;
        let close = T::RBrace;
        let (dots1, tfs, dots2) = self.dotted(Some(&close), Self::comma, |p| p.typcon(Self::prem_bin))?;
        self.expect(&close)?;
        if (dots1, dots2) == (Dots::NoDots, Dots::NoDots)
            && let [tc] = elems(&tfs).collect::<Vec<_>>()[..]
            && !is_typfield(&tc.typ)
        {
            return error(tc.typ.at, "syntax error: a type in braces that is not a record");
        }
        let (mut ts, mut fields) = (Vec::new(), Vec::new());
        let mut in_types = false;
        for tf in tfs.into_iter().rev() {
            match tf {
                Nl::Nl if in_types => ts.push(Nl::Nl),
                Nl::Nl => fields.push(Nl::Nl),
                Nl::Elem(tc) => match &tc.typ.it {
                    SeqT(xs) if !in_types && xs.len() == 2 && matches!(xs[0].it, AtomT(_)) => {
                        let AtomT(atom) = &xs[0].it else { unreachable!() };
                        let con = TypCon { typ: xs[1].clone(), ..tc.clone() };
                        fields.push(Nl::Elem(TypField { atom: atom.clone(), con }));
                    }
                    AtomT(_) | InfixT(..) | BrackT(..) | SeqT(_) => {
                        return error(tc.typ.at, "syntax error: malformed field type");
                    }
                    _ if tc.prems.is_empty() && tc.hints.is_empty() => {
                        ts.push(Nl::Elem(tc.typ));
                        in_types = true;
                    }
                    _ => return error(tc.typ.at, "syntax error: misplaced type"),
                },
            }
        }
        ts.reverse();
        fields.reverse();
        Ok(StrT(dots1, ts, fields, dots2))
    }

    fn variant(&mut self) -> R<TypK> {
        // A bar in front of the first case, or of the dots, says nothing.
        self.bar::<()>();
        let (dots1, tcs, dots2) = self.dotted(None, Self::bar, |p| p.typcon(Self::prem))?;
        if (dots1, dots2) == (Dots::NoDots, Dots::NoDots)
            && let [tc] = elems(&tcs).collect::<Vec<_>>()[..]
            && !is_typcase(&tc.typ)
        {
            if is_typcon(&tc.typ) || !tc.prems.is_empty() {
                return Ok(ConT(tc.clone()));
            }
            if let Some(h) = tc.hints.first() {
                return error(h.id.at, "syntax error: misplaced hint");
            }
            let [Nl::Elem(tc)] = <[_; 1]>::try_from(tcs)
                .map_err(|_| Error { at: self.last(), msg: "syntax error: misplaced line break".into() })?
            else {
                unreachable!()
            };
            return Ok(match Rc::try_unwrap(tc.typ) {
                Ok(t) => t.it,
                Err(_) => unreachable!("a type just read"),
            });
        }
        let (mut ts, mut cases) = (Vec::new(), Vec::new());
        let mut in_cases = true;
        for tc in tcs.into_iter().rev() {
            match tc {
                Nl::Nl if in_cases => cases.push(Nl::Nl),
                Nl::Nl => ts.push(Nl::Nl),
                Nl::Elem(tc) => {
                    let head = match &tc.typ.it {
                        SeqT(xs) if !xs.is_empty() => &xs[0],
                        _ => &tc.typ,
                    };
                    let atom = match &head.it {
                        AtomT(a) | InfixT(_, a, _) | BrackT(a, ..) => Some(a.clone()),
                        _ => None,
                    };
                    if let Some(atom) = atom {
                        cases.push(Nl::Elem(TypField { atom, con: tc }));
                        in_cases = true;
                    } else if tc.prems.is_empty() && tc.hints.is_empty() {
                        ts.push(Nl::Elem(tc.typ));
                        in_cases = false;
                    } else {
                        return error(tc.typ.at, "syntax error: misplaced type");
                    }
                }
            }
        }
        ts.reverse();
        cases.reverse();
        Ok(CaseT(dots1, ts, cases, dots2))
    }

    fn range(&mut self) -> R<TypK> {
        let mut out = Vec::new();
        loop {
            let e1 = if out.is_empty() { self.range_start()? } else { self.arith()? };
            let mut e2 = None;
            if *self.peek() == T::Bar && *self.peek_at(1) == T::Dot3 {
                self.i += 2;
                self.expect(&T::Bar)?;
                e2 = Some(self.arith()?);
            }
            out.push(Nl::Elem((e1, e2)));
            match self.bar() {
                Some(nl) => out.extend(nl),
                None => return Ok(RangeT(out)),
            }
        }
    }

    fn range_start(&mut self) -> R<Exp> {
        let start = self.start();
        if let Some(op) = unop(self.peek()) {
            self.i += 1;
            let e = self.arith_un()?;
            return Ok(ph(UnE(op, e), self.from(start)));
        }
        if self.eat(&T::Dollar) {
            if let Some(n) = numtyp(self.peek()) {
                self.i += 1;
                self.expect(&T::Dollar)?;
                self.expect(&T::LParen)?;
                let e = self.arith()?;
                self.expect(&T::RParen)?;
                return Ok(ph(CvtE(e, n), self.from(start)));
            }
            self.expect(&T::LParen)?;
            let e = self.arith()?;
            self.expect(&T::RParen)?;
            return Ok(e);
        }
        match self.exp_lit() {
            Some(e) => Ok(ph(e, self.from(start))),
            None => self.unexpected("a number or a text"),
        }
    }
}

// Expressions.

impl Parser<'_> {
    fn exp_lit(&mut self) -> Option<ExpK> {
        let e = match self.peek() {
            T::BoolLit(b) => BoolE(*b),
            T::NatLit(n) => NumE(NumOp::Dec, n.clone()),
            T::HexLit(n) => NumE(NumOp::Hex, n.clone()),
            T::CharLit(n) => NumE(NumOp::Char, n.clone()),
            T::TextLit(s) => TextE(s.clone()),
            T::Tick => match self.peek_at(1) {
                T::NatLit(n) => {
                    let e = NumE(NumOp::Atom, n.clone());
                    self.i += 2;
                    return Some(e);
                }
                _ => return None,
            },
            _ => return None,
        };
        self.i += 1;
        Some(e)
    }

    fn exp_var(&mut self) -> R<Option<ExpK>> {
        let x = match self.peek() {
            T::KBool => "bool",
            T::KText => "text",
            t => match numtyp(t) {
                Some(n) => n.text(),
                None => match self.class() {
                    Some(Class::Lo | Class::LoSub) => {
                        return Ok(Some(VarE(self.any_id()?, vec![])));
                    }
                    Some(Class::LoParen) => {
                        let x = Id { it: self.name(), at: self.last() };
                        return Ok(Some(VarE(x, self.comma_list(&T::RParen, Self::arg)?)));
                    }
                    _ => return Ok(None),
                },
            },
        };
        self.i += 1;
        Ok(Some(VarE(id(x, self.last()), vec![])))
    }

    /// `$f` and `$f(...)`, when next.
    fn exp_call(&mut self) -> R<Option<ExpK>> {
        if *self.peek() != T::Dollar {
            return Ok(None);
        }
        match self.peek_at(1) {
            T::KIf => {}
            T::Id(_) => {}
            _ => return Ok(None),
        }
        self.i += 1;
        if self.at_lparen_id() {
            let x = Id { it: self.name(), at: self.last() };
            return Ok(Some(CallE(x, self.comma_list(&T::RParen, Self::arg)?)));
        }
        Ok(Some(CallE(self.defid()?, vec![])))
    }

    fn exp_hole(&mut self) -> R<Option<ExpK>> {
        let h = match self.peek() {
            T::HoleN(n) => Hole::Num(*n),
            T::Hole => Hole::Next,
            T::MultiHole => Hole::Rest,
            T::Nothing => Hole::None,
            T::Latex => {
                self.i += 1;
                self.expect(&T::LParen)?;
                let mut out = Vec::new();
                while let T::TextLit(s) = self.peek() {
                    out.push(String::from_utf8_lossy(s).into_owned());
                    self.i += 1;
                }
                self.expect(&T::RParen)?;
                return Ok(Some(LatexE(out.join(" "))));
            }
            _ => return Ok(None),
        };
        self.i += 1;
        Ok(Some(HoleE(h)))
    }

    /// `$nat$(...)`, after the dollar and before the type.
    fn conversion(&mut self, n: NumTyp) -> R<ExpK> {
        self.i += 1;
        self.expect(&T::Dollar)?;
        self.expect(&T::LParen)?;
        let e = self.arith()?;
        self.expect(&T::RParen)?;
        Ok(CvtE(e, n))
    }

    fn at_exp_atom(&self) -> bool {
        match self.peek() {
            T::BoolLit(_) | T::NatLit(_) | T::HexLit(_) | T::CharLit(_) | T::TextLit(_) => true,
            T::HoleN(_) | T::Hole | T::MultiHole | T::Nothing | T::Latex => true,
            T::Id(_) | T::KBool | T::KText | T::Dollar | T::KEps => true,
            T::LBrace | T::LParen | T::FuseFuse => true,
            T::Tick => {
                self.at_atom()
                    || self.at_atom_sub()
                    || self.bracket().is_some()
                    || matches!(self.peek_at(1), T::NatLit(_))
            }
            t => numtyp(t).is_some() || self.at_atom(),
        }
    }

    fn exp_prim(&mut self) -> R<Exp> {
        let start = self.start();
        if let Some(e) = self.exp_lit() {
            return Ok(ph(e, self.from(start)));
        }
        if let Some(e) = self.exp_var()? {
            return Ok(ph(e, self.from(start)));
        }
        if let Some(e) = self.exp_call()? {
            return Ok(ph(e, self.from(start)));
        }
        if let Some(e) = self.exp_hole()? {
            return Ok(ph(e, self.from(start)));
        }
        if let Some((close, l, r)) = self.bracket() {
            self.i += 2;
            let l = Atom::new(l, self.last());
            let e = if *self.peek() == close { ph(SeqE(vec![]), self.here()) } else { self.exp()? };
            self.expect(&close)?;
            let r = Atom::new(r, self.last());
            return Ok(ph(BrackE(l, e, r), self.from(start)));
        }
        let e = match self.next() {
            T::KEps => EpsE,
            T::LBrace => StrE(self.comma_nl_list(&T::RBrace, Self::fieldexp)?),
            T::LParen => {
                let mut es = self.comma_list(&T::RParen, |p| p.exp_rel(false, 0))?;
                match es.len() {
                    0 => ParenE(ph(SeqE(vec![]), self.from(start))),
                    1 => ParenE(es.pop().unwrap()),
                    _ => TupE(es),
                }
            }
            T::Dollar => match numtyp(self.peek()) {
                Some(n) => self.conversion(n)?,
                None => {
                    self.expect(&T::LParen)?;
                    let e = self.arith()?;
                    self.expect(&T::RParen)?;
                    return Ok(self.regioned(e, start));
                }
            },
            T::FuseFuse => UnparenE(self.exp_prim()?),
            _ => {
                self.i -= 1;
                return self.unexpected("an expression");
            }
        };
        Ok(ph(e, self.from(start)))
    }

    /// `e`, for which the text from `start` stands: the brackets of `$(e)` are part of it.
    fn regioned(&self, e: Exp, start: Pos) -> Exp {
        let at = self.from(start);
        match Rc::try_unwrap(e) {
            Ok(e) => ph(e.it, at),
            Err(_) => unreachable!("an expression just read"),
        }
    }

    fn fieldexp(&mut self) -> R<(Atom, Exp)> {
        let atom = self.fieldid()?;
        let start = self.start();
        let mut es = vec![self.exp_atom()?];
        while self.at_exp_atom() && !self.at_atom_sub() {
            es.push(self.exp_atom()?);
        }
        if es.len() == 1 {
            return Ok((atom, es.pop().unwrap()));
        }
        Ok((atom, ph(SeqE(es), self.from(start))))
    }

    fn exp_atom(&mut self) -> R<Exp> {
        let start = self.start();
        let mut post = false;
        let mut e = if self.at_atom() {
            let a = self.atom()?;
            ph(AtomE(a), self.from(start))
        } else if self.class() == Some(Class::UpParen) {
            let a = Atom::new(AtomK::Atom(self.name()), self.last());
            let at = a.at;
            let e = self.exp()?;
            self.expect(&T::RParen)?;
            let es = vec![ph(AtomE(a), at), ph(ParenE(e.clone()), e.at)];
            ph(SeqE(es), self.from(start))
        } else {
            post = true;
            self.exp_prim()?
        };
        loop {
            if *self.peek() == T::LBrack {
                let k = self.subscript(&e)?;
                e = ph(k, self.from(start));
            } else if let Some(it) = self.iter()? {
                e = ph(IterE(e, it), self.from(start));
            } else if post && let Some(a) = self.dotid() {
                e = ph(DotE(e, a), self.from(start));
            } else {
                return Ok(e);
            }
            post = true;
        }
    }

    /// `[i]`, `[i : n]`, `[path = e]` or `[path =++ e]` after `e`.
    fn subscript(&mut self, e: &Exp) -> R<ExpK> {
        self.expect(&T::LBrack)?;
        let k = match self.peek() {
            T::LBrack | T::DotId(_) | T::DotIdSub(_) | T::Eq | T::EqCat => {
                let p = self.path()?;
                if self.eat(&T::Eq) {
                    UpdE(e.clone(), p, self.exp()?)
                } else {
                    self.expect(&T::EqCat)?;
                    ExtE(e.clone(), p, self.exp()?)
                }
            }
            _ => {
                let e1 = self.arith()?;
                if self.eat(&T::Colon) { SliceE(e.clone(), e1, self.arith()?) } else { IdxE(e.clone(), e1) }
            }
        };
        self.expect(&T::RBrack)?;
        Ok(k)
    }

    fn path(&mut self) -> R<Path> {
        let end = self.end();
        let start = self.start();
        let mut p = ph(RootP, Region { left: end, right: end });
        loop {
            if self.eat(&T::LBrack) {
                let e1 = self.arith()?;
                let k = if self.eat(&T::Colon) { SliceP(p, e1, self.arith()?) } else { IdxP(p, e1) };
                self.expect(&T::RBrack)?;
                p = ph(k, self.from(start));
            } else if let Some(a) = self.dotid() {
                p = ph(DotP(p, a), self.from(start));
            } else {
                return Ok(p);
            }
        }
    }

    fn exp_list(&mut self) -> R<Exp> {
        let start = self.start();
        self.expect(&T::LBrack)?;
        let es = if *self.peek() == T::RBrack { vec![] } else { as_seq_exp(self.exp_seq()?) };
        self.expect(&T::RBrack)?;
        let mut e = ph(ListE(es), self.from(start));
        while let Some(it) = self.iter()? {
            e = ph(IterE(e, it), self.from(start));
        }
        Ok(e)
    }

    /// An element of a sequence, and whether it is an atom with a subscript to follow.
    fn exp_elem(&mut self) -> R<(Exp, bool)> {
        if self.at_atom_sub() {
            let start = self.start();
            let a = self.atom()?;
            return Ok((ph(AtomE(a), self.from(start)), true));
        }
        Ok((self.exp_atom()?, false))
    }

    fn exp_seq(&mut self) -> R<Exp> {
        let start = self.start();
        let (mut e, mut sub) =
            if *self.peek() == T::LBrack { (self.exp_list()?, false) } else { self.exp_elem()? };
        loop {
            if self.eat(&T::Fuse) {
                let (x, s) = self.exp_elem()?;
                e = ph(FuseE(e, x), self.from(start));
                sub = s;
            } else if self.at_exp_atom() {
                let (x, s) = self.exp_elem()?;
                let mut es = as_seq_exp(e);
                es.push(x);
                e = ph(SeqE(es), self.from(start));
                sub = s;
            } else if sub {
                return self.unexpected("a subscript");
            } else {
                return Ok(e);
            }
        }
    }

    fn no_exp(at: Region) -> Exp {
        ph(SeqE(vec![]), at)
    }

    fn length(&mut self) -> R<Option<ExpK>> {
        if self.bar::<()>().is_some() {
            let e = self.exp()?;
            self.expect_bar()?;
            return Ok(Some(LenE(e)));
        }
        if self.eat(&T::BarBar) {
            let x = self.any_id()?;
            self.expect(&T::BarBar)?;
            return Ok(Some(SizeE(x)));
        }
        Ok(None)
    }

    fn exp_un(&mut self) -> R<Exp> {
        let start = self.start();
        let at = self.here();
        if let Some(e) = self.length()? {
            return Ok(ph(e, self.from(start)));
        }
        if let Some(op) = unop(self.peek()) {
            self.i += 1;
            let e = self.exp_un()?;
            return Ok(ph(UnE(op, e), self.from(start)));
        }
        if let Some(op) = infixop(self.peek()) {
            return self.infix_exp(Self::no_exp(at), op, false, Self::exp_un);
        }
        if let Some(op) = infixop_sub(self.peek()) {
            return self.infix_exp(Self::no_exp(at), op, true, Self::exp_un);
        }
        self.exp_seq()
    }

    fn infix_exp(
        &mut self,
        left: Exp,
        op: AtomK,
        sub: bool,
        right: impl FnOnce(&mut Self) -> R<Exp>,
    ) -> R<Exp> {
        let atom = Atom::new(op, self.here());
        self.i += 1;
        let e = if sub {
            let e1 = self.exp_prim()?;
            cat_seq_exp(e1, right(self)?)
        } else {
            right(self)?
        };
        let at = self.from(left.at.left);
        Ok(ph(InfixE(left, atom, e), at))
    }

    /// `left op right` for the operators that expressions and arithmetic share.
    fn shared_op(&mut self, left: &Exp, t: &T, right: impl FnOnce(&mut Self) -> R<Exp>) -> R<Exp> {
        self.i += 1;
        let r = right(self)?;
        let at = self.from(left.at.left);
        let left = left.clone();
        let e = if let Some(op) = cmpop(t) {
            CmpE(left, op, r)
        } else if let Some(op) = boolop(t) {
            BinE(left, op, r)
        } else {
            match t {
                T::Cat => CatE(left, r),
                T::Mem => MemE(left, r),
                T::NotMem => UnE(UnOp::Not, ph(MemE(left, r), at)),
                _ => BinE(left, binop(t).expect("an operator"), r),
            }
        };
        Ok(ph(e, at))
    }

    fn exp_bin(&mut self, min: u8) -> R<Exp> {
        let mut left = self.exp_un()?;
        loop {
            let t = self.peek().clone();
            let shared =
                cmpop(&t).is_some() || boolop(&t).is_some() || matches!(t, T::Cat | T::Mem | T::NotMem);
            let (op, op_sub) = (infixop(&t), infixop_sub(&t));
            if !(shared || op.is_some() || op_sub.is_some()) || prec(&t).0 < min {
                return Ok(left);
            }
            let sub = op.is_none();
            left = match op.or(op_sub) {
                Some(op) => self.infix_exp(left, op, sub, |p| p.exp_bin(operand(&t)))?,
                None => self.shared_op(&left, &t, |p| p.exp_bin(operand(&t)))?,
            };
        }
    }

    /// Expressions with relational operators, and with commas if `commas`.
    fn exp_rel(&mut self, commas: bool, min: u8) -> R<Exp> {
        let t = self.peek().clone();
        let here = self.here();
        let mut left = match (relop_prefix(&t), relop_sub_prefix(&t)) {
            _ if commas && matches!(t, T::Comma | T::CommaNl) => {
                self.i += 1;
                let e = self.exp_rel(commas, operand(&t))?;
                ph(CommaE(Self::no_exp(here), e), self.from(here.left))
            }
            (None, None) => self.exp_bin(0)?,
            (op, op_sub) => {
                let sub = op.is_none();
                let op = op.or(op_sub).unwrap();
                self.infix_exp(Self::no_exp(here), op, sub, |p| p.exp_rel(commas, operand(&t)))?
            }
        };
        loop {
            let t = self.peek().clone();
            let comma = commas && matches!(t, T::Comma | T::CommaNl);
            let (op, op_sub) = (relop(&t), relop_sub(&t));
            if !(comma || op.is_some() || op_sub.is_some()) || prec(&t).0 < min {
                return Ok(left);
            }
            if comma {
                self.i += 1;
                let e = self.exp_rel(commas, operand(&t))?;
                let at = self.from(left.at.left);
                left = ph(CommaE(left, e), at);
                continue;
            }
            let sub = op.is_none();
            let op = op.or(op_sub).unwrap();
            left = self.infix_exp(left, op, sub, |p| p.exp_rel(commas, operand(&t)))?;
        }
    }

    fn exp(&mut self) -> R<Exp> {
        self.exp_rel(true, 0)
    }

    // Arithmetic.

    fn arith_prim(&mut self) -> R<Exp> {
        let start = self.start();
        if let Some(e) = self.exp_lit() {
            return Ok(ph(e, self.from(start)));
        }
        if let Some(e) = self.exp_var()? {
            return Ok(ph(e, self.from(start)));
        }
        if let Some(e) = self.exp_call()? {
            return Ok(ph(e, self.from(start)));
        }
        if let Some(e) = self.exp_hole()? {
            return Ok(ph(e, self.from(start)));
        }
        let e = match self.next() {
            T::LParen => {
                let e = self.arith_bin(0)?;
                let it = match (self.peek(), self.peek_at(1)) {
                    (T::Star, T::RParen) => Some(Iter::List),
                    (T::Plus, T::RParen) => Some(Iter::List1),
                    (T::Quest, _) => Some(Iter::Opt),
                    _ => None,
                };
                match it {
                    None => {
                        self.expect(&T::RParen)?;
                        ParenE(e)
                    }
                    Some(it) => {
                        if !is_post_exp(&e) {
                            return error(self.here(), "syntax error: misplaced token");
                        }
                        self.i += 1;
                        self.expect(&T::RParen)?;
                        IterE(e, it)
                    }
                }
            }
            T::Dollar => match numtyp(self.peek()) {
                Some(n) => self.conversion(n)?,
                None => {
                    self.expect(&T::LParen)?;
                    let e = self.exp()?;
                    self.expect(&T::RParen)?;
                    return Ok(self.regioned(e, start));
                }
            },
            _ => {
                self.i -= 1;
                return self.unexpected("an arithmetic expression");
            }
        };
        Ok(ph(e, self.from(start)))
    }

    fn arith_atom(&mut self) -> R<Exp> {
        let start = self.start();
        let mut post = true;
        let mut e = if self.at_atom() {
            post = false;
            let a = self.atom()?;
            ph(AtomE(a), self.from(start))
        } else {
            self.arith_prim()?
        };
        loop {
            if self.eat(&T::Up) {
                let e2 = self.arith_prim()?;
                e = ph(BinE(e, BinOp::Pow, e2), self.from(start));
            } else if self.eat(&T::LBrack) {
                let e2 = self.arith()?;
                self.expect(&T::RBrack)?;
                e = ph(IdxE(e, e2), self.from(start));
            } else if post && let Some(a) = self.dotid() {
                e = ph(DotE(e, a), self.from(start));
            } else {
                return Ok(e);
            }
            post = true;
        }
    }

    fn arith_un(&mut self) -> R<Exp> {
        let start = self.start();
        if let Some(e) = self.length()? {
            return Ok(ph(e, self.from(start)));
        }
        if let Some(op) = unop(self.peek()) {
            self.i += 1;
            let e = self.arith_un()?;
            return Ok(ph(UnE(op, e), self.from(start)));
        }
        self.arith_atom()
    }

    fn arith_bin(&mut self, min: u8) -> R<Exp> {
        let mut left = self.arith_un()?;
        loop {
            let t = self.peek().clone();
            // `(x*)` is an iteration, not half a product.
            let iteration = matches!(t, T::Star | T::Plus) && *self.peek_at(1) == T::RParen;
            let op = binop(&t).is_some()
                || cmpop(&t).is_some()
                || boolop(&t).is_some()
                || matches!(t, T::Cat | T::Mem | T::NotMem);
            if iteration || !op || prec(&t).0 < min {
                return Ok(left);
            }
            left = self.shared_op(&left, &t, |p| p.arith_bin(operand(&t)))?;
        }
    }

    fn arith(&mut self) -> R<Exp> {
        self.arith_bin(0)
    }
}

// Premises, arguments and parameters.

impl Parser<'_> {
    /// Premises, each after `--`; a doubled `--` is a line break.
    fn prem_list(&mut self, prem: fn(&mut Self) -> R<Prem>) -> R<NlList<Prem>> {
        self.enter_scope();
        let mut out = Vec::new();
        while self.eat(&T::Dash) {
            if self.eat(&T::Dash) {
                out.push(Nl::Nl);
            } else {
                out.push(Nl::Elem(prem(self)?));
            }
        }
        self.exit_scope();
        Ok(out)
    }

    fn prem(&mut self) -> R<Prem> {
        self.prem_with(false)
    }

    /// A premise of a field, which commas separate from the next field.
    fn prem_bin(&mut self) -> R<Prem> {
        self.prem_with(true)
    }

    fn prem_with(&mut self, bin: bool) -> R<Prem> {
        let start = self.start();
        let exp = |p: &mut Self| if bin { p.exp_bin(0) } else { p.exp() };
        let k = match self.peek() {
            T::KOtherwise => {
                self.i += 1;
                ElsePr
            }
            T::LParen => {
                self.i += 1;
                let mut p = self.prem()?;
                self.expect(&T::RParen)?;
                let mut iters = Vec::new();
                while let Some(it) = self.iter()? {
                    iters.push(it);
                }
                let at = self.from(start);
                if iters.is_empty() {
                    p = match Rc::try_unwrap(p) {
                        Ok(p) => ph(p.it, at),
                        Err(_) => unreachable!("a premise just read"),
                    };
                }
                return Ok(iters.into_iter().fold(p, |p, it| ph(IterPr(p, it), at)));
            }
            T::KVar if !bin => {
                self.i += 1;
                let x = self.varid_bind_with_suffix()?;
                self.expect(&T::Colon)?;
                VarPr(x, self.typ()?)
            }
            T::KIf => {
                self.i += 1;
                fn iters(e: &Exp) -> PremK {
                    match &e.it {
                        IterE(e1, it) => IterPr(ph(iters(e1), e1.at), it.clone()),
                        _ => IfPr(e.clone()),
                    }
                }
                iters(&exp(self)?)
            }
            _ => {
                let x = self.any_id()?;
                if self.eat(&T::LParen) {
                    let args = self.comma_list(&T::RParen, Self::arg)?;
                    self.expect(&T::Colon)?;
                    RulePr(x, args, self.exp_bin(0)?)
                } else {
                    self.expect(&T::Colon)?;
                    RulePr(x, vec![], exp(self)?)
                }
            }
        };
        Ok(ph(k, self.from(start)))
    }

    fn arg(&mut self) -> R<Arg> {
        let start = self.start();
        let k = match self.peek() {
            T::KSyntax => {
                self.i += 1;
                if self.class() == Some(Class::Up) {
                    let x = self.any_id()?;
                    self.make_var(&x.it);
                    let at = x.at;
                    TypA(ph(VarT(x, vec![]), at))
                } else {
                    TypA(self.typ()?)
                }
            }
            T::KGrammar => {
                self.i += 1;
                GramA(self.sym_alt()?)
            }
            T::KDef => {
                self.i += 1;
                let call = self.start();
                let Some(e) = self.exp_call()? else { return self.unexpected("a function") };
                let e = ph(e, self.from(call));
                if self.eat(&T::Colon) {
                    let t = self.typ()?;
                    ExpA(ph(TypE(e, t), self.from(start)))
                } else {
                    match &e.it {
                        CallE(x, args) if args.is_empty() => DefA(x.clone()),
                        _ => return self.unexpected("`:`"),
                    }
                }
            }
            _ => ExpA(self.exp_bin(0)?),
        };
        Ok(arg(k, self.from(start)))
    }

    fn param(&mut self) -> R<Param> {
        let start = self.start();
        let k = match self.peek() {
            T::KSyntax => {
                self.i += 1;
                TypP(self.varid_bind()?)
            }
            T::KGrammar => {
                self.i += 1;
                if self.at_lparen_id() {
                    let x = Id { it: self.name(), at: self.last() };
                    self.enter_scope();
                    let ps = self.comma_list(&T::RParen, Self::param)?;
                    self.expect(&T::Colon)?;
                    let t = self.typ()?;
                    self.exit_scope();
                    GramP(x, ps, t)
                } else {
                    let x = self.any_id()?;
                    self.expect(&T::Colon)?;
                    GramP(x, vec![], self.typ()?)
                }
            }
            T::KDef => {
                self.i += 1;
                self.expect(&T::Dollar)?;
                if self.at_lparen_id() {
                    let x = Id { it: self.name(), at: self.last() };
                    self.enter_scope();
                    let ps = self.comma_list(&T::RParen, Self::param)?;
                    self.expect(&T::Colon)?;
                    let t = self.typ()?;
                    self.exit_scope();
                    DefP(x, ps, t)
                } else {
                    let x = self.defid()?;
                    self.expect(&T::Colon)?;
                    DefP(x, vec![], self.typ()?)
                }
            }
            T::Id(x) if !x.lparen && *self.peek_at(1) == T::Colon => {
                let x = self.varid_bind_with_suffix()?;
                self.expect(&T::Colon)?;
                ExpP(x, self.typ()?)
            }
            _ => {
                let t = self.typ()?;
                ExpP(varid_of_typ(&t), t)
            }
        };
        Ok(ph(k, self.from(start)))
    }
}

// Grammars.

/// The productions of a grammar and whether dots follow them.
type Prods = (NlList<Prod>, Dots);

fn long_prod(g: Sym, e: Exp, prems: NlList<Prem>) -> Nl<Prod> {
    let at = over([g.at, e.at].into_iter().chain(elems(&prems).map(|p| p.at)));
    Nl::Elem(ph(SynthP(g, e, prems), at))
}

fn equiv_prod(g1: Sym, g2: Sym, prems: NlList<Prem>) -> Nl<Prod> {
    let at = over([g1.at, g2.at].into_iter().chain(elems(&prems).map(|p| p.at)));
    Nl::Elem(ph(EquivP(g1, g2, prems), at))
}

/// The name of the result of a production that does not write it.
pub const IMPLICIT: &str = "<implicit-prod-result>";

fn short_prod(g: Sym, prems: NlList<Prem>) -> Nl<Prod> {
    let var = || ph(VarE(id(IMPLICIT, g.at), vec![]), g.at);
    let at = over([g.at].into_iter().chain(elems(&prems).map(|p| p.at)));
    let attr = ph(AttrG(var(), g.clone()), g.at);
    Nl::Elem(ph(SynthP(attr, var(), prems), at))
}

fn alternatives(alts: NlList<Sym>) -> Sym {
    let at = over(elems(&alts).map(|g| g.at));
    ph(AltG(alts), at)
}

/// All alternatives as one symbol.
fn alt_sym(alts: NlList<Sym>) -> Sym {
    let mut rest = &alts[..];
    while let [Nl::Nl, tail @ ..] = rest {
        rest = tail;
    }
    match rest {
        [Nl::Elem(g), tail @ ..] if elems(tail).next().is_none() => g.clone(),
        _ => alternatives(rest.to_vec()),
    }
}

/// The alternatives before `=>` or `==` are one production, as `prod` makes it.
fn joined_prod(
    mut alts: NlList<Sym>,
    prems: NlList<Prem>,
    prod: impl FnOnce(Sym, NlList<Prem>) -> Nl<Prod>,
) -> NlList<Prod> {
    let mut nls = 0;
    while matches!(alts.last(), Some(Nl::Nl)) {
        alts.pop();
        nls += prems.is_empty() as usize;
    }
    let single = elems(&alts).count() == 1 && matches!(alts.last(), Some(Nl::Elem(_)));
    let g = match alts.last() {
        Some(Nl::Elem(g)) if single => g.clone(),
        _ => {
            let at = over(elems(&alts).map(|g| g.at));
            ph(AltG(alts), at)
        }
    };
    let mut out = vec![prod(g, prems)];
    out.extend((0..nls).map(|_| Nl::Nl));
    out
}

fn long_alt_prod(alts: NlList<Sym>, e: Exp, prems: NlList<Prem>) -> NlList<Prod> {
    joined_prod(alts, prems, |g, prems| long_prod(g, e, prems))
}

fn long_equiv_prod(alts: NlList<Sym>, g2: Sym, prems: NlList<Prem>) -> NlList<Prod> {
    joined_prod(alts, prems, |g1, prems| equiv_prod(g1, g2, prems))
}

/// Alternatives without `=>` are a production each; the premises are the last one's.
fn short_alt_prod(mut alts: NlList<Sym>, prems: NlList<Prem>) -> NlList<Prod> {
    let mut nls = 0;
    while matches!(alts.last(), Some(Nl::Nl)) {
        alts.pop();
        nls += prems.is_empty() as usize;
    }
    let last = match alts.pop() {
        Some(Nl::Elem(g)) => Some(short_prod(g, prems)),
        _ => None,
    };
    let mut out: NlList<Prod> = alts
        .into_iter()
        .map(|g| match g {
            Nl::Nl => Nl::Nl,
            Nl::Elem(g) => short_prod(g, vec![]),
        })
        .collect();
    out.extend(last);
    out.extend((0..nls).map(|_| Nl::Nl));
    out
}

fn before(first: NlList<Prod>, rest: Prods) -> Prods {
    let mut out = first;
    out.extend(rest.0);
    (out, rest.1)
}

impl Parser<'_> {
    fn at_sym(&self) -> bool {
        match self.peek() {
            T::Id(_) | T::NatLit(_) | T::HexLit(_) | T::CharLit(_) | T::TextLit(_) => true,
            T::KEps | T::LParen | T::Dollar => true,
            T::Tick => matches!(self.peek_at(1), T::NatLit(_)),
            _ => false,
        }
    }

    fn sym_attr(&mut self) -> R<Sym> {
        let start = self.start();
        let g = self.sym_post()?;
        if !self.eat(&T::Colon) {
            return Ok(g);
        }
        let g2 = self.sym_post()?;
        Ok(ph(AttrG(exp_of_sym(&g)?, g2), self.from(start)))
    }

    fn sym_post(&mut self) -> R<Sym> {
        let start = self.start();
        let k = match self.next() {
            T::NatLit(n) => NumG(NumOp::Dec, n),
            T::HexLit(n) => NumG(NumOp::Hex, n),
            T::CharLit(n) => NumG(NumOp::Char, n),
            T::TextLit(s) => TextG(s),
            T::KEps => EpsG,
            T::Tick => match self.next() {
                T::NatLit(n) => NumG(NumOp::Atom, n),
                _ => {
                    self.i -= 1;
                    return self.unexpected("a number");
                }
            },
            T::Id(x) => {
                let name = Id { it: x.name, at: self.last() };
                let args = if x.lparen { self.comma_list(&T::RParen, Self::arg)? } else { vec![] };
                VarG(name, args)
            }
            T::LParen => {
                let mut gs = self.comma_list(&T::RParen, Self::sym_alt)?;
                match gs.len() {
                    0 => ParenG(ph(SeqG(vec![]), self.from(start))),
                    1 => ParenG(gs.pop().unwrap()),
                    _ => TupG(gs),
                }
            }
            T::Dollar => match numtyp(self.peek()) {
                Some(n) => {
                    let e = self.conversion(n)?;
                    ArithG(ph(e, self.from(start)))
                }
                None => {
                    self.expect(&T::LParen)?;
                    let e = self.arith()?;
                    self.expect(&T::RParen)?;
                    ArithG(e)
                }
            },
            _ => {
                self.i -= 1;
                return self.unexpected("a symbol");
            }
        };
        let mut g = ph(k, self.from(start));
        while let Some(it) = self.iter()? {
            g = ph(IterG(g, it), self.from(start));
        }
        Ok(g)
    }

    fn sym_seq(&mut self) -> R<Sym> {
        let start = self.start();
        let mut g = self.sym_attr()?;
        while self.at_sym() {
            let g2 = self.sym_attr()?;
            let mut gs = as_seq_sym(g);
            gs.push(Nl::Elem(g2));
            g = ph(SeqG(gs), self.from(start));
        }
        Ok(g)
    }

    fn sym_alt(&mut self) -> R<Sym> {
        let start = self.start();
        let mut g = self.sym_seq()?;
        while let Some(nl) = self.bar() {
            if self.eat(&T::Dot3) {
                self.expect_bar()?;
                let g2 = self.sym_seq()?;
                g = ph(RangeG(g, g2), self.from(start));
            } else {
                let g2 = self.sym_seq()?;
                let mut gs = as_alt_sym(g);
                gs.extend(nl);
                gs.push(Nl::Elem(g2));
                g = ph(AltG(gs), self.from(start));
            }
        }
        Ok(g)
    }

    fn gram(&mut self) -> R<Gram> {
        let (end, start, none) = (self.end(), self.start(), self.i);
        self.bar::<()>();
        let mut dots1 = Dots::NoDots;
        let mut prods = Vec::new();
        if *self.peek() == T::Dot3 && is_bar(self.peek_at(1)) {
            self.i += 1;
            prods.extend(self.bar().unwrap());
            dots1 = Dots::Dots;
        }
        let (more, dots2) = self.gram_long_or_short(vec![])?;
        prods.extend(more);
        let start = if self.i == none { end } else { start };
        Ok(Gram { dots1, prods, dots2, at: self.from(start) })
    }

    /// The dots at the end of a grammar, or nothing.
    fn gram_end(&mut self) -> Option<Dots> {
        if self.eat(&T::Dot3) {
            Some(Dots::Dots)
        } else if self.at_sym() {
            None
        } else {
            Some(Dots::NoDots)
        }
    }

    /// The rest of a grammar after the alternatives `alts`: whether they are productions with a
    /// result (`=>`) or without only shows further on.
    fn gram_long_or_short(&mut self, mut alts: NlList<Sym>) -> R<Prods> {
        if let Some(dots) = self.gram_end() {
            return Ok((short_alt_prod(alts, vec![]), dots));
        }
        let g = self.sym_seq()?;
        match self.peek() {
            T::Arrow2 => {
                alts.push(Nl::Elem(g));
                self.i += 1;
                let e = self.exp()?;
                if *self.peek() == T::Dash {
                    let prems = self.prem_list(Self::prem)?;
                    let rest = self.gram_cont(Self::gram_long)?;
                    return Ok(before(long_alt_prod(alts, e, prems), rest));
                }
                match self.bar() {
                    Some(nl) => self.long_range_or_long(alt_sym(alts), e, nl),
                    None => Ok((long_alt_prod(alts, e, vec![]), Dots::NoDots)),
                }
            }
            T::Equiv => {
                alts.push(Nl::Elem(g));
                self.i += 1;
                let g2 = self.sym_seq()?;
                let prems = self.prem_list(Self::prem)?;
                let rest = self.gram_cont(Self::gram_long)?;
                Ok(before(long_equiv_prod(alts, g2, prems), rest))
            }
            T::Dash => {
                alts.push(Nl::Elem(g));
                let prems = self.prem_list(Self::prem)?;
                let rest = self.gram_cont(Self::gram_short)?;
                Ok(before(short_alt_prod(alts, prems), rest))
            }
            t if is_bar(t) => {
                let nl = self.bar().unwrap();
                self.short_range_or_any(alts, g, nl)
            }
            _ => {
                alts.push(Nl::Elem(g));
                Ok((short_alt_prod(alts, vec![]), Dots::NoDots))
            }
        }
    }

    /// After `g1 |`: a range of symbols, or any other alternative.
    fn short_range_or_any(&mut self, mut alts: NlList<Sym>, g1: Sym, nl: NlList<Sym>) -> R<Prods> {
        if !(*self.peek() == T::Dot3 && is_bar(self.peek_at(1))) {
            alts.push(Nl::Elem(g1));
            alts.extend(nl);
            return self.gram_long_or_short(alts);
        }
        self.i += 1;
        self.expect_bar()?;
        let g2 = self.sym_seq()?;
        let at = over([g1.at, g2.at]);
        alts.push(Nl::Elem(ph(RangeG(g1, g2), at)));
        let breaks = nl.iter().map(|_| Nl::Nl);
        match self.peek() {
            T::Arrow2 => {
                self.i += 1;
                let e = self.exp()?;
                let prems = self.prem_list(Self::prem)?;
                let rest = self.gram_cont(Self::gram_long)?;
                let mut out = long_alt_prod(alts, e, prems);
                out.extend(breaks);
                Ok(before(out, rest))
            }
            T::Dash => {
                let prems = self.prem_list(Self::prem)?;
                let rest = self.gram_cont(Self::gram_short)?;
                let mut out = short_alt_prod(alts, prems);
                out.extend(breaks);
                Ok(before(out, rest))
            }
            t if is_bar(t) => {
                let nl2 = self.bar().unwrap();
                alts.extend(nl);
                alts.extend(nl2);
                self.gram_long_or_short(alts)
            }
            _ => {
                let mut out = short_alt_prod(alts, vec![]);
                out.extend(breaks);
                Ok((out, Dots::NoDots))
            }
        }
    }

    /// After `g1 => e1 |`: a range of productions, or the next one.
    fn long_range_or_long(&mut self, g1: Sym, e1: Exp, nl: NlList<Prod>) -> R<Prods> {
        let (prod, rest) = if *self.peek() == T::Dot3 && is_bar(self.peek_at(1)) {
            self.i += 1;
            self.expect_bar()?;
            let g2 = self.sym_seq()?;
            self.expect(&T::Arrow2)?;
            let e2 = self.exp()?;
            let at = over([g1.at, e2.at]);
            let prod = ph(RangeP(g1, e1, g2, e2), at);
            (prod, self.gram_cont(Self::gram_long)?)
        } else {
            let at = over([g1.at, e1.at]);
            (ph(SynthP(g1, e1, vec![]), at), self.gram_long()?)
        };
        let mut out = vec![Nl::Elem(prod)];
        out.extend(nl);
        Ok(before(out, rest))
    }

    fn gram_long(&mut self) -> R<Prods> {
        if let Some(dots) = self.gram_end() {
            return Ok((vec![], dots));
        }
        let g = self.sym_alt()?;
        if self.eat(&T::Equiv) {
            let g2 = self.sym_seq()?;
            let prems = self.prem_list(Self::prem)?;
            let rest = self.gram_cont(Self::gram_long)?;
            return Ok(before(vec![equiv_prod(g, g2, prems)], rest));
        }
        self.expect(&T::Arrow2)?;
        let e = self.exp()?;
        if *self.peek() == T::Dash {
            let prems = self.prem_list(Self::prem)?;
            let rest = self.gram_cont(Self::gram_long)?;
            return Ok(before(vec![long_prod(g, e, prems)], rest));
        }
        match self.bar() {
            Some(nl) => self.long_range_or_long(g, e, nl),
            None => Ok((vec![long_prod(g, e, vec![])], Dots::NoDots)),
        }
    }

    fn gram_short(&mut self) -> R<Prods> {
        if let Some(dots) = self.gram_end() {
            return Ok((vec![], dots));
        }
        let g = self.sym_seq()?;
        let prems = self.prem_list(Self::prem)?;
        let rest = self.gram_cont(Self::gram_short)?;
        Ok(before(vec![short_prod(g, prems)], rest))
    }

    fn gram_cont(&mut self, gram: fn(&mut Self) -> R<Prods>) -> R<Prods> {
        match self.bar() {
            Some(nl) => Ok(before(nl, gram(self)?)),
            None => Ok((vec![], Dots::NoDots)),
        }
    }
}

// Definitions.

impl Parser<'_> {
    fn def(&mut self) -> R<Def> {
        let start = self.start();
        let k = match self.next() {
            T::NlNlNl => SepD,
            T::KSyntax => self.syntax(start)?,
            T::KGrammar => self.grammar(start)?,
            T::KRelation => self.relation(start)?,
            T::KRule => self.rule(start)?,
            T::KVar => {
                let x = self.varid_bind()?;
                if self.eat(&T::Colon) {
                    let t = self.typ()?;
                    VarD(x, t, self.hints()?)
                } else {
                    let hints = self.hints()?;
                    HintD(ph(HintDefK::VarH(x, hints), self.from(start)))
                }
            }
            T::KDef => self.function(start)?,
            _ => {
                self.i -= 1;
                return self.unexpected("a definition");
            }
        };
        Ok(ph(k, self.from(start)))
    }

    fn syntax(&mut self, start: Pos) -> R<DefK> {
        if self.at_lparen_id() {
            let x = self.varid_bind_lparen()?;
            self.enter_scope();
            let args = self.comma_list(&T::RParen, Self::arg)?;
            let fragment = self.ruleid_list()?;
            let hints = self.hints()?;
            let k = if self.eat(&T::Eq) {
                TypD(x, fragment, args, self.deftyp()?, hints)
            } else {
                FamD(x, args.iter().map(param_of_arg).collect::<R<_>>()?, hints)
            };
            self.exit_scope();
            return Ok(k);
        }
        let x = self.varid_bind()?;
        let fragment = self.ruleid_list()?;
        let atom = match self.bracket() {
            Some((_, l, _)) => {
                self.i += 2;
                Some(Atom::new(l, self.last()))
            }
            None if self.at_atom() || self.at_atom_sub() => Some(self.atom()?),
            None => None,
        };
        let hints = self.hints()?;
        if let Some(atom) = atom {
            return Ok(HintD(ph(HintDefK::AtomH(x, atom, hints), self.from(start))));
        }
        if self.eat(&T::Eq) {
            return Ok(TypD(x, fragment, vec![], self.deftyp()?, hints));
        }
        Ok(HintD(ph(HintDefK::TypH(x, fragment, hints), self.from(start))))
    }

    fn grammar(&mut self, start: Pos) -> R<DefK> {
        let at = self.last();
        let scoped = self.at_lparen_id();
        let (x, ps) = if scoped {
            let x = self.varid_bind_lparen()?;
            self.enter_scope();
            (x, self.comma_list(&T::RParen, Self::param)?)
        } else {
            (self.varid_bind()?, vec![])
        };
        let fragment = self.ruleid_list()?;
        let typ = if self.eat(&T::Colon) { Some(self.typ()?) } else { None };
        let hints = self.hints()?;
        if typ.is_none() && !scoped && *self.peek() != T::Eq {
            return Ok(HintD(ph(HintDefK::GramH(x, fragment, hints), self.from(start))));
        }
        self.expect(&T::Eq)?;
        let gram = self.gram()?;
        if scoped {
            self.exit_scope();
        }
        let typ = typ.unwrap_or_else(|| ph(TupT(vec![]), at));
        Ok(GramD(x, fragment, ps, typ, gram, hints))
    }

    fn relation(&mut self, start: Pos) -> R<DefK> {
        let x = self.any_id()?;
        let mut ps = vec![];
        if self.eat(&T::LParen) {
            ps = self.comma_list(&T::RParen, Self::param)?;
        } else if *self.peek() != T::Colon {
            let hints = self.hints()?;
            return Ok(HintD(ph(HintDefK::RelH(x, hints), self.from(start))));
        }
        self.expect(&T::Colon)?;
        let t = self.nottyp()?;
        Ok(RelD(x, ps, t, self.hints()?))
    }

    fn rule(&mut self, start: Pos) -> R<DefK> {
        let x = self.any_id()?;
        let mut ps = vec![];
        if self.eat(&T::LParen) {
            ps = self.comma_list(&T::RParen, Self::param)?;
        }
        let name = self.ruleid_list()?;
        if *self.peek() != T::Colon {
            let hints = self.hints()?;
            return Ok(HintD(ph(HintDefK::RuleH(x, name, hints), self.from(start))));
        }
        self.i += 1;
        let e = self.exp()?;
        let prems = self.prem_list(Self::prem)?;
        Ok(RuleD(x, ps, name, e, prems, self.hints()?))
    }

    fn function(&mut self, start: Pos) -> R<DefK> {
        self.expect(&T::Dollar)?;
        let scoped = self.at_lparen_id();
        let (x, args) = if scoped {
            let x = Id { it: self.name(), at: self.last() };
            self.enter_scope();
            (x, self.comma_list(&T::RParen, Self::arg)?)
        } else {
            (self.defid()?, vec![])
        };
        let k = match self.peek() {
            T::Colon => {
                self.i += 1;
                let t = self.typ()?;
                let ps = args.iter().map(param_of_arg).collect::<R<_>>()?;
                DecD(x, ps, t, self.hints()?)
            }
            T::Eq => {
                self.i += 1;
                let e = self.exp()?;
                DefD(x, args, e, self.prem_list(Self::prem)?)
            }
            _ if !scoped => {
                let hints = self.hints()?;
                HintD(ph(HintDefK::DecH(x, hints), self.from(start)))
            }
            _ => return self.unexpected("`:` or `=`"),
        };
        if scoped {
            self.exit_scope();
        }
        Ok(k)
    }
}
