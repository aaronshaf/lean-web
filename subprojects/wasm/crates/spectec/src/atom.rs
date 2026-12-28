//! The atoms of notation, and mixfix operators built of them.

use crate::source::*;
use std::cell::RefCell;
use std::rc::Rc;

/// What elaboration finds out about an atom: the type (or relation) whose notation it belongs
/// to, and the case. The rendering of the atom depends on it.
#[derive(Debug, Default)]
pub struct AtomInfo {
    pub def: RefCell<Name>,
    pub case: RefCell<Name>,
}

#[derive(Clone, Debug)]
pub struct Atom {
    pub it: AtomK,
    pub at: Region,
    pub note: Rc<AtomInfo>,
}

macro_rules! atoms {
    ($($k:ident $text:literal $name:literal,)*) => {
        #[derive(Clone, PartialEq, Eq, Debug)]
        pub enum AtomK { Atom(Name), $($k),* }

        impl AtomK {
            /// The way it is written.
            pub fn text(&self) -> &str {
                match self { AtomK::Atom(s) => s, $(AtomK::$k => $text),* }
            }
            /// Its name, mostly the one of its LaTeX command.
            pub fn name(&self) -> &str {
                match self { AtomK::Atom(s) => s, $(AtomK::$k => $name),* }
            }
        }
    };
}

atoms! {
    Infinity "infinity" "infty",
    Bot "_|_" "bot",
    Top "^|^" "top",
    Dot "." "dot",
    Dot2 ".." "dotdot",
    Dot3 "..." "dots",
    Semicolon ";" "semicolon",
    Slash "/" "slash",
    Backslash "\\" "setminus",
    Not "~" "not",
    And "/\\" "and",
    Or "\\/" "or",
    Mem "<-" "in",
    NotMem "</-" "notin",
    Arrow "->" "arrow",
    Arrow2 "=>" "darrow",
    ArrowSub "->_" "arrow_",
    Arrow2Sub "=>_" "darrow_",
    Colon ":" "colon",
    ColonSub ":_" "colon_",
    Sub "<:" "sub",
    Sup ":>" "sup",
    Assign ":=" "assign",
    Equal "=" "eq",
    EqualSub "=_" "eq_",
    NotEqual "=/=" "neq",
    Less "<" "lt",
    Greater ">" "gt",
    LessEqual "<=" "leq",
    GreaterEqual ">=" "geq",
    Equiv "==" "equiv",
    EquivSub "==_" "equiv_",
    Approx "~~" "approx",
    ApproxSub "~~_" "approx_",
    Sim "~" "sim",
    SimSub "~_" "sim_",
    SqArrow "~>" "sqarrow",
    SqArrowSub "~>_" "sqarrow_",
    SqArrowStar "~>*" "sqarrowstar",
    SqArrowStarSub "~>*_" "sqarrowstar_",
    Prec "<<" "prec",
    Succ ">>" "succ",
    PrecSub "<<_" "prec_",
    SuccSub ">>_" "succ_",
    Turnstile "|-" "vdash",
    TurnstileSub "|-_" "vdash_",
    Tilesturn "-|" "dashv",
    TilesturnSub "-|_" "dashv_",
    Quest "^?" "quest",
    Star "^*" "ast",
    Iter "^+" "iter",
    Plus "+" "plus",
    Minus "-" "minus",
    PlusMinus "+-" "plusminus",
    MinusPlus "-+" "minusplus",
    Times "*" "times",
    Comma "," "comma",
    Cat "++" "cat",
    Bar "|" "bar",
    BigAnd "(/\\)" "bigand",
    BigOr "(\\/)" "bigor",
    BigForall "(!)" "forall",
    BigExists "(?)" "exists",
    BigAdd "(+)" "bigadd",
    BigMul "(*)" "bigmul",
    BigCat "(++)" "bigcat",
    LParen "(" "lparen",
    RParen ")" "rparen",
    LBrack "[" "lbrack",
    RBrack "]" "rbrack",
    LBrace "{" "lbrace",
    RBrace "}" "rbrace",
}

impl AtomK {
    /// Whether `self` is `o` with a subscript.
    pub fn sub(&self, o: &AtomK) -> bool {
        use AtomK::*;
        match (self, o) {
            (Atom(a), Atom(b)) => a.strip_suffix('_') == Some(b),
            (ArrowSub, Arrow)
            | (Arrow2Sub, Arrow2)
            | (ColonSub, Colon)
            | (EqualSub, Equal)
            | (EquivSub, Equiv)
            | (ApproxSub, Approx)
            | (SimSub, Sim)
            | (SqArrowSub, SqArrow)
            | (SqArrowStarSub, SqArrowStar)
            | (PrecSub, Prec)
            | (SuccSub, Succ)
            | (TurnstileSub, Turnstile)
            | (TilesturnSub, Tilesturn) => true,
            _ => false,
        }
    }
}

impl Atom {
    pub fn new(it: AtomK, at: Region) -> Atom {
        Atom { it, at, note: Rc::new(AtomInfo::default()) }
    }

    /// The same atom, about which nothing is known yet.
    pub fn fresh(&self) -> Atom {
        Atom::new(self.it.clone(), self.at)
    }

    pub fn def(&self) -> Name {
        self.note.def.borrow().clone()
    }
}

/// A mixfix operator: notation with holes for its arguments.
#[derive(Clone, Debug)]
pub enum Mix<A> {
    Arg(A),
    Atom(Atom),
    Brack(Atom, Box<Mix<A>>, Atom),
    Infix(Box<Mix<A>>, Atom, Box<Mix<A>>),
    Seq(Vec<Mix<A>>),
}

pub type Mixop = Rc<Mix<()>>;

impl<A> Mix<A> {
    pub fn map<B>(&self, f: &mut dyn FnMut(&A) -> B) -> Mix<B> {
        match self {
            Mix::Arg(x) => Mix::Arg(f(x)),
            Mix::Atom(a) => Mix::Atom(a.clone()),
            Mix::Brack(l, m, r) => Mix::Brack(l.clone(), Box::new(m.map(f)), r.clone()),
            Mix::Infix(m1, a, m2) => {
                let m1 = m1.map(f);
                Mix::Infix(Box::new(m1), a.clone(), Box::new(m2.map(f)))
            }
            Mix::Seq(ms) => Mix::Seq(ms.iter().map(|m| m.map(f)).collect()),
        }
    }

    /// The operator with `xs` for its arguments, from left to right.
    pub fn apply<B: Clone>(&self, xs: &[B]) -> Mix<B> {
        let mut rest = xs.iter();
        let out = self.map(&mut |_| rest.next().expect("too few arguments").clone());
        assert!(rest.next().is_none(), "too many arguments");
        out
    }

    pub fn arity(&self) -> usize {
        let mut n = 0;
        self.map(&mut |_| n += 1);
        n
    }

    /// The atom the operator is known by.
    pub fn head(&self) -> Option<&Atom> {
        match self {
            Mix::Arg(_) => None,
            Mix::Atom(a) | Mix::Brack(a, ..) | Mix::Infix(_, a, _) => Some(a),
            Mix::Seq(ms) => ms.iter().find_map(Mix::head),
        }
    }

    /// The atoms before, between and after the arguments.
    pub fn flatten(&self) -> Vec<Vec<AtomK>> {
        fn go<A>(m: &Mix<A>, out: &mut Vec<Vec<AtomK>>) {
            let atom = |a: &Atom, out: &mut Vec<Vec<AtomK>>| {
                out.last_mut().unwrap().push(a.it.clone());
            };
            match m {
                Mix::Arg(_) => out.push(vec![]),
                Mix::Atom(a) => atom(a, out),
                Mix::Brack(l, m, r) => {
                    atom(l, out);
                    go(m, out);
                    atom(r, out);
                }
                Mix::Infix(m1, a, m2) => {
                    go(m1, out);
                    atom(a, out);
                    go(m2, out);
                }
                Mix::Seq(ms) => ms.iter().for_each(|m| go(m, out)),
            }
        }
        let mut out = vec![vec![]];
        go(self, &mut out);
        out
    }

    pub fn same(&self, o: &Mix<A>) -> bool {
        self.flatten() == o.flatten()
    }

    /// With `%` for each argument; those after a leading atom are left out.
    pub fn text(&self) -> String {
        if let Mix::Seq(ms) = self
            && let [Mix::Atom(a), rest @ ..] = ms.as_slice()
            && rest.iter().all(|m| matches!(m, Mix::Arg(_)))
        {
            return a.it.text().to_string();
        }
        fn go<A>(m: &Mix<A>, out: &mut String) {
            match m {
                Mix::Arg(_) => out.push('%'),
                Mix::Atom(a) => out.push_str(a.it.text()),
                Mix::Brack(l, m, r) => {
                    out.push_str(l.it.text());
                    go(m, out);
                    out.push_str(r.it.text());
                }
                Mix::Infix(m1, a, m2) => {
                    go(m1, out);
                    out.push_str(a.it.text());
                    go(m2, out);
                }
                Mix::Seq(ms) => ms.iter().for_each(|m| go(m, out)),
            }
        }
        let mut out = String::new();
        go(self, &mut out);
        out
    }
}
