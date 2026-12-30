//! The numbers and the operators of SpecTec.

use crate::int::Z;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NumTyp {
    Nat,
    Int,
    Rat,
    Real,
}

/// A number with its type. A rational is in lowest terms with a positive denominator.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Num {
    Nat(Z),
    Int(Z),
    Rat(Z, Z),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnOp {
    Not,
    Plus,
    Minus,
    PlusMinus,
    MinusPlus,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinOp {
    And,
    Or,
    Impl,
    Equiv,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
}

/// A power with an exponent that is larger than this is not computed.
const LARGEST: u32 = 1 << 14;

/// The type an operator works on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OpTyp {
    Bool,
    Num(NumTyp),
}

impl NumTyp {
    pub fn text(self) -> &'static str {
        match self {
            NumTyp::Nat => "nat",
            NumTyp::Int => "int",
            NumTyp::Rat => "rat",
            NumTyp::Real => "real",
        }
    }

    pub fn fits(self, o: NumTyp) -> bool {
        use NumTyp::*;
        matches!((self, o), (_, Real) | (Nat, _) | (Int, Rat)) || self == o
    }
}

impl UnOp {
    pub fn text(self) -> &'static str {
        match self {
            UnOp::Not => "~",
            UnOp::Plus => "+",
            UnOp::Minus => "-",
            UnOp::PlusMinus => "+-",
            UnOp::MinusPlus => "-+",
        }
    }
}

impl BinOp {
    pub fn text(self) -> &'static str {
        match self {
            BinOp::And => "/\\",
            BinOp::Or => "\\/",
            BinOp::Impl => "=>",
            BinOp::Equiv => "<=>",
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "\\",
            BinOp::Pow => "^",
        }
    }

    pub fn is_bool(self) -> bool {
        matches!(self, BinOp::And | BinOp::Or | BinOp::Impl | BinOp::Equiv)
    }
}

impl CmpOp {
    pub fn text(self) -> &'static str {
        match self {
            CmpOp::Eq => "=",
            CmpOp::Ne => "=/=",
            CmpOp::Lt => "<",
            CmpOp::Gt => ">",
            CmpOp::Le => "<=",
            CmpOp::Ge => ">=",
        }
    }
}

fn gcd(a: &Z, b: &Z) -> Z {
    let (mut a, mut b) = (a.abs(), b.abs());
    while !b.is_zero() {
        let r = a.div_rem(&b).1;
        a = std::mem::replace(&mut b, r);
    }
    a
}

/// The rational `n / d`, for `d` not zero.
fn rat(n: Z, d: Z) -> Num {
    let g = gcd(&n, &d);
    let (n, d) = (n.div_rem(&g).0, d.div_rem(&g).0);
    if d.is_neg() { Num::Rat(n.neg(), d.neg()) } else { Num::Rat(n, d) }
}

/// What an operator gives when at least one operand is known.
pub enum Partial<T> {
    Unknown,
    Undefined,
    Left,
    Right,
    New(T),
}

impl Num {
    pub fn text(&self) -> String {
        match self {
            Num::Nat(n) => n.to_string(),
            Num::Int(i) => format!("{}{}", if i.is_neg() { "-" } else { "+" }, i.abs()),
            Num::Rat(n, d) => format!("{n}/{d}"),
        }
    }

    pub fn typ(&self) -> NumTyp {
        match self {
            Num::Nat(_) => NumTyp::Nat,
            Num::Int(_) => NumTyp::Int,
            Num::Rat(..) => NumTyp::Rat,
        }
    }

    /// The number as one of the type `t`, if it has one. Real numbers are not there: the source of the core
    /// specification has none.
    pub fn cvt(&self, t: NumTyp) -> Option<Num> {
        let one = Z::from(1);
        match (self, t) {
            (_, NumTyp::Real) => panic!("real numbers are not supported"),
            (Num::Nat(_), NumTyp::Nat) | (Num::Int(_), NumTyp::Int) => Some(self.clone()),
            (Num::Rat(..), NumTyp::Rat) => Some(self.clone()),
            (Num::Nat(n), NumTyp::Int) => Some(Num::Int(n.clone())),
            (Num::Nat(n) | Num::Int(n), NumTyp::Rat) => Some(Num::Rat(n.clone(), one)),
            (Num::Int(i), NumTyp::Nat) => (!i.is_neg()).then(|| Num::Nat(i.clone())),
            (Num::Rat(n, d), NumTyp::Int) => d.is_one().then(|| Num::Int(n.clone())),
            (Num::Rat(..), NumTyp::Nat) => self.cvt(NumTyp::Int)?.cvt(t),
        }
    }

    pub fn is_neg(&self) -> bool {
        match self {
            Num::Nat(_) => false,
            Num::Int(i) => i.is_neg(),
            Num::Rat(n, _) => n.is_neg(),
        }
    }

    pub fn abs(&self) -> Num {
        match self {
            Num::Nat(n) => Num::Nat(n.clone()),
            Num::Int(i) => Num::Int(i.abs()),
            Num::Rat(n, d) => Num::Rat(n.abs(), d.clone()),
        }
    }

    fn is_zero(&self) -> bool {
        match self {
            Num::Nat(n) | Num::Int(n) | Num::Rat(n, _) => n.is_zero(),
        }
    }

    fn is_one(&self) -> bool {
        match self {
            Num::Nat(n) | Num::Int(n) => n.is_one(),
            Num::Rat(n, d) => n.is_one() && d.is_one(),
        }
    }

    fn of_typ(t: NumTyp, n: i64) -> Num {
        match t {
            NumTyp::Nat => Num::Nat(Z::from(n)),
            NumTyp::Int => Num::Int(Z::from(n)),
            _ => Num::Rat(Z::from(n), Z::from(1)),
        }
    }

    pub fn un(op: UnOp, n: &Num) -> Option<Num> {
        match (op, n) {
            (UnOp::Plus, _) => Some(n.clone()),
            (UnOp::Minus, Num::Nat(n) | Num::Int(n)) => Some(Num::Int(n.neg())),
            (UnOp::Minus, Num::Rat(n, d)) => Some(Num::Rat(n.neg(), d.clone())),
            _ => None,
        }
    }

    /// Whether no power with this exponent is computed.
    pub fn is_large(&self) -> bool {
        let (Num::Nat(n) | Num::Int(n) | Num::Rat(n, _)) = self;
        n.abs().to_u32().is_none_or(|n| n > LARGEST)
    }

    pub fn bin(op: BinOp, a: &Num, b: &Num) -> Option<Num> {
        use Num::*;
        // The official tool would write out any power.
        let exponent = |y: &Z| y.to_u32().filter(|y| *y <= LARGEST);
        let exact = |x: &Z, y: &Z| {
            if y.is_zero() {
                return None;
            }
            let (q, r) = x.div_rem(y);
            r.is_zero().then_some(q)
        };
        Some(match (op, a, b) {
            (BinOp::Add, Nat(x), Nat(y)) => Nat(x.add(y)),
            (BinOp::Add, Int(x), Int(y)) => Int(x.add(y)),
            (BinOp::Add, Rat(n, d), Rat(m, e)) => rat(n.mul(e).add(&m.mul(d)), d.mul(e)),
            (BinOp::Sub, Nat(x), Nat(y)) if x >= y => Nat(x.sub(y)),
            (BinOp::Sub, Int(x), Int(y)) => Int(x.sub(y)),
            (BinOp::Sub, Rat(n, d), Rat(m, e)) => rat(n.mul(e).sub(&m.mul(d)), d.mul(e)),
            (BinOp::Mul, Nat(x), Nat(y)) => Nat(x.mul(y)),
            (BinOp::Mul, Int(x), Int(y)) => Int(x.mul(y)),
            (BinOp::Mul, Rat(n, d), Rat(m, e)) => rat(n.mul(m), d.mul(e)),
            (BinOp::Div, Nat(x), Nat(y)) => Nat(exact(x, y)?),
            (BinOp::Div, Int(x), Int(y)) => Int(exact(x, y)?),
            (BinOp::Div, Rat(n, d), Rat(m, e)) if !m.is_zero() => rat(n.mul(e), d.mul(m)),
            (BinOp::Mod, Nat(x), Nat(y)) if !y.is_zero() => Nat(x.div_rem(y).1),
            (BinOp::Mod, Int(x), Int(y)) if !y.is_zero() => Int(x.div_rem(y).1),
            (BinOp::Pow, Nat(x), Nat(y)) => Nat(x.pow(exponent(y)?)),
            (BinOp::Pow, Int(x), Int(y)) if !y.is_neg() => Int(x.pow(exponent(y)?)),
            (BinOp::Pow, Rat(n, d), Rat(m, e)) if e.is_one() && !m.is_neg() => {
                let e = exponent(m)?;
                rat(n.pow(e), d.pow(e))
            }
            (BinOp::Pow, Rat(n, _), Rat(m, e)) if e.is_one() && !n.is_zero() => {
                match Num::bin(op, a, &Rat(m.neg(), e.clone()))? {
                    Rat(n, d) => rat(d, n),
                    _ => return None,
                }
            }
            _ => return None,
        })
    }

    /// The functions on numbers that no clause of the source can compute, by their names in `wasm-gen`'s `numerics.spectec`. They are
    /// not the official tool's. The inner `None` is that the function is undefined there.
    pub fn builtin(&self, x: &str) -> Option<Option<Num>> {
        let Num::Rat(n, d) = self else { return None };
        // The greatest integer that is not above.
        let floor = |n: &Z, d: &Z| {
            let (q, r) = n.div_rem(d);
            if n.is_neg() && !r.is_zero() { q.sub(&Z::from(1)) } else { q }
        };
        match x {
            "floorz" => Some(Some(Num::Int(floor(n, d)))),
            // The greatest i with 2^i below or at the number.
            "log2z" if n.is_neg() || n.is_zero() => Some(None),
            "log2z" => {
                let i = n.bits() as i64 - d.bits() as i64;
                let is_above = |i: i64| {
                    let two = |i: i64| Z::from(2).pow(i.unsigned_abs() as u32);
                    let (n, d) =
                        if i < 0 { (n.mul(&two(i)), d.clone()) } else { (n.clone(), d.mul(&two(i))) };
                    n >= d
                };
                Some(Some(Num::Int(Z::from(if is_above(i) { i } else { i - 1 }))))
            }
            "sqrtz" if n.is_neg() => Some(None),
            "sqrtz" => Some(Some(Num::Nat(floor(n, d).sqrt()))),
            _ => None,
        }
    }

    /// The laws the official tool simplifies with when an operand is not a number.
    pub fn bin_partial(op: BinOp, a: Option<&Num>, b: Option<&Num>) -> Partial<Num> {
        use BinOp::*;
        match (op, a, b) {
            (_, Some(a), Some(b)) => match Num::bin(op, a, b) {
                Some(n) => Partial::New(n),
                None => Partial::Unknown,
            },
            (Add, Some(a), _) if a.is_zero() => Partial::Right,
            (Mul, Some(a), _) if a.is_one() => Partial::Right,
            (Add | Sub, _, Some(b)) if b.is_zero() => Partial::Left,
            (Mul | Div | Pow, _, Some(b)) if b.is_one() => Partial::Left,
            (Mul | Div | Mod | Pow, Some(a), _) if a.is_zero() => Partial::Left,
            (Pow, Some(a @ Num::Nat(_)), _) if a.is_one() => Partial::Left,
            (Mul, _, Some(b)) if b.is_zero() => Partial::Right,
            (Mod, _, Some(b)) if b.is_one() => Partial::New(Num::of_typ(b.typ(), 0)),
            (Pow, _, Some(b)) if b.is_zero() => Partial::New(Num::of_typ(b.typ(), 1)),
            (Div, _, Some(b)) if b.is_zero() => Partial::Undefined,
            (Pow, _, Some(b @ Num::Int(_))) if b.is_neg() => Partial::Undefined,
            _ => Partial::Unknown,
        }
    }

    pub fn cmp(op: CmpOp, a: &Num, b: &Num) -> Option<bool> {
        let ord = match (a, b) {
            (Num::Nat(x), Num::Nat(y)) | (Num::Int(x), Num::Int(y)) => x.cmp(y),
            (Num::Rat(n, d), Num::Rat(m, e)) => n.mul(e).cmp(&m.mul(d)),
            _ => return None,
        };
        match op {
            CmpOp::Lt => Some(ord.is_lt()),
            CmpOp::Gt => Some(ord.is_gt()),
            CmpOp::Le => Some(ord.is_le()),
            CmpOp::Ge => Some(ord.is_ge()),
            CmpOp::Eq | CmpOp::Ne => None,
        }
    }
}

pub fn bool_bin_partial(op: BinOp, a: Option<bool>, b: Option<bool>) -> Partial<bool> {
    use BinOp::*;
    match (op, a, b) {
        (And, Some(a), Some(b)) => Partial::New(a && b),
        (Or, Some(a), Some(b)) => Partial::New(a || b),
        (Impl, Some(a), Some(b)) => Partial::New(!a || b),
        (Equiv, Some(a), Some(b)) => Partial::New(a == b),
        (And, Some(a), None) => {
            if a {
                Partial::Right
            } else {
                Partial::Left
            }
        }
        (And, None, Some(b)) => {
            if b {
                Partial::Left
            } else {
                Partial::Right
            }
        }
        (Or, Some(a), None) => {
            if a {
                Partial::Left
            } else {
                Partial::Right
            }
        }
        (Or, None, Some(b)) => {
            if b {
                Partial::Right
            } else {
                Partial::Left
            }
        }
        (Impl, Some(a), None) => {
            if a {
                Partial::Right
            } else {
                Partial::New(true)
            }
        }
        (Impl, None, Some(true)) => Partial::Right,
        (Equiv, Some(true), None) => Partial::Right,
        (Equiv, None, Some(true)) => Partial::Left,
        _ => Partial::Unknown,
    }
}
