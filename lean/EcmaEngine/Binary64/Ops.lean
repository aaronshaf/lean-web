import EcmaEngine.Binary64.Correct

/-!
# The operations on Numbers

Each operation computes the exact result with whole numbers and rounds it once (spec 012 FR1). The laws
say that it is the operation of §6.1.6.1, for every class of operands: *NaN*, the infinities, zeros of
each sign and finite values (spec 012 FR2).
-/

namespace EcmaEngine.Binary64

open Ecma

set_option exponentiation.threshold 2100

/-! ## Definitions -/

/-- -_x_ (§6.1.6.1.1) -/
def neg : Binary64 → Binary64
  | .nan => .nan
  | .inf s => .inf (!s)
  | .finite s m e h => .finite (!s) m e h

/-- The Number for a signed whole number of units; `s` is the sign of the result 0. -/
def roundInt (s : Bool) : Int → Binary64
  | .ofNat 0 => zero s
  | .ofNat (n + 1) => round false (n + 1) 1
  | .negSucc n => round true (n + 1) 1

/-- _x_ + _y_ (§6.1.6.1.7) -/
def add : Binary64 → Binary64 → Binary64
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf s, .inf t => match s == t with
    | true => .inf s
    | false => .nan
  | .inf s, .finite .. => .inf s
  | .finite .., .inf t => .inf t
  | .finite s m e _, .finite t n f _ =>
    roundInt (s && t) (signed s (m * 2 ^ e) + signed t (n * 2 ^ f))

/-- _x_ × _y_ (§6.1.6.1.4) -/
def mul : Binary64 → Binary64 → Binary64
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf s, .inf t => .inf (s != t)
  | .inf s, .finite t n _ _ => match n with
    | 0 => .nan
    | _ + 1 => .inf (s != t)
  | .finite s m _ _, .inf t => match m with
    | 0 => .nan
    | _ + 1 => .inf (s != t)
  | .finite s m e _, .finite t n f _ => round (s != t) (m * n * 2 ^ (e + f)) (2 ^ 1074)

/-- _x_ / _y_ (§6.1.6.1.5) -/
def div : Binary64 → Binary64 → Binary64
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf _, .inf _ => .nan
  | .inf s, .finite t _ _ _ => .inf (s != t)
  | .finite s _ _ _, .inf t => zero (s != t)
  | .finite s m e _, .finite t n f _ => match n, m with
    | 0, 0 => .nan
    | 0, _ + 1 => .inf (s != t)
    | n + 1, m => round (s != t) (m * 2 ^ (e + 1074)) ((n + 1) * 2 ^ f)

/-- _x_ < _y_; false when either is *NaN* (§6.1.6.1.12). -/
def lt : Binary64 → Binary64 → Bool
  | .nan, _ => false
  | _, .nan => false
  | .inf s, .inf t => s && !t
  | .inf s, .finite .. => s
  | .finite .., .inf t => !t
  | .finite s m e _, .finite t n f _ => Math.intLt (signed s (m * 2 ^ e)) (signed t (n * 2 ^ f))

/-- Whether two Numbers are the same value. -/
def same : Binary64 → Binary64 → Bool
  | .nan, .nan => true
  | .inf s, .inf t => s == t
  | .finite s m e _, .finite t n f _ => s == t && Nat.beq m n && Nat.beq e f
  | _, _ => false

/-- ℝ(_x_) for a finite Number (§5.2.6). -/
def toMath : Binary64 → Option Math
  | .finite s m e _ => some <|
    match Nat.ble 1074 e with
    | true => .int (signed s (m * 2 ^ (e - 1074)))
    | false => match Nat.beq (Nat.mod m (2 ^ (1074 - e))) 0 with
      | true => .int (signed s (Nat.div m (2 ^ (1074 - e))))
      | false => .ofRat (mkRat (signed s m) (2 ^ (1074 - e)))
  | _ => none

/-- 𝔽(_x_) (§6.1.6.1). -/
def ofMath : Math → Binary64
  | .int n => round (Math.intLt n 0) (n.natAbs * 2 ^ 1074) 1
  | .frac q _ => ofRat q
  | .posInf => .inf false
  | .negInf => .inf true

end EcmaEngine.Binary64
