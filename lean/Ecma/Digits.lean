import Ecma.Log2
import Ecma.Math

/-!
# Digits of numbers

How numbers are written in a radix, computed with natural numbers: the digits of an integer, and where the
first digit of a fraction is.
-/

namespace Ecma

/-- How many digits the positive natural number `n` has in a radix; 0 has none. `fuel` bounds them. -/
def digitCount (radix : Nat) : (fuel n : Nat) → Nat
  | 0, _ => 0
  | fuel + 1, n => match n with
    | 0 => 0
    | n + 1 => digitCount radix fuel (Nat.div (n + 1) radix) + 1

/-- The smallest `j` with `D ≤ N * radix ^ j`, counted from `j`. `fuel` bounds the search. -/
def leadingZeros (radix D : Nat) : (fuel N j : Nat) → Nat
  | 0, _, j => j
  | fuel + 1, N, j => match Nat.ble D N with
    | true => j
    | false => leadingZeros radix D fuel (N * radix) (j + 1)

/-- The `n` for which `radix ^ (n - 1) ≤ N / D < radix ^ n`: where the first digit of `N / D` is. -/
def scale (radix N D : Nat) : Int :=
  match Nat.div N D with
  | 0 => 1 - Int.ofNat (leadingZeros radix D (log2 D + 1) N 0)
  | q + 1 => Int.ofNat (digitCount radix (log2 (q + 1) + 1) (q + 1))

/-- The first `count` significant digits of the positive rational number `N / D` in decimal: the integer
they spell, the exponent of the power of ten it is multiplied by, and whether nothing is left over. -/
def leadingDigits (count N D : Nat) : Nat × Int × Bool :=
  match scale 10 N D - Int.ofNat count with
  | .ofNat e => (Nat.div N (D * 10 ^ e), .ofNat e, Nat.beq (Nat.mod N (D * 10 ^ e)) 0)
  | .negSucc e =>
    (Nat.div (N * 10 ^ (e + 1)) D, .negSucc e, Nat.beq (Nat.mod (N * 10 ^ (e + 1)) D) 0)

/-- The closest number with `count` significant digits to the positive rational number `N / D`, and the greater one of two:
`(e, n)` for `n * 10 ^ (e - count + 1)`, `n` with `count` digits (§21.1.3.2, §21.1.3.5). -/
def closest (count N D : Nat) : Int × Nat :=
  let e := scale 10 N D - 1
  let (A, B) := match e + 1 - Int.ofNat count with
    | .ofNat k => (N, D * 10 ^ k)
    | .negSucc k => (N * 10 ^ (k + 1), D)
  let n := Nat.div A B
  match Nat.ble B (2 * Nat.mod A B), Nat.beq (n + 1) (10 ^ count) with
  | true, true => (e + 1, 10 ^ (count - 1))
  | true, false => (e, n + 1)
  | false, _ => (e, n)

example : closest 3 12345 1 = (4, 123) ∧ closest 2 995 10 = (2, 10) ∧ closest 1 1 2 = (-1, 5) ∧
    closest 2 125 100 = (0, 13) := by decide +kernel

/-- `± n * 10 ^ e` -/
def decimalValue (neg : Bool) (n : Nat) (e : Int) : Math :=
  match e with
  | .ofNat e => .int (match neg with | true => -(Int.ofNat (n * 10 ^ e)) | false => .ofNat (n * 10 ^ e))
  | .negSucc e =>
    .ofRat (mkRat (match neg with | true => -(Int.ofNat n) | false => .ofNat n) (10 ^ (e + 1)))

/-- The numerator, the denominator and the sign of a mathematical value; `none` for +∞ and -∞. -/
def Math.fraction? : Math → Option (Bool × Nat × Nat)
  | .int n => some (intLt n 0, n.natAbs, 1)
  | .frac q _ => some (intLt q.num 0, q.num.natAbs, q.den)
  | _ => none

/-- "the decimal representation of _n_ has _count_ or fewer significant digits" (§7.1.4.1.3). -/
def Math.hasAtMostDigits (x : Math) (count : Nat) : Option Bool :=
  match x.fraction? with
  | some (_, 0, _) => some true
  | some (_, N, D) => match leadingDigits count N D with
    | (_, _, exact) => some exact
  | none => none

/-- "the mathematical value denoted by the result of replacing each significant digit in the decimal
representation of _n_ after the 20th with a 0 digit", and then incrementing it at the 20th position `up`
times (§7.1.4.1.3). -/
def Math.round20 (up : Nat) (x : Math) : Option Math :=
  match x.fraction? with
  | some (_, 0, _) => some (.int 0)
  | some (neg, N, D) => match leadingDigits 20 N D with
    | (n, e, _) => some (decimalValue neg (n + up) e)
  | none => none

example : (Math.int 123).hasAtMostDigits 3 = some true := by decide
example : (Math.int 123).hasAtMostDigits 2 = some false := by decide
example : (Math.ofRat (mkRat 1 8)).hasAtMostDigits 3 = some true := by decide +kernel
example : (Math.ofRat (mkRat 1 3)).hasAtMostDigits 20 = some false := by decide +kernel
example : (Math.int 123456789012345678901234).round20 0 = some (.int 123456789012345678900000) := by
  decide +kernel
example : (Math.int 123456789012345678901234).round20 1 = some (.int 123456789012345678910000) := by
  decide +kernel

end Ecma
