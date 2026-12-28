import Ecma.Digits
import EcmaEngine.Binary64.Ops

/-!
# The shortest digits of a Number

Number::toString (§6.1.6.1.20) needs integers _n_, _k_ and _s_ "such that _k_ ≥ 1, _radix_^(_k_ - 1) ≤ _s_
< _radix_^_k_, 𝔽(_s_ × _radix_^(_n_ - _k_)) is _x_, and _k_ is as small as possible". Several _s_ can
satisfy this; every profile takes the one the standard recommends: "choose the value of _s_ for which
_s_ × _radix_^(_n_ - _k_) is closest in value to ℝ(_x_). If there are two such possible values of _s_,
choose the one that is even" (spec 012 FR4, FR8).

The search tries _k_ = 1, 2, …: the two numbers of _k_ digits on each side of _x_, rounded exactly.
`DigitsCorrect.lean` proves that it finds what the standard asks for.
-/

namespace EcmaEngine.Binary64

open Ecma

/-- Whether the magnitude `N / D`, in units, rounds to the finite value `m * 2 ^ e`. -/
def roundsTo (m e N D : Nat) : Bool :=
  match roundPair N D with
  | (m', e') => Nat.beq m m' && Nat.beq e e'

/-- How many units make 1. -/
def one : Nat := 2 ^ 1074

/-- Whether `t * up / down` rounds to `m * 2 ^ e` units. -/
def fits (m e t up down : Nat) : Bool := roundsTo m e (t * up * one) down

/-- `radix ^ p` as a fraction. -/
def powerFraction (radix : Nat) : (p : Int) → Nat × Nat
  | .ofNat p => (radix ^ p, 1)
  | .negSucc p => (1, radix ^ (p + 1))

/-- The digits of `s * radix ^ (n - k)`, where `s` has `k` digits or is `radix ^ k`. -/
def digitsFor (radix : Nat) (n : Int) (k s : Nat) : Int × Nat × Nat :=
  match Nat.beq s (radix ^ k) with
  | true => (n + 1, k, radix ^ (k - 1))
  | false => (n, k, s)

/-- Which of `s` and `s + 1` to take when both round to _x_, where `r / den` is what `s` lacks: the nearer
one, and the even one on a tie. -/
def nearer (s r den : Nat) : Nat :=
  match Nat.blt (2 * r) den || (Nat.beq (2 * r) den && Nat.beq (Nat.mod s 2) 0) with
  | true => s
  | false => s + 1

/-- The digits to take when the value lies between `s` and `s + 1` units of its last place, `r / den` above
`s`: those that round to _x_, if any do. -/
def pick (fits : Nat → Bool) (radix : Nat) (n : Int) (k s r den : Nat) : Option (Int × Nat × Nat) :=
  match fits s, fits (s + 1) with
  | true, true => some (digitsFor radix n k (nearer s r den))
  | true, false => some (digitsFor radix n k s)
  | false, true => some (digitsFor radix n k (s + 1))
  | false, false => none

/-- `pick` for `N / D` in units of `up / down`. -/
def tryWith (radix m e N D : Nat) (n : Int) (k : Nat) : Nat × Nat → Option (Int × Nat × Nat)
  | (up, down) => pick (fun t => fits m e t up down) radix n k
      (Nat.div (N * down) (D * up)) (Nat.mod (N * down) (D * up)) (D * up)

/-- The digits of _x_ = `N / D` = `m * 2 ^ e` units, if `k` of them are enough; `n` is where the first one
is. -/
def tryDigits (radix m e N D : Nat) (n : Int) (k : Nat) : Option (Int × Nat × Nat) :=
  tryWith radix m e N D n k (powerFraction radix (n - Int.ofNat k))

/-- The first answer for `k`, `k + 1`, … digits; `fuel` bounds how many are tried. -/
def search (attempt : (k : Nat) → Option (Int × Nat × Nat)) : (fuel k : Nat) → Int × Nat × Nat
  | 0, k => (0, k, 0)
  | fuel + 1, k => match attempt k with
    | some answer => answer
    | none => search attempt fuel (k + 1)

/-- The integers _n_, _k_ and _s_ of Number::toString for a finite _x_ > *+0*𝔽 (§6.1.6.1.20, step 5). 55
digits are enough in every radix. -/
def digits (x : Binary64) (radix : Nat) : Int × Nat × Nat :=
  match x with
  | .finite _ m e _ =>
    search (tryDigits radix m e (m * 2 ^ e) one (scale radix (m * 2 ^ e) one)) 55 1
  | _ => (0, 1, 0)

/-- spec 012 FR4: the shortest digits, and of two shortest the closest: 123, 0.1, 0.1 + 0.2, the smallest
positive Number (5e-324) and the largest finite one (1.7976931348623157e308). -/
theorem digits_edge_cases :
    digits (ofMath (.int 123)) 10 = (3, 3, 123) ∧
    digits (ofRat (mkRat 1 10)) 10 = (0, 1, 1) ∧
    digits (add (ofRat (mkRat 1 10)) (ofRat (mkRat 2 10))) 10 = (0, 17, 30000000000000004) ∧
    digits (.finite false 1 0 rfl) 10 = (-323, 1, 5) ∧
    digits (.finite false 9007199254740991 2045 rfl) 10 = (309, 17, 17976931348623157) := by
  decide +kernel

end EcmaEngine.Binary64
