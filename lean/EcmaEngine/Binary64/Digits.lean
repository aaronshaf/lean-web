import EcmaEngine.Binary64.Ops

/-!
# The shortest digits of a Number

Number::toString (§6.1.6.1.20) needs integers _n_, _k_ and _s_ "such that _k_ ≥ 1, _radix_^(_k_ - 1) ≤ _s_
< _radix_^_k_, 𝔽(_s_ × _radix_^(_n_ - _k_)) is _x_, and _k_ is as small as possible". Several _s_ can
satisfy this; every profile takes the one the standard recommends: "choose the value of _s_ for which
_s_ × _radix_^(_n_ - _k_) is closest in value to ℝ(_x_). If there are two such possible values of _s_,
choose the one that is even" (spec 012 FR4, FR8).

The search tries _k_ = 1, 2, …: the two numbers of _k_ digits on each side of _x_, rounded exactly.
-/

namespace EcmaEngine.Binary64

/-- Whether the magnitude `N / D` rounds to the finite value `m * 2 ^ e`. -/
def roundsTo (m e N D : Nat) : Bool :=
  match roundPair N D with
  | (m', e') => Nat.beq m m' && Nat.beq e e'

/-- How many digits the positive natural number `n` has in a radix. `fuel` bounds them. -/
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

/-- The `n` for which `radix ^ (n - 1) ≤ N / D < radix ^ n`. -/
def scale (radix N D : Nat) : Int :=
  match Nat.div N D with
  | 0 => 1 - Int.ofNat (leadingZeros radix D (Nat.log2 D + 1) N 0)
  | q + 1 => Int.ofNat (digitCount radix (Nat.log2 (q + 1) + 1) (q + 1))

/-- The search for `k`, from `k` up: `N / D` is the magnitude `m * 2 ^ e` in units of 1, `n` its scale. -/
def search (radix m e N D : Nat) (n : Int) : (fuel k : Nat) → Int × Nat × Nat
  | 0, k => (n, k, 0)
  | fuel + 1, k =>
    -- `s` is the magnitude divided by `radix ^ (n - k)`, rounded down; `num / den` is the exact one
    let (num, den, up, down) := match n - Int.ofNat k with
      | .ofNat p => (N, D * radix ^ p, radix ^ p, 1)
      | .negSucc p => (N * radix ^ (p + 1), D, 1, radix ^ (p + 1))
    let s := Nat.div num den
    let r := Nat.mod num den
    let low := roundsTo m e (s * up * 2 ^ 1074) down
    let high := roundsTo m e ((s + 1) * up * 2 ^ 1074) down
    -- the nearer of the two, and the even one on a tie
    let useLow := Nat.blt (2 * r) den || (Nat.beq (2 * r) den && Nat.beq (Nat.mod s 2) 0)
    let answer := fun s => match Nat.beq s (radix ^ k) with
      | true => (n + 1, k, radix ^ (k - 1))
      | false => (n, k, s)
    match low, high with
    | true, true => match useLow with
      | true => answer s
      | false => answer (s + 1)
    | true, false => answer s
    | false, true => answer (s + 1)
    | false, false => search radix m e N D n fuel (k + 1)

/-- The integers _n_, _k_ and _s_ of Number::toString for a finite _x_ > *+0*𝔽 (§6.1.6.1.20, step 5).
Sixty digits are more than any radix needs. -/
def digits (x : Binary64) (radix : Nat) : Int × Nat × Nat :=
  match x with
  | .finite _ m e _ =>
    let N := m * 2 ^ e
    let D := 2 ^ 1074
    search radix m e N D (scale radix N D) 60 1
  | _ => (0, 1, 0)

example : digits (ofMath (.int 123)) 10 = (3, 3, 123) := by decide +kernel
example : digits (ofRat (mkRat 1 10)) 10 = (0, 1, 1) := by decide +kernel
example : digits (add (ofRat (mkRat 1 10)) (ofRat (mkRat 2 10))) 10 = (0, 17, 30000000000000004) := by
  decide +kernel
/-- The smallest positive Number, 5e-324. -/
example : digits (.finite false 1 0 rfl) 10 = (-323, 1, 5) := by decide +kernel
/-- The largest finite Number, 1.7976931348623157e308. -/
example : digits (.finite false 9007199254740991 2045 rfl) 10 = (309, 17, 17976931348623157) := by
  decide +kernel

end EcmaEngine.Binary64
