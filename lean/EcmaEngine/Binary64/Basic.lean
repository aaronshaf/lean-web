import Ecma.Laws
import EcmaEngine.Binary64.Round

/-!
# Exact binary64 values

The Number type (§6.1.6.1) as data: *NaN*, two infinities, and finite values with a sign, a significand
and an exponent (spec 012 FR1). Every Number is one value of the type, so Numbers are equal when the
data is, and the kernel computes with them (spec 012 DEC-1).

A finite value is counted in units of 2^-1074, the smallest positive Number: `finite neg m e` is
`± m * 2 ^ e` units. The mathematical value is the number of units divided by 2^1074.
-/

namespace EcmaEngine

open Ecma

/-- A Number (§6.1.6.1). -/
inductive Binary64 where
  /-- *NaN* -/
  | nan
  /-- *+∞*𝔽, or *-∞*𝔽 when `neg`. -/
  | inf (neg : Bool)
  /-- The finite value `± m * 2 ^ (e - 1074)`; `m = 0` is *+0*𝔽 or *-0*𝔽. -/
  | finite (neg : Bool) (m e : Nat) (h : Binary64.canonical m e = true)
deriving DecidableEq

namespace Binary64

set_option exponentiation.threshold 2100

/-- *+0*𝔽, or *-0*𝔽 when `neg`. -/
def zero (neg : Bool) : Binary64 := .finite neg 0 0 rfl

instance : Inhabited Binary64 := ⟨zero false⟩

/-- An integer with a sign and a magnitude. -/
def signed (neg : Bool) (n : Nat) : Int :=
  match neg with
  | true => -(Int.ofNat n)
  | false => Int.ofNat n

/-- The magnitude `N / D`, in units, rounded to the nearest Number, ties to even, with a sign. -/
def round (neg : Bool) (N D : Nat) : Binary64 :=
  match roundPair N D with
  | (m, e) => match h : canonical m e with
    | true => .finite neg m e h
    | false => .inf neg

/-- The mathematical value of one unit, 2^-1074. -/
def unit : Rat := ((2 ^ 1074 : Nat) : Rat)⁻¹

/-- The mathematical value of `± m * 2 ^ e` units. -/
def valueOf (neg : Bool) (m e : Nat) : Rat := ((signed neg (m * 2 ^ e) : Int) : Rat) * unit

/-- What a Number is (§6.1.6.1). -/
def view : Binary64 → NumberView
  | .nan => .nan
  | .inf false => .posInf
  | .inf true => .negInf
  | .finite neg m e _ => match m, neg with
    | 0, true => .negZero
    | 0, false => .real 0
    | m + 1, neg => .real (valueOf neg (m + 1) e)

/-- 𝔽(_x_) for a rational number: "the Number value for _x_" (§6.1.6.1). -/
def ofRat (q : Rat) : Binary64 :=
  round (decide (q.num < 0)) (q.num.natAbs * 2 ^ 1074) q.den

/-! ## Units and rational numbers -/

theorem unit_pos : 0 < unit := by
  unfold unit
  rw [Rat.inv_pos, Rat.natCast_pos]
  exact Nat.two_pow_pos _

theorem mul_unit_two_pow : ((2 ^ 1074 : Nat) : Rat) * unit = 1 := by
  unfold unit
  apply Rat.mul_inv_cancel
  rw [Ne, Rat.natCast_eq_zero_iff]
  exact Nat.ne_of_gt (Nat.two_pow_pos _)

/-- The distance of two multiples of a positive `w` is the distance of the multipliers, times `w`. -/
theorem abs_sub_mul (a b : Int) {w : Rat} (hw : 0 < w) :
    ((a : Rat) * w - (b : Rat) * w).abs = ((a - b).natAbs : Rat) * w := by
  have h1 : (a : Rat) * w - (b : Rat) * w = ((a - b : Int) : Rat) * w := by
    rw [Rat.intCast_sub]; grind
  have hw' : 0 ≤ w := Rat.le_of_lt hw
  rw [h1]
  rcases Int.le_total 0 (a - b) with h | h
  · rw [Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.intCast_nonneg.2 h) hw')]
    congr 1
    rw [← Rat.intCast_natCast, Int.natAbs_of_nonneg h]
  · have h2 : ((a - b : Int) : Rat) * w ≤ 0 := by
      have : 0 ≤ ((-(a - b) : Int) : Rat) * w :=
        Rat.mul_nonneg (Rat.intCast_nonneg.2 (by omega)) hw'
      rw [Rat.intCast_neg] at this
      grind
    rw [Rat.abs_of_nonpos h2, ← Rat.neg_mul, ← Rat.intCast_neg]
    congr 1
    rw [← Rat.intCast_natCast, ← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]

theorem natCast_mul_le {a b : Nat} {w : Rat} (hw : 0 < w) :
    (a : Rat) * w ≤ (b : Rat) * w ↔ a ≤ b := by
  constructor
  · intro h
    exact Rat.natCast_le_natCast.1 (Rat.le_of_mul_le_mul_right h hw)
  · intro h
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) (Rat.le_of_lt hw)

theorem natCast_mul_inj {a b : Nat} {w : Rat} (hw : 0 < w) :
    (a : Rat) * w = (b : Rat) * w ↔ a = b := by
  constructor
  · intro h
    exact Nat.le_antisymm ((natCast_mul_le hw).1 (h ▸ Rat.le_refl))
      ((natCast_mul_le hw).1 (h ▸ Rat.le_refl))
  · rintro rfl; rfl

theorem intCast_mul_inj {a b : Int} {w : Rat} (hw : 0 < w) :
    (a : Rat) * w = (b : Rat) * w ↔ a = b := by
  constructor
  · intro h
    have h0 : (a : Rat) * w - (b : Rat) * w = 0 := by rw [h]; exact Rat.sub_self
    have h1 := abs_sub_mul a b hw
    rw [h0, Rat.abs_zero] at h1
    have h2 : ((0 : Nat) : Rat) * w = ((a - b).natAbs : Rat) * w := by rw [← h1]; simp
    have h3 := (natCast_mul_inj hw).1 h2
    omega
  · rintro rfl; rfl

end Binary64

end EcmaEngine
