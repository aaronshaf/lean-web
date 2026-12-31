import Shaders.Wgsl.Texel

/-!
# Round-trip proof for channel formats

Proves that for every channel format in `Gen.channelFormats`, storing the value loaded from a
finite, non-least-signed-norm code recovers the original code.
-/

namespace Shaders.Wgsl

open Raster.Real

namespace TexelProof

/-! ## Basic `Rat` helpers -/

private theorem two_ne_zero : (2 : Rat) ≠ 0 := by decide

private theorem two_pos : (0 : Rat) < (2 : Rat) := by decide

private theorem zpow_two_pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e :=
  Rat.zpow_pos two_pos

private theorem zpow_two_nonneg (e : Int) : (0 : Rat) ≤ (2 : Rat) ^ e :=
  Rat.le_of_lt (zpow_two_pos e)

private theorem zpow_two_ne_zero (e : Int) : (2 : Rat) ^ e ≠ 0 :=
  Rat.ne_of_gt (zpow_two_pos e)

private theorem zpow_two_add (a b : Int) : (2 : Rat) ^ (a + b) = (2 : Rat) ^ a * (2 : Rat) ^ b :=
  Rat.zpow_add two_ne_zero a b

private theorem zpow_two_natCast (n : Nat) : (2 : Rat) ^ (n : Int) = ((2 ^ n : Nat) : Rat) := by
  rw [Rat.zpow_natCast, Rat.natCast_pow]
  rfl

private theorem zpow_two_natCast_int (n : Nat) : (2 : Rat) ^ (n : Int) = ((2 ^ n : Int) : Rat) := by
  rw [Rat.zpow_natCast, Rat.intCast_pow]
  rfl

private theorem zpow_two_neg_one : (2 : Rat) ^ (-1 : Int) = (1 / 2 : Rat) := by
  rw [Rat.zpow_neg, Rat.zpow_one, Rat.div_def, Rat.one_mul]

private theorem half_pos : (0 : Rat) < (2 : Rat) ^ (-1 : Int) := zpow_two_pos (-1)

private theorem zpow_two_mono {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ (2 : Rat) ^ b := by
  obtain ⟨k, hk⟩ := Int.le.dest h
  have hb : b = a + (k : Int) := by omega
  rw [hb, zpow_two_add]
  have h1 : (1 : Rat) ≤ (2 : Rat) ^ (k : Int) := by
    rw [zpow_two_natCast]
    exact Rat.natCast_le_natCast.mpr (Nat.pow_pos (by decide))
  have := Rat.mul_le_mul_of_nonneg_left h1 (zpow_two_nonneg a)
  rwa [Rat.mul_one] at this

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_neg_one_le_zero : (-1 : Rat) ≤ 0 := by
  have : (-1 : Rat) = ((-1 : Int) : Rat) := by rw [Rat.intCast_neg, Rat.intCast_one]
  rw [this, ← Rat.intCast_zero]
  exact Rat.intCast_le_intCast.mpr (by omega)

private theorem rat_zero_le_one : (0 : Rat) ≤ 1 := by
  rw [← Rat.intCast_zero, ← Rat.intCast_one]
  exact Rat.intCast_le_intCast.mpr (by omega)

private theorem rat_neg_one_le_one : (-1 : Rat) ≤ 1 :=
  Rat.le_trans rat_neg_one_le_zero rat_zero_le_one

private theorem rat_one_lt_two : (1 : Rat) < 2 := by
  have : (2 : Rat) = ((2 : Int) : Rat) := rfl
  rw [← Rat.intCast_one, this]
  exact Rat.intCast_lt_intCast.mpr (by omega)

private theorem rat_mul_neg_of_neg_of_pos {a b : Rat} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have h1 : 0 < (-a) * b := Rat.mul_pos (by grind) hb
  rw [Rat.neg_mul] at h1
  grind

private theorem rat_int_cast_pow_two (n : Nat) : ((2 ^ n : Int) : Rat) = ((2 ^ n : Nat) : Rat) := by
  rw [← Rat.intCast_natCast]; congr 1

private theorem int_pow_two_pos (m : Nat) : (0 : Int) < (2 ^ m : Int) := by
  have : 0 < 2 ^ m := Nat.pow_pos (by decide)
  exact_mod_cast this

private theorem int_pow_two_ne_zero (m : Nat) : (2 ^ m : Int) ≠ 0 :=
  Int.ne_of_gt (int_pow_two_pos m)

/-! ## Basic `Dyadic`, `scaled`, `twoTo`, `abs`, and `shiftLeft` lemmas -/

private theorem toRat_scaled (n e : Int) : (scaled n e).toRat = (n : Rat) * (2 : Rat) ^ e := by
  rw [scaled, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Int.neg_neg]

private theorem toRat_twoTo (e : Int) : (twoTo e).toRat = (2 : Rat) ^ e := by
  rw [twoTo, toRat_scaled, Rat.intCast_one, Rat.one_mul]

private theorem toRat_zero : (0 : Dyadic).toRat = 0 := rfl
private theorem toRat_one : (1 : Dyadic).toRat = 1 := rfl
private theorem toRat_neg_one : (-(1 : Dyadic)).toRat = -1 := rfl

private theorem dyadic_neg_neg (x : Dyadic) : -(-x) = x := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, Dyadic.toRat_neg, Rat.neg_neg]

private theorem toRat_abs (x : Dyadic) : (abs x).toRat = if x.toRat < 0 then -x.toRat else x.toRat := by
  unfold abs
  by_cases h : x < 0
  · have hr : x.toRat < 0 := Dyadic.toRat_lt_toRat_iff.mpr h
    simp [h, hr, Dyadic.toRat_neg]
  · have hr : ¬(x.toRat < 0) := fun hlt => h (Dyadic.toRat_lt_toRat_iff.mp hlt)
    simp [h, hr]

private theorem abs_toRat_eq_of_nonneg {x : Dyadic} (h : 0 ≤ x.toRat) : (abs x).toRat = x.toRat := by
  rw [toRat_abs]
  have : ¬(x.toRat < 0) := fun hlt => Rat.not_lt.mpr h hlt
  simp [this]

private theorem abs_neg_eq (x : Dyadic) : abs (-x) = abs x := by
  rw [← Dyadic.toRat_inj, toRat_abs, toRat_abs, Dyadic.toRat_neg]
  split <;> split <;> grind

private theorem toRat_shiftLeft (x : Dyadic) (i : Int) : (x <<< i).toRat = x.toRat * (2 : Rat) ^ i := by
  change (Dyadic.shiftLeft x i).toRat = x.toRat * (2 : Rat) ^ i
  cases x with
  | zero =>
    change (Dyadic.zero : Dyadic).toRat = (Dyadic.zero : Dyadic).toRat * (2 : Rat) ^ i
    rw [show (Dyadic.zero : Dyadic).toRat = 0 from rfl, Rat.zero_mul]
  | ofOdd n k hn =>
    simp only [Dyadic.shiftLeft, Dyadic.toRat_ofOdd_eq_mul_two_pow]
    rw [Rat.mul_assoc, ← zpow_two_add]
    congr 2; omega

/-! ## `floor` and `roundEven` -/

private theorem floor_spec (x : Dyadic) :
    ((floor x : Int) : Rat) ≤ x.toRat ∧ x.toRat < ((floor x : Int) : Rat) + 1 := by
  cases x with
  | zero =>
    simp only [floor, Rat.intCast_zero]
    change (0 : Rat) ≤ 0 ∧ (0 : Rat) < 0 + 1
    exact ⟨Rat.le_refl, by rw [Rat.zero_add]; exact Rat.lt_of_le_of_ne rat_zero_le_one (by decide)⟩
  | ofOdd n k hn =>
    cases k with
    | ofNat m =>
      simp only [floor, Dyadic.toRat_ofOdd_eq_mul_two_pow, Int.ofNat_eq_natCast]
      rw [Int.shiftRight_eq_div_pow]
      have hpos : (0 : Rat) < (2 : Rat) ^ (-(m : Int)) := zpow_two_pos _
      have hm_ne : (2 ^ m : Int) ≠ 0 := int_pow_two_ne_zero m
      have hm_pos : (0 : Int) < (2 ^ m : Int) := int_pow_two_pos m
      have h1 : (n / (2 ^ m : Int)) * (2 ^ m : Int) ≤ n := Int.ediv_mul_le n hm_ne
      have h2 : n < (n / (2 ^ m : Int) + 1) * (2 ^ m : Int) := by
        have hdm := Int.ediv_mul_add_emod n (2 ^ m : Int)
        have hmod := Int.emod_lt_of_pos n hm_pos
        rw [Int.add_mul, Int.one_mul]
        omega
      have hpow : (2 : Rat) ^ (m : Int) = ((2 ^ m : Int) : Rat) := zpow_two_natCast_int m
      have hinv : (2 : Rat) ^ (m : Int) * (2 : Rat) ^ (-(m : Int)) = 1 := by
        rw [← zpow_two_add, Int.add_right_neg, Rat.zpow_zero]
      constructor
      · have := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h1) (Rat.le_of_lt hpos)
        rw [Rat.intCast_mul, ← hpow, Rat.mul_assoc, hinv, Rat.mul_one] at this
        exact this
      · have := Rat.mul_lt_mul_of_pos_right (Rat.intCast_lt_intCast.mpr h2) hpos
        rw [Rat.intCast_mul, ← hpow, Rat.mul_assoc, hinv, Rat.mul_one] at this
        simpa [Rat.intCast_add, Rat.intCast_one] using this
    | negSucc m =>
      simp only [floor, Dyadic.toRat_ofOdd_eq_mul_two_pow]
      have hne : -(Int.negSucc m) = ((m + 1 : Nat) : Int) := by omega
      rw [hne, zpow_two_natCast_int, ← Rat.intCast_mul]
      exact ⟨Rat.le_refl, by grind⟩

private theorem floor_eq_of_bounds {x : Dyadic} {n : Int}
    (h1 : (n : Rat) ≤ x.toRat) (h2 : x.toRat < (n : Rat) + 1) : floor x = n := by
  have ⟨hf1, hf2⟩ := floor_spec x
  have hlt1 : (floor x : Rat) < ((n + 1 : Int) : Rat) := by
    rw [Rat.intCast_add, Rat.intCast_one]; exact Std.lt_of_le_of_lt hf1 h2
  have hlt2 : (n : Rat) < ((floor x + 1 : Int) : Rat) := by
    rw [Rat.intCast_add, Rat.intCast_one]; exact Std.lt_of_le_of_lt h1 hf2
  have := Rat.intCast_lt_intCast.mp hlt1
  have := Rat.intCast_lt_intCast.mp hlt2
  omega

private theorem floor_of_eq_intCast {x : Dyadic} {n : Int} (h : x.toRat = (n : Rat)) : floor x = n :=
  floor_eq_of_bounds (by rw [h]; exact Rat.le_refl) (by rw [h]; grind)

private theorem roundEven_eq_of_lt_half {x : Dyadic} {n : Int}
    (h1 : (n : Rat) - (2 : Rat) ^ (-1 : Int) < x.toRat)
    (h2 : x.toRat < (n : Rat) + (2 : Rat) ^ (-1 : Int)) : roundEven x = n := by
  have hhalf : (twoTo (-1)).toRat = (2 : Rat) ^ (-1 : Int) := toRat_twoTo (-1)
  have hhp : (0 : Rat) < (2 : Rat) ^ (-1 : Int) := half_pos
  have hhlt1 : (2 : Rat) ^ (-1 : Int) < 1 := by
    have : (2 : Rat) ^ (-1 : Int) * 2 = 1 := by
      have := zpow_two_add (-1) 1
      rw [Int.add_left_neg, Rat.zpow_zero, Rat.zpow_one] at this
      exact this.symm
    grind
  unfold roundEven
  by_cases hx : (n : Rat) ≤ x.toRat
  · have hf : floor x = n := floor_eq_of_bounds hx (by grind)
    rw [hf]
    have hlt : x - (n : Dyadic) < twoTo (-1) := by
      rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_sub, Dyadic.toRat_intCast, hhalf]
      grind
    simp [hlt]
  · have hf : floor x = n - 1 := floor_eq_of_bounds
      (by rw [Rat.intCast_sub, Rat.intCast_one]; grind)
      (by rw [Rat.intCast_sub, Rat.intCast_one]; grind)
    rw [hf]
    have hnot : ¬(x - ((n - 1 : Int) : Dyadic) < twoTo (-1)) := by
      rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_sub, Dyadic.toRat_intCast, hhalf, Rat.intCast_sub, Rat.intCast_one]
      grind
    have hgt : twoTo (-1) < x - ((n - 1 : Int) : Dyadic) := by
      rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_sub, Dyadic.toRat_intCast, hhalf, Rat.intCast_sub, Rat.intCast_one]
      grind
    simp [hnot, hgt]

/-! ## `exponent` lemmas -/

private theorem exponent_neg (x : Dyadic) : exponent (-x) = exponent x := by
  cases x with
  | zero => rfl
  | ofOdd n k hn =>
    change exponent (Dyadic.ofOdd (-n) k _) = exponent (Dyadic.ofOdd n k hn)
    simp [exponent]

private theorem exponent_spec {x : Dyadic} {e : Int} (h : exponent x = some e) :
    (2 : Rat) ^ e ≤ (abs x).toRat ∧ (abs x).toRat < (2 : Rat) ^ (e + 1) := by
  cases x with
  | zero => cases h
  | ofOdd n k hn =>
    simp only [exponent, Option.some.injEq] at h
    subst h
    have hn_ne : n.natAbs ≠ 0 := by
      intro hz; simp [Int.natAbs_eq_zero.mp hz] at hn
    have hlo : 2 ^ n.natAbs.log2 ≤ n.natAbs := Nat.log2_self_le hn_ne
    have hhi : n.natAbs < 2 ^ (n.natAbs.log2 + 1) := Nat.lt_log2_self
    have hpos : 0 < (2 : Rat) ^ (-k) := zpow_two_pos _
    have habs : (abs (Dyadic.ofOdd n k hn)).toRat = ((n.natAbs : Nat) : Rat) * (2 : Rat) ^ (-k) := by
      rw [toRat_abs, Dyadic.toRat_ofOdd_eq_mul_two_pow]
      by_cases hlt : (n : Rat) * (2 : Rat) ^ (-k) < 0
      · rw [ite_eq_left hlt]
        have hnneg : n < 0 :=
          Decidable.byContradiction fun hc =>
            Rat.not_lt.mpr (Rat.mul_nonneg (Rat.intCast_nonneg.mpr (by omega)) (Rat.le_of_lt hpos)) hlt
        rw [← Rat.neg_mul]
        congr 1
        have : (n.natAbs : Int) = -n := by omega
        rw [← Rat.intCast_natCast, this, Rat.intCast_neg]
      · rw [ite_eq_right hlt]
        congr 1
        have hnn : 0 ≤ n :=
          Decidable.byContradiction fun hc =>
            hlt (rat_mul_neg_of_neg_of_pos (Rat.intCast_lt_intCast.mpr (by omega)) hpos)
        have : (n.natAbs : Int) = n := by omega
        rw [← Rat.intCast_natCast, this]
    rw [habs]
    have h1 : (2 : Rat) ^ (n.natAbs.log2 : Int) ≤ (n.natAbs : Rat) := by
      rw [zpow_two_natCast]; exact Rat.natCast_le_natCast.mpr hlo
    have h2 : (n.natAbs : Rat) < (2 : Rat) ^ ((n.natAbs.log2 + 1 : Nat) : Int) := by
      rw [zpow_two_natCast]; exact Rat.natCast_lt_natCast.mpr hhi
    constructor
    · have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hpos)
      rw [← zpow_two_add, ← Int.sub_eq_add_neg] at this
      exact this
    · have := Rat.mul_lt_mul_of_pos_right h2 hpos
      rw [← zpow_two_add] at this
      have heq : ((n.natAbs.log2 + 1 : Nat) : Int) + -k = (n.natAbs.log2 : Int) - k + 1 := by omega
      rw [heq] at this
      exact this

private theorem exponent_eq_of_bounds {x : Dyadic} {e : Int}
    (h1 : (2 : Rat) ^ e ≤ (abs x).toRat) (h2 : (abs x).toRat < (2 : Rat) ^ (e + 1)) :
    exponent x = some e := by
  cases hx : exponent x with
  | none =>
    cases x with
    | zero =>
      have hz : (abs (0 : Dyadic)).toRat = 0 := by rw [toRat_abs]; simp
      have hp := zpow_two_pos e
      change (2 : Rat) ^ e ≤ (abs (0 : Dyadic)).toRat at h1
      rw [hz] at h1
      exact absurd (Std.lt_of_lt_of_le hp h1) Rat.lt_irrefl
    | ofOdd n k hn => simp [exponent] at hx
  | some e' =>
    have ⟨g1, g2⟩ := exponent_spec hx
    have hlt1 : e' < e + 1 :=
      Decidable.byContradiction fun hc =>
        absurd (Std.lt_of_le_of_lt (Rat.le_trans (zpow_two_mono (a := e + 1) (b := e') (by omega)) g1) h2) Rat.lt_irrefl
    have hlt2 : e < e' + 1 :=
      Decidable.byContradiction fun hc =>
        absurd (Std.lt_of_le_of_lt (Rat.le_trans (zpow_two_mono (a := e' + 1) (b := e) (by omega)) h1) g2) Rat.lt_irrefl
    congr 1; omega

private theorem exponent_le_of_abs_le {x y : Dyadic} {ex ey : Int}
    (hx : exponent x = some ex) (hy : exponent y = some ey)
    (hle : (abs x).toRat ≤ (abs y).toRat) : ex ≤ ey := by
  have ⟨x1, _⟩ := exponent_spec hx
  have ⟨_, y2⟩ := exponent_spec hy
  exact Decidable.byContradiction fun hc =>
    absurd (Std.lt_of_le_of_lt (Rat.le_trans (Rat.le_trans (zpow_two_mono (a := ey + 1) (b := ex) (by omega)) x1) hle) y2) Rat.lt_irrefl

/-! ## `roundDown`, `roundUp`, and `Format.nearest` -/

private theorem eq_of_odd_mul_two_pow {n m : Int} {d : Nat} (hn : n % 2 = 1)
    (h : n = m * (2 ^ d : Int)) : d = 0 := by
  cases d with
  | zero => rfl
  | succ k =>
    exfalso
    rw [Int.pow_succ, ← Int.mul_assoc] at h
    have : (m * (2 ^ k : Int) * 2) % 2 = 0 := Int.mul_emod_left _ _
    rw [← h, hn] at this
    omega

private theorem roundDown_eq_self_of_mul_two_pow {x : Dyadic} {m p : Int}
    (h : x.toRat = (m : Rat) * (2 : Rat) ^ (-p)) : x.roundDown p = x := by
  cases x with
  | zero => rfl
  | ofOdd n k hn =>
    unfold Dyadic.roundDown
    dsimp
    cases hkp : k - p with
    | negSucc _ => rfl
    | ofNat l =>
      have hk : k = p + (l : Int) := by
        have : Int.ofNat l = (l : Int) := rfl
        omega
      rw [Dyadic.toRat_ofOdd_eq_mul_two_pow, hk] at h
      have heq : (n : Rat) = (m : Rat) * (2 : Rat) ^ (l : Int) := by
        have hmul := congrArg (· * (2 : Rat) ^ (p + (l : Int))) h
        simp only [Rat.mul_assoc, ← zpow_two_add] at hmul
        rw [show -(p + (l : Int)) + (p + (l : Int)) = 0 by omega, Rat.zpow_zero, Rat.mul_one] at hmul
        rw [hmul]
        congr 2; omega
      rw [zpow_two_natCast_int, ← Rat.intCast_mul] at heq
      have hinj : n = m * (2 ^ l : Int) := Rat.intCast_inj.mp heq
      have hl0 : l = 0 := eq_of_odd_mul_two_pow hn hinj
      subst hl0
      have hke : p = k := by
        have : Int.ofNat 0 = (0 : Int) := rfl
        omega
      subst hke
      simp [Dyadic.ofOdd_eq_ofIntWithPrec]

private theorem roundUp_eq_self_of_mul_two_pow {x : Dyadic} {m p : Int}
    (h : x.toRat = (m : Rat) * (2 : Rat) ^ (-p)) : x.roundUp p = x := by
  rw [Dyadic.roundUp_eq_neg_roundDown_neg]
  have hneg : (-x).toRat = ((-m : Int) : Rat) * (2 : Rat) ^ (-p) := by
    rw [Dyadic.toRat_neg, h, Rat.intCast_neg, Rat.neg_mul]
  rw [roundDown_eq_self_of_mul_two_pow hneg, dyadic_neg_neg]

private theorem le_roundDown_of_mul_two_pow {x y : Dyadic} {m p : Int}
    (hxy : y ≤ x) (hy : y.toRat = (m : Rat) * (2 : Rat) ^ (-p)) : y ≤ x.roundDown p := by
  cases x with
  | zero => exact hxy
  | ofOdd n k hn =>
    unfold Dyadic.roundDown
    dsimp
    cases hkp : k - p with
    | negSucc _ => exact hxy
    | ofNat l =>
      rw [← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, hy]
      refine Rat.mul_le_mul_of_nonneg_right ?_ (zpow_two_nonneg (-p))
      have hk : k = p + (l : Int) := by
        have : Int.ofNat l = (l : Int) := rfl
        omega
      have hrat := Dyadic.toRat_le_toRat_iff.mpr hxy
      rw [hy, Dyadic.toRat_ofOdd_eq_mul_two_pow, hk] at hrat
      have hmul := Rat.mul_le_mul_of_nonneg_right hrat (zpow_two_nonneg (p + (l : Int)))
      simp only [Rat.mul_assoc, ← zpow_two_add] at hmul
      rw [show -(p + (l : Int)) + (p + (l : Int)) = 0 by omega, Rat.zpow_zero, Rat.mul_one] at hmul
      rw [show -p + (p + (l : Int)) = (l : Int) by omega, zpow_two_natCast_int, ← Rat.intCast_mul] at hmul
      have hint : m * (2 ^ l : Int) ≤ n := Rat.intCast_le_intCast.mp hmul
      rw [Int.shiftRight_eq_div_pow]
      exact Rat.intCast_le_intCast.mpr (Int.le_ediv_of_mul_le (int_pow_two_pos l) hint)

private theorem roundUp_le_of_mul_two_pow {x y : Dyadic} {m p : Int}
    (hxy : x ≤ y) (hy : y.toRat = (m : Rat) * (2 : Rat) ^ (-p)) : x.roundUp p ≤ y := by
  rw [Dyadic.roundUp_eq_neg_roundDown_neg, ← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_neg]
  have hneg : (-y).toRat = ((-m : Int) : Rat) * (2 : Rat) ^ (-p) := by
    rw [Dyadic.toRat_neg, hy, Rat.intCast_neg, Rat.neg_mul]
  have hle : (-y) ≤ (-x) := by
    rw [← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_neg, Dyadic.toRat_neg]
    exact Rat.neg_le_neg (Dyadic.toRat_le_toRat_iff.mpr hxy)
  have h := Dyadic.toRat_le_toRat_iff.mpr (le_roundDown_of_mul_two_pow hle hneg)
  rw [Dyadic.toRat_neg] at h
  grind

private theorem roundUp_sub_roundDown_le (x : Dyadic) (p : Int) :
    (x.roundUp p).toRat - (x.roundDown p).toRat ≤ (2 : Rat) ^ (-p) := by
  cases x with
  | zero =>
    change (0 : Rat) - 0 ≤ (2 : Rat) ^ (-p)
    rw [Rat.sub_self]
    exact zpow_two_nonneg (-p)
  | ofOdd n k hn =>
    rw [Dyadic.roundUp_eq_neg_roundDown_neg, Dyadic.toRat_neg]
    have hneg_eq : (-Dyadic.ofOdd n k hn) = Dyadic.ofOdd (-n) k (by simpa using hn) := rfl
    rw [hneg_eq]
    unfold Dyadic.roundDown
    dsimp
    cases hkp : k - p with
    | negSucc _ =>
      rw [Dyadic.toRat_ofOdd_eq_mul_two_pow, Dyadic.toRat_ofOdd_eq_mul_two_pow, Rat.intCast_neg, Rat.neg_mul, Rat.neg_neg]
      rw [Rat.sub_self]
      exact zpow_two_nonneg (-p)
    | ofNat l =>
      rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
      rw [← Rat.neg_mul, ← rat_sub_mul]
      rw [Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
      have hd_pos : (0 : Int) < (2 ^ l : Int) := int_pow_two_pos l
      have hd_ne : (2 ^ l : Int) ≠ 0 := int_pow_two_ne_zero l
      have hstep : -((-n) / (2 ^ l : Int)) - n / (2 ^ l : Int) ≤ 1 := by
        have h1 := Int.ediv_mul_add_emod n (2 ^ l : Int)
        have h2 := Int.ediv_mul_add_emod (-n) (2 ^ l : Int)
        have hm1 := Int.emod_nonneg n hd_ne
        have hm2 := Int.emod_nonneg (-n) hd_ne
        have hl1 := Int.emod_lt_of_pos n hd_pos
        have hl2 := Int.emod_lt_of_pos (-n) hd_pos
        exact Decidable.byContradiction fun hc => by
          have hle : n / (2 ^ l : Int) + (-n) / (2 ^ l : Int) ≤ -2 := by omega
          have hmul_le : (n / (2 ^ l : Int) + (-n) / (2 ^ l : Int)) * (2 ^ l : Int) ≤ (-2) * (2 ^ l : Int) :=
            Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hd_pos)
          rw [Int.add_mul] at hmul_le
          omega
      have hrat_le : (((-((-n) / (2 ^ l : Int)) - n / (2 ^ l : Int) : Int) : Rat)) ≤ 1 := by
        simpa [Rat.intCast_one] using Rat.intCast_le_intCast.mpr hstep
      have hmul := Rat.mul_le_mul_of_nonneg_right hrat_le (zpow_two_nonneg (-p))
      rw [Rat.one_mul, Rat.intCast_sub, Rat.intCast_neg] at hmul
      exact hmul

private theorem format_nearest_error (f : Format) (x : Dyadic) :
    (abs (f.nearest x - x)).toRat ≤ (2 : Rat) ^ (f.spacing x - 1) := by
  have ha : (f.down x).toRat ≤ x.toRat := Dyadic.toRat_le_toRat_iff.mpr Dyadic.roundDown_le
  have hb : x.toRat ≤ (f.up x).toRat := Dyadic.toRat_le_toRat_iff.mpr Dyadic.le_roundUp
  have hdiff : (f.up x).toRat - (f.down x).toRat ≤ (2 : Rat) ^ f.spacing x := by
    simpa [Format.down, Format.up] using roundUp_sub_roundDown_le x (-f.spacing x)
  have htwo : (2 : Rat) ^ f.spacing x = (2 : Rat) ^ (f.spacing x - 1) + (2 : Rat) ^ (f.spacing x - 1) := by
    have : f.spacing x = (f.spacing x - 1) + 1 := by omega
    calc (2 : Rat) ^ f.spacing x
        = (2 : Rat) ^ ((f.spacing x - 1) + 1) := by rw [← this]
      _ = (2 : Rat) ^ (f.spacing x - 1) * 2 := by rw [zpow_two_add, Rat.zpow_one]
      _ = (2 : Rat) ^ (f.spacing x - 1) + (2 : Rat) ^ (f.spacing x - 1) := by grind
  rw [htwo] at hdiff
  have ha_err : (abs (f.down x - x)).toRat = x.toRat - (f.down x).toRat := by
    rw [toRat_abs, Dyadic.toRat_sub]; split <;> grind
  have hb_err : (abs (f.up x - x)).toRat = (f.up x).toRat - x.toRat := by
    rw [toRat_abs, Dyadic.toRat_sub]; split <;> grind
  unfold Format.nearest
  dsimp only
  split
  · rename_i heq
    have : (f.up x).toRat = (f.down x).toRat := by rw [heq]
    rw [ha_err]; grind
  · split
    · rename_i hlt
      have hlt' := Dyadic.toRat_lt_toRat_iff.mpr hlt
      rw [Dyadic.toRat_sub, Dyadic.toRat_sub] at hlt'
      rw [ha_err]; grind
    · split
      · rename_i hlt2
        have hlt2' := Dyadic.toRat_lt_toRat_iff.mpr hlt2
        rw [Dyadic.toRat_sub, Dyadic.toRat_sub] at hlt2'
        rw [hb_err]; grind
      · rename_i hn1 hn2
        have h1 : ¬(x.toRat - (f.down x).toRat < (f.up x).toRat - x.toRat) := fun h =>
          hn1 (Dyadic.toRat_lt_toRat_iff.mp (by rw [Dyadic.toRat_sub, Dyadic.toRat_sub]; exact h))
        have h2 : ¬((f.up x).toRat - x.toRat < x.toRat - (f.down x).toRat) := fun h =>
          hn2 (Dyadic.toRat_lt_toRat_iff.mp (by rw [Dyadic.toRat_sub, Dyadic.toRat_sub]; exact h))
        split
        · rw [ha_err]; grind
        · rw [hb_err]; grind

private theorem format_nearest_eq_self {f : Format} {x : Dyadic} (h : f.down x = x) :
    f.nearest x = x := by
  have hup : f.up x = x := by
    unfold Format.down at h
    unfold Format.up
    rw [Dyadic.roundUp_eq_neg_roundDown_neg]
    cases x with
    | zero => rfl
    | ofOdd n k hn =>
      let p := -f.spacing (Dyadic.ofOdd n k hn)
      have hneg_eq : (-Dyadic.ofOdd n k hn) = Dyadic.ofOdd (-n) k (by simpa using hn) := rfl
      have hneg_down : (-Dyadic.ofOdd n k hn).roundDown p = -Dyadic.ofOdd n k hn := by
        unfold Dyadic.roundDown at h
        dsimp at h
        cases hkp : k - p with
        | negSucc _ =>
          rw [hneg_eq]; unfold Dyadic.roundDown; dsimp; simp [hkp]
        | ofNat l =>
          rw [hkp] at h
          dsimp only at h
          have hmr : (-Dyadic.ofOdd n k hn).toRat = ((-(n >>> l) : Int) : Rat) * (2 : Rat) ^ (-p) := by
            have := congrArg Dyadic.toRat h
            rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow] at this
            rw [Dyadic.toRat_neg, ← this, Rat.intCast_neg, Rat.neg_mul]
          exact roundDown_eq_self_of_mul_two_pow hmr
      rw [hneg_down, dyadic_neg_neg]
  unfold Format.nearest
  dsimp only
  rw [h, hup]
  simp

private theorem binary32_spacing_one : binary32.spacing 1 = -23 := by
  have h : exponent (1 : Dyadic) = some 0 := by
    refine exponent_eq_of_bounds ?_ ?_
    · rw [abs_toRat_eq_of_nonneg (by rw [toRat_one]; exact rat_zero_le_one), toRat_one, Rat.zpow_zero]
      exact Rat.le_refl
    · rw [abs_toRat_eq_of_nonneg (by rw [toRat_one]; exact rat_zero_le_one), toRat_one, show (0 : Int) + 1 = 1 from rfl, Rat.zpow_one]
      exact rat_one_lt_two
  simp [Format.spacing, h, binary32, Format.least, Format.bias]
  decide

private theorem binary32_spacing_neg_one : binary32.spacing (-1) = -23 := by
  rw [Format.spacing, exponent_neg]
  simpa [Format.spacing] using binary32_spacing_one

private theorem binary32_down_one : binary32.down 1 = 1 :=
  roundDown_eq_self_of_mul_two_pow (m := (2 ^ 23 : Int)) (p := -binary32.spacing 1) (by
    rw [binary32_spacing_one, Int.neg_neg, toRat_one, ← zpow_two_natCast_int, ← zpow_two_add]
    simp [Rat.zpow_zero])

private theorem binary32_down_neg_one : binary32.down (-1) = -1 :=
  roundDown_eq_self_of_mul_two_pow (m := -(2 ^ 23 : Int)) (p := -binary32.spacing (-1)) (by
    rw [binary32_spacing_neg_one, Int.neg_neg, toRat_neg_one, Rat.intCast_neg, Rat.neg_mul, ← zpow_two_natCast_int, ← zpow_two_add]
    simp [Rat.zpow_zero])

private theorem binary32_up_one : binary32.up 1 = 1 :=
  roundUp_eq_self_of_mul_two_pow (m := (2 ^ 23 : Int)) (p := -binary32.spacing 1) (by
    rw [binary32_spacing_one, Int.neg_neg, toRat_one, ← zpow_two_natCast_int, ← zpow_two_add]
    simp [Rat.zpow_zero])

private theorem binary32_up_neg_one : binary32.up (-1) = -1 :=
  roundUp_eq_self_of_mul_two_pow (m := -(2 ^ 23 : Int)) (p := -binary32.spacing (-1)) (by
    rw [binary32_spacing_neg_one, Int.neg_neg, toRat_neg_one, Rat.intCast_neg, Rat.neg_mul, ← zpow_two_natCast_int, ← zpow_two_add]
    simp [Rat.zpow_zero])

private theorem binary32_greatest_ge_one : (1 : Dyadic) ≤ binary32.greatest := by
  rw [← Dyadic.toRat_le_toRat_iff, toRat_one, Format.greatest, toRat_scaled]
  change (1 : Rat) ≤ ((2 ^ (23 + 1) - 1 : Int) : Rat) * (2 : Rat) ^ ((104 : Nat) : Int)
  rw [zpow_two_natCast_int 104, ← Rat.intCast_mul, ← Rat.intCast_one]
  exact Rat.intCast_le_intCast.mpr (by
    have h1 : (1 : Int) ≤ 2 ^ 24 - 1 := by decide
    have h2 : (1 : Int) ≤ 2 ^ 104 := int_pow_two_pos 104
    exact Int.mul_le_mul h1 h2 (by omega) (by omega))

private theorem binary32_down_zero : binary32.down 0 = 0 := rfl

private theorem binary32_down_nonneg {x : Dyadic} (hx : 0 ≤ x) : 0 ≤ binary32.down x :=
  le_roundDown_of_mul_two_pow (m := 0) hx (by rw [toRat_zero, Rat.intCast_zero, Rat.zero_mul])

private theorem binary32_nearest_nonneg {x : Dyadic} (hx : 0 ≤ x) : 0 ≤ binary32.nearest x := by
  have hd : 0 ≤ binary32.down x := binary32_down_nonneg hx
  have hu : 0 ≤ binary32.up x := Std.le_trans hd (Std.le_trans Dyadic.roundDown_le Dyadic.le_roundUp)
  unfold Format.nearest
  dsimp only
  split
  · exact hd
  · split
    · exact hd
    · split
      · exact hu
      · split
        · exact hd
        · exact hu

private theorem binary32_bounds_of_abs_le_one {x : Dyadic} (hx : (abs x).toRat ≤ 1) :
    roundNearest binary32 x = .finite (binary32.nearest x) ∧
    -(1 : Dyadic) ≤ binary32.nearest x ∧ binary32.nearest x ≤ 1 := by
  have h1_le : -1 ≤ x.toRat ∧ x.toRat ≤ 1 := by
    rw [toRat_abs] at hx; split at hx <;> grind
  have hsp_lt : x.toRat ≠ -1 → x.toRat ≠ 1 → binary32.spacing x ≤ -24 := by
    intro hnm hp
    cases hex : exponent x with
    | none =>
      simp [Format.spacing, hex, binary32, Format.least, Format.bias]
    | some e =>
      have ⟨g1, _⟩ := exponent_spec hex
      have he_le : e ≤ -1 :=
        Decidable.byContradiction fun hc => by
          have hm := zpow_two_mono (a := 0) (b := e) (by omega)
          rw [Rat.zpow_zero] at hm
          have heq1 : (abs x).toRat = 1 := Rat.le_antisymm hx (Rat.le_trans hm g1)
          rw [toRat_abs] at heq1
          split at heq1
          · exact hnm (by grind)
          · exact hp heq1
      simp [Format.spacing, hex, binary32, Format.least, Format.bias]
      omega
  have hdown_neg1 : -(1 : Dyadic) ≤ binary32.down x := by
    by_cases hm : x.toRat = -1
    · have : x = -1 := by rw [← Dyadic.toRat_inj, hm, toRat_neg_one]
      rw [this, binary32_down_neg_one]; exact Dyadic.le_refl _
    · by_cases hp : x.toRat = 1
      · have : x = 1 := by rw [← Dyadic.toRat_inj, hp, toRat_one]
        rw [this, binary32_down_one, ← Dyadic.toRat_le_toRat_iff, toRat_neg_one, toRat_one]
        exact rat_neg_one_le_one
      · let p := -binary32.spacing x
        have hp_ge : 0 ≤ p := by have := hsp_lt hm hp; omega
        obtain ⟨k, hk⟩ := Int.le.dest hp_ge
        have hrepr : (-(1 : Dyadic)).toRat = (-(2 ^ k : Int) : Rat) * (2 : Rat) ^ (-p) := by
          have : (-(2 ^ k : Int) : Rat) = -(2 : Rat) ^ (k : Int) := by
            rw [zpow_two_natCast_int]
          rw [toRat_neg_one, this, Rat.neg_mul, ← zpow_two_add,
            show (k : Int) + -p = 0 by omega, Rat.zpow_zero]
        exact le_roundDown_of_mul_two_pow
          (Dyadic.toRat_le_toRat_iff.mp (by rw [toRat_neg_one]; exact h1_le.1)) hrepr
  have hup_pos1 : binary32.up x ≤ 1 := by
    by_cases hp : x.toRat = 1
    · have : x = 1 := by rw [← Dyadic.toRat_inj, hp, toRat_one]
      rw [this, binary32_up_one]; exact Dyadic.le_refl _
    · by_cases hm : x.toRat = -1
      · have : x = -1 := by rw [← Dyadic.toRat_inj, hm, toRat_neg_one]
        rw [this, binary32_up_neg_one, ← Dyadic.toRat_le_toRat_iff, toRat_neg_one, toRat_one]
        exact rat_neg_one_le_one
      · let p := -binary32.spacing x
        have hp_ge : 0 ≤ p := by have := hsp_lt hm hp; omega
        obtain ⟨k, hk⟩ := Int.le.dest hp_ge
        have hrepr : (1 : Dyadic).toRat = ((2 ^ k : Int) : Rat) * (2 : Rat) ^ (-p) := by
          rw [toRat_one, ← zpow_two_natCast_int, ← zpow_two_add,
            show (k : Int) + -p = 0 by omega, Rat.zpow_zero]
        exact roundUp_le_of_mul_two_pow
          (Dyadic.toRat_le_toRat_iff.mp (by rw [toRat_one]; exact h1_le.2)) hrepr
  have hdu : binary32.down x ≤ binary32.up x :=
    Std.le_trans Dyadic.roundDown_le Dyadic.le_roundUp
  have hnear_bounds : -(1 : Dyadic) ≤ binary32.nearest x ∧ binary32.nearest x ≤ 1 := by
    unfold Format.nearest
    dsimp only
    constructor
    · split
      · exact hdown_neg1
      · split
        · exact hdown_neg1
        · split
          · exact Std.le_trans hdown_neg1 hdu
          · split
            · exact hdown_neg1
            · exact Std.le_trans hdown_neg1 hdu
    · split
      · exact Std.le_trans hdu hup_pos1
      · split
        · exact Std.le_trans hdu hup_pos1
        · split
          · exact hup_pos1
          · split
            · exact Std.le_trans hdu hup_pos1
            · exact hup_pos1
  have hnot_gt : ¬(abs (binary32.nearest x) > binary32.greatest) := by
    have h1 := Dyadic.toRat_le_toRat_iff.mpr hnear_bounds.1
    have h2 := Dyadic.toRat_le_toRat_iff.mpr hnear_bounds.2
    have h3 := Dyadic.toRat_le_toRat_iff.mpr binary32_greatest_ge_one
    rw [toRat_neg_one] at h1; rw [toRat_one] at h2 h3
    intro hlt
    have h4 := Dyadic.toRat_lt_toRat_iff.mpr hlt
    rw [toRat_abs] at h4
    split at h4 <;> grind
  exact ⟨by simp [roundNearest, hnot_gt], hnear_bounds⟩

/-! ## Family 2: Normalized integer formats -/

theorem interval_middle_point (x : Dyadic) : (Interval.point x).middle = x := by
  unfold Interval.middle Interval.isPoint Interval.point
  simp

private theorem norm_round_trip {n : Nat} (hn1 : 1 ≤ n) (hn2 : n < 65536) {code : Int}
    (hlo : -(n : Int) ≤ code) (hhi : code ≤ n) :
    let q := quotient 64 (code : Dyadic) (n : Dyadic)
    ∃ y : Dyadic, roundNearest binary32 q.middle = .finite y ∧
      -(1 : Dyadic) ≤ y ∧ y ≤ 1 ∧ (0 ≤ code → 0 ≤ y) ∧ roundEven (y * (n : Dyadic)) = code := by
  have hn_pos : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr (by omega)
  have hn_ne : (n : Dyadic) ≠ 0 := by
    intro h; have := congrArg Dyadic.toRat h
    rw [Dyadic.toRat_natCast, toRat_zero] at this
    exact Rat.ne_of_gt hn_pos this
  by_cases h0 : code = 0
  · subst h0
    have hq : quotient 64 ((0 : Int) : Dyadic) (n : Dyadic) = .point 0 := by
      have h0d : ((0 : Int) : Dyadic) = .zero := rfl
      rw [h0d]; rfl
    refine ⟨0, ?_,
      by rw [← Dyadic.toRat_le_toRat_iff, toRat_neg_one, toRat_zero]; exact rat_neg_one_le_zero,
      by rw [← Dyadic.toRat_le_toRat_iff, toRat_zero, toRat_one]; exact rat_zero_le_one,
      fun _ => Dyadic.le_refl _, ?_⟩
    · rw [hq, interval_middle_point]
      have h0n : binary32.nearest 0 = 0 := format_nearest_eq_self binary32_down_zero
      have hng : ¬(abs (0 : Dyadic) > binary32.greatest) := by
        intro hlt
        have h1 := Dyadic.toRat_lt_toRat_iff.mpr hlt
        have h2 := Dyadic.toRat_le_toRat_iff.mpr binary32_greatest_ge_one
        rw [toRat_abs, toRat_zero] at h1; rw [toRat_one] at h2
        split at h1 <;> grind
      simp [roundNearest, h0n, hng]
    · rw [Dyadic.zero_mul]
      exact roundEven_eq_of_lt_half
        (by rw [toRat_zero, Rat.intCast_zero]; have := half_pos; grind)
        (by rw [toRat_zero, Rat.intCast_zero]; have := half_pos; grind)
  · by_cases hp : code = n
    · subst hp
      have hcast_eq : ((n : Int) : Dyadic) = (n : Dyadic) := by
        rw [← Dyadic.toRat_inj, Dyadic.toRat_intCast, Dyadic.toRat_natCast, Rat.intCast_natCast]
      have hq : quotient 64 ((n : Int) : Dyadic) (n : Dyadic) = .point 1 := by
        rw [hcast_eq]
        unfold quotient
        cases hex : exponent (n : Dyadic) with
        | none =>
          exfalso
          cases hc : (n : Dyadic) with
          | zero => exact hn_ne hc
          | ofOdd _ _ _ => simp [hc, exponent] at hex
        | some en =>
          dsimp only
          have hprec : ((64 : Nat) : Int) + 1 - (en - en) = 65 := by omega
          rw [hprec]
          have hlow_eq : (n : Dyadic).divAtPrec (n : Dyadic) 65 = 1 := by
            have hdiv := Dyadic.eq_divAtPrec (a := (n : Dyadic)) (b := (n : Dyadic)) (y := 1)
              (Dyadic.toRat_lt_toRat_iff.mp (by rw [toRat_zero, Dyadic.toRat_natCast]; exact hn_pos))
              (prec := 65)
              (by
                have h1p : (1 : Dyadic) = .ofOdd 1 0 (by decide) := rfl
                rw [h1p]; simp [Dyadic.precision])
              (by rw [Dyadic.one_mul]; exact Dyadic.le_refl _)
              (by
                rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_mul, Dyadic.toRat_add, toRat_one,
                  Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Rat.intCast_one, Rat.one_mul, Dyadic.toRat_natCast]
                have hmul := Rat.mul_lt_mul_of_pos_right
                  (by have := zpow_two_pos (-65 : Int); grind : (1 : Rat) < 1 + (2 : Rat) ^ (-65 : Int)) hn_pos
                simpa [Rat.one_mul] using hmul)
            exact hdiv.symm
          rw [hlow_eq, Dyadic.one_mul]
          simp
      refine ⟨1, ?_,
        by rw [← Dyadic.toRat_le_toRat_iff, toRat_neg_one, toRat_one]; exact rat_neg_one_le_one,
        Dyadic.le_refl _,
        fun _ => by rw [← Dyadic.toRat_le_toRat_iff, toRat_zero, toRat_one]; exact rat_zero_le_one,
        ?_⟩
      · have hb := binary32_bounds_of_abs_le_one (x := 1) (by rw [abs_toRat_eq_of_nonneg (by rw [toRat_one]; exact rat_zero_le_one), toRat_one]; exact Rat.le_refl)
        have h1n : binary32.nearest 1 = 1 := format_nearest_eq_self binary32_down_one
        rw [hq, interval_middle_point]
        rw [h1n] at hb
        exact hb.1
      · refine roundEven_eq_of_lt_half ?_ ?_ <;>
          (rw [Dyadic.one_mul, Dyadic.toRat_natCast, Rat.intCast_natCast]; have := half_pos; grind)
    · by_cases hm : code = -n
      · subst hm
        have hcast_eq : (((-(n : Int) : Int) : Dyadic)) = -(n : Dyadic) := by
          rw [← Dyadic.toRat_inj, Dyadic.toRat_intCast, Dyadic.toRat_neg, Dyadic.toRat_natCast,
            Rat.intCast_neg, Rat.intCast_natCast]
        have hq : quotient 64 ((-(n : Int) : Int) : Dyadic) (n : Dyadic) = .point (-1) := by
          rw [hcast_eq]
          unfold quotient
          rw [exponent_neg]
          cases hex : exponent (n : Dyadic) with
          | none =>
            exfalso
            cases hc : (n : Dyadic) with
            | zero => exact hn_ne hc
            | ofOdd _ _ _ => simp [hc, exponent] at hex
          | some en =>
            dsimp only
            have hprec : ((64 : Nat) : Int) + 1 - (en - en) = 65 := by omega
            rw [hprec]
            have hlow_eq : (-(n : Dyadic)).divAtPrec (n : Dyadic) 65 = -1 := by
              have hdiv := Dyadic.eq_divAtPrec (a := -(n : Dyadic)) (b := (n : Dyadic)) (y := -1)
                (Dyadic.toRat_lt_toRat_iff.mp (by rw [toRat_zero, Dyadic.toRat_natCast]; exact hn_pos))
                (prec := 65)
                (by
                  have h1p : (-1 : Dyadic) = .ofOdd (-1) 0 (by decide) := rfl
                  rw [h1p]; simp [Dyadic.precision])
                (by rw [Dyadic.neg_mul, Dyadic.one_mul]; exact Dyadic.le_refl _)
                (by
                  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_mul, Dyadic.toRat_add, toRat_neg_one,
                    Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Rat.intCast_one, Rat.one_mul,
                    Dyadic.toRat_neg, Dyadic.toRat_natCast]
                  have hmul := Rat.mul_lt_mul_of_pos_right
                    (by have := zpow_two_pos (-65 : Int); grind : (-1 : Rat) < -1 + (2 : Rat) ^ (-65 : Int)) hn_pos
                  simpa [Rat.neg_mul, Rat.one_mul] using hmul)
              exact hdiv.symm
            rw [hlow_eq, Dyadic.neg_mul, Dyadic.one_mul]
            simp
        refine ⟨-1, ?_, Dyadic.le_refl _,
          by rw [← Dyadic.toRat_le_toRat_iff, toRat_neg_one, toRat_one]; exact rat_neg_one_le_one,
          fun hc => by omega, ?_⟩
        · have hb := binary32_bounds_of_abs_le_one (x := -1) (by rw [abs_neg_eq, abs_toRat_eq_of_nonneg (by rw [toRat_one]; exact rat_zero_le_one), toRat_one]; exact Rat.le_refl)
          have h1n : binary32.nearest (-1) = -1 := format_nearest_eq_self binary32_down_neg_one
          rw [hq, interval_middle_point]
          rw [h1n] at hb
          exact hb.1
        · refine roundEven_eq_of_lt_half ?_ ?_ <;>
            (rw [Dyadic.neg_mul, Dyadic.one_mul, Dyadic.toRat_neg, Dyadic.toRat_natCast, Rat.intCast_neg, Rat.intCast_natCast]; have := half_pos; grind)
      · -- Strict interior: 0 < |code| < n.
        have habs_lt : code.natAbs < n := by omega
        have hcode_ne : (code : Dyadic) ≠ 0 := by
          intro h; have := congrArg Dyadic.toRat h
          rw [Dyadic.toRat_intCast, toRat_zero] at this
          exact h0 (Rat.intCast_inj.mp (by rw [this, Rat.intCast_zero]))
        cases hex1 : exponent (code : Dyadic) with
        | none =>
          exfalso
          cases hcast : (code : Dyadic) with
          | zero => exact hcode_ne hcast
          | ofOdd _ _ _ => simp [hcast, exponent] at hex1
        | some ec =>
          cases hex2 : exponent (n : Dyadic) with
          | none =>
            exfalso
            cases hcast : (n : Dyadic) with
            | zero => exact hn_ne hcast
            | ofOdd _ _ _ => simp [hcast, exponent] at hex2
          | some en =>
            have hle_abs : (abs (code : Dyadic)).toRat ≤ (abs (n : Dyadic)).toRat := by
              rw [toRat_abs, toRat_abs, Dyadic.toRat_intCast, Dyadic.toRat_natCast]
              have hnn : ¬((n : Rat) < 0) := fun h => by
                have h0' : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
                exact Rat.not_lt.mpr h0' h
              rw [ite_eq_right hnn]
              have hlo' : -(n : Rat) ≤ (code : Rat) := by
                have := Rat.intCast_le_intCast.mpr hlo
                rwa [Rat.intCast_neg, Rat.intCast_natCast] at this
              have hhi' : (code : Rat) ≤ (n : Rat) := by
                have := Rat.intCast_le_intCast.mpr hhi
                rwa [Rat.intCast_natCast] at this
              split <;> grind
            have hec_le : ec ≤ en := exponent_le_of_abs_le hex1 hex2 hle_abs
            let prec : Int := 64 + 1 - (ec - en)
            have hprec_ge : 65 ≤ prec := by omega
            let q := quotient 64 (code : Dyadic) (n : Dyadic)
            let r : Rat := (code : Rat) / (n : Rat)
            have hq_err : q.middle.toRat - r ≤ (2 : Rat) ^ (-65 : Int) ∧ r - q.middle.toRat ≤ (2 : Rat) ^ (-65 : Int) := by
              have hq_has := quotient_has 64 (code : Dyadic) hn_ne
              rw [Dyadic.toRat_intCast, Dyadic.toRat_natCast] at hq_has
              have hq_def : q = (let low := (code : Dyadic).divAtPrec (n : Dyadic) prec
                  if low * (n : Dyadic) = (code : Dyadic) then .point low else ⟨low, low + twoTo (-prec)⟩) := by
                simp [q, quotient, hex1, hex2, prec]
              change q.Has r at hq_has
              rw [hq_def] at hq_has ⊢
              dsimp only at hq_has ⊢
              split at hq_has
              · rename_i heq
                simp only [heq, ↓reduceIte, interval_middle_point]
                have hlow_eq : ((code : Dyadic).divAtPrec (n : Dyadic) prec).toRat = r := by
                  have h := congrArg Dyadic.toRat heq
                  rw [Dyadic.toRat_mul, Dyadic.toRat_intCast, Dyadic.toRat_natCast] at h
                  have := congrArg (· / (n : Rat)) h
                  simp only [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hn_pos), Rat.mul_one] at this
                  simpa [r, Rat.div_def] using this
                rw [hlow_eq]
                exact ⟨by have := zpow_two_nonneg (-65 : Int); grind, by have := zpow_two_nonneg (-65 : Int); grind⟩
              · rename_i hne
                simp only [hne, ↓reduceIte, Interval.middle, Interval.isPoint]
                have hpt_ne : ¬((code : Dyadic).divAtPrec (n : Dyadic) prec = (code : Dyadic).divAtPrec (n : Dyadic) prec + twoTo (-prec)) := by
                  intro h; have := congrArg Dyadic.toRat h
                  rw [Dyadic.toRat_add, toRat_twoTo] at this
                  have := zpow_two_pos (-prec); grind
                simp only [hpt_ne, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hmid_eq : (((code : Dyadic).divAtPrec (n : Dyadic) prec + ((code : Dyadic).divAtPrec (n : Dyadic) prec + twoTo (-prec))) * twoTo (-1)).toRat =
                    ((code : Dyadic).divAtPrec (n : Dyadic) prec).toRat + (2 : Rat) ^ (-prec) * (2 : Rat) ^ (-1 : Int) := by
                  rw [Dyadic.toRat_mul, Dyadic.toRat_add, Dyadic.toRat_add, toRat_twoTo, toRat_twoTo, zpow_two_neg_one]
                  grind
                rw [hmid_eq]
                have hlo_r : ((code : Dyadic).divAtPrec (n : Dyadic) prec).toRat ≤ r := hq_has.1
                have hhi_r : r ≤ ((code : Dyadic).divAtPrec (n : Dyadic) prec).toRat + (2 : Rat) ^ (-prec) := by
                  simpa [toRat_twoTo, Dyadic.toRat_add] using hq_has.2
                have hle_p : (2 : Rat) ^ (-prec) ≤ (2 : Rat) ^ (-65 : Int) := zpow_two_mono (by omega)
                have hpos_p : 0 < (2 : Rat) ^ (-prec) := zpow_two_pos (-prec)
                have hhalf_eq : (2 : Rat) ^ (-prec) * (2 : Rat) ^ (-1 : Int) + (2 : Rat) ^ (-prec) * (2 : Rat) ^ (-1 : Int) = (2 : Rat) ^ (-prec) := by
                  rw [zpow_two_neg_one]; grind
                have hhalf_pos : 0 < (2 : Rat) ^ (-prec) * (2 : Rat) ^ (-1 : Int) := Rat.mul_pos hpos_p half_pos
                grind
            -- Bound |r| ≤ 1 - 1/n
            have hr_abs : (if r < 0 then -r else r) ≤ 1 - (n : Rat)⁻¹ := by
              have hcode_le : (if (code : Rat) < 0 then -(code : Rat) else (code : Rat)) ≤ (n : Rat) - 1 := by
                have h1 : code.natAbs ≤ n - 1 := by omega
                have h2 : ((code.natAbs : Nat) : Rat) ≤ ((n - 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr h1
                have h3 : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
                  rw [← Rat.intCast_natCast, show ((n - 1 : Nat) : Int) = (n : Int) - 1 by omega,
                    Rat.intCast_sub, Rat.intCast_one, Rat.intCast_natCast]
                rw [h3] at h2
                split
                · rename_i hc
                  have hlt_i : code < 0 := Rat.intCast_lt_intCast.mp (by simpa [Rat.intCast_zero] using hc)
                  have : (code.natAbs : Int) = -code := by omega
                  rw [← Rat.intCast_natCast, this, Rat.intCast_neg] at h2; exact h2
                · rename_i hc
                  have hge_i : 0 ≤ code :=
                    Decidable.byContradiction fun hlt_i =>
                      hc (by simpa [Rat.intCast_zero] using Rat.intCast_lt_intCast.mpr (by omega : code < 0))
                  have : (code.natAbs : Int) = code := by omega
                  rw [← Rat.intCast_natCast, this] at h2; exact h2
              have hinv_pos : 0 < (n : Rat)⁻¹ := Rat.inv_pos.mpr hn_pos
              have hmul := Rat.mul_le_mul_of_nonneg_right hcode_le (Rat.le_of_lt hinv_pos)
              have hsub : ((n : Rat) - 1) * (n : Rat)⁻¹ = 1 - (n : Rat)⁻¹ := by
                rw [rat_sub_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt hn_pos), Rat.one_mul]
              rw [hsub] at hmul
              change (if (code : Rat) / (n : Rat) < 0 then -((code : Rat) / (n : Rat)) else (code : Rat) / (n : Rat)) ≤ _
              rw [Rat.div_def]
              split
              · rename_i hneg
                have hcneg : (code : Rat) < 0 :=
                  Decidable.byContradiction fun hc =>
                    absurd hneg (Rat.not_lt.mpr (Rat.mul_nonneg (by grind) (Rat.le_of_lt hinv_pos)))
                rw [ite_eq_left hcneg] at hmul; rw [← Rat.neg_mul]; exact hmul
              · rename_i hnn
                have hcnn : ¬((code : Rat) < 0) := fun hc => hnn (rat_mul_neg_of_neg_of_pos hc hinv_pos)
                rw [ite_eq_right hcnn] at hmul; exact hmul
            -- Show |q.middle| < 1
            have hmid_lt_one : (abs q.middle).toRat < 1 := by
              have hinv_gt : (2 : Rat) ^ (-65 : Int) < (n : Rat)⁻¹ := by
                have h1 : (n : Rat) < (2 : Rat) ^ ((65 : Nat) : Int) := by
                  rw [zpow_two_natCast]
                  have : 65536 ≤ 2 ^ 65 := by decide
                  exact Rat.natCast_lt_natCast.mpr (by omega)
                have h2 := Rat.mul_lt_mul_of_pos_right h1 (Rat.inv_pos.mpr hn_pos)
                rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hn_pos)] at h2
                have h3 := Rat.mul_lt_mul_of_pos_left h2 (zpow_two_pos (-65 : Int))
                rw [Rat.mul_one, ← Rat.mul_assoc, ← zpow_two_add, show (-65 : Int) + (65 : Nat) = 0 by omega, Rat.zpow_zero, Rat.one_mul] at h3
                exact h3
              rw [toRat_abs]
              split at hr_abs <;> split <;> grind
            have hmid_le_one : (abs q.middle).toRat ≤ 1 := Rat.le_of_lt hmid_lt_one
            have ⟨hround, hylo, hyhi⟩ := binary32_bounds_of_abs_le_one hmid_le_one
            let y := binary32.nearest q.middle
            have hy_nonneg : 0 ≤ code → 0 ≤ y := fun hcode_nn => by
              have hq_def : q = (let low := (code : Dyadic).divAtPrec (n : Dyadic) prec
                  if low * (n : Dyadic) = (code : Dyadic) then .point low else ⟨low, low + twoTo (-prec)⟩) := by
                simp [q, quotient, hex1, hex2, prec]
              have hdiv_nn : 0 ≤ (code : Dyadic).divAtPrec (n : Dyadic) prec := by
                have hq_nn : 0 ≤ (code : Dyadic).toRat / (n : Dyadic).toRat := by
                  rw [Dyadic.toRat_intCast, Dyadic.toRat_natCast, Rat.div_def]
                  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr hcode_nn) (Rat.le_of_lt (Rat.inv_pos.mpr hn_pos))
                have hlow_eq : (code : Dyadic).divAtPrec (n : Dyadic) prec =
                    ((code : Dyadic).toRat / (n : Dyadic).toRat).toDyadic prec := by
                  cases hc : (code : Dyadic) with
                  | zero =>
                    have hcz : (Dyadic.zero : Dyadic).toRat = 0 := rfl
                    rw [hcz, Rat.div_def, Rat.zero_mul]
                    cases hnc : (n : Dyadic) with
                    | zero => exact absurd hnc hn_ne
                    | ofOdd _ _ _ =>
                      rw [Dyadic.divAtPrec]
                      rw [show (Dyadic.zero : Dyadic).toRat = 0 from rfl, Rat.div_def, Rat.zero_mul]
                      intro h; cases h
                  | ofOdd _ _ _ =>
                    cases hn_c : (n : Dyadic) with
                    | zero => exact absurd hn_c hn_ne
                    | ofOdd _ _ _ => rfl
                rw [← Dyadic.toRat_le_toRat_iff, toRat_zero, hlow_eq, Rat.toRat_toDyadic]
                have hprod_nn : 0 ≤ ((code : Dyadic).toRat / (n : Dyadic).toRat) * (2 : Rat) ^ prec :=
                  Rat.mul_nonneg hq_nn (zpow_two_nonneg prec)
                have hfl_nn : 0 ≤ (((code : Dyadic).toRat / (n : Dyadic).toRat) * (2 : Rat) ^ prec).floor := by
                  have hlt := Rat.lt_floor_add_one (((code : Dyadic).toRat / (n : Dyadic).toRat) * (2 : Rat) ^ prec)
                  have hlt0 : ((-1 : Int) : Rat) < (((code : Dyadic).toRat / (n : Dyadic).toRat) * (2 : Rat) ^ prec).floor := by
                    rw [Rat.intCast_neg, Rat.intCast_one]; grind
                  have := Rat.intCast_lt_intCast.mp hlt0; omega
                exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr hfl_nn) (by rw [show ((2 : Rat) ^ prec).inv = (2 : Rat) ^ (-prec) from (Rat.zpow_neg 2 prec).symm]; exact zpow_two_nonneg (-prec))
              have hlo_nn : 0 ≤ q.low := by
                rw [hq_def]; dsimp only; split <;> exact hdiv_nn
              have hq_hi_ge : q.low ≤ q.high := by
                have hq_has := quotient_has 64 (code : Dyadic) hn_ne
                exact Dyadic.toRat_le_toRat_iff.mp (Rat.le_trans hq_has.1 hq_has.2)
              have hmid_nn : 0 ≤ q.middle := by
                rw [← Dyadic.toRat_le_toRat_iff, toRat_zero]
                unfold Interval.middle
                split
                · exact Dyadic.toRat_le_toRat_iff.mpr hlo_nn
                · rw [Dyadic.toRat_mul, Dyadic.toRat_add, toRat_twoTo]
                  have h1 := Dyadic.toRat_le_toRat_iff.mpr hlo_nn
                  have h2 := Dyadic.toRat_le_toRat_iff.mpr hq_hi_ge
                  rw [toRat_zero] at h1
                  exact Rat.mul_nonneg (by grind) (zpow_two_nonneg (-1))
              exact binary32_nearest_nonneg hmid_nn
            exact ⟨y, hround, hylo, hyhi, hy_nonneg, by
            -- Spacing of binary32 at q.middle is ≤ -24
            have hsp : binary32.spacing q.middle ≤ -24 := by
              cases hex : exponent q.middle with
              | none => simp [Format.spacing, hex, binary32, Format.least, Format.bias]
              | some e =>
                have ⟨g1, _⟩ := exponent_spec hex
                have he_le : e ≤ -1 :=
                  Decidable.byContradiction fun hc => by
                    have hm := zpow_two_mono (a := 0) (b := e) (by omega)
                    rw [Rat.zpow_zero] at hm
                    exact absurd (Std.lt_of_le_of_lt (Rat.le_trans hm g1) hmid_lt_one) Rat.lt_irrefl
                simp [Format.spacing, hex, binary32, Format.least, Format.bias]; omega
            have hy_err : (abs (y - q.middle)).toRat ≤ (2 : Rat) ^ (-25 : Int) :=
              Rat.le_trans (format_nearest_error binary32 q.middle) (zpow_two_mono (by omega))
            -- Total error |y - r| ≤ 2^(-25) + 2^(-65)
            have htot_lo : r - ((2 : Rat) ^ (-25 : Int) + (2 : Rat) ^ (-65 : Int)) ≤ y.toRat := by
              rw [toRat_abs, Dyadic.toRat_sub] at hy_err
              split at hy_err <;> grind
            have htot_hi : y.toRat ≤ r + ((2 : Rat) ^ (-25 : Int) + (2 : Rat) ^ (-65 : Int)) := by
              rw [toRat_abs, Dyadic.toRat_sub] at hy_err
              split at hy_err <;> grind
            -- Multiply by n: n * (2^(-25) + 2^(-65)) < 1/2
            have hn_err_lt : ((2 : Rat) ^ (-25 : Int) + (2 : Rat) ^ (-65 : Int)) * (n : Rat) < (2 : Rat) ^ (-1 : Int) := by
              have hbound : (2 : Rat) ^ (-25 : Int) + (2 : Rat) ^ (-65 : Int) < (2 : Rat) ^ (-24 : Int) := by
                have hlt1 : (2 : Rat) ^ (-65 : Int) < (2 : Rat) ^ (-25 : Int) := by
                  have h1 : (2 : Rat) ^ (-65 : Int) * (2 : Rat) ^ (65 : Int) = 1 := by
                    rw [← zpow_two_add, Int.add_left_neg, Rat.zpow_zero]
                  have h2 : (2 : Rat) ^ (-25 : Int) * (2 : Rat) ^ (65 : Int) = (2 : Rat) ^ (40 : Int) := by
                    rw [← zpow_two_add]; congr 1
                  have h3 : (1 : Rat) < (2 : Rat) ^ ((40 : Nat) : Int) := by
                    rw [zpow_two_natCast]; exact Rat.natCast_lt_natCast.mpr (by decide)
                  have h4 := Rat.mul_lt_mul_of_pos_right
                    (by rw [h1, h2]; exact h3 : (2 : Rat) ^ (-65 : Int) * (2 : Rat) ^ (65 : Int) < (2 : Rat) ^ (-25 : Int) * (2 : Rat) ^ (65 : Int))
                    (zpow_two_pos (-65 : Int))
                  grind
                have hdouble : (2 : Rat) ^ (-25 : Int) + (2 : Rat) ^ (-25 : Int) = (2 : Rat) ^ (-24 : Int) := by
                  have : (-24 : Int) = (-25 : Int) + 1 := by omega
                  rw [this, zpow_two_add, Rat.zpow_one]; grind
                grind
              have hmul1 := Rat.mul_lt_mul_of_pos_right hbound hn_pos
              have hn_lt : (n : Rat) < (2 : Rat) ^ ((23 : Nat) : Int) := by
                rw [zpow_two_natCast]
                have : 65536 ≤ 2 ^ 23 := by decide
                exact Rat.natCast_lt_natCast.mpr (by omega)
              have hmul2 := Rat.mul_lt_mul_of_pos_left hn_lt (zpow_two_pos (-24 : Int))
              rw [← zpow_two_add, show (-24 : Int) + (23 : Nat) = -1 by omega] at hmul2
              exact Std.lt_trans hmul1 hmul2
            have hmul_lo := Rat.mul_le_mul_of_nonneg_right htot_lo (Rat.le_of_lt hn_pos)
            have hmul_hi := Rat.mul_le_mul_of_nonneg_right htot_hi (Rat.le_of_lt hn_pos)
            have hrn : r * (n : Rat) = (code : Rat) := by
              simp only [r, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hn_pos), Rat.mul_one]
            rw [rat_sub_mul, hrn] at hmul_lo
            rw [Rat.add_mul, hrn] at hmul_hi
            refine roundEven_eq_of_lt_half ?_ ?_
            · rw [Dyadic.toRat_mul, Dyadic.toRat_natCast]; grind
            · rw [Dyadic.toRat_mul, Dyadic.toRat_natCast]; grind⟩

/-! ## Family 3: Floating-point formats -/

private theorem bias_pos {f : Format} (he : 2 ≤ f.exponentBits) : 1 ≤ f.bias := by
  unfold Format.bias
  have h2 : 2 ≤ 2 ^ (f.exponentBits - 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (f.exponentBits - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem bias_le_of_le {f g : Format} (he : f.exponentBits ≤ g.exponentBits) : f.bias ≤ g.bias := by
  unfold Format.bias
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show f.exponentBits - 1 ≤ g.exponentBits - 1 by omega)
  omega

private theorem format_ofBits_spec {f : Format} (he : 2 ≤ f.exponentBits)
    (hf_exact : (f.exponentBits = 5 ∧ f.fractionBits ≤ 10) ∨ f = binary32)
    {n : Nat} {v : Dyadic} (h : f.ofBits n = some v) :
    binary32.has v = true ∧ f.has v = true := by
  have he32 : f.exponentBits ≤ 8 := by rcases hf_exact with ⟨h1, _⟩ | h1; omega; rw [h1]; decide
  have hm32 : f.fractionBits ≤ 23 := by rcases hf_exact with ⟨_, h2⟩ | h1; omega; rw [h1]; decide
  unfold Format.ofBits at h
  dsimp only at h
  split at h
  · cases h
  · rename_i he_ne
    simp only [Option.some.injEq] at h
    subst h
    let frac := n % 2 ^ f.fractionBits
    let e := n / 2 ^ f.fractionBits % 2 ^ f.exponentBits
    let isNeg := n / 2 ^ (f.fractionBits + f.exponentBits) % 2 = 1
    let mag := if e = 0 then scaled frac (f.least - f.fractionBits)
      else scaled (2 ^ f.fractionBits + frac) (e - f.bias - f.fractionBits)
    let val := if isNeg then -mag else mag
    have hfrac_lt : frac < 2 ^ f.fractionBits := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have he_lt : e < 2 ^ f.exponentBits - 1 := by
      have h1 : e < 2 ^ f.exponentBits := Nat.mod_lt _ (Nat.pow_pos (by decide))
      omega
    have hbias_eq : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by
      have hsub : f.exponentBits = (f.exponentBits - 1) + 1 := by omega
      calc 2 ^ f.exponentBits
          = 2 ^ ((f.exponentBits - 1) + 1) := by rw [← hsub]
        _ = 2 ^ (f.exponentBits - 1) * 2 := Nat.pow_succ ..
        _ = 2 * 2 ^ (f.exponentBits - 1) := Nat.mul_comm ..
    have hbias_def : f.bias = 2 ^ (f.exponentBits - 1) - 1 := rfl
    have hmag_nn : 0 ≤ mag.toRat := by
      simp only [mag]
      split
      · rw [toRat_scaled]; exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.natCast_nonneg _)) (zpow_two_nonneg _)
      · rw [toRat_scaled]
        exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.add_nonneg (Int.pow_nonneg (by decide)) (Int.natCast_nonneg _))) (zpow_two_nonneg _)
    have habs_val : (abs val).toRat = mag.toRat := by
      simp only [val]; split
      · rw [abs_neg_eq]; exact abs_toRat_eq_of_nonneg hmag_nn
      · exact abs_toRat_eq_of_nonneg hmag_nn
    have hgreatest_le : (abs val).toRat ≤ f.greatest.toRat := by
      rw [habs_val, Format.greatest, toRat_scaled]
      have hbp : 1 ≤ f.bias := bias_pos he
      have h2m : 2 ^ (f.fractionBits + 1) = 2 * 2 ^ f.fractionBits := by rw [Nat.pow_succ, Nat.mul_comm]
      have hcast_g : ((2 ^ (f.fractionBits + 1) - 1 : Int) : Rat) = ((2 ^ (f.fractionBits + 1) - 1 : Nat) : Rat) := by
        rw [← Rat.intCast_natCast]; congr 1
        have h1 : 1 ≤ 2 ^ (f.fractionBits + 1) := Nat.pow_pos (by decide)
        rw [Int.ofNat_sub h1]; simp [Int.natCast_pow]
      rw [hcast_g]
      simp only [mag]
      split
      · rw [toRat_scaled, Rat.intCast_natCast]
        have hm : (frac : Rat) ≤ ((2 ^ (f.fractionBits + 1) - 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
        have hpow : (2 : Rat) ^ (f.least - f.fractionBits) ≤ (2 : Rat) ^ ((f.bias : Int) - f.fractionBits) :=
          zpow_two_mono (by simp [Format.least]; omega)
        exact Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right hm (zpow_two_nonneg _))
          (Rat.mul_le_mul_of_nonneg_left hpow (by rw [← Rat.intCast_zero, ← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr (Int.natCast_nonneg _)))
      · rw [toRat_scaled]
        have hcast_l : ((2 ^ f.fractionBits + (frac : Int) : Int) : Rat) = ((2 ^ f.fractionBits + frac : Nat) : Rat) := by
          rw [← Rat.intCast_natCast]; congr 1
        rw [hcast_l]
        have hm : ((2 ^ f.fractionBits + frac : Nat) : Rat) ≤ ((2 ^ (f.fractionBits + 1) - 1 : Nat) : Rat) :=
          Rat.natCast_le_natCast.mpr (by omega)
        have he_le_bias : (e : Int) - f.bias ≤ f.bias := by omega
        have hpow : (2 : Rat) ^ ((e : Int) - f.bias - f.fractionBits) ≤ (2 : Rat) ^ ((f.bias : Int) - f.fractionBits) :=
          zpow_two_mono (by omega)
        exact Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right hm (zpow_two_nonneg _))
          (Rat.mul_le_mul_of_nonneg_left hpow (by rw [← Rat.intCast_zero, ← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr (Int.natCast_nonneg _)))
    have hdown_of_le (g : Format) (hge : f.exponentBits ≤ g.exponentBits) (hgm : f.fractionBits ≤ g.fractionBits) :
        g.down val = val := by
      have hgb : f.bias ≤ g.bias := bias_le_of_le hge
      have hgl : g.least ≤ f.least := by simp [Format.least]; omega
      have hsign (m : Int) (exp : Int) (hmag : mag.toRat = (m : Rat) * (2 : Rat) ^ exp)
          (hsp : g.spacing val ≤ exp) :
          ∃ (m' : Int), val.toRat = (m' : Rat) * (2 : Rat) ^ g.spacing val := by
        obtain ⟨k, hk⟩ := Int.le.dest hsp
        have hpow : (2 : Rat) ^ exp = (2 : Rat) ^ (k : Int) * (2 : Rat) ^ g.spacing val := by
          rw [← zpow_two_add]; congr 1; omega
        have hmag' : mag.toRat = ((m * (2 ^ k : Int) : Int) : Rat) * (2 : Rat) ^ g.spacing val := by
          rw [hmag, hpow, ← Rat.mul_assoc, Rat.intCast_mul, zpow_two_natCast_int]
        by_cases hs : isNeg
        · refine ⟨-(m * (2 ^ k : Int)), ?_⟩
          change (if isNeg then -mag else mag).toRat = _
          rw [ite_eq_left hs, Dyadic.toRat_neg, hmag', Rat.intCast_neg, Rat.neg_mul]
        · refine ⟨m * (2 ^ k : Int), ?_⟩
          change (if isNeg then -mag else mag).toRat = _
          rw [ite_eq_right hs, hmag']
      have hsp_ex : ∃ (m' : Int), val.toRat = (m' : Rat) * (2 : Rat) ^ g.spacing val := by
        by_cases he0 : e = 0
        · by_cases hf0 : frac = 0
          · refine ⟨0, ?_⟩
            have : mag = 0 := by
              rw [← Dyadic.toRat_inj, toRat_zero]; simp [mag, he0, hf0, toRat_scaled, Rat.zero_mul]
            simp [val, this, Rat.zero_mul]
          · have hmag : mag.toRat = (frac : Rat) * (2 : Rat) ^ (f.least - f.fractionBits) := by
              simp [mag, he0, toRat_scaled, Rat.intCast_natCast]
            have hlt_least : (abs val).toRat < (2 : Rat) ^ f.least := by
              rw [habs_val, hmag]
              have h1 : (frac : Rat) < (2 : Rat) ^ (f.fractionBits : Int) := by
                rw [zpow_two_natCast]; exact Rat.natCast_lt_natCast.mpr hfrac_lt
              have h2 := Rat.mul_lt_mul_of_pos_right h1 (zpow_two_pos (f.least - f.fractionBits))
              rw [← zpow_two_add, show (f.fractionBits : Int) + (f.least - f.fractionBits) = f.least by omega] at h2
              exact h2
            have hsp : g.spacing val ≤ f.least - f.fractionBits := by
              cases hex : exponent val with
              | none => simp [Format.spacing, hex]; omega
              | some ev =>
                have ⟨g1, _⟩ := exponent_spec hex
                have hev_lt : ev < f.least :=
                  Decidable.byContradiction fun hc => by
                    have hm := zpow_two_mono (a := f.least) (b := ev) (by omega)
                    exact absurd (Std.lt_of_le_of_lt (Rat.le_trans hm g1) hlt_least) Rat.lt_irrefl
                simp [Format.spacing, hex]; omega
            exact hsign frac (f.least - f.fractionBits) (by rwa [Rat.intCast_natCast]) hsp
        · have hmag : mag.toRat = ((2 ^ f.fractionBits + frac : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - f.bias - f.fractionBits) := by
            simp only [mag, he0, ↓reduceIte, toRat_scaled]
            congr 1
          have hlo_e : (2 : Rat) ^ ((e : Int) - f.bias) ≤ (abs val).toRat := by
            rw [habs_val, hmag]
            have h1 : (2 : Rat) ^ (f.fractionBits : Int) ≤ ((2 ^ f.fractionBits + frac : Nat) : Rat) := by
              rw [zpow_two_natCast]; exact Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
            have h2 := Rat.mul_le_mul_of_nonneg_right h1 (zpow_two_nonneg ((e : Int) - f.bias - f.fractionBits))
            rw [← zpow_two_add, show (f.fractionBits : Int) + ((e : Int) - f.bias - f.fractionBits) = (e : Int) - f.bias by omega] at h2
            exact h2
          have hhi_e : (abs val).toRat < (2 : Rat) ^ ((e : Int) - f.bias + 1) := by
            rw [habs_val, hmag]
            have h1 : ((2 ^ f.fractionBits + frac : Nat) : Rat) < (2 : Rat) ^ ((f.fractionBits + 1 : Nat) : Int) := by
              rw [zpow_two_natCast]
              have : 2 ^ (f.fractionBits + 1) = 2 * 2 ^ f.fractionBits := by rw [Nat.pow_succ, Nat.mul_comm]
              exact Rat.natCast_lt_natCast.mpr (by omega)
            have h2 := Rat.mul_lt_mul_of_pos_right h1 (zpow_two_pos ((e : Int) - f.bias - f.fractionBits))
            rw [← zpow_two_add, show ((f.fractionBits + 1 : Nat) : Int) + ((e : Int) - f.bias - f.fractionBits) = (e : Int) - f.bias + 1 by omega] at h2
            exact h2
          have hex : exponent val = some ((e : Int) - f.bias) := exponent_eq_of_bounds hlo_e hhi_e
          have hge_l : g.least ≤ (e : Int) - f.bias := by simp [Format.least]; omega
          have hsp : g.spacing val ≤ (e : Int) - f.bias - f.fractionBits := by
            simp [Format.spacing, hex]; omega
          exact hsign ((2 ^ f.fractionBits + frac : Nat) : Int) ((e : Int) - f.bias - f.fractionBits) (by rwa [Rat.intCast_natCast]) hsp
      obtain ⟨m, hm⟩ := hsp_ex
      exact roundDown_eq_self_of_mul_two_pow (x := val) (p := -g.spacing val) (by rw [Int.neg_neg]; exact hm)
    have hgf_le32 : f.greatest.toRat ≤ binary32.greatest.toRat := by
      rcases hf_exact with ⟨he5, _⟩ | hf32
      · simp only [Format.greatest, toRat_scaled]
        have h1 : ((2 ^ (f.fractionBits + 1) - 1 : Int) : Rat) * (2 : Rat) ^ ((f.bias : Int) - f.fractionBits) ≤ (2 : Rat) ^ ((f.bias : Int) + 1) := by
          have hm : ((2 ^ (f.fractionBits + 1) - 1 : Int) : Rat) ≤ (2 : Rat) ^ ((f.fractionBits + 1 : Nat) : Int) := by
            rw [zpow_two_natCast_int]; exact Rat.intCast_le_intCast.mpr (by omega)
          have := Rat.mul_le_mul_of_nonneg_right hm (zpow_two_nonneg ((f.bias : Int) - f.fractionBits))
          rw [← zpow_two_add, show ((f.fractionBits + 1 : Nat) : Int) + ((f.bias : Int) - f.fractionBits) = (f.bias : Int) + 1 by omega] at this
          exact this
        have h16 : (f.bias : Int) + 1 = 16 := by simp [Format.bias, he5]
        rw [h16] at h1
        have h2 : (2 : Rat) ^ ((16 : Nat) : Int) ≤ ((2 ^ (23 + 1) - 1 : Int) : Rat) * (2 : Rat) ^ ((binary32.bias : Int) - 23) := by
          rw [zpow_two_natCast_int 16, show (binary32.bias : Int) - 23 = ((104 : Nat) : Int) from rfl, zpow_two_natCast_int 104, ← Rat.intCast_mul]
          exact Rat.intCast_le_intCast.mpr (by
            have h1' : (2 ^ 16 : Int) ≤ 2 ^ 104 := by
              have : 2 ^ 16 ≤ 2 ^ 104 := Nat.pow_le_pow_right (by decide) (by decide)
              exact_mod_cast this
            have h2' : (1 : Int) ≤ 2 ^ 24 - 1 := by decide
            have := Int.mul_le_mul h2' h1' (by omega) (by omega)
            simp)
        exact Rat.le_trans h1 h2
      · rw [hf32]; exact Rat.le_refl
    constructor
    · simp only [Format.has, decide_eq_true_eq]
      exact ⟨Dyadic.toRat_le_toRat_iff.mp (Rat.le_trans hgreatest_le hgf_le32), hdown_of_le binary32 he32 hm32⟩
    · simp only [Format.has, decide_eq_true_eq]
      exact ⟨Dyadic.toRat_le_toRat_iff.mp hgreatest_le, hdown_of_le f (Nat.le_refl _) (Nat.le_refl _)⟩

private theorem bitsOf_ofBits {f : Format} (_he : 2 ≤ f.exponentBits) {n : Nat} {v : Dyadic}
    (h : f.ofBits n = some v)
    (hlt : n < 2 ^ (f.fractionBits + f.exponentBits + 1))
    (hne : n ≠ 2 ^ (f.fractionBits + f.exponentBits)) :
    f.bitsOf v = n := by
  unfold Format.ofBits at h
  dsimp only at h
  split at h
  · cases h
  · rename_i he_ne
    simp only [Option.some.injEq] at h
    subst h
    let W := f.fractionBits + f.exponentBits
    let frac := n % 2 ^ f.fractionBits
    let e := n / 2 ^ f.fractionBits % 2 ^ f.exponentBits
    let isNeg := n / 2 ^ W % 2 = 1
    let mag := if e = 0 then scaled frac (f.least - f.fractionBits)
      else scaled (2 ^ f.fractionBits + frac) (e - f.bias - f.fractionBits)
    have hfrac_lt : frac < 2 ^ f.fractionBits := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hn_decomp : n = (if isNeg then 2 ^ W else 0) + e * 2 ^ f.fractionBits + frac := by
      have h1 : n / 2 ^ W < 2 := by
        have hpow : 2 ^ (W + 1) = 2 ^ W * 2 := Nat.pow_succ ..
        have hlt' : n < 2 * 2 ^ W := by rw [Nat.mul_comm, ← hpow]; exact hlt
        exact Nat.div_lt_of_lt_mul (Nat.mul_comm 2 (2 ^ W) ▸ hlt')
      have h2 : n = (n / 2 ^ W) * 2 ^ W + n % 2 ^ W := (Nat.div_add_mod' n (2 ^ W)).symm
      have h3 : n % 2 ^ W / 2 ^ f.fractionBits = e := by
        have hpow : 2 ^ W = 2 ^ f.exponentBits * 2 ^ f.fractionBits := by
          rw [← Nat.pow_add, Nat.add_comm]
        have hmod := Nat.mod_mul_right_div_self n (2 ^ f.fractionBits) (2 ^ f.exponentBits)
        rw [Nat.mul_comm] at hmod
        rw [hpow, hmod]
      have h4 : n % 2 ^ W % 2 ^ f.fractionBits = frac := by
        have hpow : 2 ^ W = 2 ^ f.fractionBits * 2 ^ f.exponentBits := by
          rw [← Nat.pow_add]
        rw [hpow, Nat.mod_mul_right_mod]
      have h5 : n % 2 ^ W = e * 2 ^ f.fractionBits + frac := by
        rw [← h3, ← h4]
        exact (Nat.div_add_mod' _ _).symm
      have hsign : (n / 2 ^ W) * 2 ^ W = if isNeg then 2 ^ W else 0 := by
        have hd_cases : n / 2 ^ W = 0 ∨ n / 2 ^ W = 1 := by
          cases hq : n / 2 ^ W with
          | zero => left; rfl
          | succ k =>
            right
            cases k with
            | zero => rfl
            | succ j => rw [hq] at h1; omega
        rcases hd_cases with h0 | h1'
        · have : ¬isNeg := by simp [isNeg, h0]
          simp [h0, this]
        · have : isNeg := by simp [isNeg, h1']
          simp [h1', this]
      omega
    have hmag_nonneg : 0 ≤ mag.toRat := by
      simp only [mag]
      split
      · rw [toRat_scaled]; exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.natCast_nonneg _)) (zpow_two_nonneg _)
      · rw [toRat_scaled]
        exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.add_nonneg (Int.pow_nonneg (by decide)) (Int.natCast_nonneg _))) (zpow_two_nonneg _)
    have hsign_eq (hpos : 0 < mag.toRat) : (if (if isNeg then -mag else mag) < 0 then 2 ^ W else 0) = if isNeg then 2 ^ W else 0 := by
      by_cases hs : isNeg
      · simp only [hs, ↓reduceIte]
        have : -mag < 0 := Dyadic.toRat_lt_toRat_iff.mp (by rw [Dyadic.toRat_neg, toRat_zero]; grind)
        simp [this]
      · simp only [hs, ↓reduceIte]
        have : ¬(mag < 0) := fun hc => by have := Dyadic.toRat_lt_toRat_iff.mpr hc; rw [toRat_zero] at this; grind
        simp [this]
    have habs_eq : abs (if isNeg then -mag else mag) = mag := by
      rw [← Dyadic.toRat_inj, toRat_abs]
      by_cases hs : isNeg
      · simp only [hs, ↓reduceIte, Dyadic.toRat_neg]; split <;> grind
      · simp only [hs, ↓reduceIte]; split <;> grind
    unfold Format.bitsOf
    dsimp only
    rw [habs_eq]
    by_cases he0 : e = 0
    · by_cases hf0 : frac = 0
      · have hmag0 : mag = 0 := by
          rw [← Dyadic.toRat_inj, toRat_zero]; simp [mag, he0, hf0, toRat_scaled, Rat.zero_mul]
        have hn0 : ¬isNeg := by
          intro hs; apply hne
          rw [hn_decomp, ite_eq_left hs, he0, hf0, Nat.zero_mul, Nat.add_zero]
        rw [hn_decomp, ite_eq_right hn0, he0, hf0, hmag0, Nat.zero_mul, Nat.add_zero]
        rfl
      · have hmag_rat : mag.toRat = (frac : Rat) * (2 : Rat) ^ (f.least - f.fractionBits) := by
          simp only [mag, he0, ↓reduceIte, toRat_scaled, Rat.intCast_natCast]
        have hmag_pos : 0 < mag.toRat := by
          rw [hmag_rat]
          exact Rat.mul_pos (Rat.natCast_pos.mpr (by omega)) (zpow_two_pos _)
        have hlt_l : mag.toRat < (2 : Rat) ^ f.least := by
          rw [hmag_rat]
          have h1 : (frac : Rat) < (2 : Rat) ^ (f.fractionBits : Int) := by
            rw [zpow_two_natCast]; exact Rat.natCast_lt_natCast.mpr hfrac_lt
          have h2 := Rat.mul_lt_mul_of_pos_right h1 (zpow_two_pos (f.least - f.fractionBits))
          rw [← zpow_two_add, show (f.fractionBits : Int) + (f.least - f.fractionBits) = f.least by omega] at h2
          exact h2
        cases hex : exponent mag with
        | none =>
          exfalso
          cases hm : mag with
          | zero => rw [hm] at hmag_pos; exact absurd hmag_pos Rat.lt_irrefl
          | ofOdd _ _ _ => simp [hm, exponent] at hex
        | some ev =>
          have ⟨g1, _⟩ := exponent_spec hex
          rw [abs_toRat_eq_of_nonneg hmag_nonneg] at g1
          have hev_lt : ev < f.least :=
            Decidable.byContradiction fun hc => by
              have hm := zpow_two_mono (a := f.least) (b := ev) (by omega)
              exact absurd (Std.lt_of_le_of_lt (Rat.le_trans hm g1) hlt_l) Rat.lt_irrefl
          rw [hsign_eq hmag_pos]
          dsimp only
          rw [ite_eq_left hev_lt]
          have hfl : floor (mag <<< ((f.fractionBits : Int) - f.least)) = (frac : Int) := by
            refine floor_of_eq_intCast ?_
            rw [toRat_shiftLeft, hmag_rat, Rat.mul_assoc, ← zpow_two_add]
            rw [show f.least - f.fractionBits + (f.fractionBits - f.least) = 0 by omega, Rat.zpow_zero, Rat.mul_one, Rat.intCast_natCast]
          have hmag_eq : (if isNeg then 2 ^ W else 0) + (floor (mag <<< ((f.fractionBits : Int) - f.least))).toNat =
              (if isNeg then 2 ^ W else 0) + frac := by
            rw [hfl]
            change (if isNeg then 2 ^ W else 0) + (frac : Int).toNat = (if isNeg then 2 ^ W else 0) + frac
            rw [Int.toNat_natCast]
          have he_zero : e * 2 ^ f.fractionBits = 0 := by rw [he0, Nat.zero_mul]
          rw [hmag_eq]
          omega
    · have hmag_rat : mag.toRat = ((2 ^ f.fractionBits + frac : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - f.bias - f.fractionBits) := by
        simp only [mag, he0, ↓reduceIte, toRat_scaled]
        congr 1
      have hmag_pos : 0 < mag.toRat := by
        rw [hmag_rat]
        exact Rat.mul_pos (Rat.natCast_pos.mpr (by have := Nat.pow_pos (by decide : 0 < 2) (n := f.fractionBits); omega)) (zpow_two_pos _)
      have hlo_e : (2 : Rat) ^ ((e : Int) - f.bias) ≤ (abs mag).toRat := by
        rw [abs_toRat_eq_of_nonneg hmag_nonneg, hmag_rat]
        have h1 : (2 : Rat) ^ (f.fractionBits : Int) ≤ ((2 ^ f.fractionBits + frac : Nat) : Rat) := by
          rw [zpow_two_natCast]; exact Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
        have h2 := Rat.mul_le_mul_of_nonneg_right h1 (zpow_two_nonneg ((e : Int) - f.bias - f.fractionBits))
        rw [← zpow_two_add, show (f.fractionBits : Int) + ((e : Int) - f.bias - f.fractionBits) = (e : Int) - f.bias by omega] at h2
        exact h2
      have hhi_e : (abs mag).toRat < (2 : Rat) ^ ((e : Int) - f.bias + 1) := by
        rw [abs_toRat_eq_of_nonneg hmag_nonneg, hmag_rat]
        have h1 : ((2 ^ f.fractionBits + frac : Nat) : Rat) < (2 : Rat) ^ ((f.fractionBits + 1 : Nat) : Int) := by
          rw [zpow_two_natCast]
          have : 2 ^ (f.fractionBits + 1) = 2 * 2 ^ f.fractionBits := by rw [Nat.pow_succ, Nat.mul_comm]
          exact Rat.natCast_lt_natCast.mpr (by omega)
        have h2 := Rat.mul_lt_mul_of_pos_right h1 (zpow_two_pos ((e : Int) - f.bias - f.fractionBits))
        rw [← zpow_two_add, show ((f.fractionBits + 1 : Nat) : Int) + ((e : Int) - f.bias - f.fractionBits) = (e : Int) - f.bias + 1 by omega] at h2
        exact h2
      have hex : exponent mag = some ((e : Int) - f.bias) := exponent_eq_of_bounds hlo_e hhi_e
      have hnot_lt : ¬((e : Int) - f.bias < f.least) := by simp [Format.least]; omega
      rw [hex, hsign_eq hmag_pos]
      dsimp only
      rw [ite_eq_right hnot_lt]
      have hfl : floor (mag <<< ((f.fractionBits : Int) - ((e : Int) - f.bias))) = ((2 ^ f.fractionBits + frac : Nat) : Int) := by
        refine floor_of_eq_intCast ?_
        rw [toRat_shiftLeft, hmag_rat, Rat.mul_assoc, ← zpow_two_add]
        rw [show (e : Int) - f.bias - f.fractionBits + (f.fractionBits - ((e : Int) - f.bias)) = 0 by omega, Rat.zpow_zero, Rat.mul_one, Rat.intCast_natCast]
      have heb : ((e : Int) - f.bias + f.bias).toNat = e := by omega
      rw [hfl, heb]
      have hsub : ((2 ^ f.fractionBits + frac : Nat) : Int).toNat - 2 ^ f.fractionBits = frac := by omega
      rw [hsub]
      exact hn_decomp.symm

private theorem clamp_eq {a b y : Dyadic} (h1 : a ≤ y) (h2 : y ≤ b) :
    greatest a (least b y) = y := by
  rw [← Dyadic.toRat_inj]
  have hr1 := Dyadic.toRat_le_toRat_iff.mpr h1
  have hr2 := Dyadic.toRat_le_toRat_iff.mpr h2
  unfold greatest least
  by_cases hyb : y < b
  · rw [ite_eq_left hyb]
    by_cases hay : a < y
    · rw [ite_eq_left hay]
    · rw [ite_eq_right hay]
      have := fun hlt => hay (Dyadic.toRat_lt_toRat_iff.mp hlt)
      grind
  · rw [ite_eq_right hyb]
    have hbe : y.toRat = b.toRat := by
      have := fun hlt => hyb (Dyadic.toRat_lt_toRat_iff.mp hlt); grind
    by_cases hab : a < b
    · rw [ite_eq_left hab, hbe]
    · rw [ite_eq_right hab]
      have := fun hlt => hab (Dyadic.toRat_lt_toRat_iff.mp hlt); grind

private theorem float_load_finite {c : ChannelLayout} {f : Format} {code : Int}
    (htype : c.type.isInteger = false)
    (hloaded : c.loaded = .itself)
    (hfmt : c.stored.format? = some f)
    (he2 : 2 ≤ f.exponentBits)
    (hf_exact : (f.exponentBits = 5 ∧ f.fractionBits ≤ 10) ∨ f = binary32)
    (hisNum : (c.number? code).isSome)
    (hbits_lt : c.bitsOf code < 2 ^ (f.fractionBits + f.exponentBits + 1))
    (hbits_ne : c.bitsOf code ≠ 2 ^ (f.fractionBits + f.exponentBits))
    (hcode : c.codeOf (c.bitsOf code) = code) :
    ∃ v r, f.ofBits (c.bitsOf code) = some v ∧
      c.load (.point code) = .float (.finite v) r none ∧
      f.nearest v = v ∧
      greatest (-f.greatest) (least f.greatest v) = v ∧
      c.codeOf (f.bitsOf v) = code := by
  have hnum : ∃ v, f.ofBits (c.bitsOf code) = some v := by
    unfold ChannelLayout.number? at hisNum
    rw [hfmt] at hisNum
    exact Option.isSome_iff_exists.mp hisNum
  obtain ⟨v, hv⟩ := hnum
  have ⟨h32_has, hf_has⟩ := format_ofBits_spec he2 hf_exact hv
  have h32_down : binary32.down v = v := (by simpa [Format.has] using h32_has : abs v ≤ binary32.greatest ∧ binary32.down v = v).2
  have h32_le : abs v ≤ binary32.greatest := (by simpa [Format.has] using h32_has : abs v ≤ binary32.greatest ∧ binary32.down v = v).1
  have hf_down : f.down v = v := (by simpa [Format.has] using hf_has : abs v ≤ f.greatest ∧ f.down v = v).2
  have hf_le : abs v ≤ f.greatest := (by simpa [Format.has] using hf_has : abs v ≤ f.greatest ∧ f.down v = v).1
  have h32_near : binary32.nearest v = v := format_nearest_eq_self h32_down
  have hf_near : f.nearest v = v := format_nearest_eq_self hf_down
  have hround : roundNearest binary32 v = .finite v := by
    unfold roundNearest; dsimp only; rw [h32_near]
    have hng : ¬(abs v > binary32.greatest) := fun h => by
      have h1 := Dyadic.toRat_lt_toRat_iff.mpr h
      have h2 := Dyadic.toRat_le_toRat_iff.mpr h32_le
      exact absurd (Std.lt_of_lt_of_le h1 h2) Rat.lt_irrefl
    simp [hng]
  have hclamp : greatest (-f.greatest) (least f.greatest v) = v := by
    have h1 := Dyadic.toRat_le_toRat_iff.mpr hf_le
    rw [toRat_abs] at h1
    have hlo : -f.greatest ≤ v := Dyadic.toRat_le_toRat_iff.mp (by rw [Dyadic.toRat_neg]; split at h1 <;> grind)
    have hhi : v ≤ f.greatest := Dyadic.toRat_le_toRat_iff.mp (by split at h1 <;> grind)
    exact clamp_eq hlo hhi
  have hbits : f.bitsOf v = c.bitsOf code := bitsOf_ofBits he2 hv hbits_lt hbits_ne
  refine ⟨v, (roundedRange binary32 ((Interval.point v).hull (Interval.point v))), hv, ?_, hf_near, hclamp, by rw [hbits, hcode]⟩
  simp only [ChannelLayout.load, htype, Bool.false_eq_true, ↓reduceIte, ChannelLayout.number?, hfmt, Code.point, hv, hloaded, Option.map_some, interval_middle_point, hround]
  rfl

private theorem clamp_snorm {y : Dyadic} (h1 : -(1 : Dyadic) ≤ y) (h2 : y ≤ 1) :
    greatest ((-1 : Int) : Dyadic) (least ((1 : Int) : Dyadic) y) = y :=
  clamp_eq h1 h2

private theorem clamp_unorm {y : Dyadic} (h1 : 0 ≤ y) (h2 : y ≤ 1) :
    greatest ((0 : Int) : Dyadic) (least ((1 : Int) : Dyadic) y) = y :=
  clamp_eq h1 h2

private theorem clamp_ufloat {v : Dyadic} (h1 : 0 ≤ v.toRat) :
    greatest v ((0 : Int) : Dyadic) = v := by
  unfold greatest
  have hn : ¬(v < ((0 : Int) : Dyadic)) := fun h => by
    have := Dyadic.toRat_lt_toRat_iff.mpr h; rw [Dyadic.toRat_intCast, Rat.intCast_zero] at this; grind
  simp [hn]

private theorem greatest_code_eq {code : Int} {n : Nat} (hlo : -(n : Int) ≤ code) :
    greatest (code : Dyadic) (-(n : Dyadic)) = (code : Dyadic) := by
  unfold greatest
  have hn : ¬((code : Dyadic) < -(n : Dyadic)) := fun h => by
    have h1 := Dyadic.toRat_lt_toRat_iff.mpr h
    rw [Dyadic.toRat_intCast, Dyadic.toRat_neg, Dyadic.toRat_natCast] at h1
    have h2 := Rat.intCast_le_intCast.mpr hlo
    rw [Rat.intCast_neg, Rat.intCast_natCast] at h2
    grind
  simp [hn]

private theorem unsigned_ofBits_nonneg {f : Format} {k : Nat} {v : Dyadic}
    (h : f.ofBits k = some v) (hk : k < 2 ^ (f.fractionBits + f.exponentBits)) :
    0 ≤ v.toRat := by
  unfold Format.ofBits at h; dsimp only at h; split at h
  · cases h
  · simp only [Option.some.injEq] at h; subst h
    have hd : k / 2 ^ (f.fractionBits + f.exponentBits) = 0 := Nat.div_eq_of_lt hk
    simp only [hd, Nat.zero_mod]
    have h01 : ¬((0 : Nat) = 1) := by decide
    rw [ite_eq_right h01]
    split
    · rw [toRat_scaled]; exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.natCast_nonneg _)) (zpow_two_nonneg _)
    · rw [toRat_scaled]
      exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.add_nonneg (Int.pow_nonneg (by decide)) (Int.natCast_nonneg _))) (zpow_two_nonneg _)

private theorem hull_self (i : Interval) : i.hull i = i := by
  unfold Interval.hull least greatest
  have h : ¬(i.high < i.high) := fun h => Rat.lt_irrefl (Dyadic.toRat_lt_toRat_iff.mpr h)
  have h' : ¬(i.low < i.low) := fun h => Rat.lt_irrefl (Dyadic.toRat_lt_toRat_iff.mpr h)
  rw [ite_eq_right h', ite_eq_right h]

private theorem ite_value_eq {p : Prop} [Decidable p] {v l1 h1 l2 h2 : Int} :
    (if p then (⟨v, l1, h1⟩ : Code) else ⟨v, l2, h2⟩).value = v := by
  by_cases h : p <;> simp [h]

private theorem store_quantized_value (c : ChannelLayout) (e m : Nat) (v : Dyadic) (r : Option Interval)
    (hs : c.stored = .float e m) (hw : c.written = .quantized) :
    (c.store (.float (.finite v) r none)).value =
      c.codeOf ((⟨e, m⟩ : Format).bitsOf (greatest (-(⟨e, m⟩ : Format).greatest) (least (⟨e, m⟩ : Format).greatest ((⟨e, m⟩ : Format).nearest v)))) := by
  cases c with
  | mk fmt bits stored ty loaded written =>
    dsimp only at hs hw
    subst hs hw
    cases r with
    | none => rfl
    | some i =>
      dsimp only [ChannelLayout.store, Stored.format?, ChannelLayout.any]
      rw [ite_eq_left (rfl : Written.quantized = Written.quantized)]
      exact ite_value_eq

private theorem norm_load_eq (c : ChannelLayout) (n : Nat) (code : Int) (y : Dyadic)
    (htype : c.type.isInteger = false) (hfmt : c.stored.format? = none) (hloaded : c.loaded = .over n)
    (hge : greatest (code : Dyadic) (-(n : Dyadic)) = (code : Dyadic))
    (hr : roundNearest binary32 (quotient 64 (code : Dyadic) (n : Dyadic)).middle = .finite y) :
    c.load (.point code) = .float (.finite y) (roundedRange binary32 (quotient 64 (code : Dyadic) (n : Dyadic))) none := by
  simp only [ChannelLayout.load, htype, Bool.false_eq_true, ↓reduceIte, ChannelLayout.number?, hfmt, Code.point, hloaded, Option.map_some, hge, hr]
  change Approx.float (.finite y) ((some (quotient 64 (code : Dyadic) (n : Dyadic))).bind (fun a => (some (quotient 64 (code : Dyadic) (n : Dyadic))).bind (fun b => some (a.hull b))) |>.bind (roundedRange binary32)) none = _
  simp only [Option.bind_some, hull_self]

end TexelProof

/-! ## Main theorem -/

/-- spec 067 FR8, FR16: storing a loaded channel code recovers the code for every uncompressed WGSL channel format. -/
theorem formats_round_trip {c : ChannelLayout} (h : c ∈ Gen.channelFormats) {code : Int} (low : c.any.low ≤ code) (high : code ≤ c.any.high)
    (isNumber : (c.number? code).isSome) (notLeast : ∀ low high n, c.stored = .integer low high → c.loaded = .over n → low < 0 → code ≠ low) :
    (c.store (c.load (.point code))).value = code := by
  simp only [Gen.channelFormats, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- 8unorm
  · simp only [ChannelLayout.any] at low high
    obtain ⟨y, hr, _, hy2, hy0, hre⟩ := TexelProof.norm_round_trip (n := 255) (code := code) (by decide) (by decide) (by omega) (by omega)
    have hge := TexelProof.greatest_code_eq (code := code) (n := 255) (by omega)
    have hload := TexelProof.norm_load_eq { format := .«8unorm», bits := 8, stored := .integer 0 255, type := .f32, loaded := .over 255, written := .within 0 1 } 255 code y rfl rfl rfl hge hr
    rw [hload]
    have hcl := TexelProof.clamp_unorm (hy0 low) hy2
    cases roundedRange binary32 (quotient 64 (code : Dyadic) (255 : Dyadic)) <;>
      (change roundEven (Interval.point (greatest ((0 : Int) : Dyadic) (least ((1 : Int) : Dyadic) y) * (255 : Dyadic))).middle = code; rw [TexelProof.interval_middle_point, hcl]; exact hre)
  -- 8snorm
  · simp only [ChannelLayout.any] at low high
    have hne := notLeast (-128) 127 127 rfl rfl (by decide)
    obtain ⟨y, hr, hy1, hy2, _, hre⟩ := TexelProof.norm_round_trip (n := 127) (code := code) (by decide) (by decide) (by omega) (by omega)
    have hge := TexelProof.greatest_code_eq (code := code) (n := 127) (by omega)
    have hload := TexelProof.norm_load_eq { format := .«8snorm», bits := 8, stored := .integer (-128) 127, type := .f32, loaded := .over 127, written := .within (-1) 1 } 127 code y rfl rfl rfl hge hr
    rw [hload]
    have hcl := TexelProof.clamp_snorm hy1 hy2
    cases roundedRange binary32 (quotient 64 (code : Dyadic) (127 : Dyadic)) <;>
      (change roundEven (Interval.point (greatest ((-1 : Int) : Dyadic) (least ((1 : Int) : Dyadic) y) * (127 : Dyadic))).middle = code; rw [TexelProof.interval_middle_point, hcl]; exact hre)
  -- 8uint
  · simp only [ChannelLayout.any] at low high
    change min 255 code = code; omega
  -- 8sint
  · simp only [ChannelLayout.any] at low high
    change max (-128) (min 127 code) = code; omega
  -- 16unorm
  · simp only [ChannelLayout.any] at low high
    obtain ⟨y, hr, _, hy2, hy0, hre⟩ := TexelProof.norm_round_trip (n := 65535) (code := code) (by decide) (by decide) (by omega) (by omega)
    have hge := TexelProof.greatest_code_eq (code := code) (n := 65535) (by omega)
    have hload := TexelProof.norm_load_eq { format := .«16unorm», bits := 16, stored := .integer 0 65535, type := .f32, loaded := .over 65535, written := .within 0 1 } 65535 code y rfl rfl rfl hge hr
    rw [hload]
    have hcl := TexelProof.clamp_unorm (hy0 low) hy2
    cases roundedRange binary32 (quotient 64 (code : Dyadic) (65535 : Dyadic)) <;>
      (change roundEven (Interval.point (greatest ((0 : Int) : Dyadic) (least ((1 : Int) : Dyadic) y) * (65535 : Dyadic))).middle = code; rw [TexelProof.interval_middle_point, hcl]; exact hre)
  -- 16snorm
  · simp only [ChannelLayout.any] at low high
    have hne := notLeast (-32768) 32767 32767 rfl rfl (by decide)
    obtain ⟨y, hr, hy1, hy2, _, hre⟩ := TexelProof.norm_round_trip (n := 32767) (code := code) (by decide) (by decide) (by omega) (by omega)
    have hge := TexelProof.greatest_code_eq (code := code) (n := 32767) (by omega)
    have hload := TexelProof.norm_load_eq { format := .«16snorm», bits := 16, stored := .integer (-32768) 32767, type := .f32, loaded := .over 32767, written := .within (-1) 1 } 32767 code y rfl rfl rfl hge hr
    rw [hload]
    have hcl := TexelProof.clamp_snorm hy1 hy2
    cases roundedRange binary32 (quotient 64 (code : Dyadic) (32767 : Dyadic)) <;>
      (change roundEven (Interval.point (greatest ((-1 : Int) : Dyadic) (least ((1 : Int) : Dyadic) y) * (32767 : Dyadic))).middle = code; rw [TexelProof.interval_middle_point, hcl]; exact hre)
  -- 16uint
  · simp only [ChannelLayout.any] at low high
    change min 65535 code = code; omega
  -- 16sint
  · simp only [ChannelLayout.any] at low high
    change max (-32768) (min 32767 code) = code; omega
  -- 16float
  · simp only [ChannelLayout.any] at low high
    let f16 : Format := ⟨5, 10⟩
    obtain ⟨v, r, _, hload, hnear, hclamp, hcode⟩ := TexelProof.float_load_finite (f := f16) rfl rfl rfl (by decide) (Or.inl ⟨rfl, by decide⟩) isNumber
      (by unfold ChannelLayout.bitsOf; dsimp only [f16]; split <;> omega)
      (by unfold ChannelLayout.bitsOf; dsimp only [f16]; split <;> omega)
      (by unfold ChannelLayout.bitsOf ChannelLayout.codeOf; dsimp only [f16]; split <;> omega)
    rw [hload, TexelProof.store_quantized_value _ 5 10 v r rfl rfl, hnear, hclamp]
    exact hcode
  -- 32uint
  · rfl
  -- 32sint
  · rfl
  -- 32float
  · simp only [ChannelLayout.any] at low high
    obtain ⟨v, r, _, hload, hnear, hclamp, hcode⟩ := TexelProof.float_load_finite (f := binary32) rfl rfl rfl (by decide) (Or.inr rfl) isNumber
      (by unfold ChannelLayout.bitsOf; dsimp only [binary32]; split <;> omega)
      (by unfold ChannelLayout.bitsOf; dsimp only [binary32]; split <;> omega)
      (by unfold ChannelLayout.bitsOf ChannelLayout.codeOf; dsimp only [binary32]; split <;> omega)
    rw [hload]
    cases r with
    | none =>
      change ChannelLayout.codeOf { format := .«32float», bits := 32, stored := .float 8 23, type := .f32, loaded := .itself, written := .itself } (binary32.bitsOf (greatest (-binary32.greatest) (least binary32.greatest (binary32.nearest v)))) = code
      rw [hnear, hclamp]; exact hcode
    | some i =>
      change ChannelLayout.codeOf { format := .«32float», bits := 32, stored := .float 8 23, type := .f32, loaded := .itself, written := .itself } (binary32.bitsOf (greatest (-binary32.greatest) (least binary32.greatest (binary32.nearest v)))) = code
      rw [hnear, hclamp]; exact hcode
  -- 2unorm
  · simp only [ChannelLayout.any] at low high
    obtain ⟨y, hr, _, hy2, hy0, hre⟩ := TexelProof.norm_round_trip (n := 3) (code := code) (by decide) (by decide) (by omega) (by omega)
    have hge := TexelProof.greatest_code_eq (code := code) (n := 3) (by omega)
    have hload := TexelProof.norm_load_eq { format := .«2unorm», bits := 2, stored := .integer 0 3, type := .f32, loaded := .over 3, written := .within 0 1 } 3 code y rfl rfl rfl hge hr
    rw [hload]
    have hcl := TexelProof.clamp_unorm (hy0 low) hy2
    cases roundedRange binary32 (quotient 64 (code : Dyadic) (3 : Dyadic)) <;>
      (change roundEven (Interval.point (greatest ((0 : Int) : Dyadic) (least ((1 : Int) : Dyadic) y) * (3 : Dyadic))).middle = code; rw [TexelProof.interval_middle_point, hcl]; exact hre)
  -- 2uint
  · simp only [ChannelLayout.any] at low high
    change min 3 code = code; omega
  -- 10unorm
  · simp only [ChannelLayout.any] at low high
    obtain ⟨y, hr, _, hy2, hy0, hre⟩ := TexelProof.norm_round_trip (n := 1023) (code := code) (by decide) (by decide) (by omega) (by omega)
    have hge := TexelProof.greatest_code_eq (code := code) (n := 1023) (by omega)
    have hload := TexelProof.norm_load_eq { format := .«10unorm», bits := 10, stored := .integer 0 1023, type := .f32, loaded := .over 1023, written := .within 0 1 } 1023 code y rfl rfl rfl hge hr
    rw [hload]
    have hcl := TexelProof.clamp_unorm (hy0 low) hy2
    cases roundedRange binary32 (quotient 64 (code : Dyadic) (1023 : Dyadic)) <;>
      (change roundEven (Interval.point (greatest ((0 : Int) : Dyadic) (least ((1 : Int) : Dyadic) y) * (1023 : Dyadic))).middle = code; rw [TexelProof.interval_middle_point, hcl]; exact hre)
  -- 10uint
  · simp only [ChannelLayout.any] at low high
    change min 1023 code = code; omega
  -- 10float
  · simp only [ChannelLayout.any] at low high
    let f10 : Format := ⟨5, 5⟩
    have hmod : code % (2 ^ 10 : Int) = code := by omega
    obtain ⟨v, r, hv, hload, hnear, hclamp, hcode⟩ := TexelProof.float_load_finite (f := f10) rfl rfl rfl (by decide) (Or.inl ⟨rfl, by decide⟩) isNumber
      (by unfold ChannelLayout.bitsOf; dsimp only [f10]; rw [hmod]; omega)
      (by unfold ChannelLayout.bitsOf; dsimp only [f10]; rw [hmod]; omega)
      (by unfold ChannelLayout.bitsOf ChannelLayout.codeOf; dsimp only [f10]; rw [hmod]; omega)
    have hnn := TexelProof.unsigned_ofBits_nonneg hv (by unfold ChannelLayout.bitsOf; dsimp only [f10]; rw [hmod]; omega)
    have hcl := TexelProof.clamp_ufloat hnn
    rw [hload]
    cases r <;> (change ChannelLayout.codeOf { format := .«10float», bits := 10, stored := .unsignedFloat 5 5, type := .f32, loaded := .itself, written := .atLeast 0 } (f10.bitsOf (greatest (-f10.greatest) (least f10.greatest (f10.nearest (greatest v ((0 : Int) : Dyadic)))))) = code; rw [hcl, hnear, hclamp]; exact hcode)
  -- 11float
  · simp only [ChannelLayout.any] at low high
    let f11 : Format := ⟨5, 6⟩
    have hmod : code % (2 ^ 11 : Int) = code := by omega
    obtain ⟨v, r, hv, hload, hnear, hclamp, hcode⟩ := TexelProof.float_load_finite (f := f11) rfl rfl rfl (by decide) (Or.inl ⟨rfl, by decide⟩) isNumber
      (by unfold ChannelLayout.bitsOf; dsimp only [f11]; rw [hmod]; omega)
      (by unfold ChannelLayout.bitsOf; dsimp only [f11]; rw [hmod]; omega)
      (by unfold ChannelLayout.bitsOf ChannelLayout.codeOf; dsimp only [f11]; rw [hmod]; omega)
    have hnn := TexelProof.unsigned_ofBits_nonneg hv (by unfold ChannelLayout.bitsOf; dsimp only [f11]; rw [hmod]; omega)
    have hcl := TexelProof.clamp_ufloat hnn
    rw [hload]
    cases r <;> (change ChannelLayout.codeOf { format := .«11float», bits := 11, stored := .unsignedFloat 5 6, type := .f32, loaded := .itself, written := .atLeast 0 } (f11.bitsOf (greatest (-f11.greatest) (least f11.greatest (f11.nearest (greatest v ((0 : Int) : Dyadic)))))) = code; rw [hcl, hnear, hclamp]; exact hcode)

end Shaders.Wgsl
