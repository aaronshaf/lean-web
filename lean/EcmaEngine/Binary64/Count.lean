import EcmaEngine.Binary64.Bits
import EcmaEngine.Binary64.Laws

/-!
# How many Numbers there are

ECMA-262 counts the values of the Number type (§6.1.6.1). Here each of them gets a number of its own, and there are as many numbers as the
text says there are values.
-/

namespace EcmaEngine.Binary64

open Ecma

set_option exponentiation.threshold 2100

/-- Whether a Number is one of the "finite" ones (§6.1.6.1). -/
def isFinite : Binary64 → Bool
  | .finite .. => true
  | _ => false

/-- The place of a magnitude among all magnitudes, the smallest first: `m * 2 ^ e` units. -/
def place (m e : Nat) : Nat := e * 2 ^ 52 + m

/-- The place of a Number among all: the finite ones that are not negative, those that are, the infinities and *NaN*. -/
def order : Binary64 → Nat
  | .finite false m e _ => place m e
  | .finite true m e _ => 2047 * 2 ^ 52 + place m e
  | .inf false => 2 ^ 64 - 2 ^ 53
  | .inf true => 2 ^ 64 - 2 ^ 53 + 1
  | .nan => 2 ^ 64 - 2 ^ 53 + 2

theorem place_lt {m e : Nat} (h : canonical m e = true) : place m e < 2047 * 2 ^ 52 := by
  rw [canonical_iff] at h; unfold place; omega

theorem place_inj {m e m' e' : Nat} (h : canonical m e = true) (h' : canonical m' e' = true) (hp : place m e = place m' e') :
    m = m' ∧ e = e' := by
  rw [canonical_iff] at h h'; unfold place at hp; omega

theorem place_surj {n : Nat} (h : n < 2047 * 2 ^ 52) : ∃ m e, canonical m e = true ∧ place m e = n := by
  by_cases hs : n < 2 ^ 53
  · exact ⟨n, 0, by rw [canonical_iff]; omega, by unfold place; omega⟩
  · exact ⟨n % 2 ^ 52 + 2 ^ 52, n / 2 ^ 52 - 1, by rw [canonical_iff]; omega, by unfold place; omega⟩

/-- spec 012 FR1 (§6.1.6.1): "The other 18,437,736,874,454,810,624 (that is, 2^64 - 2^53) values are called the finite numbers. Half of these
are positive numbers and half are negative numbers": each has a number below that of its own, each number belongs to one, and the first
half of them belongs to those without a sign. -/
theorem finite_numbers : (∀ x : Binary64, x.isFinite = true → x.order < 18437736874454810624) ∧
    (∀ x y : Binary64, x.order = y.order → x = y) ∧
    (∀ n < 18437736874454810624, ∃ x : Binary64, x.isFinite = true ∧ x.order = n) ∧
    (∀ x : Binary64, x.isFinite = true → (x.order < 18437736874454810624 / 2 ↔ x.view.isNeg = false)) ∧
    18437736874454810624 = 2 ^ 64 - 2 ^ 53 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro x h
    cases x with
    | finite neg m e hc => have := place_lt hc; cases neg <;> simp only [order] <;> omega
    | _ => cases h
  · intro x y h
    cases x with
    | nan => cases y with
      | nan => rfl
      | inf s => cases s <;> simp [order] at h
      | finite s m e hc => have := place_lt hc; cases s <;> simp only [order] at h <;> omega
    | inf s => cases y with
      | nan => cases s <;> simp [order] at h
      | inf t => cases s <;> cases t <;> first | rfl | simp [order] at h
      | finite t m e hc => have := place_lt hc; cases s <;> cases t <;> simp only [order] at h <;> omega
    | finite s m e hc =>
      have hp := place_lt hc
      cases y with
      | nan => cases s <;> simp only [order] at h <;> omega
      | inf t => cases s <;> cases t <;> simp only [order] at h <;> omega
      | finite t m' e' hc' =>
        have hp' := place_lt hc'
        cases s <;> cases t <;> simp only [order] at h <;> first
          | omega
          | (obtain ⟨rfl, rfl⟩ := place_inj hc hc' (by omega); rfl)
  · intro n h
    by_cases hn : n < 2047 * 2 ^ 52
    · obtain ⟨m, e, hc, hp⟩ := place_surj hn
      exact ⟨.finite false m e hc, rfl, hp⟩
    · obtain ⟨m, e, hc, hp⟩ := place_surj (n := n - 2047 * 2 ^ 52) (by omega)
      exact ⟨.finite true m e hc, rfl, by simp only [order, hp]; omega⟩
  · intro x h
    cases x with
    | finite neg m e hc =>
      have := place_lt hc
      show _ ↔ (view _).isNeg = false
      rw [isNeg_finite]
      cases neg <;> simp only [order] <;> simp <;> omega
    | _ => cases h

/-- spec 012 FR1 (§6.1.6.1): "The Number type has exactly 18,437,736,874,454,810,627 (that is, 2^64 - 2^53 + 3) values, representing the
double-precision floating point IEEE 754-2019 binary64 values …, except that the 9,007,199,254,740,990 (that is, 2^53 - 2) distinct NaN
values of the IEEE Standard are represented in ECMAScript as a single special *NaN* value." -/
theorem number_type : (∀ x : Binary64, x.order < 18437736874454810627) ∧ (∀ x y : Binary64, x.order = y.order → x = y) ∧
    (∀ n < 18437736874454810627, ∃ x : Binary64, x.order = n) ∧ 18437736874454810627 = 2 ^ 64 - 2 ^ 53 + 3 := by
  obtain ⟨hf, hi, hs, _⟩ := finite_numbers
  refine ⟨?_, hi, ?_, by decide⟩
  · intro x
    cases x with
    | nan => decide
    | inf s => cases s <;> decide
    | finite s m e hc => have := hf (.finite s m e hc) rfl; omega
  · intro n h
    by_cases hn : n < 18437736874454810624
    · obtain ⟨x, _, hx⟩ := hs n hn; exact ⟨x, hx⟩
    · rcases (by omega : n = 2 ^ 64 - 2 ^ 53 ∨ n = 2 ^ 64 - 2 ^ 53 + 1 ∨ n = 2 ^ 64 - 2 ^ 53 + 2) with rfl | rfl | rfl
      · exact ⟨.inf false, rfl⟩
      · exact ⟨.inf true, rfl⟩
      · exact ⟨.nan, rfl⟩

/-- Whether a Number is one of the finite ones that are not zero and "normalized", with 2^52 ≤ _m_ (§6.1.6.1). -/
def isNormalized : Binary64 → Bool
  | .finite _ m _ _ => Nat.ble (2 ^ 52) m
  | _ => false

/-- Whether a Number is one of the finite ones that are not zero and "denormalized", with _m_ < 2^52 (§6.1.6.1). -/
def isDenormalized : Binary64 → Bool
  | .finite _ m _ _ => Nat.blt 0 m && Nat.blt m (2 ^ 52)
  | _ => false

/-- spec 012 FR1 (§6.1.6.1): the finite non-zero values "are of two kinds", those that are "normalized, having the form _s_ × _m_ × 2^_e_
where _s_ is 1 or -1, _m_ is an integer in the interval from 2^52 (inclusive) to 2^53 (exclusive), and _e_ is an integer in the inclusive
interval from -1074 to 971", and those that are "denormalized, having the form _s_ × _m_ × 2^_e_ where _s_ is 1 or -1, _m_ is an integer in
the interval from 0 (exclusive) to 2^52 (exclusive), and _e_ is -1074". Every value of one of the forms is there. -/
theorem forms (x : Binary64) :
    (x.isNormalized = true ↔ ∃ neg m e, x.view = .real (scaled neg m e) ∧ 2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971) ∧
    (x.isDenormalized = true ↔ ∃ neg m, x.view = .real (scaled neg m (-1074)) ∧ 0 < m ∧ m < 2 ^ 52) ∧
    (x.isFinite = true ∧ x.view.isZero = false ↔
      (x.isNormalized = true ∧ x.isDenormalized = false) ∨ (x.isNormalized = false ∧ x.isDenormalized = true)) ∧
    (∀ neg m e, 2 ^ 52 ≤ m → m < 2 ^ 53 → -1074 ≤ e → e ≤ 971 → ∃ y : Binary64, y.view = .real (scaled neg m e)) ∧
    (∀ neg m, 0 < m → m < 2 ^ 52 → ∃ y : Binary64, y.view = .real (scaled neg m (-1074))) := by
  -- The Number with the value of a form.
  have made (neg : Bool) (m : Nat) (e : Int) (h0 : 0 < m) (h1 : m < 2 ^ 53) (h2 : -1074 ≤ e) (h3 : e ≤ 971) (h4 : 2 ^ 52 ≤ m ∨ e = -1074) :
      ∃ hc : canonical m (e + 1074).toNat = true, view (.finite neg m (e + 1074).toNat hc) = .real (scaled neg m e) := by
    refine ⟨by rw [canonical_iff]; omega, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [view_succ, ← scaled_eq, show (((e + 1074).toNat : Nat) : Int) - 1074 = e by omega]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    cases x with
    | finite neg m e hc =>
      have hm : 2 ^ 52 ≤ m := Nat.le_of_ble_eq_true h
      obtain ⟨h1, h2, _⟩ := canonical_iff.1 hc
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact ⟨neg, k + 1, (e : Int) - 1074, by rw [view_succ, scaled_eq], hm, h1, by omega, by omega⟩
    | _ => cases h
  · rintro ⟨neg, m, e, hv, h1, h2, h3, h4⟩
    obtain ⟨hc, hm⟩ := made neg m e (by omega) h2 h3 h4 (.inl h1)
    rw [view_inj (hv.trans hm.symm)]
    exact Nat.ble_eq_true_of_le h1
  · intro h
    cases x with
    | finite neg m e hc =>
      obtain ⟨h0, h1⟩ : 0 < m ∧ m < 2 ^ 52 := by simpa [isDenormalized, Nat.blt_eq] using h
      obtain ⟨_, _, h3⟩ := canonical_iff.1 hc
      obtain rfl : e = 0 := by omega
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact ⟨neg, k + 1, by rw [view_succ, ← scaled_eq]; rfl, h0, h1⟩
    | _ => cases h
  · rintro ⟨neg, m, hv, h0, h1⟩
    obtain ⟨hc, hm⟩ := made neg m (-1074) h0 (by omega) (by omega) (by omega) (.inr rfl)
    rw [view_inj (hv.trans hm.symm)]
    simp [isDenormalized, Nat.blt_eq, h0, h1]
  · cases x with
    | finite neg m e hc =>
      rw [isZero_finite]
      simp only [isFinite, isNormalized, isDenormalized, true_and]
      by_cases hm : 2 ^ 52 ≤ m
      · have h0 : m.beq 0 = false := by cases m with | zero => omega | succ k => rfl
        have h1 : (2 ^ 52).ble m = true := Nat.ble_eq_true_of_le hm
        have h2 : m.blt (2 ^ 52) = false := Bool.eq_false_iff.2 fun h => by rw [Nat.blt_eq] at h; omega
        simp [h0, h1, h2]
      · have h1 : (2 ^ 52).ble m = false := Bool.eq_false_iff.2 fun h => hm (Nat.le_of_ble_eq_true h)
        have h2 : m.blt (2 ^ 52) = true := by rw [Nat.blt_eq]; omega
        cases m with
        | zero => simp [h1]
        | succ k => simp [h1, h2, Nat.blt_eq, show (k + 1).beq 0 = false from rfl]
    | inf s => cases s <;> simp [isFinite, isNormalized, isDenormalized]
    | nan => simp [isFinite, isNormalized, isDenormalized]
  · intro neg m e h1 h2 h3 h4
    obtain ⟨hc, hm⟩ := made neg m e (by omega) h2 h3 h4 (.inl h1)
    exact ⟨_, hm⟩
  · intro neg m h0 h1
    obtain ⟨hc, hm⟩ := made neg m (-1074) h0 (by omega) (by omega) (by omega) (.inr rfl)
    exact ⟨_, hm⟩

/-- spec 012 FR1 (§6.1.6.1): "The 18,437,736,874,454,810,622 (that is, 2^64 - 2^53 - 2) finite non-zero values are of two kinds:
18,428,729,675,200,069,632 (that is, 2^64 - 2^54) of them are normalized", and "remaining 9,007,199,254,740,990 (that is, 2^53 - 2) values are
denormalized". Each has a place of its own among those with its sign: the normalized ones have the 2046 * 2^52 places from 2^52 on, and the
denormalized ones the 2^52 - 1 places from 1 on. -/
theorem kinds : (∀ neg m e h, isNormalized (.finite neg m e h) = true ↔ 2 ^ 52 ≤ place m e) ∧
    (∀ neg m e h, isDenormalized (.finite neg m e h) = true ↔ 1 ≤ place m e ∧ place m e < 2 ^ 52) ∧
    2 * (2047 * 2 ^ 52 - 2 ^ 52) = 18428729675200069632 ∧ 2 * (2 ^ 52 - 1) = 9007199254740990 ∧ 18428729675200069632 = 2 ^ 64 - 2 ^ 54 ∧
    9007199254740990 = 2 ^ 53 - 2 ∧ 18428729675200069632 + 9007199254740990 = 18437736874454810622 ∧
    18437736874454810622 = 2 ^ 64 - 2 ^ 53 - 2 := by
  refine ⟨fun neg m e h => ?_, fun neg m e h => ?_, by decide⟩
  · rw [canonical_iff] at h
    show Nat.ble (2 ^ 52) m = true ↔ _
    unfold place
    constructor
    · intro hm; have := Nat.le_of_ble_eq_true hm; omega
    · intro hm; exact Nat.ble_eq_true_of_le (by omega)
  · rw [canonical_iff] at h
    show (Nat.blt 0 m && Nat.blt m (2 ^ 52)) = true ↔ _
    unfold place
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]
    omega

/-- spec 012 FR1 (§6.1.6.1): "Note that all the positive and negative integers whose magnitude is no greater than 2^53 are representable in the
Number type." -/
theorem integers (n : Int) (h : n.natAbs ≤ 2 ^ 53) : ∃ x : Binary64, x.isFinite = true ∧ x.view.value = n := by
  have ofInt (neg : Bool) (k : Nat) : ofUnits neg (k * 2 ^ 1074) = ((signed neg k : Int) : Rat) := by
    have h1 : ofUnits false (k * 2 ^ 1074) = ((k : Nat) : Rat) := by
      show (((k * 2 ^ 1074 : Nat) : Int) : Rat) * unit = _
      rw [show (((k * 2 ^ 1074 : Nat) : Int) : Rat) = ((k : Nat) : Rat) * ((2 ^ 1074 : Nat) : Rat) from by rw [← Rat.natCast_mul]; rfl,
        Rat.mul_assoc, mul_unit_two_pow, Rat.mul_one]
    cases neg with
    | false => rw [h1]; rfl
    | true => rw [ofUnits_true, h1]; show _ = ((-(k : Int) : Int) : Rat); rw [Rat.intCast_neg]; rfl
  obtain ⟨neg, k, rfl, hk⟩ : ∃ neg k, signed neg k = n ∧ k ≤ 2 ^ 53 := by
    by_cases hn : 0 ≤ n
    · exact ⟨false, n.natAbs, by show ((n.natAbs : Nat) : Int) = n; omega, h⟩
    · exact ⟨true, n.natAbs, by show -((n.natAbs : Nat) : Int) = n; omega, h⟩
  have made (m e : Nat) (hc : canonical m e = true) (hm : m * 2 ^ e = k * 2 ^ 1074) :
      ∃ x : Binary64, x.isFinite = true ∧ x.view.value = ((signed neg k : Int) : Rat) :=
    ⟨.finite neg m e hc, rfl, by rw [value_finite, hm, ofInt]⟩
  by_cases h0 : k = 0
  · exact made 0 0 rfl (by rw [h0])
  by_cases h53 : k = 2 ^ 53
  · exact made (2 ^ 52) 1075 (by decide) (by rw [h53, ← Nat.pow_add])
  · -- As many bits as a significand has, and the rest for the exponent.
    have hl := Nat.log2_self_le h0
    have hl' := Nat.lt_log2_self (n := k)
    have hs : k.log2 < 53 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (Nat.lt_of_le_of_lt hl (by omega))
    refine made (k * 2 ^ (52 - k.log2)) (1022 + k.log2) (canonical_iff.2 ⟨?_, by omega, .inl ?_⟩) ?_
    · calc k * 2 ^ (52 - k.log2) < 2 ^ (k.log2 + 1) * 2 ^ (52 - k.log2) := Nat.mul_lt_mul_of_pos_right hl' (Nat.two_pow_pos _)
        _ = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
    · calc 2 ^ 52 = 2 ^ k.log2 * 2 ^ (52 - k.log2) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_right _ hl
    · rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega

/-- spec 012 FR1 (§6.1.6.1): "The integer 0 has two representations in the Number type: *+0*𝔽 and *-0*𝔽." -/
theorem zeros (x : Binary64) : x.isFinite = true ∧ x.view.value = 0 ↔ x = zero false ∨ x = zero true := by
  constructor
  · intro ⟨h, hv⟩
    cases x with
    | finite s m e hc =>
      rw [value_finite, ← ofUnits_zero s] at hv
      have hm : m * 2 ^ e = 0 := ofUnits_inj hv
      obtain rfl : m = 0 := (Nat.mul_eq_zero.1 hm).resolve_right (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos e))
      obtain rfl : e = 0 := by rw [canonical_iff] at hc; omega
      cases s
      · exact .inl rfl
      · exact .inr rfl
    | _ => cases h
  · rintro (rfl | rfl) <;> exact ⟨rfl, rfl⟩

end EcmaEngine.Binary64
