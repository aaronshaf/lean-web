import EcmaEngine.Binary64.Basic

/-!
# Rounding gives "the Number value for x"

`round_correct` states §6.1.6.1's definition of "the Number value for _x_" of `Binary64.ofRat`: the
closest finite value, ties to an even significand, 2^1024 replaced by *+∞*𝔽 (spec 012 FR2). The work on
whole numbers is `round_closest`; this module relates units and rational numbers.
-/

namespace EcmaEngine.Binary64

open Ecma

set_option exponentiation.threshold 2100

/-- The mathematical value of a signed number of units. -/
def ofUnits (neg : Bool) (A : Nat) : Rat := ((signed neg A : Int) : Rat) * unit

theorem valueOf_eq (neg : Bool) (m e : Nat) : valueOf neg m e = ofUnits neg (m * 2 ^ e) := rfl

theorem two_zpow (e : Nat) : (2 : Rat) ^ ((e : Int) - 1074) = ((2 ^ e : Nat) : Rat) * unit := by
  have h2 : (2 : Rat) ≠ 0 := by decide
  rw [Int.sub_eq_add_neg, Rat.zpow_add h2, Rat.zpow_natCast, Rat.zpow_neg]
  unfold unit
  rw [Rat.natCast_pow, Rat.natCast_pow]
  rfl

theorem scaled_eq (neg : Bool) (m e : Nat) :
    scaled neg m ((e : Int) - 1074) = valueOf neg m e := by
  unfold scaled valueOf
  rw [two_zpow]
  cases neg with
  | true =>
    simp only [ite_true, signed]
    rw [Rat.intCast_neg, show ((Int.ofNat (m * 2 ^ e) : Int) : Rat) = ((m * 2 ^ e : Nat) : Rat) from rfl,
      Rat.natCast_mul]
    grind
  | false =>
    simp only [Bool.false_eq_true, ite_false, signed]
    rw [show ((Int.ofNat (m * 2 ^ e) : Int) : Rat) = ((m * 2 ^ e : Nat) : Rat) from rfl,
      Rat.natCast_mul]
    grind

/-- The two forms of §6.1.6.1 are the canonical ones. -/
theorem hasSignificand_iff {q : Rat} {m : Nat} :
    HasSignificand q m ↔ 0 < m ∧ ∃ neg e, canonical m e = true ∧ q = valueOf neg m e := by
  constructor
  · rintro ⟨neg, e, rfl, h⟩
    refine ⟨by omega, neg, (e + 1074).toNat, ?_, ?_⟩
    · rw [canonical_iff]; omega
    · rw [← scaled_eq]; congr 1; omega
  · rintro ⟨hm, neg, e, hc, rfl⟩
    obtain ⟨h1, h2, h3⟩ := canonical_iff.1 hc
    exact ⟨neg, (e : Int) - 1074, (scaled_eq neg m e).symm, by omega⟩

theorem ofUnits_zero (neg : Bool) : ofUnits neg 0 = 0 := by
  cases neg <;> simp [ofUnits, signed]

theorem two_pow_1024 : (2 : Rat) ^ 1024 = ofUnits false (2 ^ 2098) := by
  have h : ((2 ^ 2098 : Nat) : Rat) = ((2 ^ 1024 : Nat) : Rat) * ((2 ^ 1074 : Nat) : Rat) := by
    rw [← Rat.natCast_mul, ← Nat.pow_add]
  show _ = ((2 ^ 2098 : Nat) : Rat) * unit
  rw [h, Rat.mul_assoc, mul_unit_two_pow, Rat.mul_one, Rat.natCast_pow]
  rfl

theorem ofUnits_true (A : Nat) : ofUnits true A = -ofUnits false A := by
  simp only [ofUnits, signed]
  rw [Rat.intCast_neg, Rat.neg_mul]

/-- The candidates of §6.1.6.1 are the magnitudes, with a sign. -/
theorem candidate_iff {q : Rat} : Candidate q ↔ ∃ neg A, Magnitude A ∧ q = ofUnits neg A := by
  constructor
  · rintro ((rfl | ⟨m, hm⟩) | rfl | rfl)
    · exact ⟨false, 0, .inl ⟨0, 0, rfl, rfl⟩, (ofUnits_zero _).symm⟩
    · obtain ⟨_, neg, e, hc, rfl⟩ := hasSignificand_iff.1 hm
      exact ⟨neg, m * 2 ^ e, .inl ⟨m, e, hc, rfl⟩, rfl⟩
    · exact ⟨false, _, .inr rfl, two_pow_1024⟩
    · exact ⟨true, _, .inr rfl, by rw [ofUnits_true, ← two_pow_1024]⟩
  · rintro ⟨neg, A, ⟨m, e, hc, rfl⟩ | hA, rfl⟩
    · left
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · left; rw [Nat.zero_mul, ofUnits_zero]
      · exact .inr ⟨m, hasSignificand_iff.2 ⟨hm, neg, e, hc, rfl⟩⟩
    · subst hA
      cases neg with
      | false => exact .inr (.inl two_pow_1024.symm)
      | true => exact .inr (.inr (by rw [ofUnits_true, ← two_pow_1024]))

/-- A magnitude has one canonical form. -/
theorem canonical_unique {m e m' e' : Nat} (h : canonical m e = true) (h' : canonical m' e' = true)
    (heq : m * 2 ^ e = m' * 2 ^ e') : m = m' ∧ e = e' := by
  obtain ⟨h1, h2, h3⟩ := canonical_iff.1 h
  obtain ⟨h1', h2', h3'⟩ := canonical_iff.1 h'
  -- the larger exponent would need a significand below 2^52
  have key : ∀ {m e m' e' : Nat}, m < 2 ^ 53 → (2 ^ 52 ≤ m' ∨ e' = 0) → m * 2 ^ e = m' * 2 ^ e' →
      ¬ e < e' := by
    intro m e m' e' hm hm' heq hlt
    have h52 : 2 ^ 52 ≤ m' := by omega
    have : m * 2 ^ e < m' * 2 ^ e' :=
      calc m * 2 ^ e < 2 ^ 53 * 2 ^ e := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
        _ = 2 ^ 52 * 2 ^ (e + 1) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        _ ≤ m' * 2 ^ e' := Nat.mul_le_mul h52 (Nat.pow_le_pow_right (by decide) hlt)
    omega
  have he : e = e' := by
    have a := key h1 h3' heq
    have b := key h1' h3 heq.symm
    omega
  subst he
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos e) heq, rfl⟩

theorem ofUnits_inj {neg : Bool} {A B : Nat} (h : ofUnits neg A = ofUnits neg B) : A = B := by
  have := (intCast_mul_inj unit_pos).1 h
  cases neg <;> simp [signed] at this <;> omega

theorem signed_natAbs (neg : Bool) (A : Nat) : (signed neg A).natAbs = A := by
  cases neg <;> simp [signed]

/-- A finite magnitude is below 2^1024. -/
theorem finite_lt {m e : Nat} (hc : canonical m e = true) : m * 2 ^ e < 2 ^ 2098 := by
  obtain ⟨hm, he, _⟩ := canonical_iff.1 hc
  calc m * 2 ^ e < 2 ^ 53 * 2 ^ e := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
    _ ≤ 2 ^ 53 * 2 ^ 2045 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
    _ = 2 ^ 2098 := by rw [← Nat.pow_add]

/-- The significand of a finite value is the one of its canonical form. -/
theorem significand_eq {neg : Bool} {m e m' : Nat} (hc : canonical m e = true)
    (h : HasSignificand (valueOf neg m e) m') : m' = m := by
  obtain ⟨_, neg', e', hc', heq⟩ := hasSignificand_iff.1 h
  have h1 := (intCast_mul_inj unit_pos).1 heq
  have h2 : m * 2 ^ e = m' * 2 ^ e' := by
    have := congrArg Int.natAbs h1
    rwa [signed_natAbs, signed_natAbs] at this
  exact (canonical_unique hc hc' h2).1.symm

/-! ## Rounding a fraction of units -/

/-- The rational number `± N / D` units. -/
def fraction (neg : Bool) (N D : Nat) : Rat := ((signed neg N : Int) : Rat) * (unit * (D : Rat)⁻¹)

/-- One unit divided by `D`. -/
theorem unit_div_pos {D : Nat} (hD : 0 < D) : 0 < unit * (D : Rat)⁻¹ :=
  Rat.mul_pos unit_pos (Rat.inv_pos.2 (Rat.natCast_pos.2 hD))

theorem ofUnits_as_fraction (neg : Bool) (A : Nat) {D : Nat} (hD : 0 < D) :
    ofUnits neg A = ((signed neg (A * D) : Int) : Rat) * (unit * (D : Rat)⁻¹) := by
  have hne : (D : Rat) ≠ 0 := by rw [Ne, Rat.natCast_eq_zero_iff]; omega
  have h1 : (D : Rat) * (D : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hne
  have h2 : ((signed neg (A * D) : Int) : Rat) = ((signed neg A : Int) : Rat) * (D : Rat) := by
    cases neg with
    | false => exact Rat.natCast_mul A D
    | true =>
      show ((-(Int.ofNat (A * D)) : Int) : Rat) = ((-(Int.ofNat A) : Int) : Rat) * (D : Rat)
      rw [Rat.intCast_neg, Rat.intCast_neg, Rat.neg_mul]
      congr 1
      exact Rat.natCast_mul A D
  unfold ofUnits
  rw [h2]
  grind

/-- The distance from `± N / D` units to `± A` units, for the same sign and for the other. -/
theorem abs_fraction_sub (neg neg' : Bool) (N A : Nat) {D : Nat} (hD : 0 < D) :
    (fraction neg N D - ofUnits neg' A).abs =
      ((if neg' = neg then dist N (A * D) else N + A * D : Nat) : Rat) * (unit * (D : Rat)⁻¹) := by
  unfold fraction
  rw [ofUnits_as_fraction neg' A hD, abs_sub_mul _ _ (unit_div_pos hD)]
  congr 2
  generalize A * D = B
  cases neg <;> cases neg' <;> simp [signed, dist] <;> omega

/-- §6.1.6.1's choice, for `± N / D` units. -/
theorem chosen_correct (neg : Bool) {N D : Nat} (hD : 0 < D) :
    Chosen (fraction neg N D) (ofUnits neg (chosen N D)) := by
  have hw := unit_div_pos hD
  have hself := abs_fraction_sub neg neg N (chosen N D) hD
  rw [ite_eq_left rfl] at hself
  -- a value of the other sign is at least as far as 0 is
  have zero := (round_closest (N := N) (A := 0) hD (.inl ⟨0, 0, rfl, rfl⟩)).1
  rw [Nat.zero_mul, show dist N 0 = N by unfold dist; omega] at zero
  refine ⟨candidate_iff.2 ⟨neg, _, chosen_magnitude hD, rfl⟩, ?_, ?_⟩
  · intro r hr
    obtain ⟨neg', A, hA, rfl⟩ := candidate_iff.1 hr
    rw [hself, abs_fraction_sub neg neg' N A hD, natCast_mul_le hw]
    split
    · exact (round_closest hD hA).1
    · omega
  · intro r hr hne heq
    obtain ⟨neg', A, hA, rfl⟩ := candidate_iff.1 hr
    rw [hself, abs_fraction_sub neg neg' N A hD, natCast_mul_inj hw] at heq
    -- the other value has the same sign, or is 0
    obtain ⟨hAne, hAeq⟩ : A ≠ chosen N D ∧ dist N (A * D) = dist N (chosen N D * D) := by
      split at heq
      · next h => subst h; exact ⟨fun h => hne (by rw [h]), heq⟩
      · have hA0 : A * D = 0 := by omega
        have hA0 : A = 0 := by
          rcases Nat.mul_eq_zero.1 hA0 with h | h
          · exact h
          · omega
        subst hA0
        rw [ofUnits_zero] at hne
        refine ⟨fun h => hne (by rw [← h, ofUnits_zero]), ?_⟩
        rw [Nat.zero_mul, show dist N 0 = N by unfold dist; omega]
        omega
    rintro ⟨m, hm, hodd⟩
    unfold chosen at hm
    split at hm
    · next h =>
      have h : (roundPair N D).2 ≤ 2045 := by simpa using h
      rw [← valueOf_eq] at hm
      rw [significand_eq (roundPair_canonical hD h) hm] at hodd
      have := (round_closest hD hA).2 hAne hAeq h
      omega
    · -- 2^1024 is not a finite value
      obtain ⟨_, neg'', e, hc, h''⟩ := hasSignificand_iff.1 hm
      have h1 := congrArg Int.natAbs ((intCast_mul_inj unit_pos).1 h'')
      rw [signed_natAbs, signed_natAbs] at h1
      exact Nat.ne_of_lt (finite_lt hc) h1.symm

/-! ## Rounding is correct -/

theorem ofUnits_eq_two_pow {neg : Bool} {A : Nat} (h : A < 2 ^ 2098) :
    ofUnits neg A ≠ 2 ^ 1024 ∧ ofUnits neg A ≠ -2 ^ 1024 := by
  constructor <;> intro he
  · rw [two_pow_1024] at he
    have := congrArg Int.natAbs ((intCast_mul_inj unit_pos).1 he)
    rw [signed_natAbs, signed_natAbs] at this
    omega
  · rw [two_pow_1024, ← ofUnits_true] at he
    have := congrArg Int.natAbs ((intCast_mul_inj unit_pos).1 he)
    rw [signed_natAbs, signed_natAbs] at this
    omega

theorem two_pow_ne_neg : (2 ^ 1024 : Rat) ≠ (-2 ^ 1024 : Rat) := by
  have h : (0 : Rat) < 2 ^ 1024 := Rat.pow_pos (by decide)
  generalize (2 ^ 1024 : Rat) = t at *
  intro he
  grind

/-- `round` gives "the Number value for" the fraction it is given, if a negative one is not 0. -/
theorem round_spec {neg : Bool} {N D : Nat} (hD : 0 < D) (hs : neg = true → 0 < N) :
    NumberValueFor (fraction neg N D) (round neg N D).view := by
  refine ⟨_, chosen_correct neg hD, ?_⟩
  unfold round
  split
  next m e hp =>
  split
  · next hc =>
    obtain ⟨_, he, _⟩ := canonical_iff.1 hc
    have hch : chosen N D = m * 2 ^ e := by
      unfold chosen
      rw [hp, show Nat.ble (m, e).2 2045 = true by rw [Nat.ble_eq]; exact he]
    obtain ⟨n1, n2⟩ := ofUnits_eq_two_pow (neg := neg) (finite_lt hc)
    rw [hch, ite_eq_right n1, ite_eq_right n2]
    cases m with
    | zero =>
      rw [Nat.zero_mul, ofUnits_zero]
      cases neg with
      | true =>
        have hx : fraction true N D < 0 := by
          have h1 : (0 : Rat) < (N : Rat) * (unit * (D : Rat)⁻¹) :=
            Rat.mul_pos (Rat.natCast_pos.2 (hs rfl)) (unit_div_pos hD)
          show ((-(Int.ofNat N) : Int) : Rat) * _ < 0
          rw [Rat.intCast_neg, Rat.neg_mul]
          have h2 : ((Int.ofNat N : Int) : Rat) = (N : Rat) := rfl
          rw [h2]
          grind
        rw [ite_eq_left ⟨rfl, hx⟩]
        rfl
      | false =>
        have hx : ¬ fraction false N D < 0 := by
          rw [Rat.not_lt]
          exact Rat.mul_nonneg (Rat.intCast_nonneg.2 (Int.natCast_nonneg N))
            (Rat.le_of_lt (unit_div_pos hD))
        rw [ite_eq_right fun h => hx h.2]
        rfl
    | succ m =>
      have hne : ofUnits neg ((m + 1) * 2 ^ e) ≠ 0 := by
        rw [← ofUnits_zero neg]
        intro h
        have := ofUnits_inj h
        have := Nat.mul_pos (show 0 < m + 1 by omega) (Nat.two_pow_pos e)
        omega
      rw [ite_eq_right fun h => hne h.1]
      cases neg <;> rfl
  · next hc =>
    have hch : chosen N D = 2 ^ 2098 := by
      unfold chosen
      split
      · next h =>
        have := roundPair_canonical hD (by simpa using h)
        rw [hp] at this
        rw [this] at hc
        cases hc
      · rfl
    rw [hch]
    cases neg with
    | false => rw [← two_pow_1024, ite_eq_left rfl]; rfl
    | true =>
      rw [ofUnits_true, ← two_pow_1024, ite_eq_right two_pow_ne_neg.symm, ite_eq_left rfl]
      rfl

theorem fraction_num_den (q : Rat) :
    fraction (decide (q.num < 0)) (q.num.natAbs * 2 ^ 1074) q.den = q := by
  have h1 : signed (decide (q.num < 0)) (q.num.natAbs * 2 ^ 1074) = q.num * ((2 ^ 1074 : Nat) : Int) := by
    by_cases h : q.num < 0
    · simp only [h, decide_true, signed]
      show -((q.num.natAbs * 2 ^ 1074 : Nat) : Int) = _
      rw [Int.natCast_mul, ← Int.neg_mul]; congr 1; omega
    · simp only [h, decide_false, signed]
      show ((q.num.natAbs * 2 ^ 1074 : Nat) : Int) = _
      rw [Int.natCast_mul]; congr 1; omega
  unfold fraction
  rw [h1, Rat.intCast_mul, Rat.intCast_natCast]
  have h2 := mul_unit_two_pow
  have h3 : q = (q.num : Rat) * (q.den : Rat)⁻¹ := by
    conv => lhs; rw [← Rat.mkRat_self q, Rat.mkRat_eq_div, Rat.div_def]
  conv => rhs; rw [h3]
  generalize ((2 ^ 1074 : Nat) : Rat) = t at *
  grind

/-- spec 012 FR1, FR2: `Binary64.ofRat x` is "the Number value for _x_" (§6.1.6.1). -/
theorem round_correct (x : Rat) : NumberValueFor x (ofRat x).view := by
  have h := round_spec (neg := decide (x.num < 0)) (N := x.num.natAbs * 2 ^ 1074) (D := x.den)
    (Rat.den_pos x) (by
      intro h
      have h : x.num < 0 := by simpa using h
      exact Nat.mul_pos (by omega) (Nat.two_pow_pos _))
  rwa [fraction_num_den] at h

end EcmaEngine.Binary64
