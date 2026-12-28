import EcmaEngine.Binary64.Correct

/-!
# "The Number value for x" is one value

§6.1.6.1 speaks of *the* Number value for a mathematical value. `numberValueFor_unique` proves that its
definition allows only one: of two neighbours that are equally close, one has an odd significand. So the laws
of `Ecma.Laws` determine the result of every operation on Numbers (spec 011 FR3, spec 012 FR2).
`numberValueFor_between` proves that rounding keeps the order: what lies between two values that round to a
Number rounds to it too.
-/

namespace EcmaEngine.Binary64

open Ecma

set_option exponentiation.threshold 2100

theorem abs_cases (x : Rat) : (0 ≤ x ∧ x.abs = x) ∨ (x ≤ 0 ∧ x.abs = -x) := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact .inl ⟨h, Rat.abs_of_nonneg h⟩
  · exact .inr ⟨h, Rat.abs_of_nonpos h⟩

/-! ## Neighbours -/

/-- The magnitude after `m * 2 ^ e` is one unit in the last place more. -/
theorem magnitude_next {m e : Nat} (h : canonical m e = true) : Magnitude ((m + 1) * 2 ^ e) := by
  obtain ⟨h1, h2, h3⟩ := canonical_iff.1 h
  rcases Nat.lt_or_ge (m + 1) (2 ^ 53) with hm | hm
  · exact .inl ⟨m + 1, e, canonical_iff.2 ⟨hm, h2, by omega⟩, rfl⟩
  · have hm : m + 1 = 2 ^ 53 := by omega
    rcases Nat.lt_or_ge e 2045 with he | he
    · refine .inl ⟨2 ^ 52, e + 1, canonical_iff.2 ⟨by decide, he, .inl (Nat.le_refl _)⟩, ?_⟩
      rw [hm, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    · have he : e = 2045 := by omega
      right
      rw [hm, he, ← Nat.pow_add]

theorem exponent_canonical {m e : Nat} (h : canonical m e = true) : exponent (m * 2 ^ e) 1 = e := by
  obtain ⟨h1, _, h3⟩ := canonical_iff.1 h
  unfold exponent
  rw [show Nat.div (m * 2 ^ e) 1 = m * 2 ^ e from Nat.div_one _]
  rcases h3 with h52 | rfl
  · split
    · next hlt =>
      have hlt := lt_of_blt hlt
      rcases Nat.eq_zero_or_pos e with rfl | he
      · rfl
      · exfalso
        have : 2 ^ 52 * 2 ^ 1 ≤ m * 2 ^ e :=
          Nat.mul_le_mul h52 (Nat.pow_le_pow_right (by decide) he)
        omega
    · have hne : m * 2 ^ e ≠ 0 := by
        have := Nat.mul_pos (show 0 < m by omega) (Nat.two_pow_pos e)
        omega
      have : Nat.log2 (m * 2 ^ e) = 52 + e := by
        rw [Nat.log2_eq_iff hne]
        constructor
        · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h52
        · rw [show 52 + e + 1 = 53 + e by omega, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos e)
      rw [Ecma.log2_eq]
      omega
  · rw [Nat.pow_zero, Nat.mul_one, show Nat.blt m 9007199254740992 = true by rw [Nat.blt_eq]; exact h1]

/-- No magnitude lies between `m * 2 ^ e` and the next one. -/
theorem magnitude_gap {m e B : Nat} (h : canonical m e = true) (hB : Magnitude B) (hlt : m * 2 ^ e < B) :
    (m + 1) * 2 ^ e ≤ B := by
  have := no_magnitude_between (N := m * 2 ^ e) (D := 1) hB
  rw [exponent_canonical h, Nat.div_one, Nat.mul_div_cancel _ (Nat.two_pow_pos e)] at this
  omega

/-- A magnitude has an odd significand. -/
def OddMagnitude (A : Nat) : Prop := ∃ m e, canonical m e = true ∧ A = m * 2 ^ e ∧ m % 2 = 1

/-- Of two magnitudes without another between them, one has an odd significand. -/
theorem neighbours_odd {A B : Nat} (hA : Magnitude A) (hB : Magnitude B) (hlt : A < B)
    (hno : ∀ C, Magnitude C → ¬ (A < C ∧ C < B)) : OddMagnitude A ∨ OddMagnitude B := by
  rcases hA with ⟨m, e, hc, rfl⟩ | rfl
  · have h1 := magnitude_gap hc hB hlt
    have h2 : (m + 1) * 2 ^ e = B := by
      have := hno _ (magnitude_next hc)
      have hpos := Nat.two_pow_pos e
      have h3 : (m + 1) * 2 ^ e = m * 2 ^ e + 2 ^ e := Nat.succ_mul ..
      omega
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · right
      obtain ⟨h4, h5, h6⟩ := canonical_iff.1 hc
      have hm' : m + 1 < 2 ^ 53 := by omega
      exact ⟨m + 1, e, canonical_iff.2 ⟨hm', h5, by omega⟩, h2.symm, by omega⟩
    · exact .inl ⟨m, e, hc, rfl, hm⟩
  · exfalso
    rcases hB with ⟨m, e, hc, rfl⟩ | rfl
    · have := finite_lt hc; omega
    · omega

theorem oddSignificand_of {neg : Bool} {A : Nat} (h : OddMagnitude A) :
    OddSignificand (ofUnits neg A) := by
  obtain ⟨m, e, hc, rfl, hm⟩ := h
  exact ⟨m, hasSignificand_iff.2 ⟨by omega, neg, e, hc, rfl⟩, hm⟩

/-! ## One value -/

/-- Two different candidates that are equally close to `x` have another candidate between them, or one of
them has an odd significand. -/
theorem between_or_odd {q r : Rat} (hq : Candidate q) (hr : Candidate r) (hlt : q < r) :
    (∃ c, Candidate c ∧ q < c ∧ c < r) ∨ OddSignificand q ∨ OddSignificand r := by
  obtain ⟨s, A, hA, rfl⟩ := candidate_iff.1 hq
  obtain ⟨t, B, hB, rfl⟩ := candidate_iff.1 hr
  -- the candidate for a magnitude, on the side of a sign
  have cand : ∀ (b : Bool) {C}, Magnitude C → Candidate (ofUnits b C) := fun b C hC =>
    candidate_iff.2 ⟨b, C, hC, rfl⟩
  have lt_iff : ∀ {b c : Bool} {C D : Nat}, ofUnits b C < ofUnits c D ↔ signed b C < signed c D := by
    intro b c C D
    unfold ofUnits
    rw [Rat.mul_lt_mul_right unit_pos, Rat.intCast_lt_intCast]
  have hlt' := lt_iff.1 hlt
  have zero : Candidate (ofUnits false 0) := cand false (.inl ⟨0, 0, rfl, rfl⟩)
  -- both on one side of 0
  have same : ∀ {b : Bool} {C D : Nat}, Magnitude C → Magnitude D → C < D →
      (∃ E, Magnitude E ∧ C < E ∧ E < D) ∨ OddSignificand (ofUnits b C) ∨ OddSignificand (ofUnits b D) := by
    intro b C D hC hD hCD
    by_cases h : ∃ E, Magnitude E ∧ C < E ∧ E < D
    · exact .inl h
    · rcases neighbours_odd hC hD hCD (fun E hE hh => h ⟨E, hE, hh.1, hh.2⟩) with ho | ho
      · exact .inr (.inl (oddSignificand_of ho))
      · exact .inr (.inr (oddSignificand_of ho))
  cases s <;> cases t
  · have hAB : A < B := by simp only [signed, Int.ofNat_eq_natCast] at hlt'; omega
    rcases same (b := false) hA hB hAB with ⟨E, hE, h1, h2⟩ | h
    · exact .inl ⟨_, cand false hE, lt_iff.2 (by simp only [signed, Int.ofNat_eq_natCast]; omega),
        lt_iff.2 (by simp only [signed, Int.ofNat_eq_natCast]; omega)⟩
    · exact .inr h
  · exfalso; simp only [signed, Int.ofNat_eq_natCast] at hlt'; omega
  · -- 0 lies between them, or one of them is 0
    simp only [signed, Int.ofNat_eq_natCast] at hlt'
    rcases Nat.eq_zero_or_pos A with rfl | hApos
    · have hB0 : 0 < B := by omega
      rw [show ofUnits true 0 = ofUnits false 0 by rw [ofUnits_zero, ofUnits_zero]]
      rcases same (b := false) (.inl ⟨0, 0, rfl, rfl⟩) hB hB0 with ⟨E, hE, h1, h2⟩ | h
      · exact .inl ⟨_, cand false hE, lt_iff.2 (by simp only [signed, Int.ofNat_eq_natCast]; omega),
          lt_iff.2 (by simp only [signed, Int.ofNat_eq_natCast]; omega)⟩
      · exact .inr h
    · rcases Nat.eq_zero_or_pos B with rfl | hBpos
      · rw [show ofUnits false 0 = ofUnits true 0 by rw [ofUnits_zero, ofUnits_zero]]
        rcases same (b := true) (.inl ⟨0, 0, rfl, rfl⟩) hA hApos with ⟨E, hE, h1, h2⟩ | h
        · exact .inl ⟨_, cand true hE, lt_iff.2 (by simp only [signed, Int.ofNat_eq_natCast]; omega),
            lt_iff.2 (by simp only [signed, Int.ofNat_eq_natCast]; omega)⟩
        · exact .inr h.symm
      · exact .inl ⟨_, zero, lt_iff.2 (by simp only [signed, Int.ofNat_eq_natCast]; omega),
          lt_iff.2 (by simp only [signed, Int.ofNat_eq_natCast]; omega)⟩
  · have hAB : B < A := by simp only [signed, Int.ofNat_eq_natCast] at hlt'; omega
    rcases same (b := true) hB hA hAB with ⟨E, hE, h1, h2⟩ | h
    · exact .inl ⟨_, cand true hE, lt_iff.2 (by simp only [signed, Int.ofNat_eq_natCast]; omega),
        lt_iff.2 (by simp only [signed, Int.ofNat_eq_natCast]; omega)⟩
    · exact .inr h.symm

/-- §6.1.6.1's choice has one answer. -/
theorem chosen_unique {x q r : Rat} (hq : Chosen x q) (hr : Chosen x r) : q = r := by
  have key : ∀ {q r : Rat}, Chosen x q → Chosen x r → ¬ q < r := by
    intro q r hq hr hlt
    have h1 := hq.closest r hr.candidate
    have h2 := hr.closest q hq.candidate
    have heq : (x - r).abs = (x - q).abs := Rat.le_antisymm h2 h1
    rcases between_or_odd hq.candidate hr.candidate hlt with ⟨c, hc, h3, h4⟩ | ho | ho
    · have h5 := hq.closest c hc
      have a1 := abs_cases (x - r)
      have a2 := abs_cases (x - q)
      have a3 := abs_cases (x - c)
      grind
    · exact hq.even r hr.candidate (by grind) heq ho
    · exact hr.even q hq.candidate (by grind) heq.symm ho
  have h1 := key hq hr
  have h2 := key hr hq
  exact Rat.le_antisymm (Rat.not_lt.1 h2) (Rat.not_lt.1 h1)

/-- spec 012 FR2, spec 011 FR3: "the Number value for _x_" is one Number. -/
theorem numberValueFor_unique {x : Rat} {v w : NumberView} (hv : NumberValueFor x v)
    (hw : NumberValueFor x w) : v = w := by
  obtain ⟨q, hq, rfl⟩ := hv
  obtain ⟨r, hr, rfl⟩ := hw
  rw [chosen_unique hq hr]

/-! ## Rounding keeps the order -/

/-- What lies between two values for which `q` is chosen has `q` chosen too. -/
theorem chosen_between {a b c q : Rat} (ha : Chosen a q) (hc : Chosen c q) (hab : a ≤ b) (hbc : b ≤ c) :
    Chosen b q where
  candidate := ha.candidate
  closest r hr := by
    have h1 := ha.closest r hr
    have h2 := hc.closest r hr
    have a1 := abs_cases (a - q)
    have a2 := abs_cases (a - r)
    have b1 := abs_cases (b - q)
    have b2 := abs_cases (b - r)
    have c1 := abs_cases (c - q)
    have c2 := abs_cases (c - r)
    grind
  even r hr hne heq := by
    have h1 := ha.closest r hr
    have h2 := hc.closest r hr
    have a1 := abs_cases (a - q)
    have a2 := abs_cases (a - r)
    have b1 := abs_cases (b - q)
    have b2 := abs_cases (b - r)
    have c1 := abs_cases (c - q)
    have c2 := abs_cases (c - r)
    rcases Rat.le_total (a := r) (b := q) with hle | hle
    · exact ha.even r hr hne (by grind)
    · exact hc.even r hr hne (by grind)

/-- spec 012 FR2: what lies between two values that round to a positive Number rounds to it. -/
theorem numberValueFor_between {a b c q : Rat} (hq : 0 < q) (ha : NumberValueFor a (.real q))
    (hc : NumberValueFor c (.real q)) (hab : a ≤ b) (hbc : b ≤ c) : NumberValueFor b (.real q) := by
  have chosen : ∀ {x}, NumberValueFor x (.real q) → Chosen x q ∧ q ≠ 2 ^ 1024 ∧ q ≠ -2 ^ 1024 := by
    rintro x ⟨p, hp, h⟩
    split at h
    · cases h
    · next h1 =>
      split at h
      · cases h
      · next h2 =>
        split at h
        · cases h
        · cases h; exact ⟨hp, h1, h2⟩
  obtain ⟨h1, h2, h3⟩ := chosen ha
  refine ⟨q, chosen_between h1 (chosen hc).1 hab hbc, ?_⟩
  rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right fun h => by have := h.1; grind]

end EcmaEngine.Binary64
