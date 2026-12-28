import EcmaEngine.Binary64.Ops

/-!
# The operations satisfy the laws

For each operation of `EcmaEngine.Binary64.Ops`, the law of `Ecma.Laws` it has to satisfy (spec 011 FR3,
spec 012 FR2).
-/

namespace EcmaEngine.Binary64

open Ecma

set_option exponentiation.threshold 2100

/-! ## What a finite Number is -/

/-- The value of a finite Number; *+0*𝔽 and *-0*𝔽 both have the value 0. -/
theorem value_finite (s : Bool) (m e : Nat) (h) :
    (view (.finite s m e h)).value = ofUnits s (m * 2 ^ e) := by
  cases m with
  | zero => rw [Nat.zero_mul, ofUnits_zero]; cases s <;> rfl
  | succ m => cases s <;> rfl

theorem valueOf_ne_zero (s : Bool) (m e : Nat) : valueOf s (m + 1) e ≠ 0 := by
  rw [valueOf_eq, ← ofUnits_zero s]
  intro h
  have := ofUnits_inj h
  have := Nat.mul_pos (show 0 < m + 1 by omega) (Nat.two_pow_pos e)
  omega

theorem view_succ (s : Bool) (m e : Nat) (h) :
    view (.finite s (m + 1) e h) = .real (valueOf s (m + 1) e) := by
  cases s <;> rfl

theorem isZero_finite (s : Bool) (m e : Nat) (h) :
    (view (.finite s m e h)).isZero = Nat.beq m 0 := by
  cases m with
  | zero => cases s <;> rfl
  | succ m =>
    rw [view_succ]
    simp [NumberView.isZero, valueOf_ne_zero]
    rfl

theorem isNeg_finite (s : Bool) (m e : Nat) (h) : (view (.finite s m e h)).isNeg = s := by
  cases m with
  | zero => cases s <;> rfl
  | succ m =>
    have hpos : (0 : Rat) < (((m + 1) * 2 ^ e : Nat) : Rat) * unit :=
      Rat.mul_pos (Rat.natCast_pos.2 (Nat.mul_pos (by omega) (Nat.two_pow_pos e))) unit_pos
    rw [view_succ]
    cases s with
    | true =>
      have : valueOf true (m + 1) e < 0 := by
        show ((-(Int.ofNat ((m + 1) * 2 ^ e)) : Int) : Rat) * unit < 0
        rw [Rat.intCast_neg, Rat.neg_mul]
        have h2 : ((Int.ofNat ((m + 1) * 2 ^ e) : Int) : Rat) = (((m + 1) * 2 ^ e : Nat) : Rat) := rfl
        rw [h2]
        grind
      simp [NumberView.isNeg, this]
    | false =>
      have : ¬ valueOf false (m + 1) e < 0 := by
        rw [Rat.not_lt]; exact Rat.le_of_lt hpos
      simp [NumberView.isNeg, this]

/-- A finite Number is not *NaN* and not an infinity. -/
theorem view_finite (s : Bool) (m e : Nat) (h) :
    view (.finite s m e h) = .negZero ∨ ∃ q, view (.finite s m e h) = .real q := by
  cases m with
  | zero => cases s
            · exact .inr ⟨0, rfl⟩
            · exact .inl rfl
  | succ m => exact .inr ⟨_, view_succ s m e h⟩

theorem view_zero (s : Bool) : view (zero s) = if s then .negZero else .real 0 := by
  cases s <;> rfl

theorem numView_finite {x : Binary64} {q : Rat} (h : view x = .real q) : IsFinite q := by
  cases x with
  | nan => cases h
  | inf s => cases s <;> cases h
  | finite s m e hc =>
    cases m with
    | zero => cases s with
      | true => cases h
      | false => cases h; exact .inl rfl
    | succ m =>
      rw [view_succ] at h
      cases h
      exact .inr ⟨m + 1, hasSignificand_iff.2 ⟨by omega, s, e, hc, rfl⟩⟩

/-! ## Equality -/

theorem same_iff_eq (x y : Binary64) : same x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [same, Nat.beq_eq, and_assoc]

/-- A Number is determined by what it is. -/
theorem view_inj {x y : Binary64} (h : view x = view y) : x = y := by
  have fin : ∀ {s m e hc t n f hd}, view (.finite s m e hc) = view (.finite t n f hd) →
      Binary64.finite s m e hc = .finite t n f hd := by
    intro s m e hc t n f hd h
    have h1 := congrArg NumberView.isNeg h
    rw [isNeg_finite, isNeg_finite] at h1
    subst h1
    have h2 := congrArg NumberView.value h
    rw [value_finite, value_finite] at h2
    obtain ⟨rfl, rfl⟩ := canonical_unique hc hd (ofUnits_inj h2)
    rfl
  have ne : ∀ {s m e hc} {v : NumberView}, view (.finite s m e hc) = v →
      v ≠ .nan ∧ v ≠ .posInf ∧ v ≠ .negInf := by
    intro s m e hc v h
    rcases view_finite s m e hc with h' | ⟨q, h'⟩ <;> rw [h'] at h <;> subst h <;> simp
  cases x with
  | nan => cases y with
    | nan => rfl
    | inf t => cases t <;> cases h
    | finite => exact absurd rfl (ne h.symm).1
  | inf s => cases y with
    | nan => cases s <;> cases h
    | inf t => cases s <;> cases t <;> first | rfl | cases h
    | finite => cases s with
      | false => exact absurd rfl (ne h.symm).2.1
      | true => exact absurd rfl (ne h.symm).2.2
  | finite => cases y with
    | nan => exact absurd rfl (ne h).1
    | inf t => cases t with
      | false => exact absurd rfl (ne h).2.1
      | true => exact absurd rfl (ne h).2.2
    | finite => exact fin h

theorem same_iff (x y : Binary64) : same x y = true ↔ view x = view y :=
  (same_iff_eq x y).trans ⟨congrArg _, view_inj⟩

/-! ## Rounding and conversions -/

theorem fraction_one (s : Bool) (N : Nat) : fraction s N 1 = ofUnits s N := by
  unfold fraction ofUnits
  have : ((1 : Nat) : Rat)⁻¹ = 1 := Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1)
  rw [this, Rat.mul_one]

theorem numberValueFor_zero : NumberValueFor 0 (.real 0) := by
  have h := round_spec (neg := false) (N := 0) (D := 1) (by decide) (by simp)
  rwa [fraction_one, ofUnits_zero] at h

/-- `roundInt` gives the Number value for a whole number of units; the sign of 0 is the one asked
for. -/
theorem roundInt_spec (s : Bool) (S : Int) :
    (S = 0 ∧ roundInt s S = zero s) ∨
      (S ≠ 0 ∧ NumberValueFor ((S : Rat) * unit) (roundInt s S).view) := by
  match S with
  | .ofNat 0 => exact .inl ⟨rfl, rfl⟩
  | .ofNat (n + 1) =>
    refine .inr ⟨by simp only [Int.ofNat_eq_natCast]; omega, ?_⟩
    have h := round_spec (neg := false) (N := n + 1) (D := 1) (by decide) (by simp)
    rw [fraction_one] at h
    exact h
  | .negSucc n =>
    refine .inr ⟨by omega, ?_⟩
    have h := round_spec (neg := true) (N := n + 1) (D := 1) (by decide) (by simp)
    rw [fraction_one] at h
    exact h

theorem view_ofMath {x : Math} {q : Rat} (h : x.rat? = some q) :
    NumberValueFor q (view (ofMath x)) := by
  cases x with
  | int n =>
    simp only [Math.rat?, Option.some.injEq] at h
    subst h
    have h := round_correct ((n : Int) : Rat)
    have e : ofRat ((n : Int) : Rat) = ofMath (.int n) := by
      unfold ofRat ofMath
      congr 1
      rw [Bool.eq_iff_iff, Math.intLt_iff, decide_eq_true_iff, Rat.num_intCast]
    rwa [e] at h
  | frac p _ =>
    simp only [Math.rat?, Option.some.injEq] at h
    subst h
    exact round_correct p
  | posInf => cases h
  | negInf => cases h

theorem view_neg (x : Binary64) : view (neg x) = (view x).neg := by
  cases x with
  | nan => rfl
  | inf s => cases s <;> rfl
  | finite s m e h =>
    cases m with
    | zero => cases s
              · rfl
              · rfl
    | succ m =>
      have h2 : view (neg (.finite s (m + 1) e h)) = .real (valueOf (!s) (m + 1) e) :=
        view_succ (!s) m e h
      rw [view_succ, h2]
      simp only [NumberView.neg, valueOf_ne_zero, ite_false]
      congr 1
      cases s with
      | true => simp only [Bool.not_true, valueOf_eq, ofUnits_true]; grind
      | false => simp only [Bool.not_false, valueOf_eq, ofUnits_true]

/-! ## Arithmetic -/

theorem signed_eq_zero {s : Bool} {A : Nat} : signed s A = 0 ↔ A = 0 := by
  cases s <;> simp [signed]

/-- The general case of the arithmetic laws needs neither operand to be *NaN* or an infinity. -/
theorem view_add (x y : Binary64) : (view x).Add (view y) (view (add x y)) := by
  cases x with
  | nan => cases y <;> simp [add, view, NumberView.Add]
  | inf s =>
    cases y with
    | nan => cases s <;> simp [add, view, NumberView.Add]
    | inf t => cases s <;> cases t <;> simp [add, view, NumberView.Add]
    | finite t n f h =>
      rcases view_finite t n f h with h' | ⟨q, h'⟩ <;> rw [h'] <;> cases s <;> rfl
  | finite s m e h =>
    cases y with
    | nan => rcases view_finite s m e h with h' | ⟨q, h'⟩ <;> rw [h'] <;> rfl
    | inf t => rcases view_finite s m e h with h' | ⟨q, h'⟩ <;> rw [h'] <;> cases t <;> rfl
    | finite t n f h2 =>
      have hv1 := value_finite s m e h
      have hv2 := value_finite t n f h2
      have hsum : (view (.finite s m e h)).value + (view (.finite t n f h2)).value =
          ((signed s (m * 2 ^ e) + signed t (n * 2 ^ f) : Int) : Rat) * unit := by
        rw [hv1, hv2, Rat.intCast_add, Rat.add_mul]; rfl
      -- both are *-0*𝔽, or the general case applies
      by_cases hz : view (.finite s m e h) = .negZero ∧ view (.finite t n f h2) = .negZero
      · rw [hz.1, hz.2]
        have hs : s = true := by
          have := isNeg_finite s m e h; rw [hz.1] at this; exact this.symm
        have ht : t = true := by
          have := isNeg_finite t n f h2; rw [hz.2] at this; exact this.symm
        have hm : m = 0 := by
          have := isZero_finite s m e h; rw [hz.1] at this
          exact Nat.beq_eq ▸ this.symm
        have hn : n = 0 := by
          have := isZero_finite t n f h2; rw [hz.2] at this
          exact Nat.beq_eq ▸ this.symm
        subst hs ht hm hn
        simp [add, signed, roundInt, view_zero, NumberView.Add]
      · have hgen : (view (.finite s m e h)).Add (view (.finite t n f h2)) =
            fun r => NumberValueFor ((view (.finite s m e h)).value +
              (view (.finite t n f h2)).value) r := by
          rcases view_finite s m e h with h' | ⟨q, h'⟩ <;>
            rcases view_finite t n f h2 with h'' | ⟨q', h''⟩ <;>
            first
              | (rw [h', h'']; rfl)
              | exact absurd ⟨h', h''⟩ hz
        rw [hgen, hsum]
        show NumberValueFor _ (view (roundInt (s && t) _))
        rcases roundInt_spec (s && t) (signed s (m * 2 ^ e) + signed t (n * 2 ^ f)) with
          ⟨h0, hr⟩ | ⟨_, hr⟩
        · rw [hr, h0]
          -- a sum of 0 is *+0*𝔽, unless both are *-0*𝔽
          have hst : (s && t) = false := by
            cases s <;> cases t <;> try rfl
            exfalso
            have h1 : m * 2 ^ e = 0 ∧ n * 2 ^ f = 0 := by
              simp only [signed, Int.ofNat_eq_natCast] at h0; omega
            have hm : m = 0 := by
              rcases Nat.mul_eq_zero.1 h1.1 with h | h
              · exact h
              · exact absurd h (Nat.ne_of_gt (Nat.two_pow_pos e))
            have hn : n = 0 := by
              rcases Nat.mul_eq_zero.1 h1.2 with h | h
              · exact h
              · exact absurd h (Nat.ne_of_gt (Nat.two_pow_pos f))
            subst hm hn
            exact hz ⟨rfl, rfl⟩
          rw [hst, view_zero]
          simpa using numberValueFor_zero
        · exact hr

/-- The sign of a product or quotient. -/
theorem signed_view (s t : Bool) (x y : Binary64) (hx : (view x).isNeg = s) (hy : (view y).isNeg = t)
    (p n : NumberView) : NumberView.signed (view x) (view y) p n = if s != t then n else p := by
  unfold NumberView.signed
  rw [hx, hy]
  cases s <;> cases t <;> rfl

theorem isNeg_inf (s : Bool) : (view (.inf s)).isNeg = s := by cases s <;> rfl

theorem view_inf (s : Bool) : view (.inf s) = if s then .negInf else .posInf := by cases s <;> rfl

/-- A finite Number is 0 when its significand is. -/
theorem isZero_iff {s : Bool} {m e : Nat} {h} : (view (.finite s m e h)).isZero = decide (m = 0) := by
  rw [isZero_finite, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

theorem inv_unit : unit = ((2 ^ 1074 : Nat) : Rat)⁻¹ := rfl

/-- The product of two finite values is the fraction `mul` rounds. -/
theorem mul_fraction (s t : Bool) (m e n f : Nat) :
    ofUnits s (m * 2 ^ e) * ofUnits t (n * 2 ^ f) =
      fraction (s != t) (m * n * 2 ^ (e + f)) (2 ^ 1074) := by
  unfold ofUnits fraction
  rw [← inv_unit]
  have h1 : ((signed (s != t) (m * n * 2 ^ (e + f)) : Int) : Rat) =
      ((signed s (m * 2 ^ e) : Int) : Rat) * ((signed t (n * 2 ^ f) : Int) : Rat) := by
    rw [← Rat.intCast_mul]
    congr 1
    have h2 : ((m * n * 2 ^ (e + f) : Nat) : Int) =
        ((m * 2 ^ e : Nat) : Int) * ((n * 2 ^ f : Nat) : Int) := by
      rw [← Int.natCast_mul]
      congr 1
      rw [Nat.pow_add]
      simp only [Nat.mul_left_comm, Nat.mul_assoc]
    cases s <;> cases t <;>
      simp only [signed, Int.ofNat_eq_natCast, bne_self_eq_false, Bool.bne_true, Bool.bne_false,
        Bool.not_false, h2, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [h1]
  grind

theorem roundPair_zero {D : Nat} (hD : 0 < D) : roundPair 0 D = (0, 0) := by
  have h1 : exponent 0 D = 0 := by
    unfold exponent
    rw [show Nat.div 0 D = 0 from Nat.zero_div D]
    rfl
  have h2 : nearest 0 (D * 2 ^ 0) = 0 := by
    unfold nearest
    rw [show Nat.mod 0 (D * 2 ^ 0) = 0 from Nat.zero_mod _,
      show Nat.blt (2 * 0) (D * 2 ^ 0) = true by rw [Nat.blt_eq]; omega]
    exact Nat.zero_div _
  unfold roundPair
  simp only
  rw [h1, h2]

theorem view_round_zero (b : Bool) {D : Nat} (hD : 0 < D) :
    view (round b 0 D) = if b then .negZero else .real 0 := by
  unfold round
  rw [roundPair_zero hD]
  cases b <;> rfl

theorem view_mul (x y : Binary64) : (view x).Mul (view y) (view (mul x y)) := by
  cases x with
  | nan => cases y <;> simp [mul, view, NumberView.Mul]
  | inf s =>
    cases y with
    | nan => cases s <;> simp [mul, view, NumberView.Mul]
    | inf t => cases s <;> cases t <;> rfl
    | finite t n f h =>
      have h0 : (view (.finite t n f h)).isZero = decide (n = 0) := isZero_iff
      have h1 := signed_view s t (.inf s) (.finite t n f h) (isNeg_inf s) (isNeg_finite ..)
        .posInf .negInf
      have h2 : (view (.inf s)).Mul (view (.finite t n f h)) = fun r =>
          r = if (view (.finite t n f h)).isZero then .nan
              else NumberView.signed (view (.inf s)) (view (.finite t n f h)) .posInf .negInf := by
        rcases view_finite t n f h with h' | ⟨q, h'⟩ <;> rw [h'] <;> cases s <;> rfl
      rw [h2, h0, h1]
      cases n with
      | zero => rfl
      | succ n => show view (.inf (s != t)) = _; rw [view_inf]; simp
  | finite s m e h =>
    cases y with
    | nan => rcases view_finite s m e h with h' | ⟨q, h'⟩ <;> rw [h'] <;> rfl
    | inf t =>
      have h0 : (view (.finite s m e h)).isZero = decide (m = 0) := isZero_iff
      have h1 := signed_view s t (.finite s m e h) (.inf t) (isNeg_finite ..) (isNeg_inf t)
        .posInf .negInf
      have h2 : (view (.finite s m e h)).Mul (view (.inf t)) = fun r =>
          r = if (view (.finite s m e h)).isZero then .nan
              else NumberView.signed (view (.finite s m e h)) (view (.inf t)) .posInf .negInf := by
        rcases view_finite s m e h with h' | ⟨q, h'⟩ <;> rw [h'] <;> cases t <;> rfl
      rw [h2, h0, h1]
      cases m with
      | zero => rfl
      | succ m => show view (.inf (s != t)) = _; rw [view_inf]; simp
    | finite t n f h2 =>
      have hx0 : (view (.finite s m e h)).isZero = decide (m = 0) := isZero_iff
      have hy0 : (view (.finite t n f h2)).isZero = decide (n = 0) := isZero_iff
      have hs := signed_view s t (.finite s m e h) (.finite t n f h2) (isNeg_finite ..)
        (isNeg_finite ..) (.real 0) .negZero
      have hgen : (view (.finite s m e h)).Mul (view (.finite t n f h2)) = fun r =>
          if (view (.finite s m e h)).isZero || (view (.finite t n f h2)).isZero then
            r = NumberView.signed (view (.finite s m e h)) (view (.finite t n f h2)) (.real 0) .negZero
          else NumberValueFor ((view (.finite s m e h)).value * (view (.finite t n f h2)).value) r := by
        rcases view_finite s m e h with h' | ⟨q, h'⟩ <;>
          rcases view_finite t n f h2 with h'' | ⟨q', h''⟩ <;> rw [h', h''] <;> rfl
      rw [hgen, hx0, hy0, hs, value_finite, value_finite, mul_fraction]
      show if _ then view (round (s != t) (m * n * 2 ^ (e + f)) (2 ^ 1074)) = _ else _
      split
      · next hz =>
        have hN : m * n * 2 ^ (e + f) = 0 := by
          rcases (by simpa using hz : m = 0 ∨ n = 0) with rfl | rfl <;> simp
        rw [hN]
        exact view_round_zero _ (Nat.two_pow_pos _)
      · next hz =>
        have hz' : ¬ m = 0 ∧ ¬ n = 0 := by simpa using hz
        exact round_spec (Nat.two_pow_pos _) fun _ =>
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.two_pow_pos _)

/-- The quotient of two finite values is the fraction `div` rounds. -/
theorem div_fraction (s t : Bool) (m e n f : Nat) (hn : 0 < n) :
    ofUnits s (m * 2 ^ e) / ofUnits t (n * 2 ^ f) =
      fraction (s != t) (m * 2 ^ (e + 1074)) (n * 2 ^ f) := by
  have hD : 0 < n * 2 ^ f := Nat.mul_pos hn (Nat.two_pow_pos f)
  have hD' : ((n * 2 ^ f : Nat) : Rat) ≠ 0 := by rw [Ne, Rat.natCast_eq_zero_iff]; omega
  have hu : unit ≠ 0 := Rat.ne_of_gt unit_pos
  have h1 : ((signed (s != t) (m * 2 ^ (e + 1074)) : Int) : Rat) * unit =
      ((signed (s != t) (m * 2 ^ e) : Int) : Rat) := by
    have h2 : ((m * 2 ^ (e + 1074) : Nat) : Rat) * unit = ((m * 2 ^ e : Nat) : Rat) := by
      rw [Nat.pow_add, ← Nat.mul_assoc, Rat.natCast_mul, Rat.mul_assoc, mul_unit_two_pow, Rat.mul_one]
    generalize (s != t) = b
    cases b with
    | false => exact h2
    | true =>
      show ((-((m * 2 ^ (e + 1074) : Nat) : Int) : Int) : Rat) * unit =
        ((-((m * 2 ^ e : Nat) : Int) : Int) : Rat)
      rw [Rat.intCast_neg, Rat.intCast_neg, Rat.neg_mul]
      exact congrArg _ h2
  unfold fraction
  rw [← Rat.mul_assoc, h1]
  -- `x * unit / (y * unit) = x / y`, and a sign moves out of the divisor
  have h3 : ofUnits s (m * 2 ^ e) / ofUnits t (n * 2 ^ f) =
      ((signed s (m * 2 ^ e) : Int) : Rat) * (((signed t (n * 2 ^ f) : Int) : Rat))⁻¹ := by
    unfold ofUnits
    rw [Rat.div_def, Rat.inv_mul_rev]
    have := Rat.mul_inv_cancel unit hu
    grind
  rw [h3]
  cases t with
  | false =>
    rw [show (s != false) = s by cases s <;> rfl]
    rfl
  | true =>
    have h4 : (((signed true (n * 2 ^ f) : Int) : Rat))⁻¹ = -((n * 2 ^ f : Nat) : Rat)⁻¹ := by
      apply Rat.inv_eq_of_mul_eq_one
      show ((-((n * 2 ^ f : Nat) : Int) : Int) : Rat) * _ = 1
      rw [Rat.intCast_neg, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      exact Rat.mul_inv_cancel _ hD'
    rw [h4]
    have h5 : ((signed (s != true) (m * 2 ^ e) : Int) : Rat) = -((signed s (m * 2 ^ e) : Int) : Rat) := by
      rw [← Rat.intCast_neg]
      congr 1
      cases s <;> simp [signed]
    rw [h5]
    grind

theorem view_div (x y : Binary64) : (view x).Div (view y) (view (div x y)) := by
  cases x with
  | nan => cases y <;> simp [div, view, NumberView.Div]
  | inf s =>
    cases y with
    | nan => cases s <;> simp [div, view, NumberView.Div]
    | inf t => cases s <;> cases t <;> rfl
    | finite t n f h =>
      have h1 := signed_view s t (.inf s) (.finite t n f h) (isNeg_inf s) (isNeg_finite ..)
        .posInf .negInf
      have h2 : (view (.inf s)).Div (view (.finite t n f h)) = fun r =>
          r = NumberView.signed (view (.inf s)) (view (.finite t n f h)) .posInf .negInf := by
        rcases view_finite t n f h with h' | ⟨q, h'⟩ <;> rw [h'] <;> cases s <;> rfl
      rw [h2, h1]
      show view (.inf (s != t)) = _
      rw [view_inf]
  | finite s m e h =>
    cases y with
    | nan => rcases view_finite s m e h with h' | ⟨q, h'⟩ <;> rw [h'] <;> rfl
    | inf t =>
      have h1 := signed_view s t (.finite s m e h) (.inf t) (isNeg_finite ..) (isNeg_inf t)
        (.real 0) .negZero
      have h2 : (view (.finite s m e h)).Div (view (.inf t)) = fun r =>
          r = NumberView.signed (view (.finite s m e h)) (view (.inf t)) (.real 0) .negZero := by
        rcases view_finite s m e h with h' | ⟨q, h'⟩ <;> rw [h'] <;> cases t <;> rfl
      rw [h2, h1]
      show view (zero (s != t)) = _
      rw [view_zero]
    | finite t n f h2 =>
      have hx0 : (view (.finite s m e h)).isZero = decide (m = 0) := isZero_iff
      have hy0 : (view (.finite t n f h2)).isZero = decide (n = 0) := isZero_iff
      have hs := fun p q => signed_view s t (.finite s m e h) (.finite t n f h2) (isNeg_finite ..)
        (isNeg_finite ..) p q
      have hgen : (view (.finite s m e h)).Div (view (.finite t n f h2)) = fun r =>
          if (view (.finite t n f h2)).isZero then
            r = if (view (.finite s m e h)).isZero then .nan
                else NumberView.signed (view (.finite s m e h)) (view (.finite t n f h2)) .posInf .negInf
          else if (view (.finite s m e h)).isZero then
            r = NumberView.signed (view (.finite s m e h)) (view (.finite t n f h2)) (.real 0) .negZero
          else NumberValueFor ((view (.finite s m e h)).value / (view (.finite t n f h2)).value) r := by
        rcases view_finite s m e h with h' | ⟨q, h'⟩ <;>
          rcases view_finite t n f h2 with h'' | ⟨q', h''⟩ <;> rw [h', h''] <;> rfl
      rw [hgen, hx0, hy0, hs, hs, value_finite, value_finite]
      cases n with
      | zero =>
        simp only [decide_true, ite_true]
        cases m with
        | zero => rfl
        | succ m => show view (.inf (s != t)) = _; rw [view_inf]; simp
      | succ n =>
        have hn : decide (n + 1 = 0) = false := by simp
        have hd : div (.finite s m e h) (.finite t (n + 1) f h2) =
            round (s != t) (m * 2 ^ (e + 1074)) ((n + 1) * 2 ^ f) := rfl
        have hD : 0 < (n + 1) * 2 ^ f := Nat.mul_pos (by omega) (Nat.two_pow_pos f)
        rw [hn, hd]
        simp only [Bool.false_eq_true, ite_false]
        split
        · next hm =>
          have hm : m = 0 := by simpa using hm
          subst hm
          rw [Nat.zero_mul]
          exact view_round_zero _ hD
        · next hm =>
          have hm : ¬ m = 0 := by simpa using hm
          rw [div_fraction s t m e (n + 1) f (by omega)]
          exact round_spec hD fun _ => Nat.mul_pos (by omega) (Nat.two_pow_pos _)

/-! ## The mathematical value -/

theorem ofRat_intCast (n : Int) : Math.ofRat (n : Rat) = .int n := by
  simp [Math.ofRat]

/-- A multiple of 2^1074 units is an integer. -/
theorem ofUnits_mul_two_pow (s : Bool) (n : Nat) :
    ofUnits s (n * 2 ^ 1074) = ((signed s n : Int) : Rat) := by
  have h : ((n * 2 ^ 1074 : Nat) : Rat) * unit = ((n : Nat) : Rat) := by
    rw [Rat.natCast_mul, Rat.mul_assoc, mul_unit_two_pow, Rat.mul_one]
  cases s with
  | false => exact h
  | true =>
    rw [ofUnits_true]
    show -(((n * 2 ^ 1074 : Nat) : Rat) * unit) = ((-((n : Nat) : Int) : Int) : Rat)
    rw [h, Rat.intCast_neg]
    rfl

theorem ofUnits_eq_mkRat (s : Bool) (m : Nat) {e : Nat} (h : e < 1074) :
    ofUnits s (m * 2 ^ e) = mkRat (signed s m) (2 ^ (1074 - e)) := by
  have h1 : ((2 ^ e : Nat) : Rat) * unit = ((2 ^ (1074 - e) : Nat) : Rat)⁻¹ := by
    refine (Rat.inv_eq_of_mul_eq_one ?_).symm
    have h2 : ((2 ^ (1074 - e) : Nat) : Rat) * ((2 ^ e : Nat) : Rat) = ((2 ^ 1074 : Nat) : Rat) := by
      rw [← Rat.natCast_mul, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt h)]
    rw [← Rat.mul_assoc, h2, mul_unit_two_pow]
  have h2 : ((m * 2 ^ e : Nat) : Rat) * unit = (m : Rat) * ((2 ^ (1074 - e) : Nat) : Rat)⁻¹ := by
    rw [Rat.natCast_mul, Rat.mul_assoc, h1]
  rw [Rat.mkRat_eq_div, Rat.div_def]
  cases s with
  | false => exact h2
  | true =>
    rw [ofUnits_true]
    show -(((m * 2 ^ e : Nat) : Rat) * unit) = ((-((m : Nat) : Int) : Int) : Rat) * _
    rw [h2, Rat.intCast_neg, Rat.neg_mul]
    rfl

theorem toMath_finite (s : Bool) (m e : Nat) (h) :
    toMath (.finite s m e h) = some (.ofRat (ofUnits s (m * 2 ^ e))) := by
  unfold toMath
  simp only [Option.some.injEq]
  split
  · next he =>
    have he : 1074 ≤ e := by simpa using he
    have : m * 2 ^ e = m * 2 ^ (e - 1074) * 2 ^ 1074 := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel he]
    rw [this, ofUnits_mul_two_pow, ofRat_intCast]
  · next he =>
    have he : e < 1074 := by
      have : ¬ 1074 ≤ e := by
        intro h'
        rw [← Nat.ble_eq] at h'
        rw [h'] at he
        cases he
      omega
    split
    · next hm =>
      have hm : m % 2 ^ (1074 - e) = 0 := by rw [Nat.beq_eq] at hm; exact hm
      have : m * 2 ^ e = m / 2 ^ (1074 - e) * 2 ^ 1074 := by
        have h1 : m = m / 2 ^ (1074 - e) * 2 ^ (1074 - e) :=
          (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm
        conv => lhs; rw [h1]
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt he)]
      rw [this, ofUnits_mul_two_pow, ofRat_intCast]
      rfl
    · rw [ofUnits_eq_mkRat s m he]

theorem toMath_eq (x : Binary64) : toMath x = match view x with
    | .real q => some (.ofRat q)
    | .negZero => some (.int 0)
    | _ => none := by
  cases x with
  | nan => rfl
  | inf s => cases s <;> rfl
  | finite s m e h =>
    rw [toMath_finite]
    cases m with
    | zero =>
      rw [Nat.zero_mul, ofUnits_zero]
      cases s <;> rfl
    | succ m => rw [view_succ]; rfl

/-! ## Order -/

theorem view_lt (x y : Binary64) : lt x y = true ↔ (view x).Lt (view y) := by
  have fin : ∀ s m e h t n f h2, lt (.finite s m e h) (.finite t n f h2) = true ↔
      (view (.finite s m e h)).value < (view (.finite t n f h2)).value := by
    intro s m e h t n f h2
    rw [value_finite, value_finite]
    show Math.intLt _ _ = true ↔ _
    rw [Math.intLt_iff]
    unfold ofUnits
    rw [Rat.mul_lt_mul_right unit_pos, Rat.intCast_lt_intCast]
  cases x with
  | nan => cases y <;> simp [lt, view, NumberView.Lt]
  | inf s =>
    cases y with
    | nan => cases s <;> simp [lt, view, NumberView.Lt]
    | inf t => cases s <;> cases t <;> simp [lt, view, NumberView.Lt]
    | finite t n f h =>
      rcases view_finite t n f h with h' | ⟨q, h'⟩ <;> rw [h'] <;> cases s <;>
        simp [lt, view, NumberView.Lt]
  | finite s m e h =>
    cases y with
    | nan => rcases view_finite s m e h with h' | ⟨q, h'⟩ <;> rw [h'] <;> simp [lt, view, NumberView.Lt]
    | inf t =>
      rcases view_finite s m e h with h' | ⟨q, h'⟩ <;> rw [h'] <;> cases t <;>
        simp [lt, view, NumberView.Lt]
    | finite t n f h2 =>
      rw [fin]
      rcases view_finite s m e h with h' | ⟨q, h'⟩ <;>
        rcases view_finite t n f h2 with h'' | ⟨q', h''⟩ <;> rw [h', h''] <;> rfl

end EcmaEngine.Binary64
