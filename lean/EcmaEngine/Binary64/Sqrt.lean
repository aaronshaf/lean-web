import EcmaEngine.Binary64.Correct
import EcmaEngine.Binary64.Ops

/-!
# Square roots

The Number nearest to the square root of a Number (Math.sqrt, §21.3.2.33), with whole numbers only (spec 012 FR1).
`sqrt_closest` says without real numbers that it is the nearest: the root lies on the right side of the middle between it and
every other candidate, and squares tell which side that is.
-/

namespace EcmaEngine.Binary64

open Ecma

set_option exponentiation.threshold 3200

/-! ## The integer square root -/

/-- The root of `n`, built from its highest bit: `s` has the bits above bit `k`. -/
def rootBits (n : Nat) : (k s : Nat) → Nat
  | 0, s => s
  | k + 1, s => match Nat.ble ((s + 2 ^ k) * (s + 2 ^ k)) n with
    | true => rootBits n k (s + 2 ^ k)
    | false => rootBits n k s

theorem rootBits_spec {n : Nat} (k s : Nat) (h : s * s ≤ n) (h' : n < (s + 2 ^ k) * (s + 2 ^ k)) :
    rootBits n k s * rootBits n k s ≤ n ∧ n < (rootBits n k s + 1) * (rootBits n k s + 1) := by
  induction k generalizing s with
  | zero => exact ⟨h, h'⟩
  | succ k ih =>
    unfold rootBits
    split
    · next hb =>
      rw [Nat.ble_eq] at hb
      refine ih _ hb ?_
      rw [show s + 2 ^ k + 2 ^ k = s + 2 ^ (k + 1) by rw [Nat.pow_succ]; omega]
      exact h'
    · next hb =>
      rw [← Bool.not_eq_true, Nat.ble_eq] at hb
      exact ih _ h (by omega)

/-- Newton's iteration for the root of `n`, from above. -/
def newton (n : Nat) : (fuel s : Nat) → Nat
  | 0, s => s
  | fuel + 1, s =>
    let t := Nat.div (s + Nat.div n s) 2
    match Nat.blt t s with
    | true => newton n fuel t
    | false => s

/-- The largest natural number whose square is at most `n`. Newton's iteration finds it in about twelve steps; what it finds
is checked, so nothing depends on why. -/
def root (n : Nat) : Nat :=
  let s := newton n 40 (Nat.pow 2 (Nat.div (Ecma.log2 n) 2 + 1))
  match Nat.ble (s * s) n && Nat.blt n ((s + 1) * (s + 1)) with
  | true => s
  | false => rootBits n (n + 1) 0

theorem lt_two_pow_mul (n : Nat) : n < 2 ^ (n + 1) * 2 ^ (n + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

theorem root_spec (n : Nat) : root n * root n ≤ n ∧ n < (root n + 1) * (root n + 1) := by
  unfold root
  simp only
  split
  · next h =>
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    exact h
  · exact rootBits_spec _ _ (by omega) (by simpa using lt_two_pow_mul n)

/-! ## The square root of a Number -/

/-- The nearest Number to the square root of a Number; *NaN* for a negative one. `m * 2 ^ e` units are `m * 2 ^ (e + 1074)`
squares of a unit. `s` is twice the root, rounded down, and a last bit says whether something is left. -/
def sqrt : Binary64 → Binary64
  | .nan => .nan
  | .inf false => .inf false
  | .inf true => .nan
  | .finite neg m e _ => match m, neg with
    | 0, _ => zero neg
    | _ + 1, true => .nan
    | _ + 1, false => rootOf (m * 2 ^ (e + 1074))
where
  /-- The nearest Number to the square root of `P` squares of a unit. -/
  rootOf (P : Nat) : Binary64 :=
    let s := root (4 * P)
    round false (2 * s + match Nat.beq (s * s) (4 * P) with
      | true => 0
      | false => 1) 4

/-- The numerator that `sqrt` rounds, over 4. -/
def doubled (P : Nat) : Nat :=
  2 * root (4 * P) + match Nat.beq (root (4 * P) * root (4 * P)) (4 * P) with
    | true => 0
    | false => 1

theorem rootOf_eq (P : Nat) : sqrt.rootOf P = round false (doubled P) 4 := rfl

/-- `doubled P / 2` is on the same side of every even number as twice the root of `P`. -/
theorem doubled_le {P b : Nat} : (doubled P ≤ 2 * b → 4 * P ≤ b * b) ∧ (2 * b ≤ doubled P → b * b ≤ 4 * P) := by
  obtain ⟨h1, h2⟩ := root_spec (4 * P)
  unfold doubled
  generalize root (4 * P) = s at *
  split
  · next h =>
    rw [Nat.beq_eq] at h
    exact ⟨fun hb => by rw [← h]; exact Nat.mul_le_mul (by omega) (by omega),
      fun hb => by rw [← h]; exact Nat.mul_le_mul (by omega) (by omega)⟩
  · exact ⟨fun hb => Nat.le_of_lt (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul (by omega) (by omega))),
      fun hb => Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) h1⟩

/-- spec 012 FR1: the magnitude chosen for the root of `P` is the nearest one. For any other magnitude `A`, the middle between
the two is on the far side of the root: `((chosen + A) / 2)²` is at least `P` for a larger `A`, and at most `P` for a smaller
one. -/
theorem sqrt_closest {P A : Nat} (hA : Magnitude A) :
    (chosen (doubled P) 4 < A → 4 * P ≤ (chosen (doubled P) 4 + A) * (chosen (doubled P) 4 + A)) ∧
    (A < chosen (doubled P) 4 → (chosen (doubled P) 4 + A) * (chosen (doubled P) 4 + A) ≤ 4 * P) := by
  have h := (round_closest (N := doubled P) (D := 4) (by decide) hA).1
  generalize chosen (doubled P) 4 = c at *
  unfold dist at h
  exact ⟨fun hc => doubled_le.1 (by omega), fun hc => doubled_le.2 (by omega)⟩

/-! ## In rational numbers -/

theorem ofUnits_false (A : Nat) : ofUnits false A = (A : Rat) * unit := by
  unfold ofUnits signed
  rfl

theorem unit_sq_pos : 0 < unit * unit := Rat.mul_pos unit_pos unit_pos

theorem four_mul (M : Nat) : 4 * ofUnits false M = ((4 * (M * 2 ^ 1074) : Nat) : Rat) * (unit * unit) := by
  rw [ofUnits_false, Rat.natCast_mul, Rat.natCast_mul]
  have h := mul_unit_two_pow
  generalize ((2 ^ 1074 : Nat) : Rat) = t at *
  rw [show ((4 : Nat) : Rat) * ((M : Rat) * t) * (unit * unit) = ((4 : Nat) : Rat) * ((M : Rat) * unit) * (t * unit) by grind, h,
    Rat.mul_one]
  rfl

theorem sq_add (C A : Nat) : (ofUnits false C + ofUnits false A) * (ofUnits false C + ofUnits false A) =
    (((C + A) * (C + A) : Nat) : Rat) * (unit * unit) := by
  rw [ofUnits_false, ofUnits_false, Rat.natCast_mul, Rat.natCast_add]
  grind

/-- The root of a finite Number is far below the largest one, so it is what rounding chooses. -/
theorem view_rootOf {P : Nat} (hP : P < 2 ^ 3172) :
    (sqrt.rootOf P).view = .real (ofUnits false (chosen (doubled P) 4)) := by
  have hroot : root (4 * P) < 2 ^ 1587 := by
    refine Nat.lt_of_not_le fun h => ?_
    have h1 := (root_spec (4 * P)).1
    have h2 : 2 ^ 1587 * 2 ^ 1587 ≤ 4 * P := Nat.le_trans (Nat.mul_le_mul h h) h1
    rw [← Nat.pow_add] at h2
    have h3 : 4 * 2 ^ 3172 = 2 ^ 3174 := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
    omega
  have hq : doubled P / 4 < 2 ^ 1587 := by unfold doubled; split <;> omega
  have hexp : exponent (doubled P) 4 ≤ 2000 := by
    rcases exponent_spec (doubled P) 4 with ⟨h, _⟩ | ⟨_, h, _⟩
    · omega
    · refine Nat.le_of_not_lt fun hlt => ?_
      have h1 : 1 ≤ doubled P / 4 / 2 ^ exponent (doubled P) 4 := Nat.le_trans (Nat.one_le_two_pow) h
      have h2 : 2 ^ exponent (doubled P) 4 ≤ doubled P / 4 := by
        have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).1 h1
        omega
      have h3 : 2 ^ 1587 ≤ 2 ^ exponent (doubled P) 4 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hpair : (roundPair (doubled P) 4).2 ≤ 2045 := by unfold roundPair; simp only; split <;> simp only <;> omega
  have hc := roundPair_canonical (N := doubled P) (D := 4) (by decide) hpair
  have hch : chosen (doubled P) 4 = (roundPair (doubled P) 4).1 * 2 ^ (roundPair (doubled P) 4).2 := by
    unfold chosen
    rw [show Nat.ble (roundPair (doubled P) 4).2 2045 = true by rw [Nat.ble_eq]; exact hpair]
  rw [rootOf_eq, hch]
  unfold round
  generalize roundPair (doubled P) 4 = r at *
  obtain ⟨m, e⟩ := r
  simp only at hc hch ⊢
  split
  · cases m with
    | zero => show NumberView.real 0 = _; rw [Nat.zero_mul, ofUnits_zero]
    | succ m => rfl
  · next h => rw [hc] at h; cases h

/-- spec 012 FR1, FR2: the square root of a Number is the finite Number nearest to the root of its value. -/
theorem view_sqrt {x : Binary64} {q : Rat} (hx : x.view = .real q) (hq : 0 ≤ q) :
    ∃ r, (sqrt x).view = .real r ∧ 0 ≤ r ∧ ∀ c, IsFinite c → 0 ≤ c →
      (r < c → 4 * q ≤ (r + c) * (r + c)) ∧ (c < r → (r + c) * (r + c) ≤ 4 * q) := by
  cases x with
  | nan => cases hx
  | inf s => cases s <;> cases hx
  | finite neg m e h =>
    cases m with
    | zero =>
      cases neg with
      | true => cases hx
      | false =>
        cases hx
        refine ⟨0, rfl, Rat.le_refl, fun c _ hc => ⟨fun _ => ?_, fun h => absurd h (Rat.not_lt.2 hc)⟩⟩
        rw [Rat.zero_add, Rat.mul_zero]
        exact Rat.mul_nonneg hc hc
    | succ m =>
      cases neg with
      | true =>
        exfalso
        have hv : valueOf true (m + 1) e = q := by cases hx; rfl
        rw [valueOf_eq, ofUnits_true, ofUnits_false] at hv
        have : 0 < (((m + 1) * 2 ^ e : Nat) : Rat) * unit :=
          Rat.mul_pos (Rat.natCast_pos.2 (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _))) unit_pos
        grind
      | false =>
        have hv : ofUnits false ((m + 1) * 2 ^ e) = q := by cases hx; rfl
        obtain ⟨hm, he, _⟩ := canonical_iff.1 h
        have hP : (m + 1) * 2 ^ (e + 1074) < 2 ^ 3172 := by
          have h1 : (m + 1) * 2 ^ (e + 1074) < 2 ^ 53 * 2 ^ (e + 1074) := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
          rw [← Nat.pow_add] at h1
          exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
        refine ⟨_, view_rootOf hP, ?_, fun c hc hc0 => ?_⟩
        · rw [ofUnits_false]
          exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt unit_pos)
        · obtain ⟨neg, A, hA, rfl⟩ := candidate_iff.1 (.inl hc)
          -- A candidate that is not negative is a magnitude.
          obtain ⟨A, hA, hcA⟩ : ∃ B, Magnitude B ∧ ofUnits neg A = ofUnits false B := by
            cases neg with
            | false => exact ⟨A, hA, rfl⟩
            | true =>
              rw [ofUnits_true] at hc0 ⊢
              have h0 : 0 ≤ ofUnits false A := by
                rw [ofUnits_false]; exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt unit_pos)
              have h1 : ofUnits false A = 0 := by grind
              exact ⟨0, .inl ⟨0, 0, rfl, rfl⟩, by rw [h1, ofUnits_zero]; rfl⟩
          have hs := sqrt_closest (P := (m + 1) * 2 ^ (e + 1074)) hA
          rw [hcA, ← hv, four_mul, sq_add]
          rw [show (m + 1) * 2 ^ e * 2 ^ 1074 = (m + 1) * 2 ^ (e + 1074) by rw [Nat.mul_assoc, ← Nat.pow_add]]
          generalize chosen (doubled ((m + 1) * 2 ^ (e + 1074))) 4 = C at *
          rw [ofUnits_false, ofUnits_false, natCast_mul_le unit_sq_pos, natCast_mul_le unit_sq_pos]
          constructor
          · intro h
            refine hs.1 (Nat.lt_of_not_le fun h' => ?_)
            exact absurd ((natCast_mul_le unit_pos).2 h') (Rat.not_le.2 h)
          · intro h
            refine hs.2 (Nat.lt_of_not_le fun h' => ?_)
            exact absurd ((natCast_mul_le unit_pos).2 h') (Rat.not_le.2 h)

/-- The significand and the exponent of a finite Number. -/
def parts : Binary64 → Nat × Nat
  | .finite _ m e _ => (m, e)
  | _ => (0, 0)

/-- spec 012 FR1: roots that are Numbers, the root of 2, the smallest Number and the largest one. -/
example : sqrt (ofRat 9) = ofRat 3 ∧ sqrt (ofRat (mkRat 1 4)) = ofRat (mkRat 1 2) ∧ sqrt (zero true) = zero true ∧
    parts (sqrt (ofRat 2)) = (0x16A09E667F3BCD, 1022) ∧ parts (sqrt (.finite false 1 0 rfl)) = (2 ^ 52, 485) ∧
    parts (sqrt (.finite false (2 ^ 53 - 1) 2045 rfl)) = (2 ^ 53 - 1, 1533) ∧ sqrt (ofRat (-1)) = .nan := by
  decide +kernel

end EcmaEngine.Binary64
