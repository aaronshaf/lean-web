import EcmaEngine.Binary64.Digits
import EcmaEngine.Binary64.Laws
import EcmaEngine.Binary64.Unique

/-!
# The search for digits finds the shortest

`digits_spec` states step 5 of Number::toString (§6.1.6.1.20) of `Binary64.digits`: the digits round to the
Number, and no fewer digits do (spec 012 FR4).

Why the search is right: the values that round to _x_ have no gaps (`numberValueFor_between`). So if any
number of _k_ digits rounds to _x_, then so does the nearest one below _x_ or the nearest one above. And 55
digits are always enough, because the nearest one below is then closer to _x_ than half of the distance to
the Number before.
-/

namespace EcmaEngine.Binary64

open Ecma

set_option exponentiation.threshold 2100

/-! ## Powers of the radix -/

section Powers
variable {b : Nat} (hb : 2 ≤ b)
include hb

theorem radix_pos : (0 : Rat) < (b : Rat) := Rat.natCast_pos.2 (by omega)

theorem radix_ne : (b : Rat) ≠ 0 := Rat.ne_of_gt (radix_pos hb)

theorem pw_pos (p : Int) : (0 : Rat) < (b : Rat) ^ p := Rat.zpow_pos (radix_pos hb)

theorem pw_add (i j : Int) : (b : Rat) ^ (i + j) = (b : Rat) ^ i * (b : Rat) ^ j :=
  Rat.zpow_add (radix_ne hb) i j

omit hb in
theorem pw_nat (t : Nat) : (b : Rat) ^ (t : Int) = ((b ^ t : Nat) : Rat) := by
  rw [Rat.zpow_natCast, Rat.natCast_pow]

theorem pw_le {i j : Int} (h : i ≤ j) : (b : Rat) ^ i ≤ (b : Rat) ^ j := by
  obtain ⟨t, rfl⟩ : ∃ t : Nat, j = i + t := ⟨(j - i).toNat, by omega⟩
  rw [pw_add hb, pw_nat]
  have h1 : (1 : Rat) ≤ ((b ^ t : Nat) : Rat) := by
    have : 1 ≤ b ^ t := Nat.pow_pos (by omega)
    exact_mod_cast this
  have h2 := pw_pos hb i
  have h3 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt h2)
  rwa [Rat.mul_one] at h3

theorem lt_of_pw_lt {i j : Int} (h : (b : Rat) ^ i < (b : Rat) ^ j) : i < j := by
  rcases Int.lt_or_le i j with h' | h'
  · exact h'
  · exact absurd h (Rat.not_lt.2 (pw_le hb h'))

end Powers

/-- Fractions compare as their cross products do. -/
theorem frac_le {a c : Rat} {d e : Rat} (hd : 0 < d) (he : 0 < e) :
    a * d⁻¹ ≤ c * e⁻¹ ↔ a * e ≤ c * d := by
  have h1 := Rat.mul_inv_cancel d (Rat.ne_of_gt hd)
  have h2 := Rat.mul_inv_cancel e (Rat.ne_of_gt he)
  have hde := Rat.mul_pos hd he
  have e1 : a * d⁻¹ * (d * e) = a * e := by grind
  have e2 : c * e⁻¹ * (d * e) = c * d := by grind
  constructor
  · intro h
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hde)
    rwa [e1, e2] at this
  · intro h
    refine Rat.le_of_mul_le_mul_right (c := d * e) ?_ hde
    rwa [e1, e2]

theorem frac_lt {a c : Rat} {d e : Rat} (hd : 0 < d) (he : 0 < e) :
    a * d⁻¹ < c * e⁻¹ ↔ a * e < c * d := by
  rw [← Rat.not_le, ← Rat.not_le, frac_le he hd]

/-! ## Where the first digit is -/

/-- What `digitsWith` asks of its powers of `b`: `n` is below the square of the greatest, and each one below the square of the
next. The last one is the radix itself, so a number below it has one digit. -/
inductive Halves (b : Nat) : (n : Nat) → List (Nat × Nat) → Prop where
  | nil {n} (h : n < b) : Halves b n []
  | cons {n p k ps} (hp : p = b ^ k) (hk : 1 ≤ k) (h : n < p * p) (hps : ∀ m, m < p → Halves b m ps) : Halves b n ((p, k) :: ps)

theorem digitsWith_spec {b : Nat} (hb : 2 ≤ b) : ∀ {ps : List (Nat × Nat)} {n acc : Nat}, 0 < n → Halves b n ps →
    ∃ c, digitsWith ps n acc = acc + (c + 1) ∧ b ^ c ≤ n ∧ n < b ^ (c + 1)
  | [], n, acc, hn, h => by
    cases h with
    | nil h => exact ⟨0, rfl, hn, by rwa [Nat.zero_add, Nat.pow_one]⟩
  | (p, k) :: ps, n, acc, hn, h => by
    cases h with
    | cons hp hk h hps =>
      unfold digitsWith
      split
      · next hle =>
        rw [Nat.ble_eq] at hle
        have hpos : 0 < p := hp ▸ Nat.pow_pos (by omega)
        have hq : 0 < n / p := Nat.div_pos hle hpos
        have hlt : n / p < p := (Nat.div_lt_iff_lt_mul hpos).2 h
        obtain ⟨c, h1, h2, h3⟩ := digitsWith_spec hb (acc := acc + k) hq (hps _ hlt)
        refine ⟨c + k, by show digitsWith ps (n / p) (acc + k) = _; omega, ?_, ?_⟩
        · rw [Nat.pow_add, ← hp]
          exact (Nat.le_div_iff_mul_le hpos).1 h2
        · rw [show c + k + 1 = c + 1 + k by omega, Nat.pow_add, ← hp]
          exact (Nat.div_lt_iff_lt_mul hpos).1 h3
      · next hle =>
        have hlt : n < p := Nat.lt_of_not_le fun h' => by rw [← Nat.ble_eq] at h'; rw [h'] at hle; cases hle
        exact digitsWith_spec hb hn (hps n hlt)

/-- `squares` goes on from the powers below `p`, until one is above `n`. -/
theorem squares_spec {b n : Nat} (hb : 2 ≤ b) : ∀ {fuel p k : Nat} {acc : List (Nat × Nat)}, p = b ^ k → 1 ≤ k →
    n < b ^ (k * 2 ^ fuel) → (∀ m, m < p → Halves b m acc) → Halves b n (squares n fuel p k acc)
  | 0, p, k, acc, hp, hk, hn, h => h n (by simpa [hp] using hn)
  | fuel + 1, p, k, acc, hp, hk, hn, h => by
    unfold squares
    split
    · refine squares_spec hb (k := k + k) (by show p * p = _; rw [hp, ← Nat.pow_add]) (by omega) ?_ fun m hm => .cons hp hk hm h
      rwa [show (k + k) * 2 ^ fuel = k * 2 ^ (fuel + 1) by rw [Nat.pow_succ]; grind]
    · next hle => exact h n (Nat.lt_of_not_le fun h' => by rw [← Nat.ble_eq] at h'; rw [h'] at hle; cases hle)

/-- spec 012 FR4 (§6.1.6.1.20, step 5): a positive number has the number of digits that says between which powers of the radix it is. -/
theorem digitCount_spec {b n : Nat} (hb : 2 ≤ b) (hn : 0 < n) :
    1 ≤ digitCount b n ∧ b ^ (digitCount b n - 1) ≤ n ∧ n < b ^ digitCount b n := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hfuel : n + 1 < b ^ (1 * 2 ^ (log2 (n + 1) + 1)) := by
    rw [log2_eq, Nat.one_mul]
    calc n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
      _ ≤ b ^ (Nat.log2 (n + 1) + 1) := Nat.pow_le_pow_left hb _
      _ ≤ b ^ 2 ^ (Nat.log2 (n + 1) + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨c, h1, h2, h3⟩ := digitsWith_spec hb (acc := 0) (Nat.succ_pos n)
    (squares_spec hb (Nat.pow_one b).symm (Nat.le_refl 1) hfuel fun m hm => .nil hm)
  rw [Nat.zero_add] at h1
  rw [show digitCount b (n + 1) = c + 1 from h1]
  exact ⟨by omega, h2, h3⟩

/-- `scale` says between which powers of the radix a positive fraction is. -/
theorem scale_spec {b N D : Nat} (hb : 2 ≤ b) (hN : 0 < N) (hD : 0 < D) :
    (b : Rat) ^ (scale b N D - 1) ≤ (N : Rat) * (D : Rat)⁻¹ ∧
      (N : Rat) * (D : Rat)⁻¹ < (b : Rat) ^ scale b N D := by
  have hD' : (0 : Rat) < (D : Rat) := Rat.natCast_pos.2 hD
  have one : (0 : Rat) < 1 := by decide
  have inv_one : (1 : Rat)⁻¹ = 1 := Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1)
  unfold scale
  generalize hq : Nat.div N D = q
  have hq : N / D = q := hq
  have hmod := Nat.div_add_mod N D
  have hlt := Nat.mod_lt N hD
  rw [hq] at hmod
  cases q with
  | zero =>
    have hND : N < D := by rw [Nat.mul_zero, Nat.zero_add] at hmod; omega
    obtain ⟨h1, h2, h3⟩ := digitCount_spec hb (Nat.div_pos (show N ≤ D - 1 by omega) hN)
    have h2 := (Nat.le_div_iff_mul_le hN).1 h2
    have h3 := (Nat.div_lt_iff_lt_mul hN).1 h3
    show (b : Rat) ^ (1 - Int.ofNat (digitCount b ((D - 1) / N)) - 1) ≤ _ ∧ _ < (b : Rat) ^ (1 - Int.ofNat (digitCount b ((D - 1) / N)))
    generalize digitCount b ((D - 1) / N) = i at *
    obtain ⟨i, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h2
    replace h3 : D ≤ N * b ^ (i + 1) := by rw [Nat.mul_comm]; omega
    replace h2 : N * b ^ i < D := by rw [Nat.mul_comm]; omega
    -- `b ^ -t` is `1 / b ^ t`
    have neg : ∀ t : Nat, (b : Rat) ^ (-(t : Int)) = 1 * ((b ^ t : Nat) : Rat)⁻¹ := by
      intro t; rw [Rat.zpow_neg, pw_nat, Rat.one_mul]
    have pos : ∀ t : Nat, (0 : Rat) < ((b ^ t : Nat) : Rat) := fun t =>
      Rat.natCast_pos.2 (Nat.pow_pos (by omega))
    constructor
    · rw [show (1 - Int.ofNat (i + 1) - 1 : Int) = -((i + 1 : Nat) : Int) by
        simp only [Int.ofNat_eq_natCast]; omega, neg, frac_le (pos _) hD', Rat.one_mul]
      exact_mod_cast h3
    · rw [show (1 - Int.ofNat (i + 1) : Int) = -((i : Nat) : Int) by
        simp only [Int.ofNat_eq_natCast]; omega, neg, frac_lt hD' (pos _), Rat.one_mul]
      exact_mod_cast h2
  | succ q =>
    show (b : Rat) ^ (Int.ofNat (digitCount b (q + 1)) - 1) ≤ _ ∧ _ < (b : Rat) ^ Int.ofNat (digitCount b (q + 1))
    obtain ⟨h1, h2, h3⟩ := digitCount_spec hb (n := q + 1) (by omega)
    generalize digitCount b (q + 1) = c at *
    constructor
    · rw [show (Int.ofNat c - 1 : Int) = ((c - 1 : Nat) : Int) by
        simp only [Int.ofNat_eq_natCast]; omega, pw_nat]
      have h4 : b ^ (c - 1) * D ≤ N := by
        have := Nat.mul_le_mul_right D h2
        rw [Nat.mul_comm] at hmod
        omega
      have h5 : ((b ^ (c - 1) : Nat) : Rat) * (1 : Rat)⁻¹ ≤ (N : Rat) * (D : Rat)⁻¹ := by
        rw [frac_le one hD', Rat.mul_one]
        exact_mod_cast h4
      rwa [inv_one, Rat.mul_one] at h5
    · rw [show (Int.ofNat c : Int) = (c : Int) from rfl, pw_nat]
      have h4 : N < b ^ c * D := by
        have := Nat.mul_le_mul_right D (show q + 1 + 1 ≤ b ^ c from h3)
        rw [Nat.succ_mul] at this
        rw [Nat.mul_comm] at hmod
        omega
      have h5 : (N : Rat) * (D : Rat)⁻¹ < ((b ^ c : Nat) : Rat) * (1 : Rat)⁻¹ := by
        rw [frac_lt hD' one, Rat.mul_one]
        exact_mod_cast h4
      rwa [inv_one, Rat.mul_one] at h5

/-! ## The neighbours with k digits -/

theorem powerFraction_spec {b : Nat} (hb : 2 ≤ b) (p : Int) :
    0 < (powerFraction b p).1 ∧ 0 < (powerFraction b p).2 ∧
      ((powerFraction b p).1 : Rat) * ((powerFraction b p).2 : Rat)⁻¹ = (b : Rat) ^ p := by
  have inv_one : ((1 : Nat) : Rat)⁻¹ = 1 := Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1)
  cases p with
  | ofNat p =>
    refine ⟨Nat.pow_pos (by omega), Nat.one_pos, ?_⟩
    show ((b ^ p : Nat) : Rat) * ((1 : Nat) : Rat)⁻¹ = _
    rw [inv_one, Rat.mul_one]
    exact (pw_nat p).symm
  | negSucc p =>
    refine ⟨Nat.one_pos, Nat.pow_pos (by omega), ?_⟩
    show ((1 : Nat) : Rat) * ((b ^ (p + 1) : Nat) : Rat)⁻¹ = _
    rw [← pw_nat, show Int.negSucc p = -((p + 1 : Nat) : Int) from rfl, Rat.zpow_neg]
    exact Rat.one_mul _

/-- The quotient is the largest whole number of `up / down` in `N / D`. -/
theorem floor_spec {N D up down : Nat} (hD : 0 < D) (hup : 0 < up) (hdown : 0 < down) :
    ((N * down / (D * up) : Nat) : Rat) * ((up : Rat) * (down : Rat)⁻¹) ≤ (N : Rat) * (D : Rat)⁻¹ ∧
      (N : Rat) * (D : Rat)⁻¹ <
        ((N * down / (D * up) + 1 : Nat) : Rat) * ((up : Rat) * (down : Rat)⁻¹) := by
  have hD' : (0 : Rat) < (D : Rat) := Rat.natCast_pos.2 hD
  have hdown' : (0 : Rat) < (down : Rat) := Rat.natCast_pos.2 hdown
  have hmul : 0 < D * up := Nat.mul_pos hD hup
  have hmod := Nat.div_add_mod (N * down) (D * up)
  have hlt := Nat.mod_lt (N * down) hmul
  generalize N * down / (D * up) = s at *
  constructor
  · rw [← Rat.mul_assoc, frac_le hdown' hD']
    have : s * up * D ≤ N * down := by
      have : D * up * s = s * up * D := by
        rw [Nat.mul_comm (D * up) s, Nat.mul_comm D up, Nat.mul_assoc]
      omega
    exact_mod_cast this
  · rw [← Rat.mul_assoc, frac_lt hD' hdown']
    have : N * down < (s + 1) * up * D := by
      have : (s + 1) * up * D = D * up * s + D * up := by
        rw [Nat.mul_assoc, Nat.mul_comm up D, Nat.succ_mul, Nat.mul_comm s]
      omega
    exact_mod_cast this

/-! ## Rounding a number of digits -/

/-- `roundsTo` decides whether a fraction of units rounds to a Number that is not negative. -/
theorem roundsTo_fraction {m e A D : Nat} (h : canonical m e = true) (hD : 0 < D) :
    roundsTo m e A D = true ↔ NumberValueFor (fraction false A D) (view (.finite false m e h)) := by
  have hr := round_spec (neg := false) (N := A) (D := D) hD (by simp)
  have round_eq : round false A D = .finite false m e h ↔ roundPair A D = (m, e) := by
    unfold round
    generalize roundPair A D = p
    obtain ⟨m', e'⟩ := p
    simp only [Prod.mk.injEq]
    split
    · simp
    · next hc =>
      constructor
      · intro h; cases h
      · rintro ⟨rfl, rfl⟩; rw [h] at hc; cases hc
  have pair_eq : roundsTo m e A D = true ↔ roundPair A D = (m, e) := by
    unfold roundsTo
    generalize roundPair A D = p
    obtain ⟨m', e'⟩ := p
    simp only [Bool.and_eq_true, Nat.beq_eq, Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  rw [pair_eq, ← round_eq]
  constructor
  · intro h'; rw [← h']; exact hr
  · intro h'; exact view_inj (numberValueFor_unique hr h')

theorem fraction_units {A u D : Nat} (hu : (u : Rat) * unit = 1) :
    fraction false (A * u) D = (A : Rat) * (D : Rat)⁻¹ := by
  show ((A * u : Nat) : Rat) * (unit * (D : Rat)⁻¹) = _
  rw [Rat.natCast_mul]
  grind

theorem one_unit : (one : Rat) * unit = 1 := mul_unit_two_pow

/-- `fits` decides whether `t * up / down` rounds to a Number. -/
theorem fits_iff {m e t up down : Nat} (h : canonical m e = true) (hdown : 0 < down) :
    fits m e t up down = true ↔
      NumberValueFor ((t : Rat) * ((up : Rat) * (down : Rat)⁻¹)) (view (.finite false m e h)) := by
  unfold fits
  rw [roundsTo_fraction h hdown, fraction_units one_unit, Rat.natCast_mul, Rat.mul_assoc]

/-! ## One step of the search -/

/-- The whole number of `radix ^ (n - k)` in a value whose first digit is where `n` says has `k` digits. -/
theorem digits_of_floor {b k s : Nat} {n : Int} {q : Rat} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hlow : (b : Rat) ^ (n - 1) ≤ q) (hhigh : q < (b : Rat) ^ n)
    (h4 : (s : Rat) * (b : Rat) ^ (n - k) ≤ q) (h5 : q < ((s + 1 : Nat) : Rat) * (b : Rat) ^ (n - k)) :
    b ^ (k - 1) ≤ s ∧ s < b ^ k := by
  have hp := pw_pos hb (n - k)
  have split1 : (b : Rat) ^ (n - 1) = ((b ^ (k - 1) : Nat) : Rat) * (b : Rat) ^ (n - k) := by
    rw [← pw_nat, ← pw_add hb]; congr 1; omega
  have split2 : (b : Rat) ^ n = ((b ^ k : Nat) : Rat) * (b : Rat) ^ (n - k) := by
    rw [← pw_nat, ← pw_add hb]; congr 1; omega
  rw [split1] at hlow
  rw [split2] at hhigh
  generalize (b : Rat) ^ (n - k) = p at *
  have h6 : ((b ^ (k - 1) : Nat) : Rat) < ((s + 1 : Nat) : Rat) :=
    (Rat.mul_lt_mul_right hp).1 (Std.lt_of_le_of_lt hlow h5)
  have h7 : ((s : Nat) : Rat) < ((b ^ k : Nat) : Rat) :=
    (Rat.mul_lt_mul_right hp).1 (Std.lt_of_le_of_lt h4 hhigh)
  exact ⟨Nat.le_of_lt_succ (Rat.natCast_lt_natCast.1 h6), Rat.natCast_lt_natCast.1 h7⟩

/-- An answer is the digits of `s` or of `s + 1`, whichever satisfies `P`, and there is none when neither
does. -/
def Picked (P : Nat → Prop) (radix : Nat) (n : Int) (k s : Nat) : Option (Int × Nat × Nat) → Prop
  | some a => ∃ t, (t = s ∨ t = s + 1) ∧ a = digitsFor radix n k t ∧ P t
  | none => ¬ P s ∧ ¬ P (s + 1)

/-- What `pick` answers, from whether the two neighbours fit. -/
theorem pick_spec {fits : Nat → Bool} {P : Nat → Prop} {radix k s r den : Nat} {n : Int}
    (h : ∀ t, fits t = true ↔ P t) : Picked P radix n k s (pick fits radix n k s r den) := by
  have no : ∀ {t}, fits t = false → ¬ P t := fun h1 h2 => by rw [(h _).2 h2] at h1; cases h1
  unfold pick
  cases hl : fits s <;> cases hh : fits (s + 1) <;> simp only [Picked]
  · exact ⟨no hl, no hh⟩
  · exact ⟨s + 1, .inr rfl, rfl, (h _).1 hh⟩
  · exact ⟨s, .inl rfl, rfl, (h _).1 hl⟩
  · unfold nearer
    split
    · exact ⟨s, .inl rfl, rfl, (h _).1 hl⟩
    · exact ⟨s + 1, .inr rfl, rfl, (h _).1 hh⟩

-- Equations to rewrite with: unfolding these under a `match` would make the kernel compute with the
-- numbers in them.
theorem tryDigits_eq (b m e N D : Nat) (n : Int) (k : Nat) :
    tryDigits b m e N D n k = tryWith b m e N D n k (powerFraction b (n - (k : Int))) := rfl

theorem tryWith_eq (b m e N D : Nat) (n : Int) (k up down : Nat) :
    tryWith b m e N D n k (up, down) = pick (fun t => fits m e t up down) b n k
      (N * down / (D * up)) (N * down % (D * up)) (D * up) := rfl

/-- What the search looks at for `k` digits: `s` and `s + 1`, the whole numbers of `radix ^ (n - k)` around
`N / D`. `s` has `k` digits. -/
theorem try_spec {b N D m e : Nat} {n : Int} (h : canonical m e = true) (hb : 2 ≤ b) (hD : 0 < D)
    (hlow : (b : Rat) ^ (n - 1) ≤ (N : Rat) * (D : Rat)⁻¹)
    (hhigh : (N : Rat) * (D : Rat)⁻¹ < (b : Rat) ^ n) {k : Nat} (hk : 1 ≤ k)
    {answer : Option (Int × Nat × Nat)} (ha : tryDigits b m e N D n k = answer) :
    ∃ s : Nat, (s : Rat) * (b : Rat) ^ (n - k) ≤ (N : Rat) * (D : Rat)⁻¹ ∧
      (N : Rat) * (D : Rat)⁻¹ < ((s + 1 : Nat) : Rat) * (b : Rat) ^ (n - k) ∧
      b ^ (k - 1) ≤ s ∧ s < b ^ k ∧
      Picked (fun t => NumberValueFor ((t : Rat) * (b : Rat) ^ (n - k)) (view (.finite false m e h)))
        b n k s answer := by
  have hf := powerFraction_spec hb (n - k)
  rw [tryDigits_eq] at ha
  generalize powerFraction b (n - k) = f at hf ha
  obtain ⟨up, down⟩ := f
  obtain ⟨h1, h2, h3⟩ := hf
  simp only at h1 h2 h3
  have hfit : ∀ t, fits m e t up down = true ↔
      NumberValueFor ((t : Rat) * (b : Rat) ^ (n - k)) (view (.finite false m e h)) := by
    intro t; rw [← h3]; exact fits_iff h h2
  obtain ⟨h4, h5⟩ := floor_spec (N := N) hD h1 h2
  rw [h3] at h4 h5
  obtain ⟨s1, s2⟩ := digits_of_floor hb hk hlow hhigh h4 h5
  rw [tryWith_eq] at ha
  refine ⟨N * down / (D * up), h4, h5, s1, s2, ?_⟩
  rw [← ha]
  exact pick_spec hfit

/-! ## The whole search -/

/-- The digits an answer stands for. -/
theorem digitsFor_spec {b k t : Nat} {n : Int} {v : NumberView} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (h1 : b ^ (k - 1) ≤ t) (h2 : t ≤ b ^ k) (h : NumberValueFor ((t : Rat) * (b : Rat) ^ (n - k)) v) :
    Digits v b (digitsFor b n k t).1 (digitsFor b n k t).2.1 (digitsFor b n k t).2.2 ∧
      (digitsFor b n k t).2.1 = k := by
  unfold digitsFor
  split
  · next heq =>
    rw [Nat.beq_eq] at heq
    subst heq
    refine ⟨⟨hk, Nat.le_refl _, Nat.pow_lt_pow_right (by omega) (Nat.sub_lt hk Nat.one_pos), ?_⟩, rfl⟩
    have : ((b ^ (k - 1) : Nat) : Rat) * (b : Rat) ^ (n + 1 - k) =
        ((b ^ k : Nat) : Rat) * (b : Rat) ^ (n - k) := by
      rw [← pw_nat, ← pw_nat, ← pw_add hb, ← pw_add hb]; congr 1; omega
    simp only
    rw [this]; exact h
  · next hne =>
    have hne : t ≠ b ^ k := by intro h; rw [← Nat.beq_eq, hne] at h; cases h
    exact ⟨⟨hk, h1, show t < b ^ k by omega, h⟩, rfl⟩

/-- When neither neighbour with `k` digits rounds to a positive Number, no number of `k` digits does. -/
theorem no_digits {b N D k s : Nat} {n : Int} {x : Rat} (hb : 2 ≤ b) (hx : 0 < x)
    (hround : NumberValueFor ((N : Rat) * (D : Rat)⁻¹) (.real x))
    (hlow : (b : Rat) ^ (n - 1) ≤ (N : Rat) * (D : Rat)⁻¹)
    (hhigh : (N : Rat) * (D : Rat)⁻¹ < (b : Rat) ^ n)
    (h1 : (s : Rat) * (b : Rat) ^ (n - k) ≤ (N : Rat) * (D : Rat)⁻¹)
    (h2 : (N : Rat) * (D : Rat)⁻¹ < ((s + 1 : Nat) : Rat) * (b : Rat) ^ (n - k))
    (h3 : b ^ (k - 1) ≤ s) (h4 : s < b ^ k)
    (h5 : ¬ NumberValueFor ((s : Rat) * (b : Rat) ^ (n - k)) (.real x))
    (h6 : ¬ NumberValueFor (((s + 1 : Nat) : Rat) * (b : Rat) ^ (n - k)) (.real x)) {n' : Int} {s' : Nat}
    (h : Digits (.real x) b n' k s') : False := by
  obtain ⟨hk, h7, h8, h9⟩ := h
  generalize (N : Rat) * (D : Rat)⁻¹ = q at *
  have hp := pw_pos hb (n - k)
  have hp' := pw_pos hb (n' - k)
  -- where the first digit of the other number is
  have low' : (b : Rat) ^ (n' - 1) ≤ (s' : Rat) * (b : Rat) ^ (n' - k) := by
    have : (b : Rat) ^ (n' - 1) = ((b ^ (k - 1) : Nat) : Rat) * (b : Rat) ^ (n' - k) := by
      rw [← pw_nat, ← pw_add hb]; congr 1; omega
    rw [this]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h7) (Rat.le_of_lt hp')
  have high' : (s' : Rat) * (b : Rat) ^ (n' - k) < (b : Rat) ^ n' := by
    have : (b : Rat) ^ n' = ((b ^ k : Nat) : Rat) * (b : Rat) ^ (n' - k) := by
      rw [← pw_nat, ← pw_add hb]; congr 1; omega
    rw [this, Rat.mul_lt_mul_right hp']
    exact Rat.natCast_lt_natCast.2 h8
  have base : (b : Rat) ^ (n - 1) ≤ (s : Rat) * (b : Rat) ^ (n - k) := by
    have : (b : Rat) ^ (n - 1) = ((b ^ (k - 1) : Nat) : Rat) * (b : Rat) ^ (n - k) := by
      rw [← pw_nat, ← pw_add hb]; congr 1; omega
    rw [this]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h3) (Rat.le_of_lt hp)
  have top : ((s + 1 : Nat) : Rat) * (b : Rat) ^ (n - k) ≤ (b : Rat) ^ n := by
    have : (b : Rat) ^ n = ((b ^ k : Nat) : Rat) * (b : Rat) ^ (n - k) := by
      rw [← pw_nat, ← pw_add hb]; congr 1; omega
    rw [this]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h4) (Rat.le_of_lt hp)
  rcases Rat.le_total (a := (s' : Rat) * (b : Rat) ^ (n' - k)) (b := q) with hle | hle
  · -- below the value: then not above the neighbour below
    have hn : n' ≤ n := by
      have := lt_of_pw_lt hb (Std.lt_of_le_of_lt (Rat.le_trans low' hle) hhigh)
      omega
    refine h5 (numberValueFor_between hx h9 hround ?_ h1)
    rcases Int.lt_or_eq_of_le hn with hlt | rfl
    · exact Rat.le_trans (Rat.le_of_lt high') (Rat.le_trans (pw_le hb (by omega)) base)
    · have : (s' : Rat) < ((s + 1 : Nat) : Rat) :=
        (Rat.mul_lt_mul_right hp).1 (Std.lt_of_le_of_lt hle h2)
      have := Rat.natCast_lt_natCast.1 this
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by omega)) (Rat.le_of_lt hp)
  · -- above the value: then not below the neighbour above
    have hn : n ≤ n' := by
      have := lt_of_pw_lt hb (Std.lt_of_le_of_lt (Rat.le_trans hlow hle) high')
      omega
    refine h6 (numberValueFor_between hx hround h9 (Rat.le_of_lt h2) ?_)
    rcases Int.lt_or_eq_of_le hn with hlt | rfl
    · exact Rat.le_trans top (Rat.le_trans (pw_le hb (by omega)) low')
    · have hs : s ≤ s' := by
        have : (s : Rat) ≤ (s' : Rat) := Rat.le_of_mul_le_mul_right (Rat.le_trans h1 hle) hp
        exact Rat.natCast_le_natCast.1 this
      rcases Nat.lt_or_eq_of_le hs with hs | rfl
      · exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hs) (Rat.le_of_lt hp)
      · -- the value is the neighbour below itself, which does not round to `x`
        exact absurd h9 h5

/-- The Number after `x` at a distance `2 ^ e` or more: what lies closer below `x` than `x / 2 ^ 54` rounds to
`x`. -/
theorem close_below {m e : Nat} {v : Rat} (h : canonical m e = true) (hm : 0 < m)
    (h1 : v ≤ ofUnits false (m * 2 ^ e)) (h2 : (ofUnits false (m * 2 ^ e) - v) * 2 ^ 54 <
      ofUnits false (m * 2 ^ e)) : NumberValueFor v (view (.finite false m e h)) := by
  obtain ⟨m, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  rw [view_succ, valueOf_eq]
  have hA : Magnitude ((m + 1) * 2 ^ e) := .inl ⟨_, _, h, rfl⟩
  have hApos : 0 < (m + 1) * 2 ^ e := Nat.mul_pos hm (Nat.two_pow_pos e)
  have hu := unit_pos
  generalize hx : ofUnits false ((m + 1) * 2 ^ e) = x at *
  have hxA : x = (((m + 1) * 2 ^ e : Nat) : Rat) * unit := hx.symm
  -- another candidate is above `x`, or below it by more than twice the distance from `v` to `x`
  have far : ∀ r, Candidate r → r ≠ x → x < r ∨ 2 * (x - v) < x - r := by
    intro r hr hne
    obtain ⟨neg, B, hB, rfl⟩ := candidate_iff.1 hr
    cases neg with
    | true =>
      right
      have : ofUnits true B ≤ 0 := by
        rw [ofUnits_true]
        have : (0 : Rat) ≤ ofUnits false B :=
          Rat.mul_nonneg (Rat.intCast_nonneg.2 (Int.natCast_nonneg B)) (Rat.le_of_lt hu)
        grind
      have hxpos : 0 < x := by
        rw [hxA]; exact Rat.mul_pos (Rat.natCast_pos.2 hApos) hu
      have : (2 : Rat) ^ 54 = 18014398509481984 := by decide +kernel
      grind
    | false =>
      have hrB : ofUnits false B = ((B : Nat) : Rat) * unit := rfl
      rcases Nat.lt_trichotomy B ((m + 1) * 2 ^ e) with hlt | heq | hgt
      · right
        -- the magnitude after `B` is at most this one, so their distance is at least this one / 2^53
        have gap : (m + 1) * 2 ^ e ≤ ((m + 1) * 2 ^ e - B) * 2 ^ 53 := by
          rcases hB with ⟨mB, eB, hcB, rfl⟩ | rfl
          · have h3 := magnitude_gap hcB hA hlt
            obtain ⟨h4, _, _⟩ := canonical_iff.1 hcB
            have h5 : (mB + 1) * 2 ^ eB = mB * 2 ^ eB + 2 ^ eB := Nat.succ_mul ..
            have h6 : mB * 2 ^ eB ≤ (2 ^ 53 - 1) * 2 ^ eB := Nat.mul_le_mul_right _ (by omega)
            generalize (m + 1) * 2 ^ e = A at *
            generalize mB * 2 ^ eB = B at *
            generalize 2 ^ eB = w at *
            omega
          · have := finite_lt h; omega
        have hsub : (((m + 1) * 2 ^ e - B : Nat) : Rat) =
            (((m + 1) * 2 ^ e : Nat) : Rat) - (B : Rat) := by
          have : (((m + 1) * 2 ^ e - B : Nat) : Rat) + (B : Rat) = (((m + 1) * 2 ^ e : Nat) : Rat) := by
            rw [← Rat.natCast_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
          grind
        have gap' : (((m + 1) * 2 ^ e : Nat) : Rat) ≤
            ((((m + 1) * 2 ^ e : Nat) : Rat) - (B : Rat)) * 9007199254740992 := by
          rw [← hsub]
          exact_mod_cast gap
        have gap'' := Rat.mul_le_mul_of_nonneg_right gap' (Rat.le_of_lt hu)
        have : (2 : Rat) ^ 54 = 18014398509481984 := by decide +kernel
        rw [hrB]
        generalize (((m + 1) * 2 ^ e : Nat) : Rat) = a at *
        generalize ((B : Nat) : Rat) = c at *
        grind
      · exact absurd (by rw [hrB, heq]; exact hxA.symm) hne
      · left
        rw [hxA, hrB, Rat.mul_lt_mul_right hu]
        exact Rat.natCast_lt_natCast.2 hgt
  refine ⟨x, ⟨candidate_iff.2 ⟨false, _, hA, hx.symm⟩, ?_, ?_⟩, ?_⟩
  · intro r hr
    by_cases hne : r = x
    · rw [hne]; exact Rat.le_refl
    · have a1 := abs_cases (v - x)
      have a2 := abs_cases (v - r)
      have := far r hr hne
      grind
  · intro r hr hne heq
    exfalso
    have a1 := abs_cases (v - x)
    have a2 := abs_cases (v - r)
    have := far r hr hne
    grind
  · obtain ⟨n1, n2⟩ := ofUnits_eq_two_pow (neg := false) (finite_lt h)
    rw [hx] at n1 n2
    have hxpos : 0 < x := by rw [hxA]; exact Rat.mul_pos (Rat.natCast_pos.2 hApos) hu
    rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right fun h => by have := h.1; grind]

theorem one_pos : 0 < one := Nat.two_pow_pos _

section Search
variable {b m e : Nat} {n : Int} (h : canonical m e = true) (hm : 0 < m) (hb : 2 ≤ b)
  (hlow : (b : Rat) ^ (n - 1) ≤ ((m * 2 ^ e : Nat) : Rat) * (one : Rat)⁻¹)
  (hhigh : ((m * 2 ^ e : Nat) : Rat) * (one : Rat)⁻¹ < (b : Rat) ^ n)
include hm hb hlow hhigh

omit hhigh in
/-- 55 digits are enough: the number of 55 digits below _x_ is closer to it than _x_ / 2^54. -/
theorem fits_55 {s : Nat} {k : Nat} (hk : 55 ≤ k)
    (h1 : (s : Rat) * (b : Rat) ^ (n - k) ≤ ((m * 2 ^ e : Nat) : Rat) * (one : Rat)⁻¹)
    (h2 : ((m * 2 ^ e : Nat) : Rat) * (one : Rat)⁻¹ < ((s + 1 : Nat) : Rat) * (b : Rat) ^ (n - k)) :
    NumberValueFor ((s : Rat) * (b : Rat) ^ (n - k)) (view (.finite false m e h)) := by
  have hx : ((m * 2 ^ e : Nat) : Rat) * (one : Rat)⁻¹ = ofUnits false (m * 2 ^ e) := rfl
  rw [hx] at h1 h2 hlow
  refine close_below h hm h1 ?_
  have hp := pw_pos hb (n - k)
  -- the last place is at most `x / 2 ^ 54`
  have hplace : (b : Rat) ^ (n - k) * 2 ^ 54 ≤ ofUnits false (m * 2 ^ e) := by
    refine Rat.le_trans ?_ hlow
    have e1 : (b : Rat) ^ (n - 1) = (b : Rat) ^ (n - k) * ((b ^ (k - 1) : Nat) : Rat) := by
      rw [← pw_nat, ← pw_add hb]; congr 1; omega
    rw [e1]
    refine Rat.mul_le_mul_of_nonneg_left ?_ (Rat.le_of_lt hp)
    have : 2 ^ 54 ≤ b ^ (k - 1) :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_left hb _)
    have := Rat.natCast_le_natCast.2 this
    rwa [Rat.natCast_pow] at this
  have hdist : ofUnits false (m * 2 ^ e) - (s : Rat) * (b : Rat) ^ (n - k) < (b : Rat) ^ (n - k) := by
    rw [Rat.natCast_add] at h2
    have : ((1 : Nat) : Rat) = 1 := rfl
    grind
  have h54 : (0 : Rat) < 2 ^ 54 := Rat.pow_pos (by decide)
  exact Std.lt_of_lt_of_le (Rat.mul_lt_mul_of_pos_right hdist h54) hplace

/-- What one step of the search has to give: an answer that is right, or that `k` digits are too few. -/
def StepSpec (v : NumberView) (radix k : Nat) : Option (Int × Nat × Nat) → Prop
  | some r => ShortestDigits v radix r
  | none => ∀ n' k' s', Digits v radix n' k' s' → k + 1 ≤ k'

theorem step_spec {k : Nat} (hk : 1 ≤ k)
    (hmin : ∀ n' k' s', Digits (view (.finite false m e h)) b n' k' s' → k ≤ k')
    {answer : Option (Int × Nat × Nat)} (ha : tryDigits b m e (m * 2 ^ e) one n k = answer) :
    StepSpec (view (.finite false m e h)) b k answer := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := try_spec h hb one_pos hlow hhigh hk ha
  clear ha
  cases answer with
  | some r =>
    obtain ⟨t, ht, hr, hfit⟩ := h5
    obtain ⟨h6, h7⟩ := digitsFor_spec hb hk (by omega : b ^ (k - 1) ≤ t) (by omega) hfit
    rw [hr]
    exact ⟨h6, fun n' k' s' h' => by rw [h7]; exact hmin n' k' s' h'⟩
  | none =>
    intro n' k' s' h'
    have := hmin n' k' s' h'
    rcases Nat.lt_or_eq_of_le this with hlt | rfl
    · exact hlt
    · exfalso
      -- the value itself rounds to the Number
      have hround : NumberValueFor (((m * 2 ^ e : Nat) : Rat) * (one : Rat)⁻¹)
          (view (.finite false m e h)) := by
        have hx : ((m * 2 ^ e : Nat) : Rat) * (one : Rat)⁻¹ = ofUnits false (m * 2 ^ e) := rfl
        have hpos : 0 < ofUnits false (m * 2 ^ e) :=
          Rat.mul_pos (Rat.natCast_pos.2 (Nat.mul_pos hm (Nat.two_pow_pos e))) unit_pos
        rw [hx]
        exact close_below h hm Rat.le_refl (by rw [Rat.sub_self, Rat.zero_mul]; exact hpos)
      obtain ⟨h5, h6⟩ := h5
      obtain ⟨x, hv, hpos⟩ : ∃ x, view (.finite false m e h) = .real x ∧ 0 < x := by
        obtain ⟨m, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
        exact ⟨_, view_succ .., Rat.mul_pos (Rat.natCast_pos.2 (Nat.mul_pos hm (Nat.two_pow_pos e))) unit_pos⟩
      rw [hv] at hround h5 h6 h'
      exact no_digits hb hpos hround hlow hhigh h1 h2 h3 h4 h5 h6 h'

omit hm hb hlow hhigh in
/-- A search whose steps are right, and which some number of digits up to 55 ends, is right. -/
theorem search_spec {v : NumberView} {attempt : Nat → Option (Int × Nat × Nat)}
    (step : ∀ k, 1 ≤ k → (∀ n' k' s', Digits v b n' k' s' → k ≤ k') → StepSpec v b k (attempt k))
    (enough : ∃ n' s', Digits v b n' 55 s') : ∀ {fuel k : Nat}, 1 ≤ k → 56 ≤ fuel + k →
    (∀ n' k' s', Digits v b n' k' s' → k ≤ k') → ShortestDigits v b (search attempt fuel k)
  | 0, k, _, hfuel, hmin => by
    obtain ⟨n', s', h'⟩ := enough
    have := hmin _ _ _ h'
    omega
  | fuel + 1, k, hk, hfuel, hmin => by
    have hs := step k hk hmin
    unfold search
    generalize attempt k = answer at hs
    cases answer with
    | some r => exact hs
    | none => exact search_spec step enough (by omega) (by omega) hs

theorem enough_digits : ∃ n' s', Digits (view (.finite false m e h)) b n' 55 s' := by
  obtain ⟨s, h1, h2, h3, h4, _⟩ := try_spec h hb one_pos hlow hhigh (k := 55) (by decide) rfl
  have hfit := fits_55 h hm hb hlow (Nat.le_refl 55) h1 h2
  obtain ⟨h5, h6⟩ := digitsFor_spec hb (by decide) h3 (Nat.le_of_lt h4) hfit
  rw [h6] at h5
  exact ⟨_, _, h5⟩

end Search

/-- spec 012 FR4: the digits of a positive Number are what step 5 of Number::toString asks for: "Let _n_,
_k_, and _s_ be integers such that _k_ ≥ 1, _radix_^(_k_ - 1) ≤ _s_ < _radix_^_k_,
𝔽(_s_ × _radix_^(_n_ - _k_)) is _x_, and _k_ is as small as possible" (§6.1.6.1.20). -/
theorem digits_spec {x : Binary64} {q : Rat} {radix : Nat} (hv : view x = .real q) (hq : 0 < q)
    (hr : 2 ≤ radix) : ShortestDigits (view x) radix (digits x radix) := by
  cases x with
  | nan => cases hv
  | inf s => cases s <;> cases hv
  | finite s m e h =>
    cases m with
    | zero => cases s <;> cases hv; exact absurd hq (by decide)
    | succ m =>
      cases s with
      | true =>
        rw [view_succ, valueOf_eq, ofUnits_true] at hv
        cases hv
        have : (0 : Rat) ≤ ofUnits false ((m + 1) * 2 ^ e) :=
          Rat.mul_nonneg (Rat.intCast_nonneg.2 (Int.natCast_nonneg _)) (Rat.le_of_lt unit_pos)
        exfalso; grind
      | false =>
        have hN : 0 < (m + 1) * 2 ^ e := Nat.mul_pos (by omega) (Nat.two_pow_pos e)
        obtain ⟨h1, h2⟩ := scale_spec hr hN (Nat.two_pow_pos 1074 : 0 < one)
        exact search_spec (fun k hk hmin => step_spec h (by omega) hr h1 h2 hk hmin rfl)
          (enough_digits h (by omega) hr h1 h2) (Nat.le_refl 1) (by decide) fun n' k' s' h' => h'.1

end EcmaEngine.Binary64
