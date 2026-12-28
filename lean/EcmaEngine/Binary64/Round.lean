import Ecma.Log2

/-!
# Rounding to the nearest

Rounding of an exact magnitude to 53 bits, to the nearest and ties to even (§6.1.6.1), with natural
numbers only. Magnitudes are counted in units of 2^-1074, the smallest positive Number, so every finite
Number is a whole number `m * 2 ^ e` of them, and the exact value to round is a fraction `N / D`.

`round_closest` and `round_even` are what rounding means, on whole numbers; `EcmaEngine.Binary64`
carries them over to Numbers.
-/

namespace EcmaEngine.Binary64

-- The largest power that appears is 2^2098, which is 2^1024 in units.
set_option exponentiation.threshold 2100

/-- `m * 2 ^ e` units is a finite Number in the one form IEEE 754 gives it: 53 significant bits, or fewer
with the smallest exponent. `e` counts from the exponent -1074, so the largest, 971, is 2045. -/
def canonical (m e : Nat) : Bool :=
  Nat.blt m 9007199254740992 && Nat.ble e 2045 && (Nat.ble 4503599627370496 m || Nat.beq e 0)

theorem canonical_iff {m e : Nat} :
    canonical m e = true ↔ m < 2 ^ 53 ∧ e ≤ 2045 ∧ (2 ^ 52 ≤ m ∨ e = 0) := by
  simp [canonical, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, and_assoc]

/-- The exponent for the magnitude `N / D`: the smallest that leaves at most 53 bits. -/
def exponent (N D : Nat) : Nat :=
  match Nat.blt (Nat.div N D) 9007199254740992 with
  | true => 0
  | false => Ecma.log2 (Nat.div N D) - 52

/-- The significand for the magnitude `N / d`: the nearest natural number, and the even one of two. -/
def nearest (N d : Nat) : Nat :=
  match Nat.blt (2 * Nat.mod N d) d with
  | true => Nat.div N d
  | false => match Nat.blt d (2 * Nat.mod N d) with
    | true => Nat.div N d + 1
    | false => Nat.div N d + Nat.mod (Nat.div N d) 2

/-- The significand and exponent nearest to the magnitude `N / D`. An exponent above 2045 means the
magnitude rounds to 2^1024 or lies beyond it. -/
def roundPair (N D : Nat) : Nat × Nat :=
  let e := exponent N D
  let m := nearest N (D * 2 ^ e)
  match Nat.beq m 9007199254740992 with
  | true => (4503599627370496, e + 1)
  | false => (m, e)

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := by rwa [Nat.blt_eq] at h

theorem not_lt_of_blt {a b : Nat} (h : Nat.blt a b = false) : ¬ a < b := by
  rwa [← Bool.not_eq_true, Nat.blt_eq] at h

/-! ## What the exponent does -/

theorem exponent_spec (N D : Nat) :
    (exponent N D = 0 ∧ N / D < 2 ^ 53) ∨
      (0 < exponent N D ∧ 2 ^ 52 ≤ N / D / 2 ^ exponent N D ∧ N / D / 2 ^ exponent N D < 2 ^ 53) := by
  unfold exponent
  split
  · next h => exact .inl ⟨rfl, lt_of_blt h⟩
  · next h =>
    have hq : 2 ^ 53 ≤ N / D := Nat.le_of_not_lt (not_lt_of_blt h)
    have hne : N / D ≠ 0 := by omega
    have h1 := Nat.log2_self_le hne
    have h2 := Nat.lt_log2_self (n := N / D)
    have h3 : 53 ≤ Nat.log2 (N / D) := (Nat.le_log2 hne).2 hq
    rw [Ecma.log2_eq]
    show (Nat.log2 (N / D) - 52 = 0 ∧ _) ∨ (0 < Nat.log2 (N / D) - 52 ∧
      2 ^ 52 ≤ N / D / 2 ^ (Nat.log2 (N / D) - 52) ∧ N / D / 2 ^ (Nat.log2 (N / D) - 52) < 2 ^ 53)
    generalize Nat.log2 (N / D) = l at *
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 52 := ⟨l - 52, by omega⟩
    simp only [Nat.add_sub_cancel]
    refine .inr ⟨by omega, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos k), ← Nat.pow_add, Nat.add_comm]; exact h1
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add,
        show 53 + k = k + 52 + 1 by omega]
      exact h2

/-! ## The nearest significand -/

/-- The significand is the quotient or one more, whichever is nearer; on a tie it is even. -/
theorem nearest_spec (N d : Nat) (hd : 0 < d) :
    (nearest N d = N / d ∧ 2 * (N % d) ≤ d ∧ (2 * (N % d) = d → nearest N d % 2 = 0)) ∨
    (nearest N d = N / d + 1 ∧ d ≤ 2 * (N % d) ∧ (2 * (N % d) = d → nearest N d % 2 = 0)) := by
  have hr : N % d < d := Nat.mod_lt _ hd
  unfold nearest
  show (_ ∧ 2 * (N % d) ≤ d ∧ _) ∨ (_ ∧ d ≤ 2 * (N % d) ∧ _)
  simp only [show N.mod d = N % d from rfl, show N.div d = N / d from rfl,
    show (N / d).mod 2 = N / d % 2 from rfl]
  split
  · next h =>
    have h := lt_of_blt h
    exact .inl ⟨rfl, by omega, by omega⟩
  · next h =>
    have h := not_lt_of_blt h
    split
    · next h' =>
      have h' := lt_of_blt h'
      exact .inr ⟨rfl, by omega, by omega⟩
    · next h' =>
      have h' := not_lt_of_blt h'
      rcases Nat.mod_two_eq_zero_or_one (N / d) with hq | hq
      · exact .inl ⟨by omega, by omega, by omega⟩
      · exact .inr ⟨by omega, by omega, by omega⟩

/-! ## Candidates -/

/-- `A` units is a magnitude rounding chooses from: a finite Number, or 2^1024 (§6.1.6.1). -/
def Magnitude (A : Nat) : Prop := (∃ m e, canonical m e = true ∧ A = m * 2 ^ e) ∨ A = 2 ^ 2098

/-- With exponent `e` and quotient `q = N / (D * 2 ^ e)`, no magnitude lies strictly between `q * 2 ^ e`
and `(q + 1) * 2 ^ e`. -/
theorem no_magnitude_between {N D A : Nat} (hA : Magnitude A) :
    A ≤ N / D / 2 ^ exponent N D * 2 ^ exponent N D ∨
      (N / D / 2 ^ exponent N D + 1) * 2 ^ exponent N D ≤ A := by
  have he := exponent_spec N D
  generalize exponent N D = e at *
  generalize N / D / 2 ^ e = q at *
  -- a multiple of `2 ^ e` is not strictly between two consecutive ones
  have mult : ∀ k, k * 2 ^ e ≤ q * 2 ^ e ∨ (q + 1) * 2 ^ e ≤ k * 2 ^ e := by
    intro k
    rcases Nat.lt_or_ge q k with h | h
    · exact .inr (Nat.mul_le_mul_right _ h)
    · exact .inl (Nat.mul_le_mul_right _ h)
  -- a smaller magnitude than `2 ^ 52 * 2 ^ e` is below, when `e` is not 0
  have small : A < 2 ^ 52 * 2 ^ e → 0 < e → A ≤ q * 2 ^ e := by
    intro h he0
    rcases he with ⟨h0, _⟩ | ⟨_, h52, _⟩
    · omega
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ h52))
  rcases hA with ⟨m, e', hc, rfl⟩ | hA
  · obtain ⟨hm, _, _⟩ := canonical_iff.1 hc
    rcases Nat.lt_or_ge e' e with h | h
    · refine .inl (small ?_ (by omega))
      calc m * 2 ^ e' < 2 ^ 53 * 2 ^ e' := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
        _ ≤ 2 ^ 53 * 2 ^ (e - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ 52 * 2 ^ e := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    · have : m * 2 ^ e' = m * 2 ^ (e' - e) * 2 ^ e := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      rw [this]
      exact mult _
  · rcases Nat.lt_or_ge 2098 e with h | h
    · refine .inl (small ?_ (by omega))
      calc A = 2 ^ 2098 := hA
        _ < 2 ^ e := Nat.pow_lt_pow_right (by decide) h
        _ ≤ 2 ^ 52 * 2 ^ e := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    · have : A = 2 ^ (2098 - e) * 2 ^ e := by
        rw [hA, ← Nat.pow_add, Nat.sub_add_cancel h]
      rw [this]
      exact mult _

/-! ## Rounding chooses the closest -/

/-- The magnitude rounding chooses for `N / D`, in units: the finite one, or 2^1024. -/
def chosen (N D : Nat) : Nat :=
  match Nat.ble (roundPair N D).2 2045 with
  | true => (roundPair N D).1 * 2 ^ (roundPair N D).2
  | false => 2 ^ 2098

/-- The distance between two natural numbers. -/
def dist (a b : Nat) : Nat := (a - b) + (b - a)

/-- The significand and exponent before a significand of 2^53 is brought back to 53 bits. -/
theorem roundPair_value (N D : Nat) :
    (roundPair N D).1 * 2 ^ (roundPair N D).2 =
      nearest N (D * 2 ^ exponent N D) * 2 ^ exponent N D := by
  unfold roundPair
  simp only
  split
  · next h =>
    rw [Nat.beq_eq] at h
    show 4503599627370496 * 2 ^ (exponent N D + 1) = _
    rw [h, Nat.pow_succ, Nat.mul_comm (2 ^ _) 2, ← Nat.mul_assoc]
  · rfl

/-- The quotient of the scaled division is the quotient, scaled. -/
theorem div_scaled (N D : Nat) : N / (D * 2 ^ exponent N D) = N / D / 2 ^ exponent N D :=
  (Nat.div_div_eq_div_mul ..).symm

theorem nearest_le (N D : Nat) (hD : 0 < D) : nearest N (D * 2 ^ exponent N D) ≤ 2 ^ 53 := by
  have hd : 0 < D * 2 ^ exponent N D := Nat.mul_pos hD (Nat.two_pow_pos _)
  have hq : N / (D * 2 ^ exponent N D) < 2 ^ 53 := by
    rw [div_scaled]
    rcases exponent_spec N D with ⟨h0, h⟩ | ⟨_, _, h⟩
    · rw [h0, Nat.pow_zero, Nat.div_one]; exact h
    · exact h
  rcases nearest_spec N _ hd with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- A chosen exponent up to 2045 comes with a significand in canonical form. -/
theorem roundPair_canonical {N D : Nat} (hD : 0 < D) (h : (roundPair N D).2 ≤ 2045) :
    canonical (roundPair N D).1 (roundPair N D).2 = true := by
  have hle := nearest_le N D hD
  have hd : 0 < D * 2 ^ exponent N D := Nat.mul_pos hD (Nat.two_pow_pos _)
  unfold roundPair at h ⊢
  simp only at h ⊢
  split
  · next hm =>
    simp only [hm] at h
    exact canonical_iff.2 ⟨by omega, h, .inl (Nat.le_refl _)⟩
  · next hm =>
    simp only [hm] at h
    have hne : nearest N (D * 2 ^ exponent N D) ≠ 2 ^ 53 := by
      intro he
      rw [he, show Nat.beq (2 ^ 53) 9007199254740992 = true from rfl] at hm
      cases hm
    refine canonical_iff.2 ⟨by omega, h, ?_⟩
    rcases exponent_spec N D with ⟨h0, _⟩ | ⟨_, h52, _⟩
    · exact .inr h0
    · left
      rw [← div_scaled] at h52
      rcases nearest_spec N _ hd with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- When the chosen exponent is above 2045, the magnitude is `2 ^ 2098` units or more, or it is nearer
to that than to any finite magnitude. -/
theorem roundPair_overflow {N D : Nat} (hD : 0 < D) (h : 2045 < (roundPair N D).2) :
    2 ^ 2098 ≤ N / D ∨ nearest N (D * 2 ^ exponent N D) * 2 ^ exponent N D = 2 ^ 2098 := by
  have hle := nearest_le N D hD
  rcases Nat.lt_or_ge 2045 (exponent N D) with he | he
  · left
    rcases exponent_spec N D with ⟨h0, _⟩ | ⟨_, h52, _⟩
    · omega
    · have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (exponent N D))).1 h52
      refine Nat.le_trans ?_ this
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · right
    unfold roundPair at h
    simp only at h
    split at h
    · next hm =>
      rw [Nat.beq_eq] at hm
      have hee : exponent N D = 2045 := by simp only at h; omega
      rw [hm, hee, show (9007199254740992 : Nat) = 2 ^ 53 from rfl, ← Nat.pow_add]
    · simp only at h; omega

theorem chosen_magnitude {N D : Nat} (hD : 0 < D) : Magnitude (chosen N D) := by
  unfold chosen
  split
  · next h => exact .inl ⟨_, _, roundPair_canonical hD (by simpa using h), rfl⟩
  · exact .inr rfl

/-- Rounding is correct, on whole numbers: no magnitude is closer to `N / D` than the chosen one, and
when another one is as close, the chosen significand is even (or the chosen magnitude is 2^1024). -/
theorem round_closest {N D A : Nat} (hD : 0 < D) (hA : Magnitude A) :
    dist N (chosen N D * D) ≤ dist N (A * D) ∧
      (A ≠ chosen N D → dist N (A * D) = dist N (chosen N D * D) →
        (roundPair N D).2 ≤ 2045 → (roundPair N D).1 % 2 = 0) := by
  have hd : 0 < D * 2 ^ exponent N D := Nat.mul_pos hD (Nat.two_pow_pos _)
  have hval := roundPair_value N D
  -- where the magnitude lies between two consecutive multiples of the unit in the last place
  have hN : N = N / (D * 2 ^ exponent N D) * (D * 2 ^ exponent N D) + N % (D * 2 ^ exponent N D) := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod ..).symm
  have hr : N % (D * 2 ^ exponent N D) < D * 2 ^ exponent N D := Nat.mod_lt _ hd
  -- the case of a chosen magnitude next to `N / D`
  have near : chosen N D = nearest N (D * 2 ^ exponent N D) * 2 ^ exponent N D →
      dist N (chosen N D * D) ≤ dist N (A * D) ∧
        (A ≠ chosen N D → dist N (A * D) = dist N (chosen N D * D) →
          nearest N (D * 2 ^ exponent N D) % 2 = 0) := by
    intro hc
    have hb := no_magnitude_between (N := N) (D := D) hA
    rw [← div_scaled] at hb
    rw [hc]
    have hn := nearest_spec N _ hd
    generalize nearest N (D * 2 ^ exponent N D) = m at *
    generalize N / (D * 2 ^ exponent N D) = q at *
    generalize N % (D * 2 ^ exponent N D) = r at *
    generalize 2 ^ exponent N D = u at *
    have e1 : ∀ k, k * u * D = k * (D * u) := fun k => by
      rw [Nat.mul_assoc, Nat.mul_comm u D]
    have e2 : (q + 1) * (D * u) = q * (D * u) + D * u := Nat.succ_mul ..
    rcases hb with hb | hb
    · have h1 : A * D ≤ q * (D * u) := by rw [← e1]; exact Nat.mul_le_mul_right _ hb
      rcases hn with ⟨hm, h2, h3⟩ | ⟨hm, h2, h3⟩ <;> rw [hm] at h3 ⊢
      · rw [e1]
        refine ⟨by unfold dist; omega, fun hne heq => ?_⟩
        have : A * D ≠ q * (D * u) := by
          rw [← e1]; intro he; exact hne (Nat.eq_of_mul_eq_mul_right hD he)
        unfold dist at heq; omega
      · rw [e1, e2]
        refine ⟨by unfold dist; omega, fun hne heq => ?_⟩
        unfold dist at heq
        exact h3 (by omega)
    · have h1 : (q + 1) * (D * u) ≤ A * D := by rw [← e1]; exact Nat.mul_le_mul_right _ hb
      rw [e2] at h1
      rcases hn with ⟨hm, h2, h3⟩ | ⟨hm, h2, h3⟩ <;> rw [hm] at h3 ⊢
      · rw [e1]
        refine ⟨by unfold dist; omega, fun hne heq => ?_⟩
        unfold dist at heq
        exact h3 (by omega)
      · rw [e1, e2]
        refine ⟨by unfold dist; omega, fun hne heq => ?_⟩
        have : A * D ≠ q * (D * u) + D * u := by
          rw [← e2, ← e1]; intro he; exact hne (Nat.eq_of_mul_eq_mul_right hD he)
        unfold dist at heq; omega
  rcases Nat.lt_or_ge 2045 (roundPair N D).2 with h | h
  · have hc : chosen N D = 2 ^ 2098 := by
      unfold chosen
      rw [show Nat.ble (roundPair N D).2 2045 = false by
        rw [← Bool.not_eq_true, Nat.ble_eq]; omega]
    refine ⟨?_, fun _ _ h' => by omega⟩
    rcases roundPair_overflow hD h with ho | ho
    · -- everything there is to choose from lies below `N / D`, and 2^1024 is the largest
      have hA' : A ≤ 2 ^ 2098 := by
        rcases hA with ⟨m, e, hm, rfl⟩ | hA
        · obtain ⟨hm, he, _⟩ := canonical_iff.1 hm
          calc m * 2 ^ e ≤ 2 ^ 53 * 2 ^ 2045 :=
                Nat.mul_le_mul (Nat.le_of_lt hm) (Nat.pow_le_pow_right (by decide) he)
            _ = 2 ^ 2098 := by rw [← Nat.pow_add]
        · exact Nat.le_of_eq hA
      rw [hc]
      generalize 2 ^ 2098 = t at *
      have h1 : t * D ≤ N := (Nat.le_div_iff_mul_le hD).1 ho
      have h2 : A * D ≤ t * D := Nat.mul_le_mul_right _ hA'
      unfold dist; omega
    · exact (near (by rw [hc, ho])).1
  · have hc : chosen N D = nearest N (D * 2 ^ exponent N D) * 2 ^ exponent N D := by
      unfold chosen
      rw [show Nat.ble (roundPair N D).2 2045 = true by rw [Nat.ble_eq]; exact h, hval]
    refine ⟨(near hc).1, fun hne heq _ => ?_⟩
    have hev := (near hc).2 hne heq
    unfold roundPair
    simp only
    split
    · show 4503599627370496 % 2 = 0
      rfl
    · exact hev

end EcmaEngine.Binary64
