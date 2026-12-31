import Pdf.Graphics.Compositing

/-!
# Compositing proofs (ISO 32000-2, 11.3.3 to 11.3.7, 11.4.4, 11.7.4)

Domain theorems for `Pdf.Graphics.Compositing` (spec 070 FR13, FR22):

1. `[0, 1]` closure of `BlendMode.component` across all blend modes (ISO 32000-2 Clause 11.3.5.2,
   Table 134), including the `Function.root` branch of `softLight`.
2. Algebraic laws of separable blend modes (commutativity, associativity, identities, absorbers,
   idempotence, De Morgan and complement dualities, `overlay` / `hardLight` symmetry,
   `difference` triangle inequality, `exclusion` vs `difference`, `softLight` continuity at `1/4`
   and monotonicity on the darkening branch).
3. Exact invariants of non-separable blend-mode helpers (`Rgb.lum`, `Rgb.sat`, `Rgb.clipped`,
   `Rgb.withLum`, `Rgb.withSat`, `BlendMode.together`, and `BlendMode.blend` for both additive and
   subtractive spaces, ISO 32000-2 Clause 11.3.5.3, Table 135).
4. Compositing formula bounds and identities for `basicColor` (Clause 11.3.3, Table 133),
   `resultShape` / `resultOpacity` (Clause 11.3.7.3, Table 137), `Pile.add` (Clause 11.4.4), and
   `overprinted` (Clause 11.7.4).

No axioms beyond `propext`, `Quot.sound`, and `Classical.choice` are used.
-/

namespace Pdf.CompositingProof

open Pdf

/-! ## Elementary `Rat` inequalities on `[0, 1]` -/

private theorem mul_le_one {a b : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  have h1 : a * b ≤ a * 1 := Rat.mul_le_mul_of_nonneg_left hb1 ha0
  grind

private theorem mul_inUnit {a b : Rat} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a * b ∧ a * b ≤ 1 :=
  ⟨Rat.mul_nonneg ha.1 hb.1, mul_le_one ha.1 ha.2 hb.2⟩

private theorem inv_nonneg' {a : Rat} (ha : 0 ≤ a) : 0 ≤ a⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; rw [Rat.inv_zero]; decide
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.lt_of_le_of_ne ha (Ne.symm h0)))

private theorem div_nonneg' {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (inv_nonneg' hb)

private theorem div_le_one' {a b : Rat} (hab : a ≤ b) (hb : 0 < b) : a / b ≤ 1 := by
  have hinv : 0 ≤ b⁻¹ := inv_nonneg' (Rat.le_of_lt hb)
  have hmul : a * b⁻¹ ≤ b * b⁻¹ := Rat.mul_le_mul_of_nonneg_right hab hinv
  have hbb : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (Rat.ne_of_gt hb)
  rw [Rat.div_def]
  grind

private theorem zero_div' (b : Rat) : (0 : Rat) / b = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

private theorem div_one' (a : Rat) : a / (1 : Rat) = a := by
  have h1 : (1 : Rat)⁻¹ = 1 := by
    have := Rat.mul_inv_cancel 1 (by decide)
    grind
  rw [Rat.div_def, h1]; grind

private theorem div_le_one_nonneg {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 ≤ b) :
    0 ≤ a / b ∧ a / b ≤ 1 := by
  refine ⟨div_nonneg' ha hb, ?_⟩
  by_cases h0 : b = 0
  · subst h0
    have : a / (0 : Rat) = 0 := by rw [Rat.div_def, Rat.inv_zero, Rat.mul_zero]
    rw [this]; decide
  · have hpos : 0 < b := Rat.lt_of_le_of_ne hb (Ne.symm h0)
    exact div_le_one' hab hpos

private theorem sq_nonneg' (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    rw [← heq]; exact hmul

private theorem convex_inUnit {t a b : Rat}
    (ht : 0 ≤ t ∧ t ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ (1 - t) * a + t * b ∧ (1 - t) * a + t * b ≤ 1 := by
  have h1 : 0 ≤ (1 - t) * a := Rat.mul_nonneg (by grind) ha.1
  have h2 : 0 ≤ t * b := Rat.mul_nonneg ht.1 hb.1
  have h3 : (1 - t) * a ≤ (1 - t) * 1 := Rat.mul_le_mul_of_nonneg_left ha.2 (by grind)
  have h4 : t * b ≤ t * 1 := Rat.mul_le_mul_of_nonneg_left hb.2 ht.1
  constructor <;> grind

private theorem mkRat_nonneg_nat (n d : Nat) : 0 ≤ mkRat (n : Int) d := by
  rw [Rat.mkRat_eq_div]
  exact div_nonneg' (by exact_mod_cast Nat.zero_le n) (by exact_mod_cast Nat.zero_le d)

private theorem mkRat_le_one_of_le {n d : Nat} (hnd : n ≤ d) (hd : 0 < d) :
    mkRat (n : Int) d ≤ 1 := by
  rw [Rat.mkRat_eq_div]
  have h1 : ((n : Int) : Rat) ≤ ((d : Nat) : Rat) := by exact_mod_cast hnd
  have h2 : (0 : Rat) < ((d : Nat) : Rat) := by exact_mod_cast hd
  exact div_le_one' h1 h2

private theorem nat_sqrt_le_of_le_sq {n k : Nat} (h : n ≤ k * k) : n.sqrt ≤ k := by
  by_cases hle : n.sqrt ≤ k
  · exact hle
  · have hgt : k + 1 ≤ n.sqrt := by omega
    have hsq : (k + 1) * (k + 1) ≤ n.sqrt * n.sqrt := Nat.mul_le_mul hgt hgt
    have hle' : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
    have : k * k < (k + 1) * (k + 1) := by
      have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    omega

private theorem rat_eq_num_div_den (b : Rat) : b = (b.num : Rat) / (b.den : Rat) := by
  have h : b = mkRat b.num b.den := by
    rw [Rat.mkRat_def]
    simp only [b.den_nz, dite_false]
    rw [Rat.normalize_eq b.den_nz]
    have hgcd : b.num.natAbs.gcd b.den = 1 := b.reduced
    cases b with
    | mk' num den den_nz reduced =>
      simp [hgcd]
  exact h.trans (Rat.mkRat_eq_div b.num b.den)

/-! ## Bounds for `Function.root` and the `softLight` curve `D` -/

private theorem root_inUnit {b : Rat} (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ Function.root b ∧ Function.root b ≤ 1 := by
  unfold Function.root
  dsimp only
  have hnum_nonneg : 0 ≤ b.num := Rat.num_nonneg.mpr hb.1
  have hden_pos : 0 < b.den := b.den_pos
  have hnum_le_den : b.num.toNat ≤ b.den := by
    have hb_eq : b = (b.num : Rat) / (b.den : Rat) := rat_eq_num_div_den b
    have hden_r_pos : (0 : Rat) < (b.den : Rat) := by exact_mod_cast hden_pos
    have hmul : (b.num : Rat) / (b.den : Rat) * (b.den : Rat) ≤ 1 * (b.den : Rat) :=
      Rat.mul_le_mul_of_nonneg_right (by rw [← hb_eq]; exact hb.2) (Rat.le_of_lt hden_r_pos)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hden_r_pos)] at hmul
    have hcast : (b.num : Rat) ≤ ((b.den : Int) : Rat) := by
      have : (1 : Rat) * (b.den : Rat) = ((b.den : Int) : Rat) := by simp; grind
      rw [← this]; exact hmul
    have hint : b.num ≤ (b.den : Int) := Rat.intCast_le_intCast.mp hcast
    omega
  have hsq_le : b.num.toNat * b.den ≤ b.den * b.den :=
    Nat.mul_le_mul_right b.den hnum_le_den
  split
  · refine ⟨mkRat_nonneg_nat _ _, mkRat_le_one_of_le ?_ hden_pos⟩
    exact nat_sqrt_le_of_le_sq hsq_le
  · refine ⟨mkRat_nonneg_nat _ _, mkRat_le_one_of_le ?_ (Nat.pow_pos (by omega))⟩
    have h4 : (4 : Nat) ^ 256 = 2 ^ 256 * 2 ^ 256 := by
      rw [← Nat.mul_pow]
    have hscaled : b.num.toNat * b.den * 4 ^ 256 ≤ (b.den * 2 ^ 256) * (b.den * 2 ^ 256) := by
      have h1 := Nat.mul_le_mul_right (4 ^ 256) hsq_le
      have h2 : b.den * b.den * 4 ^ 256 = (b.den * 2 ^ 256) * (b.den * 2 ^ 256) := by
        rw [h4]
        rw [Nat.mul_assoc b.den b.den, Nat.mul_left_comm b.den (2 ^ 256), Nat.mul_assoc]
      rw [← h2]; exact h1
    have hsqrt_le : (b.num.toNat * b.den * 4 ^ 256).sqrt ≤ b.den * 2 ^ 256 :=
      nat_sqrt_le_of_le_sq hscaled
    exact Nat.div_le_of_le_mul hsqrt_le

/-- spec 070 FR13: `Function.root 0 = 0`. -/
theorem root_zero : Function.root 0 = 0 := by decide +kernel

/-- spec 070 FR13: `Function.root 1 = 1`. -/
theorem root_one : Function.root 1 = 1 := by decide +kernel

/-- spec 070 FR13: `Function.root (1 / 4) = 1 / 2`. -/
theorem root_quarter : Function.root (1 / 4) = 1 / 2 := by decide +kernel

/-- spec 070 FR13: the two branches of `softLight`'s `D(b)` agree at `b = 1 / 4` (ISO 32000-2 Table 134). -/
theorem softLight_d_continuous :
    ((16 * (1 / 4 : Rat) - 12) * (1 / 4) + 4) * (1 / 4) = Function.root (1 / 4) := by
  rw [root_quarter]; grind

private theorem softLight_poly_inUnit {b : Rat} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 4) :
    0 ≤ ((16 * b - 12) * b + 4) * b ∧ ((16 * b - 12) * b + 4) * b ≤ 1 := by
  have hq1 : 0 ≤ (4 * b - 3 / 2) * (4 * b - 3 / 2) + 7 / 4 := by
    have := sq_nonneg' (4 * b - 3 / 2); grind
  have hlo : 0 ≤ ((16 * b - 12) * b + 4) * b := by
    have heq : ((16 * b - 12) * b + 4) * b = b * ((4 * b - 3 / 2) * (4 * b - 3 / 2) + 7 / 4) := by
      grind
    rw [heq]; exact Rat.mul_nonneg hb0 hq1
  have hq2 : 0 ≤ (4 * b - 1) * (4 * b - 1) + 1 := by
    have := sq_nonneg' (4 * b - 1); grind
  have hhalf : ((16 * b - 12) * b + 4) * b ≤ 1 / 2 := by
    have heq : 1 / 2 - ((16 * b - 12) * b + 4) * b = (1 / 4 - b) * ((4 * b - 1) * (4 * b - 1) + 1) := by
      grind
    have hnn : 0 ≤ 1 / 2 - ((16 * b - 12) * b + 4) * b := by
      rw [heq]; exact Rat.mul_nonneg (by grind) hq2
    grind
  exact ⟨hlo, by grind⟩

/-! ## 1. `[0, 1]` closure for all blend mode components (ISO 32000-2 Clause 11.3.5.2, Table 134) -/

private theorem hard_isPart {b s : Rat} (hb : 0 ≤ b ∧ b ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) :
    0 ≤ (if s ≤ 1 / 2 then b * (2 * s) else b + (2 * s - 1) - b * (2 * s - 1)) ∧
    (if s ≤ 1 / 2 then b * (2 * s) else b + (2 * s - 1) - b * (2 * s - 1)) ≤ 1 := by
  split
  · exact mul_inUnit hb ⟨by grind, by grind⟩
  · exact union_isPart hb ⟨by grind, by grind⟩

/-- spec 070 FR13, FR22: for inputs in `[0, 1]`, every blend mode's `component` function returns a
value in `[0, 1]` (ISO 32000-2 Clause 11.3.5.2, Table 134). -/
theorem component_isPart (mode : BlendMode) {b s : Rat} (hb : 0 ≤ b ∧ b ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) :
    0 ≤ mode.component b s ∧ mode.component b s ≤ 1 := by
  cases mode <;> simp only [BlendMode.component]
  · exact hs
  · exact mul_inUnit hb hs
  · exact union_isPart hb hs
  · exact hard_isPart hs hb
  · constructor <;> grind
  · constructor <;> grind
  · split
    · decide
    · split
      · decide
      · exact div_le_one_nonneg hb.1 (by grind) (by grind)
  · split
    · decide
    · split
      · decide
      · have h := div_le_one_nonneg (a := 1 - b) (b := s) (by grind) (by grind) hs.1
        grind
  · exact hard_isPart hb hs
  · split
    · have ht : 0 ≤ 1 - 2 * s ∧ 1 - 2 * s ≤ 1 := ⟨by grind, by grind⟩
      have h1 : 0 ≤ (1 - 2 * s) * (1 - b) ∧ (1 - 2 * s) * (1 - b) ≤ 1 :=
        mul_inUnit ht ⟨by grind, by grind⟩
      have heq : b - (1 - 2 * s) * b * (1 - b) = b * (1 - (1 - 2 * s) * (1 - b)) := by grind
      rw [heq]
      exact mul_inUnit hb ⟨by grind, by grind⟩
    · have hd : 0 ≤ (if b ≤ 1 / 4 then ((16 * b - 12) * b + 4) * b else Function.root b) ∧
          (if b ≤ 1 / 4 then ((16 * b - 12) * b + 4) * b else Function.root b) ≤ 1 := by
        split
        · exact softLight_poly_inUnit hb.1 (by assumption)
        · exact root_inUnit hb
      have ht : 0 ≤ 2 * s - 1 ∧ 2 * s - 1 ≤ 1 := ⟨by grind, by grind⟩
      have heq :
          b + (2 * s - 1) * ((if b ≤ 1 / 4 then ((16 * b - 12) * b + 4) * b else Function.root b) - b) =
          (1 - (2 * s - 1)) * b + (2 * s - 1) *
            (if b ≤ 1 / 4 then ((16 * b - 12) * b + 4) * b else Function.root b) := by grind
      rw [heq]
      exact convex_inUnit ht hb hd
  · split <;> constructor <;> grind
  · have h1 : 0 ≤ b * (1 - s) := Rat.mul_nonneg hb.1 (by grind)
    have h2 : 0 ≤ s * (1 - b) := Rat.mul_nonneg hs.1 (by grind)
    have h3 : 0 ≤ (1 - b) * (1 - s) := Rat.mul_nonneg (by grind) (by grind)
    have h4 : 0 ≤ b * s := Rat.mul_nonneg hb.1 hs.1
    have heq1 : b + s - 2 * b * s = b * (1 - s) + s * (1 - b) := by grind
    have heq2 : 1 - (b + s - 2 * b * s) = (1 - b) * (1 - s) + b * s := by grind
    grind
  · exact hs
  · exact hs
  · exact hs
  · exact hs

/-! ## 2. Algebraic laws of separable blend modes (ISO 32000-2 Clause 11.3.5.2, Table 134) -/

/-- spec 070 FR13: `Normal` returns the source component. -/
theorem normal_component (b s : Rat) : BlendMode.normal.component b s = s := rfl

/-- spec 070 FR13: `Multiply` is commutative. -/
theorem multiply_comm (b s : Rat) :
    BlendMode.multiply.component b s = BlendMode.multiply.component s b := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `Multiply` is associative. -/
theorem multiply_assoc (a b c : Rat) :
    BlendMode.multiply.component (BlendMode.multiply.component a b) c =
    BlendMode.multiply.component a (BlendMode.multiply.component b c) := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `1` (white) is the right identity for `Multiply`. -/
theorem multiply_id_right (b : Rat) : BlendMode.multiply.component b 1 = b := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `1` (white) is the left identity for `Multiply`. -/
theorem multiply_id_left (s : Rat) : BlendMode.multiply.component 1 s = s := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `0` (black) is the right absorbing element for `Multiply`. -/
theorem multiply_zero_right (b : Rat) : BlendMode.multiply.component b 0 = 0 := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `0` (black) is the left absorbing element for `Multiply`. -/
theorem multiply_zero_left (s : Rat) : BlendMode.multiply.component 0 s = 0 := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `Screen` is commutative. -/
theorem screen_comm (b s : Rat) :
    BlendMode.screen.component b s = BlendMode.screen.component s b := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `Screen` is associative. -/
theorem screen_assoc (a b c : Rat) :
    BlendMode.screen.component (BlendMode.screen.component a b) c =
    BlendMode.screen.component a (BlendMode.screen.component b c) := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `0` (black) is the right identity for `Screen`. -/
theorem screen_id_right (b : Rat) : BlendMode.screen.component b 0 = b := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `0` (black) is the left identity for `Screen`. -/
theorem screen_id_left (s : Rat) : BlendMode.screen.component 0 s = s := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `1` (white) is the right absorbing element for `Screen`. -/
theorem screen_one_right (b : Rat) : BlendMode.screen.component b 1 = 1 := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `1` (white) is the left absorbing element for `Screen`. -/
theorem screen_one_left (s : Rat) : BlendMode.screen.component 1 s = 1 := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: De Morgan duality between `Screen` and `Multiply` (ISO 32000-2 Table 134). -/
theorem screen_dual_multiply (b s : Rat) :
    BlendMode.screen.component b s = 1 - BlendMode.multiply.component (1 - b) (1 - s) := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `Overlay` swaps the backdrop and source arguments of `HardLight`. -/
theorem overlay_eq_hardLight_swap (b s : Rat) :
    BlendMode.overlay.component b s = BlendMode.hardLight.component s b := rfl

/-- spec 070 FR13: neutral gray `1 / 2` is a right identity for `HardLight`. -/
theorem hardLight_half (b : Rat) : BlendMode.hardLight.component b (1 / 2) = b := by
  simp only [BlendMode.component]; split <;> grind

/-- spec 070 FR13: neutral gray `1 / 2` is a left identity for `Overlay`. -/
theorem overlay_half_left (s : Rat) : BlendMode.overlay.component (1 / 2) s = s := by
  exact hardLight_half s

/-- spec 070 FR13: black source gives black under `HardLight`. -/
theorem hardLight_zero (b : Rat) : BlendMode.hardLight.component b 0 = 0 := by
  simp only [BlendMode.component]; split <;> grind

/-- spec 070 FR13: white source gives white under `HardLight`. -/
theorem hardLight_one (b : Rat) : BlendMode.hardLight.component b 1 = 1 := by
  simp only [BlendMode.component]; split <;> grind

/-- spec 070 FR13: black backdrop gives black under `Overlay`. -/
theorem overlay_zero_left (s : Rat) : BlendMode.overlay.component 0 s = 0 :=
  hardLight_zero s

/-- spec 070 FR13: white backdrop gives white under `Overlay`. -/
theorem overlay_one_left (s : Rat) : BlendMode.overlay.component 1 s = 1 :=
  hardLight_one s

/-- spec 070 FR13: `HardLight` is self-dual under component inversion. -/
theorem hardLight_dual (b s : Rat) :
    BlendMode.hardLight.component (1 - b) (1 - s) = 1 - BlendMode.hardLight.component b s := by
  simp only [BlendMode.component]
  by_cases h : s = 1 / 2
  · subst h; split <;> split <;> grind
  · split <;> split <;> grind

/-- spec 070 FR13: `Overlay` is self-dual under component inversion. -/
theorem overlay_dual (b s : Rat) :
    BlendMode.overlay.component (1 - b) (1 - s) = 1 - BlendMode.overlay.component b s :=
  hardLight_dual s b

/-- spec 070 FR13: `Darken` is commutative. -/
theorem darken_comm (b s : Rat) :
    BlendMode.darken.component b s = BlendMode.darken.component s b := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `Darken` is associative. -/
theorem darken_assoc (a b c : Rat) :
    BlendMode.darken.component (BlendMode.darken.component a b) c =
    BlendMode.darken.component a (BlendMode.darken.component b c) := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `Darken` is idempotent. -/
theorem darken_idem (b : Rat) : BlendMode.darken.component b b = b := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `Lighten` is commutative. -/
theorem lighten_comm (b s : Rat) :
    BlendMode.lighten.component b s = BlendMode.lighten.component s b := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `Lighten` is associative. -/
theorem lighten_assoc (a b c : Rat) :
    BlendMode.lighten.component (BlendMode.lighten.component a b) c =
    BlendMode.lighten.component a (BlendMode.lighten.component b c) := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `Lighten` is idempotent. -/
theorem lighten_idem (b : Rat) : BlendMode.lighten.component b b = b := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: duality between `Darken` and `Lighten` under component inversion. -/
theorem darken_dual_lighten (b s : Rat) :
    BlendMode.darken.component b s = 1 - BlendMode.lighten.component (1 - b) (1 - s) := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: exact duality between `ColorDodge` and `ColorBurn` (ISO 32000-2 Table 134). -/
theorem colorDodge_dual_colorBurn (b s : Rat) :
    BlendMode.colorDodge.component b s = 1 - BlendMode.colorBurn.component (1 - b) (1 - s) := by
  simp only [BlendMode.component]
  by_cases hb : b = 0
  · subst hb
    have h1 : (1 : Rat) - 0 = 1 := by grind
    simp only [h1, ite_true]; grind
  · have h1b : ¬ (1 - b = 1) := by grind
    simp only [hb, h1b, ite_false]
    by_cases hs : 1 - s ≤ b
    · have hs' : 1 - s ≤ 1 - (1 - b) := by grind
      simp only [hs, hs', ite_true]; grind
    · have hsub : 1 - (1 - b) = b := by grind
      simp only [hs, hsub, ite_false]
      grind

/-- spec 070 FR13: `0` is a right identity for `ColorDodge` on `[0, 1]`. -/
theorem colorDodge_zero_right {b : Rat} (hb : 0 ≤ b ∧ b ≤ 1) :
    BlendMode.colorDodge.component b 0 = b := by
  simp only [BlendMode.component]
  by_cases h0 : b = 0
  · subst h0; simp
  · by_cases h1 : b = 1
    · subst h1
      have : (1 : Rat) - 0 ≤ 1 := by grind
      simp [this]
    · have : ¬ (1 - (0 : Rat) ≤ b) := by grind
      simp only [h0, this, ite_false]
      have : (1 : Rat) - 0 = 1 := by grind
      rw [this, div_one']

/-- spec 070 FR13: `1` is a right identity for `ColorBurn` on `[0, 1]`. -/
theorem colorBurn_one_right {b : Rat} (hb : 0 ≤ b ∧ b ≤ 1) :
    BlendMode.colorBurn.component b 1 = b := by
  have h := colorDodge_dual_colorBurn (1 - b) 0
  have h1 := colorDodge_zero_right (b := 1 - b) ⟨by grind, by grind⟩
  have hsub : 1 - (1 - b) = b := by grind
  have h10 : (1 : Rat) - 0 = 1 := by grind
  rw [h1, hsub, h10] at h
  grind

/-- spec 070 FR13: `1` gives `1` for any nonzero backdrop under `ColorDodge`. -/
theorem colorDodge_one_right {b : Rat} (hb : 0 < b) :
    BlendMode.colorDodge.component b 1 = 1 := by
  simp only [BlendMode.component]
  have h0 : b ≠ 0 := Rat.ne_of_gt hb
  have h1 : 1 - (1 : Rat) ≤ b := by grind
  simp [h0, h1]

/-- spec 070 FR13: `0` gives `0` for any non-white backdrop under `ColorBurn`. -/
theorem colorBurn_zero_right {b : Rat} (hb : b < 1) :
    BlendMode.colorBurn.component b 0 = 0 := by
  have h := colorDodge_dual_colorBurn (1 - b) 1
  have h1 := colorDodge_one_right (b := 1 - b) (by grind)
  have hsub : 1 - (1 - b) = b := by grind
  have h11 : (1 : Rat) - 1 = 0 := by grind
  rw [h1, hsub, h11] at h
  grind

/-- spec 070 FR13: neutral gray `1 / 2` is a right identity for `SoftLight`. -/
theorem softLight_half (b : Rat) : BlendMode.softLight.component b (1 / 2) = b := by
  simp only [BlendMode.component]; split <;> grind

/-- spec 070 FR13: black backdrop stays black under `SoftLight`. -/
theorem softLight_zero_left (s : Rat) : BlendMode.softLight.component 0 s = 0 := by
  simp only [BlendMode.component]
  split
  · grind
  · have : (0 : Rat) ≤ 1 / 4 := by grind
    simp only [this, ite_true]; grind

/-- spec 070 FR13: white backdrop stays white under `SoftLight`. -/
theorem softLight_one_left (s : Rat) : BlendMode.softLight.component 1 s = 1 := by
  simp only [BlendMode.component]
  split
  · grind
  · have : ¬ ((1 : Rat) ≤ 1 / 4) := by grind
    simp only [this, ite_false, root_one]; grind

/-- spec 070 FR13: the darkening branch of `SoftLight` (`s ≤ 1 / 2`) never brightens a backdrop in `[0, 1]`. -/
theorem softLight_le_backdrop {b s : Rat} (hb : 0 ≤ b ∧ b ≤ 1) (hs : s ≤ 1 / 2) :
    BlendMode.softLight.component b s ≤ b := by
  simp only [BlendMode.component, hs, ite_true]
  have h1 : 0 ≤ (1 - 2 * s) * b := Rat.mul_nonneg (by grind) hb.1
  have h2 : 0 ≤ (1 - 2 * s) * b * (1 - b) := Rat.mul_nonneg h1 (by grind)
  grind

/-- spec 070 FR13: `Difference` is commutative. -/
theorem difference_comm (b s : Rat) :
    BlendMode.difference.component b s = BlendMode.difference.component s b := by
  simp only [BlendMode.component]; split <;> split <;> grind

/-- spec 070 FR13: `Difference` of a component with itself is `0`. -/
theorem difference_self (b : Rat) : BlendMode.difference.component b b = 0 := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `0` is a right identity for `Difference` on nonnegative inputs. -/
theorem difference_zero_right {b : Rat} (hb : 0 ≤ b) : BlendMode.difference.component b 0 = b := by
  simp only [BlendMode.component]; split <;> grind

/-- spec 070 FR13: `0` is a left identity for `Difference` on nonnegative inputs. -/
theorem difference_zero_left {s : Rat} (hs : 0 ≤ s) : BlendMode.difference.component 0 s = s := by
  rw [difference_comm]; exact difference_zero_right hs

/-- spec 070 FR13: `1` inverts a component in `[0, 1]` under `Difference`. -/
theorem difference_one_right {b : Rat} (hb : b ≤ 1) : BlendMode.difference.component b 1 = 1 - b := by
  simp only [BlendMode.component]; split <;> grind

/-- spec 070 FR13: `Difference` satisfies the triangle inequality. -/
theorem difference_triangle (a b c : Rat) :
    BlendMode.difference.component a c ≤
    BlendMode.difference.component a b + BlendMode.difference.component b c := by
  simp only [BlendMode.component]; split <;> split <;> split <;> grind

/-- spec 070 FR13: `Exclusion` is commutative. -/
theorem exclusion_comm (b s : Rat) :
    BlendMode.exclusion.component b s = BlendMode.exclusion.component s b := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `0` is the right identity for `Exclusion`. -/
theorem exclusion_id_right (b : Rat) : BlendMode.exclusion.component b 0 = b := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `0` is the left identity for `Exclusion`. -/
theorem exclusion_id_left (s : Rat) : BlendMode.exclusion.component 0 s = s := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `1` inverts under `Exclusion`. -/
theorem exclusion_one_right (b : Rat) : BlendMode.exclusion.component b 1 = 1 - b := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: neutral gray `1 / 2` is absorbing for `Exclusion`. -/
theorem exclusion_half_right (b : Rat) : BlendMode.exclusion.component b (1 / 2) = 1 / 2 := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: `Exclusion` is invariant under simultaneous inversion of both inputs. -/
theorem exclusion_inv_symm (b s : Rat) :
    BlendMode.exclusion.component (1 - b) (1 - s) = BlendMode.exclusion.component b s := by
  simp only [BlendMode.component]; grind

/-- spec 070 FR13: on `[0, 1]`, `Exclusion` is at least `Difference`. -/
theorem difference_le_exclusion {b s : Rat} (hb : 0 ≤ b ∧ b ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) :
    BlendMode.difference.component b s ≤ BlendMode.exclusion.component b s := by
  simp only [BlendMode.component]
  have h1 : 0 ≤ b * (1 - s) := Rat.mul_nonneg hb.1 (by grind)
  have h2 : 0 ≤ s * (1 - b) := Rat.mul_nonneg hs.1 (by grind)
  split <;> grind

/-! ## 3. Non-separable blend modes and `Rgb` helpers (ISO 32000-2 Clause 11.3.5.3, Table 135) -/

/-- All three components of an `Rgb` color lie in `[0, 1]`. -/
def RgbInUnit (c : BlendMode.Rgb) : Prop :=
  (0 ≤ c.red ∧ c.red ≤ 1) ∧ (0 ≤ c.green ∧ c.green ≤ 1) ∧ (0 ≤ c.blue ∧ c.blue ≤ 1)

private theorem rgb_least_le (c : BlendMode.Rgb) :
    c.least ≤ c.red ∧ c.least ≤ c.green ∧ c.least ≤ c.blue := by
  simp only [BlendMode.Rgb.least]; refine ⟨?_, ?_, ?_⟩ <;> grind

private theorem rgb_le_greatest (c : BlendMode.Rgb) :
    c.red ≤ c.greatest ∧ c.green ≤ c.greatest ∧ c.blue ≤ c.greatest := by
  simp only [BlendMode.Rgb.greatest]; refine ⟨?_, ?_, ?_⟩ <;> grind

private theorem rgb_least_le_lum (c : BlendMode.Rgb) : c.least ≤ c.lum := by
  have ⟨hr, hg, hb⟩ := rgb_least_le c
  simp only [BlendMode.Rgb.lum]
  have h1 : (3 / 10 : Rat) * c.least ≤ 3 / 10 * c.red :=
    Rat.mul_le_mul_of_nonneg_left hr (by grind)
  have h2 : (59 / 100 : Rat) * c.least ≤ 59 / 100 * c.green :=
    Rat.mul_le_mul_of_nonneg_left hg (by grind)
  have h3 : (11 / 100 : Rat) * c.least ≤ 11 / 100 * c.blue :=
    Rat.mul_le_mul_of_nonneg_left hb (by grind)
  grind

private theorem rgb_lum_le_greatest (c : BlendMode.Rgb) : c.lum ≤ c.greatest := by
  have ⟨hr, hg, hb⟩ := rgb_le_greatest c
  simp only [BlendMode.Rgb.lum]
  have h1 : (3 / 10 : Rat) * c.red ≤ 3 / 10 * c.greatest :=
    Rat.mul_le_mul_of_nonneg_left hr (by grind)
  have h2 : (59 / 100 : Rat) * c.green ≤ 59 / 100 * c.greatest :=
    Rat.mul_le_mul_of_nonneg_left hg (by grind)
  have h3 : (11 / 100 : Rat) * c.blue ≤ 11 / 100 * c.greatest :=
    Rat.mul_le_mul_of_nonneg_left hb (by grind)
  grind

/-- spec 070 FR13: `Rgb.lum` preserves `[0, 1]`. -/
theorem lum_inUnit {c : BlendMode.Rgb} (hc : RgbInUnit c) : 0 ≤ c.lum ∧ c.lum ≤ 1 := by
  have hlo := rgb_least_le_lum c
  have hhi := rgb_lum_le_greatest c
  simp only [BlendMode.Rgb.least, BlendMode.Rgb.greatest] at hlo hhi
  grind [RgbInUnit]

/-- spec 070 FR13: `Rgb.lum` of a neutral gray equals its component. -/
theorem lum_gray (g : Rat) : (BlendMode.Rgb.mk g g g).lum = g := by
  simp only [BlendMode.Rgb.lum]; grind

/-- spec 070 FR13: `Rgb.sat` is always nonnegative. -/
theorem sat_nonneg (c : BlendMode.Rgb) : 0 ≤ c.sat := by
  have hlo := rgb_least_le c
  have hhi := rgb_le_greatest c
  simp only [BlendMode.Rgb.sat]; grind

/-- spec 070 FR13: `Rgb.sat` lies in `[0, 1]` for any color in `[0, 1]³`. -/
theorem sat_inUnit {c : BlendMode.Rgb} (hc : RgbInUnit c) : 0 ≤ c.sat ∧ c.sat ≤ 1 := by
  refine ⟨sat_nonneg c, ?_⟩
  simp only [BlendMode.Rgb.sat, BlendMode.Rgb.least, BlendMode.Rgb.greatest]
  grind [RgbInUnit]

/-- spec 070 FR13: `Rgb.sat` of a neutral gray is `0`. -/
theorem sat_gray (g : Rat) : (BlendMode.Rgb.mk g g g).sat = 0 := by
  simp only [BlendMode.Rgb.sat, BlendMode.Rgb.least, BlendMode.Rgb.greatest]
  grind

private theorem lum_affine (c : BlendMode.Rgb) (l k : Rat) :
    (c.map fun v => l + (v - l) * k).lum = l + (c.lum - l) * k := by
  simp only [BlendMode.Rgb.map, BlendMode.Rgb.lum]; grind

private theorem clip_low_bounds {l n x v : Rat}
    (hl : 0 ≤ l) (hn : n < 0) (hvn : n ≤ v) (hvx : v ≤ x) (hlx : l ≤ x) :
    0 ≤ l + (v - l) * l / (l - n) ∧ l + (v - l) * l / (l - n) ≤ x := by
  have hden : 0 < l - n := by grind
  have hratio : 0 ≤ l / (l - n) ∧ l / (l - n) ≤ 1 :=
    div_le_one_nonneg hl (by grind) (Rat.le_of_lt hden)
  have heq : l + (v - l) * l / (l - n) = l + (v - l) * (l / (l - n)) := by
    rw [Rat.div_def, Rat.div_def]; grind
  rw [heq]
  constructor
  · have h1 : (n - l) * (l / (l - n)) ≤ (v - l) * (l / (l - n)) :=
      Rat.mul_le_mul_of_nonneg_right (by grind) hratio.1
    have h2 : (n - l) * (l / (l - n)) = -l := by
      have hne : l - n ≠ 0 := Rat.ne_of_gt hden
      have hcancel : (l - n) * (l / (l - n)) = l := by
        rw [Rat.mul_comm, Rat.div_mul_cancel hne]
      have : n - l = -(l - n) := by grind
      rw [this, Rat.neg_mul, hcancel]
    grind
  · have h1 : (v - l) * (l / (l - n)) ≤ (x - l) * (l / (l - n)) :=
      Rat.mul_le_mul_of_nonneg_right (by grind) hratio.1
    have h2 : (x - l) * (l / (l - n)) ≤ (x - l) * 1 :=
      Rat.mul_le_mul_of_nonneg_left hratio.2 (by grind)
    grind

private theorem clip_high_bounds {l x v : Rat}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hx : 1 < x) (hv0 : 0 ≤ v) (hvx : v ≤ x) :
    0 ≤ l + (v - l) * (1 - l) / (x - l) ∧ l + (v - l) * (1 - l) / (x - l) ≤ 1 := by
  have hden : 0 < x - l := by grind
  have hratio : 0 ≤ (1 - l) / (x - l) ∧ (1 - l) / (x - l) ≤ 1 :=
    div_le_one_nonneg (by grind) (by grind) (Rat.le_of_lt hden)
  have heq : l + (v - l) * (1 - l) / (x - l) = l + (v - l) * ((1 - l) / (x - l)) := by
    rw [Rat.div_def, Rat.div_def]; grind
  rw [heq]
  constructor
  · have hcv : l + (v - l) * ((1 - l) / (x - l)) =
        (1 - (1 - l) / (x - l)) * l + ((1 - l) / (x - l)) * v := by grind
    rw [hcv]
    have h1 : 0 ≤ (1 - (1 - l) / (x - l)) * l := Rat.mul_nonneg (by grind) hl0
    have h2 : 0 ≤ ((1 - l) / (x - l)) * v := Rat.mul_nonneg hratio.1 hv0
    grind
  · have h1 : (v - l) * ((1 - l) / (x - l)) ≤ (x - l) * ((1 - l) / (x - l)) :=
      Rat.mul_le_mul_of_nonneg_right (by grind) hratio.1
    have h2 : (x - l) * ((1 - l) / (x - l)) = 1 - l := by
      rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt hden)]
    grind

/-- spec 070 FR13, FR22: `Rgb.clipped` maps any color whose luminosity lies in `[0, 1]` into `[0, 1]³`
(ISO 32000-2 Clause 11.3.5.3). -/
theorem clipped_inUnit {c : BlendMode.Rgb} (hl : 0 ≤ c.lum ∧ c.lum ≤ 1) : RgbInUnit c.clipped := by
  unfold BlendMode.Rgb.clipped
  dsimp only
  have hlo := rgb_least_le c
  have hhi := rgb_le_greatest c
  have hlx : c.lum ≤ c.greatest := rgb_lum_le_greatest c
  have hstep1 :
      let c1 := if c.least < 0 then c.map fun v => c.lum + (v - c.lum) * c.lum / (c.lum - c.least) else c
      (0 ≤ c1.red ∧ c1.red ≤ c.greatest) ∧
      (0 ≤ c1.green ∧ c1.green ≤ c.greatest) ∧
      (0 ≤ c1.blue ∧ c1.blue ≤ c.greatest) := by
    split
    · next hn =>
      exact ⟨clip_low_bounds hl.1 hn hlo.1 hhi.1 hlx,
             clip_low_bounds hl.1 hn hlo.2.1 hhi.2.1 hlx,
             clip_low_bounds hl.1 hn hlo.2.2 hhi.2.2 hlx⟩
    · next hn =>
      exact ⟨⟨by grind, hhi.1⟩, ⟨by grind, hhi.2.1⟩, ⟨by grind, hhi.2.2⟩⟩
  dsimp only at hstep1
  split
  · next hx =>
    exact ⟨clip_high_bounds hl.1 hl.2 hx hstep1.1.1 hstep1.1.2,
           clip_high_bounds hl.1 hl.2 hx hstep1.2.1.1 hstep1.2.1.2,
           clip_high_bounds hl.1 hl.2 hx hstep1.2.2.1 hstep1.2.2.2⟩
  · next hx =>
    exact ⟨⟨hstep1.1.1, by grind⟩, ⟨hstep1.2.1.1, by grind⟩, ⟨hstep1.2.2.1, by grind⟩⟩

/-- spec 070 FR13, FR22: `Rgb.clipped` preserves luminosity exactly for every color
(ISO 32000-2 Clause 11.3.5.3). -/
theorem clipped_lum (c : BlendMode.Rgb) : c.clipped.lum = c.lum := by
  unfold BlendMode.Rgb.clipped
  dsimp only
  have hstep1 :
      (if c.least < 0 then c.map fun v => c.lum + (v - c.lum) * c.lum / (c.lum - c.least) else c).lum =
      c.lum := by
    split
    · have h := lum_affine c c.lum (c.lum / (c.lum - c.least))
      have heq : (c.map fun v => c.lum + (v - c.lum) * c.lum / (c.lum - c.least)) =
          c.map fun v => c.lum + (v - c.lum) * (c.lum / (c.lum - c.least)) := by
        simp only [BlendMode.Rgb.map]; congr 1 <;> (rw [Rat.div_def, Rat.div_def]; grind)
      rw [heq, h]; grind
    · rfl
  split
  · let c1 := if c.least < 0 then c.map fun v => c.lum + (v - c.lum) * c.lum / (c.lum - c.least) else c
    have h := lum_affine c1 c.lum ((1 - c.lum) / (c.greatest - c.lum))
    have heq : (c1.map fun v => c.lum + (v - c.lum) * (1 - c.lum) / (c.greatest - c.lum)) =
        c1.map fun v => c.lum + (v - c.lum) * ((1 - c.lum) / (c.greatest - c.lum)) := by
      simp only [BlendMode.Rgb.map]; congr 1 <;> (rw [Rat.div_def, Rat.div_def]; grind)
    change (c1.map fun v => c.lum + (v - c.lum) * (1 - c.lum) / (c.greatest - c.lum)).lum = c.lum
    rw [heq, h, hstep1]; grind
  · exact hstep1

/-- spec 070 FR13: `Rgb.clipped` is the identity on colors already in `[0, 1]³`. -/
theorem clipped_id {c : BlendMode.Rgb} (hc : RgbInUnit c) : c.clipped = c := by
  unfold BlendMode.Rgb.clipped
  have h1 : ¬ (c.least < 0) := by
    simp only [BlendMode.Rgb.least]; grind [RgbInUnit]
  have h2 : ¬ (1 < c.greatest) := by
    simp only [BlendMode.Rgb.greatest]; grind [RgbInUnit]
  simp [h1, h2]

/-- spec 070 FR13, FR22: `Rgb.withLum` produces a color in `[0, 1]³` whenever the target luminosity
lies in `[0, 1]` (ISO 32000-2 Clause 11.3.5.3). -/
theorem withLum_inUnit (c : BlendMode.Rgb) {l : Rat} (hl : 0 ≤ l ∧ l ≤ 1) :
    RgbInUnit (c.withLum l) := by
  unfold BlendMode.Rgb.withLum
  apply clipped_inUnit
  have hshifted : (c.map (· + (l - c.lum))).lum = l := by
    simp only [BlendMode.Rgb.map, BlendMode.Rgb.lum]; grind
  rw [hshifted]; exact hl

/-- spec 070 FR13, FR22: `Rgb.withLum` sets the exact requested luminosity (ISO 32000-2 Clause 11.3.5.3). -/
theorem withLum_lum (c : BlendMode.Rgb) (l : Rat) : (c.withLum l).lum = l := by
  unfold BlendMode.Rgb.withLum
  rw [clipped_lum]
  simp only [BlendMode.Rgb.map, BlendMode.Rgb.lum]; grind

/-- spec 070 FR13: `Rgb.withLum` leaves an in-gamut color unchanged when given its own luminosity. -/
theorem withLum_self {c : BlendMode.Rgb} (hc : RgbInUnit c) : c.withLum c.lum = c := by
  unfold BlendMode.Rgb.withLum
  dsimp only
  have h0 : c.lum - c.lum = 0 := by grind
  have hmap : c.map (· + (c.lum - c.lum)) = c := by
    rw [h0]
    cases c; simp only [BlendMode.Rgb.map]; congr 1 <;> grind
  rw [hmap, clipped_id hc]

/-- spec 070 FR13, FR22: `Rgb.withSat` produces a color in `[0, 1]³` whenever `s ∈ [0, 1]`
(ISO 32000-2 Clause 11.3.5.3). -/
theorem withSat_inUnit (c : BlendMode.Rgb) {s : Rat} (hs : 0 ≤ s ∧ s ≤ 1) :
    RgbInUnit (c.withSat s) := by
  unfold BlendMode.Rgb.withSat
  dsimp only
  split
  · next hlt =>
    have hlo := rgb_least_le c
    have hhi := rgb_le_greatest c
    have hpos : 0 < c.greatest - c.least := by grind
    have comp : ∀ v, c.least ≤ v → v ≤ c.greatest →
        0 ≤ (v - c.least) * s / (c.greatest - c.least) ∧
        (v - c.least) * s / (c.greatest - c.least) ≤ 1 := fun v h1 h2 => by
      have hnum : (v - c.least) * s ≤ c.greatest - c.least := by
        have ha : (v - c.least) * s ≤ (v - c.least) * 1 :=
          Rat.mul_le_mul_of_nonneg_left hs.2 (by grind)
        grind
      exact div_le_one_nonneg (Rat.mul_nonneg (by grind) hs.1) hnum (Rat.le_of_lt hpos)
    exact ⟨comp c.red hlo.1 hhi.1, comp c.green hlo.2.1 hhi.2.1, comp c.blue hlo.2.2 hhi.2.2⟩
  · exact ⟨by decide, by decide, by decide⟩

/-- spec 070 FR13, FR22: `Rgb.withSat` achieves the exact requested saturation `s ≥ 0` on any
non-gray color (ISO 32000-2 Clause 11.3.5.3). -/
theorem withSat_sat {c : BlendMode.Rgb} {s : Rat} (hlt : c.least < c.greatest) (hs : 0 ≤ s) :
    (c.withSat s).sat = s := by
  unfold BlendMode.Rgb.withSat
  simp only [hlt, ite_true]
  have hden : 0 < c.greatest - c.least := by grind
  have hk : 0 ≤ s / (c.greatest - c.least) := div_nonneg' hs (Rat.le_of_lt hden)
  have mono : ∀ u v : Rat, u ≤ v →
      (u - c.least) * s / (c.greatest - c.least) ≤ (v - c.least) * s / (c.greatest - c.least) := by
    intro u v huv
    rw [Rat.div_def, Rat.div_def]
    have hmul : (u - c.least) * s ≤ (v - c.least) * s :=
      Rat.mul_le_mul_of_nonneg_right (by grind) hs
    exact Rat.mul_le_mul_of_nonneg_right hmul (inv_nonneg' (Rat.le_of_lt hden))
  have f_eq : ∀ v : Rat,
      (v - c.least) * s / (c.greatest - c.least) = (v - c.least) * (s / (c.greatest - c.least)) := by
    intro v; rw [Rat.div_def, Rat.div_def]; grind
  have f_zero : (c.least - c.least) * s / (c.greatest - c.least) = 0 := by
    rw [Rat.sub_self, Rat.zero_mul, zero_div']
  have hmin : (c.map fun v => (v - c.least) * s / (c.greatest - c.least)).least = 0 := by
    let f := fun v => (v - c.least) * s / (c.greatest - c.least)
    change min (f c.red) (min (f c.green) (f c.blue)) = 0
    have hlo := rgb_least_le c
    have heq_case : c.red = c.least ∨ c.green = c.least ∨ c.blue = c.least := by
      change c.red = min c.red (min c.green c.blue) ∨
             c.green = min c.red (min c.green c.blue) ∨
             c.blue = min c.red (min c.green c.blue)
      grind
    have hr0 : 0 ≤ f c.red := by dsimp only [f]; rw [f_eq]; exact Rat.mul_nonneg (by grind) hk
    have hg0 : 0 ≤ f c.green := by dsimp only [f]; rw [f_eq]; exact Rat.mul_nonneg (by grind) hk
    have hb0 : 0 ≤ f c.blue := by dsimp only [f]; rw [f_eq]; exact Rat.mul_nonneg (by grind) hk
    have hf0 : f c.least = 0 := f_zero
    rcases heq_case with h | h | h
    · have : f c.red = 0 := by rw [h]; exact hf0
      grind
    · have : f c.green = 0 := by rw [h]; exact hf0
      grind
    · have : f c.blue = 0 := by rw [h]; exact hf0
      grind
  have hmax : (c.map fun v => (v - c.least) * s / (c.greatest - c.least)).greatest = s := by
    let f := fun v => (v - c.least) * s / (c.greatest - c.least)
    change max (f c.red) (max (f c.green) (f c.blue)) = s
    have hhi := rgb_le_greatest c
    have hne : c.greatest - c.least ≠ 0 := Rat.ne_of_gt hden
    have f_max : f c.greatest = s := by
      dsimp only [f]; rw [Rat.mul_comm, Rat.mul_div_cancel hne]
    have hr : f c.red ≤ s := by rw [← f_max]; exact mono _ _ hhi.1
    have hg : f c.green ≤ s := by rw [← f_max]; exact mono _ _ hhi.2.1
    have hb : f c.blue ≤ s := by rw [← f_max]; exact mono _ _ hhi.2.2
    have heq_case : c.red = c.greatest ∨ c.green = c.greatest ∨ c.blue = c.greatest := by
      change c.red = max c.red (max c.green c.blue) ∨
             c.green = max c.red (max c.green c.blue) ∨
             c.blue = max c.red (max c.green c.blue)
      grind
    rcases heq_case with h | h | h
    · have : f c.red = s := by rw [h]; exact f_max
      grind
    · have : f c.green = s := by rw [h]; exact f_max
      grind
    · have : f c.blue = s := by rw [h]; exact f_max
      grind
  simp only [BlendMode.Rgb.sat, hmin, hmax]; grind

/-- spec 070 FR13, FR22: `BlendMode.together` preserves `[0, 1]³` for all modes (ISO 32000-2 Table 135). -/
theorem together_inUnit (mode : BlendMode) {b s : BlendMode.Rgb}
    (hb : RgbInUnit b) (hs : RgbInUnit s) : RgbInUnit (mode.together b s) := by
  cases mode <;> simp only [BlendMode.together]
  any_goals exact hs
  · exact withLum_inUnit _ (lum_inUnit hb)
  · exact withLum_inUnit _ (lum_inUnit hb)
  · exact withLum_inUnit _ (lum_inUnit hb)
  · exact withLum_inUnit _ (lum_inUnit hs)

/-- spec 070 FR13: `Hue`, `Saturation`, and `Color` preserve the backdrop luminosity exactly. -/
theorem together_lum_preserves_backdrop (b s : BlendMode.Rgb) :
    (BlendMode.hue.together b s).lum = b.lum ∧
    (BlendMode.saturation.together b s).lum = b.lum ∧
    (BlendMode.color.together b s).lum = b.lum :=
  ⟨withLum_lum _ _, withLum_lum _ _, withLum_lum _ _⟩

/-- spec 070 FR13: `Luminosity` adopts the source luminosity exactly. -/
theorem together_lum_luminosity (b s : BlendMode.Rgb) :
    (BlendMode.luminosity.together b s).lum = s.lum :=
  withLum_lum _ _

/-! ### `BlendMode.blend` bounds and length preservation on color lists -/

private theorem mem_turn_inUnit {xs : List Rat} (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    ∀ x ∈ xs.map (1 - ·), 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  have := h y hy
  grind

private theorem mem_zip_component_inUnit (mode : BlendMode) :
    ∀ (b s : List Rat), (∀ x ∈ b, 0 ≤ x ∧ x ≤ 1) → (∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) →
      ∀ x ∈ (b.zip s).map (fun (b, s) => mode.component b s), 0 ≤ x ∧ x ≤ 1
  | [], _, _, _, _, hx => by simp at hx
  | _, [], _, _, _, hx => by simp at hx
  | a :: b, c :: s, hb, hs, x, hx => by
    simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact component_isPart mode (hb a (by simp)) (hs c (by simp))
    · exact mem_zip_component_inUnit mode b s
        (fun y hy => hb y (by simp [hy])) (fun y hy => hs y (by simp [hy])) x hx

/-- spec 070 FR13, FR22: `BlendMode.blend` keeps every output component in `[0, 1]` whenever all
input components lie in `[0, 1]`, for both additive and subtractive spaces (ISO 32000-2 Clause 11.3.5). -/
theorem blend_inUnit (mode : BlendMode) (isSubtractive : Bool) {b s : List Rat}
    (hb : ∀ x ∈ b, 0 ≤ x ∧ x ≤ 1) (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) :
    ∀ x ∈ mode.blend isSubtractive b s, 0 ≤ x ∧ x ≤ 1 := by
  unfold BlendMode.blend
  cases hsep : mode.isSeparable
  · simp only [Bool.false_eq_true, ite_false]
    split
    · next b1 s1 =>
      intro x hx
      have hb1 : 0 ≤ b1 ∧ b1 ≤ 1 := hb b1 (by simp)
      have hs1 : 0 ≤ s1 ∧ s1 ≤ 1 := hs s1 (by simp)
      have hown := together_inUnit mode (b := ⟨b1, b1, b1⟩) (s := ⟨s1, s1, s1⟩)
        ⟨hb1, hb1, hb1⟩ ⟨hs1, hs1, hs1⟩
      simp only [List.mem_singleton] at hx
      subst hx
      exact lum_inUnit hown
    · next r g bl r' g' b' =>
      intro x hx
      have hown := together_inUnit mode (b := ⟨r, g, bl⟩) (s := ⟨r', g', b'⟩)
        ⟨hb r (by simp), hb g (by simp), hb bl (by simp)⟩
        ⟨hs r' (by simp), hs g' (by simp), hs b' (by simp)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hown.1
      · exact hown.2.1
      · exact hown.2.2
    · next c m y k c' m' y' k' =>
      intro x hx
      have hc := hb c (by simp); have hm := hb m (by simp)
      have hy := hb y (by simp); have hk := hb k (by simp)
      have hc' := hs c' (by simp); have hm' := hs m' (by simp)
      have hy' := hs y' (by simp); have hk' := hs k' (by simp)
      have hown := together_inUnit mode
        (b := ⟨1 - c, 1 - m, 1 - y⟩) (s := ⟨1 - c', 1 - m', 1 - y'⟩)
        ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
        ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have := hown.1; grind
      · have := hown.2.1; grind
      · have := hown.2.2; grind
      · split <;> assumption
    · exact hs
  · simp only [ite_true]
    cases isSubtractive
    · simp only [Bool.false_eq_true, ite_false]
      exact mem_zip_component_inUnit mode b s hb hs
    · simp only [ite_true]
      exact mem_turn_inUnit (mem_zip_component_inUnit mode _ _ (mem_turn_inUnit hb) (mem_turn_inUnit hs))

/-- spec 070 FR13: `BlendMode.blend` preserves color length when backdrop and source have the same
number of components. -/
theorem blend_length (mode : BlendMode) (isSubtractive : Bool) {b s : List Rat}
    (h : b.length = s.length) : (mode.blend isSubtractive b s).length = s.length := by
  unfold BlendMode.blend
  cases hsep : mode.isSeparable
  · simp only [Bool.false_eq_true, ite_false]
    split <;> rfl
  · simp only [ite_true]
    cases isSubtractive <;> simp [h]

/-! ## 4. Compositing formulas (ISO 32000-2 Clauses 11.3.3, 11.3.7.3, 11.4.4, 11.7.4) -/

/-- spec 070 FR13, FR22: `union` is monotone on `[0, 1]`. -/
theorem union_mono {b1 b2 s1 s2 : Rat}
    (hb12 : b1 ≤ b2) (hb2 : b2 ≤ 1)
    (hs12 : s1 ≤ s2) (hs2 : s2 ≤ 1) :
    union b1 s1 ≤ union b2 s2 := by
  rw [union_eq, union_eq]
  have h1 : (1 - b2) * (1 - s2) ≤ (1 - b1) * (1 - s2) :=
    Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
  have h2 : (1 - b1) * (1 - s2) ≤ (1 - b1) * (1 - s1) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
  grind

/-- spec 070 FR13, FR22: `resultShape` lies in `[0, 1]` for inputs in `[0, 1]`
(ISO 32000-2 Clause 11.3.7.3, Table 137). -/
theorem resultShape_inUnit {fb fs : Rat} (hb : 0 ≤ fb ∧ fb ≤ 1) (hs : 0 ≤ fs ∧ fs ≤ 1) :
    0 ≤ resultShape fb fs ∧ resultShape fb fs ≤ 1 :=
  union_isPart hb hs

/-- spec 070 FR13, FR22: `resultOpacity` lies in `[0, 1]` for shapes and opacities in `[0, 1]`
(ISO 32000-2 Clause 11.3.7.3, Table 137). -/
theorem resultOpacity_inUnit {fb qb fs qs : Rat}
    (hfb : 0 ≤ fb ∧ fb ≤ 1) (hqb : 0 ≤ qb ∧ qb ≤ 1)
    (hfs : 0 ≤ fs ∧ fs ≤ 1) (hqs : 0 ≤ qs ∧ qs ≤ 1) :
    0 ≤ resultOpacity fb qb fs qs ∧ resultOpacity fb qb fs qs ≤ 1 := by
  unfold resultOpacity
  have hprod_b := mul_inUnit hfb hqb
  have hprod_s := mul_inUnit hfs hqs
  have hnum := union_isPart hprod_b hprod_s
  have hden := union_isPart hfb hfs
  have hle : union (fb * qb) (fs * qs) ≤ union fb fs :=
    union_mono (by have := Rat.mul_le_mul_of_nonneg_left hqb.2 hfb.1; grind) hfb.2
               (by have := Rat.mul_le_mul_of_nonneg_left hqs.2 hfs.1; grind) hfs.2
  exact div_le_one_nonneg hnum.1 hle hden.1

/-- spec 070 FR13, FR22: the scalar basic compositing formula stays in `[0, 1]` whenever
`0 ≤ αb ≤ 1`, `0 ≤ αs ≤ αr ≤ 1`, and the backdrop, source, and blended components lie in `[0, 1]`
(ISO 32000-2 Clause 11.3.3, Table 133). -/
theorem basicColor_scalar_inUnit {αb αs αr b s mixed : Rat}
    (hαb : 0 ≤ αb ∧ αb ≤ 1) (hαs : 0 ≤ αs) (hαsr : αs ≤ αr) (hαr : 0 ≤ αr)
    (hb : 0 ≤ b ∧ b ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) (hm : 0 ≤ mixed ∧ mixed ≤ 1) :
    0 ≤ (1 - αs / αr) * b + αs / αr * ((1 - αb) * s + αb * mixed) ∧
    (1 - αs / αr) * b + αs / αr * ((1 - αb) * s + αb * mixed) ≤ 1 := by
  have ht : 0 ≤ αs / αr ∧ αs / αr ≤ 1 := div_le_one_nonneg hαs hαsr hαr
  have hinner := convex_inUnit hαb hs hm
  exact convex_inUnit ht hb hinner

/-- spec 070 FR13, FR22: `basicColor` keeps every resulting color component in `[0, 1]`
(ISO 32000-2 Clause 11.3.3, Table 133). -/
theorem basicColor_inUnit {αb αs αr : Rat} {blending : Blending} {backdrop source : List Rat}
    (hαb : 0 ≤ αb ∧ αb ≤ 1) (hαs : 0 ≤ αs) (hαsr : αs ≤ αr) (hαr : 0 ≤ αr)
    (hb : ∀ x ∈ backdrop, 0 ≤ x ∧ x ≤ 1)
    (hs : ∀ x ∈ source, 0 ≤ x ∧ x ≤ 1)
    (hm : ∀ x ∈ blending backdrop source, 0 ≤ x ∧ x ≤ 1) :
    ∀ x ∈ basicColor αb αs αr blending backdrop source, 0 ≤ x ∧ x ≤ 1 := by
  have go : ∀ (b s m : List Rat),
      (∀ x ∈ b, 0 ≤ x ∧ x ≤ 1) → (∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) → (∀ x ∈ m, 0 ≤ x ∧ x ≤ 1) →
      ∀ x ∈ ((b.zip s).zip m).map (fun ((b, s), mixed) =>
        (1 - αs / αr) * b + αs / αr * ((1 - αb) * s + αb * mixed)), 0 ≤ x ∧ x ≤ 1 := by
    intro b
    induction b with
    | nil => intro s m _ _ _ x hx; simp at hx
    | cons b0 b ih =>
      intro s m hb hs hm x hx
      cases s with
      | nil => simp at hx
      | cons s0 s =>
        cases m with
        | nil => simp at hx
        | cons m0 m =>
          simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact basicColor_scalar_inUnit hαb hαs hαsr hαr
              (hb b0 (by simp)) (hs s0 (by simp)) (hm m0 (by simp))
          · exact ih s m
              (fun y hy => hb y (by simp [hy]))
              (fun y hy => hs y (by simp [hy]))
              (fun y hy => hm y (by simp [hy])) x hx
  exact go backdrop source (blending backdrop source) hb hs hm

/-- spec 070 FR13: when `αs = 0`, `basicColor` leaves the backdrop unchanged. -/
theorem basicColor_transparent_source {αb αr : Rat} {blending : Blending}
    {backdrop source : List Rat}
    (hs : backdrop.length ≤ source.length)
    (hm : backdrop.length ≤ (blending backdrop source).length) :
    basicColor αb 0 αr blending backdrop source = backdrop := by
  have go : ∀ (b s m : List Rat), b.length ≤ s.length → b.length ≤ m.length →
      ((b.zip s).zip m).map (fun ((b, s), mixed) =>
        (1 - (0 : Rat) / αr) * b + 0 / αr * ((1 - αb) * s + αb * mixed)) = b := by
    intro b
    induction b with
    | nil => intro s m _ _; rfl
    | cons b0 b ih =>
      intro s m h1 h2
      cases s with
      | nil => simp at h1
      | cons s0 s =>
        cases m with
        | nil => simp at h2
        | cons m0 m =>
          simp only [List.zip_cons_cons, List.map_cons]
          rw [ih s m (by simpa using h1) (by simpa using h2)]
          have h0 : (0 : Rat) / αr = 0 := by rw [Rat.div_def, Rat.zero_mul]
          congr 1; rw [h0]; grind
  exact go backdrop source (blending backdrop source) hs hm

/-- spec 070 FR13, FR22: `Pile.add` preserves `[0, 1]` bounds on `groupShape`, `groupAlpha`,
`alpha`, and every component of `color` (ISO 32000-2 Clause 11.4.4). -/
theorem pile_add_inUnit (pile first : Pile) (isKnockout : Bool) (color : List Rat)
    (shape alpha : Rat) (inputs : Inputs)
    (hshape : 0 ≤ shape ∧ shape ≤ 1)
    (halpha : 0 ≤ alpha ∧ alpha ≤ shape)
    (hms : 0 ≤ inputs.maskShape ∧ inputs.maskShape ≤ 1)
    (hmo : 0 ≤ inputs.maskOpacity ∧ inputs.maskOpacity ≤ 1)
    (hcs : 0 ≤ inputs.constantShape ∧ inputs.constantShape ≤ 1)
    (hco : 0 ≤ inputs.constantOpacity ∧ inputs.constantOpacity ≤ 1)
    (hf_alpha : 0 ≤ first.alpha ∧ first.alpha ≤ 1)
    (hp_gs : 0 ≤ pile.groupShape ∧ pile.groupShape ≤ 1)
    (hp_ga : 0 ≤ pile.groupAlpha ∧ pile.groupAlpha ≤ 1)
    (hp_alpha_eq : pile.alpha = union first.alpha pile.groupAlpha)
    (hf_ga_eq : isKnockout = true → first.groupAlpha = 0)
    (hp_col : ∀ x ∈ pile.color, 0 ≤ x ∧ x ≤ 1)
    (hf_col : ∀ x ∈ first.color, 0 ≤ x ∧ x ≤ 1)
    (hc_col : ∀ x ∈ color, 0 ≤ x ∧ x ≤ 1)
    (hm_col : ∀ x ∈ inputs.blending (if isKnockout then first else pile).color color, 0 ≤ x ∧ x ≤ 1) :
    let next := pile.add isKnockout first color shape alpha inputs
    (0 ≤ next.groupShape ∧ next.groupShape ≤ 1) ∧
    (0 ≤ next.groupAlpha ∧ next.groupAlpha ≤ 1) ∧
    (0 ≤ next.alpha ∧ next.alpha ≤ 1) ∧
    (∀ x ∈ next.color, 0 ≤ x ∧ x ≤ 1) := by
  dsimp only [Pile.add]
  let seen := if isKnockout then first else pile
  let fs := shape * inputs.maskShape * inputs.constantShape
  let αs := alpha * (inputs.maskShape * inputs.maskOpacity) * (inputs.constantShape * inputs.constantOpacity)
  let groupAlpha := (1 - fs) * pile.groupAlpha + (fs - αs) * seen.groupAlpha + αs
  let α := union first.alpha groupAlpha
  change (0 ≤ union pile.groupShape fs ∧ union pile.groupShape fs ≤ 1) ∧
    (0 ≤ groupAlpha ∧ groupAlpha ≤ 1) ∧
    (0 ≤ α ∧ α ≤ 1) ∧
    (∀ x ∈ ((pile.color.zip seen.color).zip (color.zip (inputs.blending seen.color color))).map
      (fun ((before, b), s, mixed) =>
        ((1 - fs) * pile.alpha * before + ((fs - αs) * seen.alpha * b + αs * ((1 - seen.alpha) * s + seen.alpha * mixed))) / α),
      0 ≤ x ∧ x ≤ 1)
  have hfs_in : 0 ≤ fs ∧ fs ≤ 1 := mul_inUnit (mul_inUnit hshape hms) hcs
  have hαs_nonneg : 0 ≤ αs := by
    exact Rat.mul_nonneg (Rat.mul_nonneg halpha.1 (Rat.mul_nonneg hms.1 hmo.1))
      (Rat.mul_nonneg hcs.1 hco.1)
  have hαs_le_fs : αs ≤ fs := by
    have hmo' : inputs.maskShape * inputs.maskOpacity ≤ inputs.maskShape := by
      have := Rat.mul_le_mul_of_nonneg_left hmo.2 hms.1; grind
    have hco' : inputs.constantShape * inputs.constantOpacity ≤ inputs.constantShape := by
      have := Rat.mul_le_mul_of_nonneg_left hco.2 hcs.1; grind
    have h1 : alpha * (inputs.maskShape * inputs.maskOpacity) ≤ shape * inputs.maskShape := by
      have ha : alpha * (inputs.maskShape * inputs.maskOpacity) ≤ shape * (inputs.maskShape * inputs.maskOpacity) :=
        Rat.mul_le_mul_of_nonneg_right halpha.2 (Rat.mul_nonneg hms.1 hmo.1)
      have hb : shape * (inputs.maskShape * inputs.maskOpacity) ≤ shape * inputs.maskShape :=
        Rat.mul_le_mul_of_nonneg_left hmo' hshape.1
      grind
    have h2 : alpha * (inputs.maskShape * inputs.maskOpacity) * (inputs.constantShape * inputs.constantOpacity) ≤
        shape * inputs.maskShape * (inputs.constantShape * inputs.constantOpacity) :=
      Rat.mul_le_mul_of_nonneg_right h1 (Rat.mul_nonneg hcs.1 hco.1)
    have h3 : shape * inputs.maskShape * (inputs.constantShape * inputs.constantOpacity) ≤
        shape * inputs.maskShape * inputs.constantShape :=
      Rat.mul_le_mul_of_nonneg_left hco' (Rat.mul_nonneg hshape.1 hms.1)
    grind
  have hseen_ga : 0 ≤ seen.groupAlpha ∧ seen.groupAlpha ≤ 1 := by
    cases isKnockout
    · simpa [seen] using hp_ga
    · simp only [seen, ite_true, hf_ga_eq rfl]; decide
  have hseen_alpha_eq : seen.alpha = union first.alpha seen.groupAlpha := by
    cases isKnockout
    · simpa [seen] using hp_alpha_eq
    · simp only [seen, ite_true, hf_ga_eq rfl]; unfold union; grind
  have hga_in : 0 ≤ groupAlpha ∧ groupAlpha ≤ 1 := by
    have w1 := Rat.mul_nonneg (by grind : 0 ≤ 1 - fs) hp_ga.1
    have w2 := Rat.mul_nonneg (by grind : 0 ≤ fs - αs) hseen_ga.1
    have u1 : (1 - fs) * pile.groupAlpha ≤ (1 - fs) * 1 :=
      Rat.mul_le_mul_of_nonneg_left hp_ga.2 (by grind)
    have u2 : (fs - αs) * seen.groupAlpha ≤ (fs - αs) * 1 :=
      Rat.mul_le_mul_of_nonneg_left hseen_ga.2 (by grind)
    dsimp only [groupAlpha]
    constructor <;> grind
  have hα_in : 0 ≤ α ∧ α ≤ 1 := union_isPart hf_alpha hga_in
  have hp_alpha_in : 0 ≤ pile.alpha ∧ pile.alpha ≤ 1 := by
    rw [hp_alpha_eq]; exact union_isPart hf_alpha hp_ga
  have hseen_alpha_in : 0 ≤ seen.alpha ∧ seen.alpha ≤ 1 := by
    rw [hseen_alpha_eq]; exact union_isPart hf_alpha hseen_ga
  have hseen_col : ∀ x ∈ seen.color, 0 ≤ x ∧ x ≤ 1 := by
    cases isKnockout
    · simpa [seen] using hp_col
    · simpa [seen] using hf_col
  refine ⟨union_isPart hp_gs hfs_in, hga_in, hα_in, ?_⟩
  have hsum : (1 - fs) * pile.alpha + (fs - αs) * seen.alpha + αs = α := by
    rw [hp_alpha_eq, hseen_alpha_eq]
    dsimp only [α, groupAlpha]
    unfold union
    grind
  have scalar : ∀ {before b s mixed : Rat},
      (0 ≤ before ∧ before ≤ 1) → (0 ≤ b ∧ b ≤ 1) → (0 ≤ s ∧ s ≤ 1) → (0 ≤ mixed ∧ mixed ≤ 1) →
      0 ≤ ((1 - fs) * pile.alpha * before + ((fs - αs) * seen.alpha * b + αs * ((1 - seen.alpha) * s + seen.alpha * mixed))) / α ∧
      ((1 - fs) * pile.alpha * before + ((fs - αs) * seen.alpha * b + αs * ((1 - seen.alpha) * s + seen.alpha * mixed))) / α ≤ 1 := by
    intro before b s mixed hbef hb hs hm
    have hmix := convex_inUnit hseen_alpha_in hs hm
    have w1 : 0 ≤ (1 - fs) * pile.alpha := Rat.mul_nonneg (by grind) hp_alpha_in.1
    have w2 : 0 ≤ (fs - αs) * seen.alpha := Rat.mul_nonneg (by grind) hseen_alpha_in.1
    have hlo : 0 ≤ (1 - fs) * pile.alpha * before + ((fs - αs) * seen.alpha * b + αs * ((1 - seen.alpha) * s + seen.alpha * mixed)) := by
      have a1 := Rat.mul_nonneg w1 hbef.1
      have a2 := Rat.mul_nonneg w2 hb.1
      have a3 := Rat.mul_nonneg hαs_nonneg hmix.1
      grind
    have hhi : (1 - fs) * pile.alpha * before + ((fs - αs) * seen.alpha * b + αs * ((1 - seen.alpha) * s + seen.alpha * mixed)) ≤ α := by
      have a1 := Rat.mul_le_mul_of_nonneg_left hbef.2 w1
      have a2 := Rat.mul_le_mul_of_nonneg_left hb.2 w2
      have a3 := Rat.mul_le_mul_of_nonneg_left hmix.2 hαs_nonneg
      rw [← hsum]; grind
    exact div_le_one_nonneg hlo hhi hα_in.1
  have go : ∀ (l1 l2 l3 l4 : List Rat),
      (∀ x ∈ l1, 0 ≤ x ∧ x ≤ 1) → (∀ x ∈ l2, 0 ≤ x ∧ x ≤ 1) →
      (∀ x ∈ l3, 0 ≤ x ∧ x ≤ 1) → (∀ x ∈ l4, 0 ≤ x ∧ x ≤ 1) →
      ∀ x ∈ ((l1.zip l2).zip (l3.zip l4)).map (fun ((before, b), s, mixed) =>
        ((1 - fs) * pile.alpha * before + ((fs - αs) * seen.alpha * b + αs * ((1 - seen.alpha) * s + seen.alpha * mixed))) / α),
        0 ≤ x ∧ x ≤ 1 := by
    intro l1
    induction l1 with
    | nil => intro l2 l3 l4 _ _ _ _ x hx; simp at hx
    | cons a l1 ih =>
      intro l2 l3 l4 h1 h2 h3 h4 x hx
      cases l2 with
      | nil => simp at hx
      | cons b l2 =>
        cases l3 with
        | nil => simp at hx
        | cons c l3 =>
          cases l4 with
          | nil => simp at hx
          | cons d l4 =>
            simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact scalar (h1 a (by simp)) (h2 b (by simp)) (h3 c (by simp)) (h4 d (by simp))
            · exact ih l2 l3 l4
                (fun y hy => h1 y (by simp [hy])) (fun y hy => h2 y (by simp [hy]))
                (fun y hy => h3 y (by simp [hy])) (fun y hy => h4 y (by simp [hy])) x hx
  exact go pile.color seen.color color (inputs.blending seen.color color) hp_col hseen_col hc_col hm_col

/-- spec 070 FR13: `overprinted` stays in `[0, 1]` whenever both backdrop and source ink amounts
lie in `[0, 1]` (ISO 32000-2 Clause 11.7.4). -/
theorem overprinted_inUnit (inking : Inking) (overprints : Bool) (mode : Int)
    (isCmykGroup isProcess : Bool) (place : Nat) {b s : Rat}
    (hb : 0 ≤ b ∧ b ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1) :
    0 ≤ overprinted inking overprints mode isCmykGroup isProcess place b s ∧
    overprinted inking overprints mode isCmykGroup isProcess place b s ≤ 1 := by
  unfold overprinted; split <;> assumption

/-- spec 070 FR13: when overprinting is disabled, `overprinted` always paints the source ink amount. -/
theorem overprinted_false (inking : Inking) (mode : Int)
    (isCmykGroup isProcess : Bool) (place : Nat) (b s : Rat) :
    overprinted inking false mode isCmykGroup isProcess place b s = s := by
  simp [overprinted]

end Pdf.CompositingProof
