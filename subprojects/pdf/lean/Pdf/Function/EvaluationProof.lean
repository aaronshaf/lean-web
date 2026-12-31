import Pdf.Function.Evaluation

/-!
# Properties of PDF function evaluation (ISO 32000-2, 7.10; spec 070 FR9, FR22)

This module proves domain invariants over `Pdf.Function` (`Pdf/Function/Evaluation.lean`) and `Pdf.Calculator`
(`Pdf/Function/Calculator.lean`):

1. `Range.clip`: clamping to `[r.1, r.2]`, identity on `[r.1, r.2]`, degenerate ranges, idempotence, monotonicity, and nearest-point
   characterization.
2. `Function.interpolate`: degenerate domain and constant-range behavior, endpoints, self-interpolation, midpoint, monotonicity, strict
   monotonicity, and range preservation.
3. `Function.values` and evaluation helpers: domain-arity mismatch, explicit range-clipping characterization, identity of input clipping on
   in-domain inputs, output length matching `outputs?` across all four function types (sampled, exponential, stitching, calculator),
   sampled grid/step invariants, exponential interpolation at `x = 0` (`C0`) and `x = 1` (`C1`), and stitching subdomain dispatch and
   range clipping.
4. `Pdf.Calculator`: fuel-0 termination of `programAt`, stack-room bounds (`≤ room`) across `checked`, `Instruction.run`, and `runAll`,
   `runAll` composition, exact number recovery of `Item.ofInt`, 32-bit two's-complement conversion bounds, and operator semantics (`add`,
   `sub`, `mul`, `neg`, `abs`, `dup`, `exch`, `pop`, `div`/`idiv`/`mod` by zero, logical/comparison/rounding/conversion operators, `copy`,
   `index`).
-/

namespace Pdf

namespace Function

/-! ### Small `Rat` helper lemmas (stdlib only) -/

private theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [Rat.lt_iff_le_and_ne] at hbc ⊢
  refine ⟨Rat.le_trans hab hbc.1, fun heq => hbc.2 ?_⟩
  exact Rat.le_antisymm hbc.1 (heq ▸ hab)

private theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [Rat.lt_iff_le_and_ne] at hab ⊢
  refine ⟨Rat.le_trans hab.1 hbc, fun heq => hab.2 ?_⟩
  exact Rat.le_antisymm hab.1 (heq ▸ hbc)

private theorem rat_sub_nonneg {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 : b + -b ≤ a + -b := Rat.add_le_add_right.mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1

private theorem rat_sub_pos {a b : Rat} (h : b < a) : 0 < a - b := by
  have h1 : b + -b < a + -b := Rat.add_lt_add_right.mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1

private theorem rat_sub_le_sub_right {a b c : Rat} (h : a ≤ b) : a - c ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.add_le_add_right.mpr h

private theorem rat_sub_lt_sub_right {a b c : Rat} (h : a < b) : a - c < b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.add_lt_add_right.mpr h

private theorem rat_sub_le_sub_left {a b c : Rat} (h : b ≤ c) : a - c ≤ a - b := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.add_le_add_left.mpr (Rat.neg_le_neg h)

private theorem rat_ne_sub_of_ne {a b : Rat} (h : a ≠ b) : b - a ≠ 0 := by
  intro heq
  apply h
  have := congrArg (· + a) heq
  rw [Rat.sub_add_cancel, Rat.zero_add] at this
  exact this.symm

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_div_le_div_of_pos {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  have hcinv : 0 ≤ c⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hc)
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right hab hcinv

private theorem rat_div_lt_div_of_pos {a b c : Rat} (hab : a < b) (hc : 0 < c) :
    a / c < b / c := by
  have hcinv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_lt_mul_of_pos_right hab hcinv

private theorem rat_one_pow : ∀ n : Nat, (1 : Rat) ^ n = 1
  | 0 => Rat.pow_zero 1
  | n + 1 => by rw [Rat.pow_succ, rat_one_pow n, Rat.one_mul]

private theorem rat_one_zpow : ∀ k : Int, (1 : Rat) ^ k = 1
  | .ofNat n => by
    change (1 : Rat) ^ (n : Int) = 1
    rw [Rat.zpow_natCast, rat_one_pow]
  | .negSucc n => by
    change ((1 : Rat) ^ (n + 1))⁻¹ = 1
    rw [rat_one_pow]
    have h1 := Rat.mul_inv_cancel (1 : Rat) (by decide)
    rwa [Rat.one_mul] at h1

/-! ## 1. `Range.clip` invariants (ISO 32000-2, 7.10.1; spec 070 FR9, FR22) -/

/-- Values strictly below the lower bound clip to the lower bound. -/
theorem clip_lt_low {r : Range} {x : Rat} (hx : x < r.1) : Range.clip r x = r.1 := by
  simp [Range.clip, hx]

/-- For an ordered range, values strictly above the upper bound clip to the upper bound. -/
theorem clip_gt_high {r : Range} {x : Rat} (hr : r.1 ≤ r.2) (hx : r.2 < x) : Range.clip r x = r.2 := by
  have hnot : ¬ x < r.1 := Rat.not_lt.mpr (Rat.le_trans hr (Rat.le_of_lt hx))
  simp [Range.clip, hnot, hx]

/-- Clipping leaves any value already inside `[r.1, r.2]` unchanged. -/
theorem clip_of_mem {r : Range} {x : Rat} (hlo : r.1 ≤ x) (hhi : x ≤ r.2) : Range.clip r x = x := by
  have h1 : ¬ x < r.1 := Rat.not_lt.mpr hlo
  have h2 : ¬ r.2 < x := Rat.not_lt.mpr hhi
  simp [Range.clip, h1, h2]

/-- Clipping to a single-point range always returns that point. -/
theorem clip_eq_of_deg {r : Range} (hr : r.1 = r.2) (x : Rat) : Range.clip r x = r.1 := by
  unfold Range.clip
  split
  · rfl
  · split
    · exact hr.symm
    · rename_i h1 h2
      have hge : r.1 ≤ x := Rat.not_lt.mp h1
      have hle : x ≤ r.1 := hr ▸ Rat.not_lt.mp h2
      exact Rat.le_antisymm hle hge

/-- For an ordered range, clipping is idempotent. -/
theorem clip_idempotent {r : Range} (hr : r.1 ≤ r.2) (x : Rat) :
    Range.clip r (Range.clip r x) = Range.clip r x := by
  have ⟨hlo, hhi⟩ := Range.clip_isInside hr x
  exact clip_of_mem hlo hhi

/-- For an ordered range, clipping is monotone. -/
theorem clip_mono {r : Range} (hr : r.1 ≤ r.2) {x y : Rat} (hxy : x ≤ y) :
    Range.clip r x ≤ Range.clip r y := by
  unfold Range.clip
  by_cases hx1 : x < r.1
  · simp only [hx1, ↓reduceIte]
    split
    · exact Rat.le_refl
    · split
      · exact hr
      · exact Rat.not_lt.mp ‹_›
  · have hx1' : r.1 ≤ x := Rat.not_lt.mp hx1
    have hy1 : ¬ y < r.1 := Rat.not_lt.mpr (Rat.le_trans hx1' hxy)
    simp only [hx1, hy1, ↓reduceIte]
    by_cases hx2 : r.2 < x
    · have hy2 : r.2 < y := rat_lt_of_lt_of_le hx2 hxy
      simp only [hx2, hy2, ↓reduceIte]
      exact Rat.le_refl
    · simp only [hx2, ↓reduceIte]
      by_cases hy2 : r.2 < y
      · simp only [hy2, ↓reduceIte]
        exact Rat.not_lt.mp hx2
      · simp only [hy2, ↓reduceIte]
        exact hxy

/-- Distance between two rationals. -/
def ratDist (a b : Rat) : Rat := if a ≤ b then b - a else a - b

/-- spec 070 FR9: a number that is clipped to a range is as near to what it was as any number of the range. -/
theorem clip_nearest {r : Range} {x y : Rat} (hlo : r.1 ≤ y) (hhi : y ≤ r.2) :
    ratDist x (Range.clip r x) ≤ ratDist x y := by
  unfold Range.clip ratDist
  by_cases hx1 : x < r.1
  · have hxy : x ≤ y := Rat.le_of_lt (rat_lt_of_lt_of_le hx1 hlo)
    have hxlo : x ≤ r.1 := Rat.le_of_lt hx1
    simp only [hx1, hxlo, hxy, ↓reduceIte]
    exact rat_sub_le_sub_right hlo
  · by_cases hx2 : r.2 < x
    · have hy_le : y ≤ x := Rat.le_trans hhi (Rat.le_of_lt hx2)
      have hxr : ¬ x ≤ r.2 := Rat.not_le.mpr hx2
      have hxy : ¬ x ≤ y := Rat.not_le.mpr (rat_lt_of_le_of_lt hhi hx2)
      simp only [hx1, hx2, hxr, hxy, ↓reduceIte]
      exact rat_sub_le_sub_left hhi
    · simp only [hx1, hx2, Rat.le_refl, Rat.sub_self, ↓reduceIte]
      split
      · exact rat_sub_nonneg ‹_›
      · exact rat_sub_nonneg (Rat.le_of_lt (Rat.not_le.mp ‹_›))

/-! ## 2. `Function.interpolate` invariants (ISO 32000-2, 7.10.1; spec 070 FR9, FR22) -/

/-- When the source range is a single point, interpolation returns the target range's lower bound. -/
theorem interpolate_deg_domain {d r : Range} (hd : d.1 = d.2) (x : Rat) :
    interpolate x d r = r.1 := by
  simp [interpolate, hd]

/-- When the target range is constant, interpolation always returns that constant. -/
theorem interpolate_const_range {d r : Range} (hr : r.1 = r.2) (x : Rat) :
    interpolate x d r = r.1 := by
  unfold interpolate
  split
  · rfl
  · simp [hr, Rat.sub_self, Rat.mul_zero, Rat.div_def, Rat.zero_mul, Rat.add_zero]

/-- Interpolation maps the left endpoint of the domain to the left endpoint of the target range. -/
theorem interpolate_left (d r : Range) : interpolate d.1 d r = r.1 := by
  unfold interpolate
  split
  · rfl
  · simp [Rat.sub_self, Rat.zero_mul, Rat.div_def, Rat.add_zero]

/-- Interpolation maps the right endpoint of a non-degenerate domain to the right endpoint of the target range. -/
theorem interpolate_right {d r : Range} (hd : d.1 ≠ d.2) : interpolate d.2 d r = r.2 := by
  have hsub : d.2 - d.1 ≠ 0 := rat_ne_sub_of_ne hd
  unfold interpolate
  rw [ite_eq_right hd]
  rw [Rat.mul_comm (d.2 - d.1) (r.2 - r.1), Rat.mul_div_cancel hsub]
  rw [Rat.add_comm r.1 (r.2 - r.1), Rat.sub_add_cancel]

/-- Interpolation maps the right endpoint of an ordered non-degenerate domain (`d.1 < d.2`) to `r.2`. -/
theorem interpolate_right_lt {d r : Range} (hd : d.1 < d.2) : interpolate d.2 d r = r.2 :=
  interpolate_right fun h => Rat.lt_irrefl (h ▸ hd)

/-- Interpolating a non-degenerate range onto itself is the identity. -/
theorem interpolate_self {d : Range} (hd : d.1 ≠ d.2) (x : Rat) : interpolate x d d = x := by
  have hsub : d.2 - d.1 ≠ 0 := rat_ne_sub_of_ne hd
  unfold interpolate
  rw [ite_eq_right hd]
  rw [Rat.mul_div_cancel hsub]
  rw [Rat.add_comm d.1 (x - d.1), Rat.sub_add_cancel]

/-- For an ordered non-degenerate domain and an ordered target range, interpolation is monotone. -/
theorem interpolate_mono {d r : Range} (hd : d.1 < d.2) (hr : r.1 ≤ r.2) {x y : Rat} (hxy : x ≤ y) :
    interpolate x d r ≤ interpolate y d r := by
  have hne : d.1 ≠ d.2 := fun h => Rat.lt_irrefl (h ▸ hd)
  have hdenom : 0 < d.2 - d.1 := rat_sub_pos hd
  have hspan : 0 ≤ r.2 - r.1 := rat_sub_nonneg hr
  have hdiff : x - d.1 ≤ y - d.1 := rat_sub_le_sub_right hxy
  have hmul : (x - d.1) * (r.2 - r.1) ≤ (y - d.1) * (r.2 - r.1) :=
    Rat.mul_le_mul_of_nonneg_right hdiff hspan
  have hdiv : (x - d.1) * (r.2 - r.1) / (d.2 - d.1) ≤ (y - d.1) * (r.2 - r.1) / (d.2 - d.1) :=
    rat_div_le_div_of_pos hmul hdenom
  unfold interpolate
  rw [ite_eq_right hne, ite_eq_right hne]
  exact Rat.add_le_add_left.mpr hdiv

/-- For strictly ordered domain and target ranges, interpolation is strictly monotone. -/
theorem interpolate_strictMono {d r : Range} (hd : d.1 < d.2) (hr : r.1 < r.2) {x y : Rat} (hxy : x < y) :
    interpolate x d r < interpolate y d r := by
  have hne : d.1 ≠ d.2 := fun h => Rat.lt_irrefl (h ▸ hd)
  have hdenom : 0 < d.2 - d.1 := rat_sub_pos hd
  have hspan : 0 < r.2 - r.1 := rat_sub_pos hr
  have hdiff : x - d.1 < y - d.1 := rat_sub_lt_sub_right hxy
  have hmul : (x - d.1) * (r.2 - r.1) < (y - d.1) * (r.2 - r.1) :=
    Rat.mul_lt_mul_of_pos_right hdiff hspan
  have hdiv : (x - d.1) * (r.2 - r.1) / (d.2 - d.1) < (y - d.1) * (r.2 - r.1) / (d.2 - d.1) :=
    rat_div_lt_div_of_pos hmul hdenom
  unfold interpolate
  rw [ite_eq_right hne, ite_eq_right hne]
  exact Rat.add_lt_add_left.mpr hdiv

/-- For an ordered target range, interpolating any point inside the domain produces a value inside the target range. -/
theorem interpolate_mem_range {d r : Range} {x : Rat} (hlo : d.1 ≤ x) (hhi : x ≤ d.2) (hr : r.1 ≤ r.2) :
    r.1 ≤ interpolate x d r ∧ interpolate x d r ≤ r.2 := by
  by_cases hdeg : d.1 = d.2
  · rw [interpolate_deg_domain hdeg]
    exact ⟨Rat.le_refl, hr⟩
  · have hd : d.1 < d.2 := Rat.lt_of_le_of_ne (Rat.le_trans hlo hhi) hdeg
    have h1 := interpolate_mono hd hr hlo
    have h2 := interpolate_mono hd hr hhi
    rw [interpolate_left] at h1
    rw [interpolate_right hdeg] at h2
    exact ⟨h1, h2⟩

/-- Interpolation maps the midpoint of a non-degenerate domain to the midpoint of the target range. -/
theorem interpolate_midpoint {d r : Range} (hd : d.1 ≠ d.2) :
    interpolate ((d.1 + d.2) / 2) d r = (r.1 + r.2) / 2 := by
  have hsub : d.2 - d.1 ≠ 0 := rat_ne_sub_of_ne hd
  have htwo : (2 : Rat) ≠ 0 := by decide
  have htwo_eq : ∀ a : Rat, a * 2 = a + a := fun a => by
    have h11 : (2 : Rat) = 1 + 1 := by
      rw [← Rat.intCast_ofNat, ← Rat.intCast_one, ← Rat.intCast_add]; rfl
    rw [h11, Rat.mul_add, Rat.mul_one]
  unfold interpolate
  rw [ite_eq_right hd]
  have hmid : (d.1 + d.2) / 2 - d.1 = (d.2 - d.1) / 2 := by
    rw [Rat.div_def, Rat.div_def]
    calc (d.1 + d.2) * (2 : Rat)⁻¹ - d.1
        = (d.1 + d.2) * (2 : Rat)⁻¹ - d.1 * (2 * (2 : Rat)⁻¹) := by
          rw [Rat.mul_inv_cancel 2 htwo, Rat.mul_one]
      _ = ((d.1 + d.2) - d.1 * 2) * (2 : Rat)⁻¹ := by
          rw [← Rat.mul_assoc d.1 2 (2 : Rat)⁻¹, ← rat_sub_mul]
      _ = (d.2 - d.1) * (2 : Rat)⁻¹ := by
          congr 1
          rw [htwo_eq, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc]
          rw [Rat.add_comm d.1 d.2, Rat.add_assoc d.2 d.1 (-d.1), Rat.add_neg_cancel, Rat.add_zero]
          rw [← Rat.sub_eq_add_neg]
  rw [hmid]
  have hcancel : (d.2 - d.1) / 2 * (r.2 - r.1) / (d.2 - d.1) = (r.2 - r.1) / 2 := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    have h1 : (d.2 - d.1) * (2 : Rat)⁻¹ * (r.2 - r.1) * (d.2 - d.1)⁻¹ =
        (r.2 - r.1) * (2 : Rat)⁻¹ * ((d.2 - d.1) * (d.2 - d.1)⁻¹) := by
      rw [Rat.mul_assoc (d.2 - d.1) (2 : Rat)⁻¹ (r.2 - r.1)]
      rw [Rat.mul_comm (2 : Rat)⁻¹ (r.2 - r.1)]
      rw [← Rat.mul_assoc (d.2 - d.1) (r.2 - r.1) (2 : Rat)⁻¹]
      rw [Rat.mul_assoc ((d.2 - d.1) * (r.2 - r.1)) (2 : Rat)⁻¹ (d.2 - d.1)⁻¹]
      rw [Rat.mul_comm (2 : Rat)⁻¹ (d.2 - d.1)⁻¹]
      rw [← Rat.mul_assoc ((d.2 - d.1) * (r.2 - r.1)) (d.2 - d.1)⁻¹ (2 : Rat)⁻¹]
      rw [Rat.mul_assoc (d.2 - d.1) (r.2 - r.1) (d.2 - d.1)⁻¹]
      rw [Rat.mul_comm (r.2 - r.1) (d.2 - d.1)⁻¹]
      rw [← Rat.mul_assoc (d.2 - d.1) (d.2 - d.1)⁻¹ (r.2 - r.1)]
      rw [Rat.mul_assoc ((d.2 - d.1) * (d.2 - d.1)⁻¹) (r.2 - r.1) (2 : Rat)⁻¹]
      rw [Rat.mul_comm ((d.2 - d.1) * (d.2 - d.1)⁻¹) ((r.2 - r.1) * (2 : Rat)⁻¹)]
    rw [h1, Rat.mul_inv_cancel _ hsub, Rat.mul_one]
  rw [hcancel, Rat.div_def, Rat.div_def]
  calc r.1 + (r.2 - r.1) * (2 : Rat)⁻¹
      = r.1 * (2 * (2 : Rat)⁻¹) + (r.2 - r.1) * (2 : Rat)⁻¹ := by
        rw [Rat.mul_inv_cancel 2 htwo, Rat.mul_one]
    _ = (r.1 * 2 + (r.2 - r.1)) * (2 : Rat)⁻¹ := by
        rw [← Rat.mul_assoc r.1 2 (2 : Rat)⁻¹, ← Rat.add_mul]
    _ = (r.1 + r.2) * (2 : Rat)⁻¹ := by
        congr 1
        rw [htwo_eq, Rat.sub_eq_add_neg, Rat.add_assoc r.1 r.1 (r.2 + -r.1)]
        rw [Rat.add_comm r.2 (-r.1), ← Rat.add_assoc r.1 (-r.1) r.2, Rat.add_neg_cancel, Rat.zero_add]

/-! ## 3. `Function.values` and evaluation invariants (ISO 32000-2, 7.10.1–7.10.4; spec 070 FR9, FR22) -/

/-- Calling a function with the wrong number of arguments always fails with `.arguments`. -/
theorem values_domain_mismatch (f : Function) (inputs : List Rat) (h : inputs.length ≠ f.domain.length) :
    f.values inputs = .error .arguments := by
  unfold values
  simp [h]

/-- When a function has a `range`, `values` clips the result of `valuesInside` to that range (or fails with `.results` on length mismatch). -/
theorem values_of_range_some {f : Function} {inputs : List Rat} {range : List Range}
    (hlen : inputs.length = f.domain.length) (hrange : f.range? = some range) :
    f.values inputs =
      match f.valuesInside ((f.domain.zip inputs).map fun (r, x) => r.clip x) with
      | .ok found =>
        if found.length = range.length then .ok ((range.zip found).map fun (r, x) => r.clip x)
        else .error .results
      | .error e => .error e := by
  unfold values
  rw [ite_eq_right (by omega), hrange]
  cases f.valuesInside ((f.domain.zip inputs).map fun (r, x) => r.clip x) <;> simp

/-- When a function has no `range`, `values` returns `valuesInside` on the domain-clipped inputs verbatim. -/
theorem values_of_range_none {f : Function} {inputs : List Rat}
    (hlen : inputs.length = f.domain.length) (hrange : f.range? = none) :
    f.values inputs = f.valuesInside ((f.domain.zip inputs).map fun (r, x) => r.clip x) := by
  unfold values
  rw [ite_eq_right (by omega), hrange]
  cases f.valuesInside ((f.domain.zip inputs).map fun (r, x) => r.clip x) <;> rfl

/-- Domain clipping is the identity on inputs that already lie inside their corresponding domain ranges. -/
theorem clip_inputs_of_in_domain : ∀ {domain : List Range} {inputs : List Rat},
    inputs.length = domain.length →
    (∀ i (hi : i < domain.length) (hj : i < inputs.length), domain[i].1 ≤ inputs[i] ∧ inputs[i] ≤ domain[i].2) →
    (domain.zip inputs).map (fun (r, x) => r.clip x) = inputs
  | [], [], _, _ => rfl
  | r :: rs, x :: xs, hlen, hmem => by
    simp only [List.zip_cons_cons, List.map_cons]
    have h0 := hmem 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [clip_of_mem h0.1 h0.2]
    congr 1
    refine clip_inputs_of_in_domain (by simpa using hlen) fun i hi hj => ?_
    exact hmem (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)

/-- If `outputsOfAll? fs = some n`, every function in `fs` declares `outputs? = some n`. -/
theorem outputsOfAll?_mem : ∀ {fs : List Function} {n : Nat},
    outputsOfAll? fs = some n → ∀ g ∈ fs, g.outputs? = some n
  | [], _, h => by simp [outputsOfAll?] at h
  | [f], n, h => by
    simp only [outputsOfAll?] at h
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact h
  | f :: g :: rest, n, h => by
    simp only [outputsOfAll?, Option.bind_eq_bind] at h
    cases hf : f.outputs? with
    | none => simp [hf] at h
    | some nf =>
      cases hrest : outputsOfAll? (g :: rest) with
      | none => simp [hf, hrest] at h
      | some nr =>
        simp [hf, hrest] at h
        obtain ⟨heq, hnf⟩ := h
        have hnr : nr = n := heq.symm.trans hnf
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hnf ▸ hf
        · exact outputsOfAll?_mem (hnr ▸ hrest) x hx'

/-- Dispatching to an in-bounds part index evaluates that exact child function. -/
theorem valuesOfPart_getElem : ∀ {fs : List Function} {part : Nat} (h : part < fs.length) (x : Rat),
    valuesOfPart fs part x = fs[part].values [x]
  | _ :: _, 0, _, _ => by simp [valuesOfPart]
  | _ :: rest, part + 1, h, x => by
    simp only [valuesOfPart, List.getElem_cons_succ]
    exact valuesOfPart_getElem (by simpa using h) x

/-- Dispatching to an out-of-bounds part index fails with `.arguments`. -/
theorem valuesOfPart_ge : ∀ {fs : List Function} {part : Nat},
    fs.length ≤ part → ∀ x : Rat, valuesOfPart fs part x = .error .arguments
  | [], _, _, _ => by simp [valuesOfPart]
  | _ :: rest, part + 1, h, x => by
    simp only [valuesOfPart]
    exact valuesOfPart_ge (by simpa using h) x

/-- `valuesOfPart` only ever invokes a member of the function list. -/
theorem valuesOfPart_mem : ∀ {fs : List Function} {part : Nat} {x : Rat} {outputs : List Rat},
    valuesOfPart fs part x = .ok outputs → ∃ g ∈ fs, g.values [x] = .ok outputs
  | [], _, _, _, h => by simp [valuesOfPart] at h
  | f :: _, 0, x, _, h => by
    simp only [valuesOfPart] at h
    exact ⟨f, List.mem_cons_self, h⟩
  | _ :: rest, part + 1, x, _, h => by
    simp only [valuesOfPart] at h
    obtain ⟨g, hg, hv⟩ := valuesOfPart_mem h
    exact ⟨g, List.mem_cons_of_mem _ hg, hv⟩

private theorem values_domain_eq_of_ok {f : Function} {inputs outputs : List Rat}
    (hv : f.values inputs = .ok outputs) : inputs.length = f.domain.length :=
  if h : inputs.length = f.domain.length then h
  else by rw [values_domain_mismatch f inputs h] at hv; cases hv

/-- Whenever a function succeeds and reports `outputs? = some n`, its output list has length `n`. -/
theorem values_outputs?_length : ∀ {f : Function} {inputs outputs : List Rat} {n : Nat},
    f.values inputs = .ok outputs → f.outputs? = some n → outputs.length = n
  | .sampled domain range cells encode decode bits samples, inputs, outputs, n, hv, ho => by
    simp only [outputs?, Option.some.injEq] at ho
    subst ho
    rw [values_of_range_some (values_domain_eq_of_ok hv) rfl] at hv
    split at hv
    · split at hv
      · cases hv
        rename_i hlen
        simp [hlen]
      · cases hv
    · cases hv
  | .calculator domain range program, inputs, outputs, n, hv, ho => by
    simp only [outputs?, Option.some.injEq] at ho
    subst ho
    rw [values_of_range_some (values_domain_eq_of_ok hv) rfl] at hv
    split at hv
    · split at hv
      · cases hv
        rename_i hlen
        simp [hlen]
      · cases hv
    · cases hv
  | .exponential domain range first last expN, inputs, outputs, n, hv, ho => by
    simp only [outputs?] at ho
    split at ho
    · rename_i hcond
      simp only [Option.some.injEq] at ho
      subst ho
      simp only [Bool.and_eq_true, decide_eq_true_eq, fits, Option.all_eq_true] at hcond
      obtain ⟨hfl, hfits⟩ := hcond
      have hdom : inputs.length = domain.length := values_domain_eq_of_ok hv
      cases hr : range with
      | some r =>
        have hrl : r.length = first.length := hfits r hr
        rw [values_of_range_some (range := r) hdom (by simp [range?, hr])] at hv
        split at hv
        · split at hv
          · cases hv
            rename_i hlen
            simp [hlen, hrl]
          · cases hv
        · cases hv
      | none =>
        rw [values_of_range_none hdom (by simp [range?, hr])] at hv
        simp only [valuesInside, bind, Except.bind, pure, Except.pure] at hv
        split at hv
        · cases hv
        · cases hv
          simp [hfl]
    · cases ho
  | .stitching domain range functions bounds encode, inputs, outputs, n, hv, ho => by
    simp only [outputs?, Option.filter_eq_some_iff] at ho
    obtain ⟨hall, hfits⟩ := ho
    simp only [fits, Option.all_eq_true] at hfits
    have hdom : inputs.length = domain.length := values_domain_eq_of_ok hv
    cases hr : range with
    | some r =>
      have hrl : r.length = n := by simpa using hfits r hr
      rw [values_of_range_some (range := r) hdom (by simp [range?, hr])] at hv
      split at hv
      · split at hv
        · cases hv
          rename_i hlen
          simp [hlen, hrl]
        · cases hv
      · cases hv
    | none =>
      rw [values_of_range_none hdom (by simp [range?, hr])] at hv
      simp only [valuesInside] at hv
      obtain ⟨g, hg, hgv⟩ := valuesOfPart_mem hv
      have hgo : g.outputs? = some n := outputsOfAll?_mem hall g hg
      have : sizeOf g < sizeOf (Function.stitching domain range functions bounds encode) := by
        have hmem_sz : sizeOf g < sizeOf functions := List.sizeOf_lt_of_mem hg
        have hst : sizeOf functions < sizeOf (Function.stitching domain range functions bounds encode) := by
          simp +arith [Function.stitching.sizeOf_spec]
        exact Nat.lt_trans hmem_sz hst
      exact values_outputs?_length hgv hgo
termination_by f _ _ _ => sizeOf f

/-- `steps` preserves the number of dimensions. -/
theorem steps_length : ∀ (cells : List Nat) (s : Nat), (steps cells s).length = cells.length
  | [], _ => rfl
  | _ :: rest, s => by simp [steps, steps_length rest]

/-- `sampledValues` produces `min outputs decode.length` values. -/
theorem sampledValues_length (domain : List Range) (outputs : Nat) (cells : List Nat) (encode decode : List Range)
    (bits : Nat) (samples : ByteArray) (inputs : List Rat) :
    (sampledValues domain outputs cells encode decode bits samples inputs).length = min outputs decode.length := by
  simp [sampledValues]

/-- When every fractional coordinate is `0`, `between` reads only the exact grid point. -/
theorem between_on_grid (sample : Nat → Rat) : ∀ (dims : List (Nat × Nat × Rat)) (offset : Nat),
    (∀ d ∈ dims, d.2.2 = 0) →
    between sample dims offset = sample (dims.foldl (fun acc d => acc + d.1 * d.2.1) offset)
  | [], offset, _ => rfl
  | (step, before, part) :: rest, offset, h => by
    have h0 : part = 0 := h (step, before, part) List.mem_cons_self
    subst h0
    simp only [between, ↓reduceIte, List.foldl_cons]
    exact between_on_grid sample rest (offset + step * before) (fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- Every successful sampled function evaluation returns `range.length` values. -/
theorem sampled_values_length {domain range : List Range} {cells : List Nat} {encode decode : List Range}
    {bits : Nat} {samples : ByteArray} {inputs outputs : List Rat}
    (h : (Function.sampled domain range cells encode decode bits samples).values inputs = .ok outputs) :
    outputs.length = range.length :=
  values_outputs?_length h rfl

/-! ### Exponential functions (ISO 32000-2, 7.10.3) -/

/-- `kept 0 = .ok 0`. -/
theorem kept_zero : kept 0 = .ok 0 := by
  unfold kept
  simp

/-- `kept 1 = .ok 1`. -/
theorem kept_one : kept 1 = .ok 1 := by
  unfold kept
  simp

/-- `0⁰ = 1` in `Function.power`. -/
theorem power_zero_zero : Function.power 0 0 = .ok 1 := by
  simp [Function.power]

/-- For positive exponent `n`, `0ⁿ = 0`. -/
theorem power_zero_pos {n : Rat} (hn : 0 < n) : Function.power 0 n = .ok 0 := by
  have hne : n ≠ 0 := fun h => Rat.lt_irrefl (h ▸ hn)
  have hnotneg : ¬ n < 0 := Rat.not_lt.mpr (Rat.le_of_lt hn)
  simp [Function.power, hne, hnotneg]

/-- For negative exponent `n`, `0ⁿ` fails with `.undefinedResult`. -/
theorem power_zero_neg {n : Rat} (hn : n < 0) : Function.power 0 n = .error .undefinedResult := by
  have hne : n ≠ 0 := fun h => Rat.lt_irrefl (h ▸ hn)
  simp [Function.power, hne, hn]

/-- For any integer exponent `y` with `|y| ≤ 64`, `1ʸ = 1`. -/
theorem power_one_int {y : Rat} (hden : y.den = 1) (habs : y.num.natAbs ≤ 64) :
    Function.power 1 y = .ok 1 := by
  unfold Function.power
  by_cases hy0 : y = 0
  · simp [hy0]
  · have h1ne0 : (1 : Rat) ≠ 0 := by decide
    simp only [hy0, h1ne0, hden, ne_eq, not_true_eq_false, habs, ↓reduceIte]
    rw [rat_one_zpow]
    exact kept_one

/-- `1¹ = 1` in `Function.power`. -/
theorem power_one_one : Function.power 1 1 = .ok 1 :=
  power_one_int rfl (by decide)

private theorem exp_map_zero : ∀ {first last : List Rat},
    first.length = last.length → (first.zip last).map (fun (a, b) => a + 0 * (b - a)) = first
  | [], [], _ => rfl
  | a :: as, b :: bs, hlen => by
    simp only [List.zip_cons_cons, List.map_cons, Rat.zero_mul, Rat.add_zero]
    have ih := exp_map_zero (first := as) (last := bs) (by simpa using hlen)
    simp only [Rat.zero_mul, Rat.add_zero] at ih
    exact congrArg (a :: ·) ih

private theorem exp_map_one : ∀ {first last : List Rat},
    first.length = last.length → (first.zip last).map (fun (a, b) => a + 1 * (b - a)) = last
  | [], [], _ => rfl
  | a :: as, b :: bs, hlen => by
    simp only [List.zip_cons_cons, List.map_cons, Rat.one_mul]
    rw [Rat.add_comm a (b - a), Rat.sub_add_cancel]
    exact congrArg (b :: ·) (by simpa [Rat.one_mul] using exp_map_one (first := as) (last := bs) (by simpa using hlen))

/-- At `x = 0` with positive `n`, an unclipped exponential function returns `C0` (`first`). -/
theorem exponential_at_zero {d : Range} {first last : List Rat} {n : Rat}
    (hlo : d.1 ≤ 0) (hhi : 0 ≤ d.2) (hn : 0 < n) (hlen : first.length = last.length) :
    (Function.exponential [d] none first last n).values [0] = .ok first := by
  rw [values_of_range_none rfl rfl]
  simp only [domain, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
  rw [clip_of_mem hlo hhi]
  simp only [valuesInside, List.headD_cons, power_zero_pos hn, bind, Except.bind, pure, Except.pure]
  exact congrArg Except.ok (exp_map_zero hlen)

/-- At `x = 0` with positive `n`, a ranged exponential function returns `C0` clipped to `range`. -/
theorem exponential_at_zero_ranged {d : Range} {r : List Range} {first last : List Rat} {n : Rat}
    (hlo : d.1 ≤ 0) (hhi : 0 ≤ d.2) (hn : 0 < n)
    (hlen : first.length = last.length) (hrlen : r.length = first.length) :
    (Function.exponential [d] (some r) first last n).values [0] =
      .ok ((r.zip first).map fun (rg, y) => rg.clip y) := by
  rw [values_of_range_some rfl rfl]
  simp only [domain, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
  rw [clip_of_mem hlo hhi]
  simp only [valuesInside, List.headD_cons, power_zero_pos hn, bind, Except.bind, pure, Except.pure]
  rw [exp_map_zero hlen, ite_eq_left hrlen.symm]

/-- At `x = 1` with any integer exponent `|n| ≤ 64`, an unclipped exponential function returns `C1` (`last`). -/
theorem exponential_at_one_int {d : Range} {first last : List Rat} {n : Rat}
    (hlo : d.1 ≤ 1) (hhi : 1 ≤ d.2) (hden : n.den = 1) (habs : n.num.natAbs ≤ 64)
    (hlen : first.length = last.length) :
    (Function.exponential [d] none first last n).values [1] = .ok last := by
  rw [values_of_range_none rfl rfl]
  simp only [domain, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
  rw [clip_of_mem hlo hhi]
  simp only [valuesInside, List.headD_cons, power_one_int hden habs, bind, Except.bind, pure, Except.pure]
  exact congrArg Except.ok (exp_map_one hlen)

/-- At `x = 1` with `n = 1`, an unclipped exponential function returns `C1` (`last`). -/
theorem exponential_at_one {d : Range} {first last : List Rat}
    (hlo : d.1 ≤ 1) (hhi : 1 ≤ d.2) (hlen : first.length = last.length) :
    (Function.exponential [d] none first last 1).values [1] = .ok last :=
  exponential_at_one_int hlo hhi rfl (by decide) hlen

/-- At `x = 1` with `n = 1`, a ranged exponential function returns `C1` clipped to `range`. -/
theorem exponential_at_one_ranged {d : Range} {r : List Range} {first last : List Rat}
    (hlo : d.1 ≤ 1) (hhi : 1 ≤ d.2)
    (hlen : first.length = last.length) (hrlen : r.length = last.length) :
    (Function.exponential [d] (some r) first last 1).values [1] =
      .ok ((r.zip last).map fun (rg, y) => rg.clip y) := by
  rw [values_of_range_some rfl rfl]
  simp only [domain, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
  rw [clip_of_mem hlo hhi]
  simp only [valuesInside, List.headD_cons, power_one_one, bind, Except.bind, pure, Except.pure]
  rw [exp_map_one hlen, ite_eq_left hrlen.symm]

/-- Output length of a valid exponential function equals `first.length`. -/
theorem exponential_values_length {domain : List Range} {range : Option (List Range)} {first last : List Rat} {n : Rat}
    {inputs outputs : List Rat}
    (hlen : first.length = last.length) (hfits : fits range first.length = true)
    (hv : (Function.exponential domain range first last n).values inputs = .ok outputs) :
    outputs.length = first.length :=
  values_outputs?_length hv (by simp [outputs?, hlen, ← hlen ▸ hfits])

/-! ### Stitching functions (ISO 32000-2, 7.10.4) -/

/-- When `bounds` starts with `d.1`, the start of the domain maps to subdomain `0`. -/
theorem partOf_domain_start {d : Range} {bounds : List Rat} (h : bounds.head? = some d.1) :
    partOf d bounds d.1 = 0 := by
  simp [partOf, h]

/-- With no bounds, every input maps to subdomain `0`. -/
theorem partOf_empty_bounds (d : Range) (x : Rat) : partOf d [] x = 0 := by
  simp [partOf]

private theorem length_takeWhile_le {α : Type} (p : α → Bool) : ∀ xs : List α, (xs.takeWhile p).length ≤ xs.length
  | [] => Nat.zero_le 0
  | x :: xs => by
    simp only [List.takeWhile_cons, List.length_cons]
    split
    · exact Nat.succ_le_succ (length_takeWhile_le p xs)
    · exact Nat.zero_le _

/-- The subdomain index returned by `partOf` never exceeds `bounds.length`. -/
theorem partOf_le_bounds_length (d : Range) (bounds : List Rat) (x : Rat) :
    partOf d bounds x ≤ bounds.length := by
  unfold partOf
  split
  · exact Nat.zero_le _
  · exact length_takeWhile_le _ _

/-- Subdomain dispatch equation for a stitching function's `valuesInside`. -/
theorem stitching_valuesInside_dispatch (domain : List Range) (range : Option (List Range))
    (functions : List Function) (bounds : List Rat) (encode : List Range) (inputs : List Rat) :
    let x := inputs.headD 0
    let d := domain.headD (0, 0)
    let part := partOf d bounds x
    let own : Range := ((d.1 :: bounds)[part]?.getD d.1, bounds[part]?.getD d.2)
    (Function.stitching domain range functions bounds encode).valuesInside inputs =
      valuesOfPart functions part (interpolate x own (encode[part]?.getD (0, 0))) := by
  simp [valuesInside]

/-- spec 070 FR9: a function made of others gives as many numbers as it has ranges, each in its own. -/
theorem stitching_values_range_clipped {domain : List Range} {range : List Range}
    {functions : List Function} {bounds : List Rat} {encode : List Range}
    {inputs outputs : List Rat}
    (hv : (Function.stitching domain (some range) functions bounds encode).values inputs = .ok outputs)
    (ordered : ∀ r ∈ range, r.1 ≤ r.2) :
    outputs.length = range.length ∧
      ∀ i (hi : i < outputs.length) (hr : i < range.length), range[i].1 ≤ outputs[i] ∧ outputs[i] ≤ range[i].2 :=
  functions_total hv rfl ordered

/-- Every successful calculator function evaluation returns `range.length` values. -/
theorem calculator_values_length {domain range : List Range} {program : List Calculator.Instruction}
    {inputs outputs : List Rat}
    (hv : (Function.calculator domain range program).values inputs = .ok outputs) :
    outputs.length = range.length :=
  values_outputs?_length hv rfl

end Function

/-! ## 4. `Pdf.Calculator` invariants (ISO 32000-2, 7.10.5 & annex B; spec 070 FR9, FR22) -/

namespace Calculator

/-- `programAt` immediately fails with `.wrong` when fuel is `0`. -/
theorem programAt_fuel_zero (bytes : ByteArray) (atMost pos : Nat) (blocks : List Block) :
    programAt bytes atMost 0 pos blocks = .error (.wrong ⟨pos, .program⟩) := rfl

/-- `checked` succeeds exactly when the stack size does not exceed `room`, returning the stack unchanged. -/
theorem checked_eq_ok {stack stack' : Stack} :
    checked stack = .ok stack' ↔ stack' = stack ∧ stack.length ≤ room := by
  unfold checked
  by_cases h : stack.length ≤ room
  · simp [h, eq_comm]
  · simp [h]

/-- `checked` returns `.stackOverflow` whenever the stack size exceeds `room`. -/
theorem checked_overflow {stack : Stack} (h : room < stack.length) :
    checked stack = .error .stackOverflow := by
  unfold checked
  simp [Nat.not_le.mpr h]

mutual

/-- Every successful instruction execution respects the `room` stack bound. -/
theorem Instruction.run_length_le_room : ∀ {instr : Instruction} {stack stack' : Stack},
    stack.length ≤ room → instr.run stack = .ok stack' → stack'.length ≤ room
  | .push item, stack, stack', _, h => by
    simp only [Instruction.run] at h
    obtain ⟨rfl, hlen⟩ := checked_eq_ok.mp h
    exact hlen
  | .operator does, stack, stack', _, h => by
    simp only [Instruction.run, bind, Except.bind] at h
    split at h
    · cases h
    · obtain ⟨rfl, hlen⟩ := checked_eq_ok.mp h
      exact hlen
  | .choice first second, stack, stack', hlen, h => by
    simp only [Instruction.run] at h
    cases stack with
    | nil => cases h
    | cons top rest =>
      cases top with
      | boolean b =>
        have hrest : rest.length ≤ room := by simp at hlen; omega
        cases b
        · exact runAll_length_le_room hrest h
        · exact runAll_length_le_room hrest h
      | integer _ => cases h
      | real _ => cases h

/-- spec 070 FR9: a program never has more on its stack than fits. -/
theorem runAll_length_le_room : ∀ {program : List Instruction} {stack stack' : Stack},
    stack.length ≤ room → runAll program stack = .ok stack' → stack'.length ≤ room
  | [], stack, stack', hlen, h => by
    simp only [runAll] at h
    cases h
    exact hlen
  | instr :: rest, stack, stack', hlen, h => by
    simp only [runAll, bind, Except.bind] at h
    cases hi : instr.run stack with
    | error e => simp [hi] at h
    | ok mid =>
      simp [hi] at h
      exact runAll_length_le_room (Instruction.run_length_le_room hlen hi) h

end

/-- Running an empty instruction list leaves the stack unchanged. -/
theorem runAll_nil (stack : Stack) : runAll [] stack = .ok stack := rfl

/-- Executing a concatenated program runs the first half and feeds its stack into the second half. -/
theorem runAll_append : ∀ (p q : List Instruction) (stack : Stack),
    runAll (p ++ q) stack = match runAll p stack with
      | .ok mid => runAll q mid
      | .error e => .error e
  | [], q, stack => rfl
  | instr :: rest, q, stack => by
    simp only [List.cons_append, runAll, bind, Except.bind]
    cases instr.run stack with
    | error e => rfl
    | ok mid => exact runAll_append rest q mid

/-- `Item.ofInt` always preserves the exact rational value of the integer. -/
theorem Item.ofInt_number? (n : Int) : (Item.ofInt n).number? = some (n : Rat) := by
  unfold Item.ofInt
  split <;> rfl

/-- `bitsOf` always produces an unsigned 32-bit value. -/
theorem bitsOf_lt (n : Int) : bitsOf n < 2 ^ 32 := by
  unfold bitsOf
  have hpos : (0 : Int) < 2 ^ 32 := by decide
  have hmod_nonneg : 0 ≤ n % (2 ^ 32 : Int) := Int.emod_nonneg n (by decide)
  have hmod_lt : n % (2 ^ 32 : Int) < (2 ^ 32 : Int) := Int.emod_lt_of_pos n hpos
  omega

/-- `ofBits` maps every unsigned 32-bit value into signed 32-bit range `[-2^31, 2^31)`. -/
theorem ofBits_bounds {b : Nat} (hb : b < 2 ^ 32) : -2 ^ 31 ≤ ofBits b ∧ ofBits b < 2 ^ 31 := by
  unfold ofBits
  split <;> omega

/-- `ofBits` is a left inverse of `bitsOf` on signed 32-bit integers. -/
theorem ofBits_bitsOf_of_signed {n : Int} (hlo : -2 ^ 31 ≤ n) (hhi : n < 2 ^ 31) :
    ofBits (bitsOf n) = n := by
  unfold ofBits bitsOf
  split <;> omega

/-! ### Basic operator semantics (PostScript annex B) -/

theorem operator_add_int (a b : Int) (rest : Stack) :
    operator? "add" = some (two (· + ·) (· + ·)) ∧
    two (· + ·) (· + ·) (.integer b :: .integer a :: rest) = .ok (.ofInt (a + b) :: rest) :=
  ⟨rfl, rfl⟩

theorem operator_sub_int (a b : Int) (rest : Stack) :
    operator? "sub" = some (two (· - ·) (· - ·)) ∧
    two (· - ·) (· - ·) (.integer b :: .integer a :: rest) = .ok (.ofInt (a - b) :: rest) :=
  ⟨rfl, rfl⟩

theorem operator_mul_int (a b : Int) (rest : Stack) :
    operator? "mul" = some (two (· * ·) (· * ·)) ∧
    two (· * ·) (· * ·) (.integer b :: .integer a :: rest) = .ok (.ofInt (a * b) :: rest) :=
  ⟨rfl, rfl⟩

theorem operator_neg_int (n : Int) (rest : Stack) :
    ∃ op, operator? "neg" = some op ∧ op (.integer n :: rest) = .ok (.ofInt (-n) :: rest) :=
  ⟨_, rfl, rfl⟩

theorem operator_neg_real (x : Rat) (rest : Stack) :
    ∃ op, operator? "neg" = some op ∧ op (.real x :: rest) = .ok (.real (-x) :: rest) :=
  ⟨_, rfl, rfl⟩

theorem operator_abs_int (n : Int) (rest : Stack) :
    ∃ op, operator? "abs" = some op ∧ op (.integer n :: rest) = .ok (.ofInt n.natAbs :: rest) :=
  ⟨_, rfl, rfl⟩

theorem operator_abs_real (x : Rat) (rest : Stack) :
    ∃ op, operator? "abs" = some op ∧
      op (.real x :: rest) = .ok (.real (if x < 0 then -x else x) :: rest) ∧
      0 ≤ (if x < 0 then -x else x) := by
  refine ⟨_, rfl, rfl, ?_⟩
  split
  · rename_i hx
    have h0 : 0 < -x := by
      have h1 : x + -x < 0 + -x := Rat.add_lt_add_right.mpr hx
      rwa [Rat.add_neg_cancel, Rat.zero_add] at h1
    exact Rat.le_of_lt h0
  · exact Rat.not_lt.mp ‹_›

theorem operator_dup (a : Item) (rest : Stack) :
    ∃ op, operator? "dup" = some op ∧ op (a :: rest) = .ok (a :: a :: rest) ∧ op [] = .error .stackUnderflow :=
  ⟨_, rfl, rfl, rfl⟩

theorem operator_exch (a b : Item) (rest : Stack) :
    ∃ op, operator? "exch" = some op ∧
      op (b :: a :: rest) = .ok (a :: b :: rest) ∧
      op [a] = .error .stackUnderflow ∧
      op [] = .error .stackUnderflow :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem operator_pop (a : Item) (rest : Stack) :
    ∃ op, operator? "pop" = some op ∧ op (a :: rest) = .ok rest ∧ op [] = .error .stackUnderflow :=
  ⟨_, rfl, rfl, rfl⟩

theorem operator_div_zero (a : Item) (rest : Stack) (x : Rat) (ha : a.number? = some x) :
    ∃ op, operator? "div" = some op ∧ op (.integer 0 :: a :: rest) = .error .undefinedResult := by
  refine ⟨_, rfl, ?_⟩
  cases a with
  | boolean _ => simp [Item.number?] at ha
  | integer n => simp [twoToReal, Item.number?]; rfl
  | real r => simp [twoToReal, Item.number?]; rfl

theorem operator_idiv_zero (a : Int) (rest : Stack) :
    ∃ op, operator? "idiv" = some op ∧ op (.integer 0 :: .integer a :: rest) = .error .undefinedResult :=
  ⟨_, rfl, by simp [dividing]⟩

theorem operator_mod_zero (a : Int) (rest : Stack) :
    ∃ op, operator? "mod" = some op ∧ op (.integer 0 :: .integer a :: rest) = .error .undefinedResult :=
  ⟨_, rfl, by simp [dividing]⟩

theorem operator_true (stack : Stack) :
    ∃ op, operator? "true" = some op ∧ op stack = .ok (.boolean true :: stack) :=
  ⟨_, rfl, rfl⟩

theorem operator_false (stack : Stack) :
    ∃ op, operator? "false" = some op ∧ op stack = .ok (.boolean false :: stack) :=
  ⟨_, rfl, rfl⟩

theorem operator_not_bool (b : Bool) (rest : Stack) :
    ∃ op, operator? "not" = some op ∧ op (.boolean b :: rest) = .ok (.boolean (!b) :: rest) :=
  ⟨_, rfl, rfl⟩

theorem operator_not_int (a : Int) (rest : Stack) :
    ∃ op, operator? "not" = some op ∧ op (.integer a :: rest) = .ok (.integer (-a - 1) :: rest) :=
  ⟨_, rfl, rfl⟩

theorem operator_and_bool (a b : Bool) (rest : Stack) :
    ∃ op, operator? "and" = some op ∧ op (.boolean b :: .boolean a :: rest) = .ok (.boolean (a && b) :: rest) :=
  ⟨_, rfl, rfl⟩

theorem operator_or_bool (a b : Bool) (rest : Stack) :
    ∃ op, operator? "or" = some op ∧ op (.boolean b :: .boolean a :: rest) = .ok (.boolean (a || b) :: rest) :=
  ⟨_, rfl, rfl⟩

theorem operator_xor_bool (a b : Bool) (rest : Stack) :
    ∃ op, operator? "xor" = some op ∧ op (.boolean b :: .boolean a :: rest) = .ok (.boolean (xor a b) :: rest) :=
  ⟨_, rfl, rfl⟩

theorem areEqual_refl (a : Item) : areEqual a a = true := by
  unfold areEqual
  cases a <;> simp [Item.number?]

theorem operator_eq_refl (a : Item) (rest : Stack) :
    ∃ op, operator? "eq" = some op ∧ op (a :: a :: rest) = .ok (.boolean true :: rest) :=
  ⟨_, rfl, by simp [areEqual_refl]⟩

theorem operator_ne_refl (a : Item) (rest : Stack) :
    ∃ op, operator? "ne" = some op ∧ op (a :: a :: rest) = .ok (.boolean false :: rest) :=
  ⟨_, rfl, by simp [areEqual_refl]⟩

theorem operator_rounding_int (n : Int) (rest : Stack) :
    (∃ op, operator? "ceiling" = some op ∧ op (.integer n :: rest) = .ok (.integer n :: rest)) ∧
    (∃ op, operator? "floor" = some op ∧ op (.integer n :: rest) = .ok (.integer n :: rest)) ∧
    (∃ op, operator? "round" = some op ∧ op (.integer n :: rest) = .ok (.integer n :: rest)) ∧
    (∃ op, operator? "truncate" = some op ∧ op (.integer n :: rest) = .ok (.integer n :: rest)) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem operator_cvi_int (n : Int) (rest : Stack) :
    ∃ op, operator? "cvi" = some op ∧ op (.integer n :: rest) = .ok (.integer n :: rest) :=
  ⟨_, rfl, rfl⟩

theorem operator_cvr_int (n : Int) (rest : Stack) :
    ∃ op, operator? "cvr" = some op ∧ op (.integer n :: rest) = .ok (.real (n : Rat) :: rest) :=
  ⟨_, rfl, rfl⟩

theorem operator_copy_zero (stack : Stack) :
    ∃ op, operator? "copy" = some op ∧ op (.integer 0 :: stack) = .ok stack :=
  ⟨_, rfl, by simp [counted, bind, Except.bind, pure, Except.pure]⟩

theorem operator_index_zero (a : Item) (rest : Stack) :
    ∃ op, operator? "index" = some op ∧ op (.integer 0 :: a :: rest) = .ok (a :: a :: rest) :=
  ⟨_, rfl, by simp [counted, bind, Except.bind, pure, Except.pure]⟩

end Calculator
end Pdf
