import Pdf.Graphics.Image

/-!
# Image proofs (ISO 32000-2, 8.9)

Domain invariants over `Pdf.Samples`, `Pdf.Stencil`, `Pdf.Image`, and the image readers in
`Pdf.Graphics.Image` (spec 070 FR12, FR13, FR22): row byte layout and bit-depth unpacking bounds,
byte-aligned extraction exactness, `Decode` interpolation bounds and symmetry, color-component
count preservation and range clamping, unit-square sampling bounds, color-key / stencil / soft
mask opacity and masking invariants, and structural postconditions of `readSamples`,
`readStencil`, `readSoft`, and `readImage`.
-/

namespace Pdf

open Raster (Point)

/-! ## Helpers -/

section Helpers

private theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

private theorem two_pow_ge_two {bits : Nat} (h : 0 < bits) : 2 ≤ 2 ^ bits := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  simpa using this

private theorem rat_two_pow_eq_nat (n : Nat) : ((2 : Rat) ^ n) = ((2 ^ n : Nat) : Rat) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, ih, Nat.pow_succ]
    simp

private theorem two_pow_sub_one_pos_rat {bits : Nat} (h : 0 < bits) : (0 : Rat) < (2 : Rat) ^ bits - 1 := by
  rw [rat_two_pow_eq_nat]
  have h2 : (2 : Rat) ≤ ((2 ^ bits : Nat) : Rat) := by exact_mod_cast two_pow_ge_two h
  grind

private theorem rat_nat_le_two_pow_sub_one {bits value : Nat} (hv : value < 2 ^ bits) :
    (value : Rat) ≤ (2 : Rat) ^ bits - 1 := by
  rw [rat_two_pow_eq_nat]
  have hsum : value + 1 ≤ 2 ^ bits := hv
  have hcast : (value : Rat) + 1 ≤ ((2 ^ bits : Nat) : Rat) := by exact_mod_cast hsum
  grind

private theorem rat_inv_pos_of_pos {b : Rat} (hb : 0 < b) : 0 < b⁻¹ := by
  if h : 0 < b⁻¹ then
    exact h
  else
    have hle : b⁻¹ ≤ 0 := by grind
    have hmul : b⁻¹ * b ≤ 0 * b := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hb)
    have hne : b ≠ 0 := by grind
    rw [Rat.inv_mul_cancel _ hne, Rat.zero_mul] at hmul
    exact absurd hmul (by decide)

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (rat_inv_pos_of_pos hb))

private theorem rat_div_le_div_of_le {a b c : Rat} (hc : 0 < c) (h : a ≤ b) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (rat_inv_pos_of_pos hc))

private theorem rat_lt_of_mul_lt_of_pos {a b c : Rat} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  if hlt : a < b then
    exact hlt
  else
    have hge : b ≤ a := by grind
    have hle : b * c ≤ a * c := Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt hc)
    grind

private theorem rat_floor_nonneg {x : Rat} (hx : 0 ≤ x) : 0 ≤ x.floor := by
  have hlt : x - 1 < (x.floor : Rat) := Rat.lt_floor
  have h1 : ((-1 : Int) : Rat) < (x.floor : Rat) := by
    have : (-1 : Rat) < (x.floor : Rat) := by grind
    simpa using this
  have h2 : (-1 : Int) < x.floor := Rat.intCast_lt_intCast.mp h1
  omega

private theorem range_clip_bounds {r : Range} (hr : r.1 ≤ r.2) (x : Rat) :
    r.1 ≤ r.clip x ∧ r.clip x ≤ r.2 := by
  unfold Range.clip
  split
  · exact ⟨by grind, hr⟩
  · split
    · exact ⟨hr, by grind⟩
    · exact ⟨by grind, by grind⟩

private theorem unit_clip_bounds (x : Rat) :
    0 ≤ ColorSpace.unit.clip x ∧ ColorSpace.unit.clip x ≤ 1 :=
  range_clip_bounds (by decide : (0 : Rat) ≤ 1) x

private theorem zip_mem_left {α β : Type} {l₁ : List α} {l₂ : List β} {p : α × β}
    (h : p ∈ l₁.zip l₂) : p.1 ∈ l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp at h
  | cons a as ih =>
    cases l₂ with
    | nil => simp at h
    | cons b bs =>
      simp only [List.zip_cons_cons, List.mem_cons] at h
      cases h with
      | inl heq => subst heq; exact List.mem_cons_self
      | inr hmem => exact List.mem_cons_of_mem a (ih hmem)

private theorem ba_singleton (b : ByteArray) (h : b.size = 1) : b.toList = [b[0]'(by omega)] := by
  rw [ByteArray.toList, ByteArray.toList.loop.eq_1]
  simp only [h, show 0 < 1 by decide, ↓reduceIte]
  rw [ByteArray.toList.loop.eq_1]
  simp only [h, show ¬ (1 < 1) by decide, ↓reduceIte, List.reverse_singleton]
  have h0 : 0 < b.size := by omega
  have hdata0 : 0 < b.data.size := h0
  congr 1
  change b.data[0]! = b.data[0]'hdata0
  exact getElem!_pos b.data 0 hdata0

private theorem list_extract_singleton_toList (data : ByteArray) (i : Nat) (hi : i < data.size) :
    (data.extract i (i + 1)).toList = [data[i]] := by
  have hsize : (data.extract i (i + 1)).size = 1 := by
    rw [ByteArray.size_extract]; omega
  rw [ba_singleton _ hsize]
  have h0 : 0 < (data.extract i (i + 1)).size := by omega
  simpa using congrArg (fun c => [c]) (ByteArray.getElem_extract h0)

private theorem readImage_pairs_length : ∀ (xs : List Nat), (Image.readImage.pairs xs).length = xs.length / 2
  | [] => by simp [Image.readImage.pairs]
  | [_] => by simp [Image.readImage.pairs]
  | a :: b :: rest => by
    simp [Image.readImage.pairs, readImage_pairs_length rest]
    omega

private theorem readImage_pairs_mem : ∀ {xs : List Nat} {p : Nat × Nat},
    p ∈ Image.readImage.pairs xs → p.1 ∈ xs ∧ p.2 ∈ xs
  | [], _, h => by simp [Image.readImage.pairs] at h
  | [_], _, h => by simp [Image.readImage.pairs] at h
  | a :: b :: rest, p, h => by
    simp only [Image.readImage.pairs, List.mem_cons] at h
    cases h with
    | inl heq => subst heq; exact ⟨by simp, by simp⟩
    | inr hmem =>
      have ⟨h1, h2⟩ := readImage_pairs_mem hmem
      exact ⟨List.mem_cons_of_mem a (List.mem_cons_of_mem b h1),
             List.mem_cons_of_mem a (List.mem_cons_of_mem b h2)⟩

end Helpers

/-! ## `Samples` invariants -/

namespace Samples

/-- Every row holds at least as many bits as all components of all pixels in that row. -/
theorem rowSize_covers_row (samples : Samples) :
    samples.width * samples.components * samples.bits ≤ samples.rowSize * 8 := by
  unfold rowSize
  omega

/-- Row byte padding adds strictly fewer than 8 bits (at most 7 unused bits per row). -/
theorem rowSize_padding_lt_eight (samples : Samples) :
    samples.rowSize * 8 < samples.width * samples.components * samples.bits + 8 := by
  unfold rowSize
  omega

/-- A non-empty image with positive components and bit depth has positive row size. -/
theorem rowSize_pos (samples : Samples) (hw : 0 < samples.width) (hc : 0 < samples.components)
    (hb : 0 < samples.bits) : 0 < samples.rowSize := by
  unfold rowSize
  have : 0 < samples.width * samples.components * samples.bits := Nat.mul_pos (Nat.mul_pos hw hc) hb
  omega

/-- A zero-width image has zero-byte rows. -/
theorem rowSize_zero_width (samples : Samples) (hw : samples.width = 0) :
    samples.rowSize = 0 := by
  simp [rowSize, hw]

/-- `at'` always returns exactly `samples.components` component values. -/
theorem at'_length (samples : Samples) (x y : Nat) :
    (samples.at' x y).length = samples.components := by
  simp [at']

/-- spec 070 FR13: Every component extracted by `at'` is strictly bounded by `2 ^ samples.bits`. -/
theorem at'_mem_lt (samples : Samples) (x y : Nat) :
    ∀ v ∈ samples.at' x y, v < 2 ^ samples.bits := by
  intro v hv
  simp only [at', List.mem_map, List.mem_range] at hv
  rcases hv with ⟨i, _, rfl⟩
  exact Nat.mod_lt _ (two_pow_pos samples.bits)

/-- Every component extracted by `at'` lies in `[0, 2 ^ samples.bits - 1]`. -/
theorem at'_mem_le (samples : Samples) (x y : Nat) :
    ∀ v ∈ samples.at' x y, v ≤ 2 ^ samples.bits - 1 := by
  intro v hv
  have h := at'_mem_lt samples x y v hv
  omega

/-- For 1-bit samples, every extracted component value is either `0` or `1`. -/
theorem at'_one_bit_mem (samples : Samples) (hb : samples.bits = 1) (x y : Nat) :
    ∀ v ∈ samples.at' x y, v = 0 ∨ v = 1 := by
  intro v hv
  have h := at'_mem_lt samples x y v hv
  rw [hb] at h
  omega

/-- `isWhole` holds precisely when the buffer has at least `rowSize * height` bytes. -/
theorem isWhole_iff (samples : Samples) :
    samples.isWhole = true ↔ samples.rowSize * samples.height ≤ samples.data.size := by
  simp [isWhole]

/-- A whole sample buffer holds at least `height * width * components * bits` total bits. -/
theorem isWhole_bit_capacity (samples : Samples) (h : samples.isWhole = true) :
    samples.height * (samples.width * samples.components * samples.bits) ≤ samples.data.size * 8 := by
  have hw := (isWhole_iff samples).mp h
  have hrow := rowSize_covers_row samples
  calc samples.height * (samples.width * samples.components * samples.bits)
      ≤ samples.height * (samples.rowSize * 8) := Nat.mul_le_mul_left _ hrow
    _ = samples.rowSize * samples.height * 8 := by ac_rfl
    _ ≤ samples.data.size * 8 := Nat.mul_le_mul_right 8 hw

/-- For byte-aligned 8-bit images with a whole buffer, `at'` reads the exact byte at
    `y * rowSize + x * components + i`. -/
theorem at'_eight_bit_getElem? (samples : Samples) (hb : samples.bits = 8)
    (hwhole : samples.isWhole = true) {x y i : Nat}
    (hx : x < samples.width) (hy : y < samples.height) (hi : i < samples.components) :
    (samples.at' x y)[i]? =
      some (samples.data[y * samples.rowSize + x * samples.components + i]'(by
        have hrow : samples.rowSize = samples.width * samples.components := by
          simp [rowSize, hb]; omega
        have hw : samples.rowSize * samples.height ≤ samples.data.size := (isWhole_iff samples).mp hwhole
        have hlt_row : x * samples.components + i < samples.rowSize := by
          rw [hrow]
          calc x * samples.components + i
              < x * samples.components + samples.components := by omega
            _ = (x + 1) * samples.components := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ samples.width * samples.components := Nat.mul_le_mul_right _ hx
        calc y * samples.rowSize + x * samples.components + i
            = y * samples.rowSize + (x * samples.components + i) := by omega
          _ < y * samples.rowSize + samples.rowSize := by omega
          _ = samples.rowSize * (y + 1) := by rw [Nat.mul_comm y, ← Nat.mul_succ]
          _ ≤ samples.rowSize * samples.height := Nat.mul_le_mul_left _ hy
          _ ≤ samples.data.size := hw)).toNat := by
  have hrow : samples.rowSize = samples.width * samples.components := by
    simp [rowSize, hb]; omega
  have hw : samples.rowSize * samples.height ≤ samples.data.size := (isWhole_iff samples).mp hwhole
  have hlt_row : x * samples.components + i < samples.rowSize := by
    rw [hrow]
    calc x * samples.components + i
        < x * samples.components + samples.components := by omega
      _ = (x + 1) * samples.components := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ samples.width * samples.components := Nat.mul_le_mul_right _ hx
  have hidx : y * samples.rowSize + x * samples.components + i < samples.data.size := by
    calc y * samples.rowSize + x * samples.components + i
        = y * samples.rowSize + (x * samples.components + i) := by omega
      _ < y * samples.rowSize + samples.rowSize := by omega
      _ = samples.rowSize * (y + 1) := by rw [Nat.mul_comm y, ← Nat.mul_succ]
      _ ≤ samples.rowSize * samples.height := Nat.mul_le_mul_left _ hy
      _ ≤ samples.data.size := hw
  let idx := y * samples.rowSize + x * samples.components + i
  simp only [at', List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq]
  have hstart : 8 * (y * samples.rowSize) + x * samples.components * 8 + i * 8 = 8 * idx := by
    omega
  have hstop : 8 * idx + 8 = 8 * (idx + 1) := by omega
  have hdiv1 : 8 * idx / 8 = idx := by omega
  have hdiv2 : (8 * (idx + 1) + 7) / 8 = idx + 1 := by omega
  have hshift : (8 - 8 * (idx + 1) % 8) % 8 = 0 := by omega
  simp only [hb, hstart, hstop, hdiv1, hdiv2, hshift, Nat.shiftRight_zero]
  rw [list_extract_singleton_toList samples.data idx hidx]
  simp only [List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
  have hbyte : (samples.data[idx]'hidx).toNat < 256 := (samples.data[idx]'hidx).toBitVec.isLt
  exact Nat.mod_eq_of_lt (by simpa using hbyte)

end Samples

/-! ## `Stencil` invariants -/

namespace Stencil

/-- Flipping `paintsOnes` inverts whether any sample is painted. -/
theorem paints_flip (stencil : Stencil) (x y : Nat) :
    ({ stencil with paintsOnes := !stencil.paintsOnes }).paints x y = !stencil.paints x y := by
  simp only [paints]
  cases (stencil.samples.at' x y == [1]) <;> cases stencil.paintsOnes <;> rfl

/-- A stencil whose sample does not have exactly 1 component never matches `[1]`. -/
theorem paints_of_components_ne_one (stencil : Stencil) (hc : stencil.samples.components ≠ 1)
    (x y : Nat) : stencil.paints x y = !stencil.paintsOnes := by
  have hne : stencil.samples.at' x y ≠ [1] := by
    intro heq
    have := congrArg List.length heq
    rw [Samples.at'_length] at this
    exact hc this
  have hbeq : (stencil.samples.at' x y == [1]) = false := by
    simpa [beq_eq_false_iff_ne] using hne
  simp [paints, hbeq]

/-- For a well-formed 1-component, 1-bit stencil, `paints` holds iff the sample equals `[1]` when
    `paintsOnes` is true, or `[0]` when `paintsOnes` is false. -/
theorem paints_iff_sample_eq (stencil : Stencil)
    (hc : stencil.samples.components = 1) (hb : stencil.samples.bits = 1) (x y : Nat) :
    stencil.paints x y = true ↔
      stencil.samples.at' x y = [if stencil.paintsOnes then 1 else 0] := by
  have hlen : (stencil.samples.at' x y).length = 1 := by
    rw [Samples.at'_length, hc]
  obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen
  have hbit : v = 0 ∨ v = 1 := by
    apply Samples.at'_one_bit_mem stencil.samples hb x y v
    rw [hv]; exact List.mem_cons_self
  rw [paints, hv]
  cases hpo : stencil.paintsOnes <;> rcases hbit with rfl | rfl <;> simp

end Stencil

/-! ## `Image` invariants -/

namespace Image

/-! ### `Decode` interpolation and range bounds -/

/-- Sample value `0` always decodes to the lower endpoint of the `Decode` range. -/
theorem decoded_zero (range : Range) (bits : Nat) :
    decoded range bits 0 = range.1 := by
  simp [decoded, Rat.div_def, Rat.zero_mul, Rat.add_zero]

/-- The maximum sample value `2 ^ bits - 1` always decodes to the upper endpoint of `Decode`. -/
theorem decoded_max (range : Range) {bits : Nat} (h : 0 < bits) :
    decoded range bits (2 ^ bits - 1) = range.2 := by
  unfold decoded
  have hge : 1 ≤ 2 ^ bits := two_pow_pos bits
  have hcast : ((2 ^ bits - 1 : Nat) : Rat) = (2 : Rat) ^ bits - 1 := by
    rw [rat_two_pow_eq_nat]
    have : ((2 ^ bits - 1 : Nat) : Rat) + 1 = ((2 ^ bits : Nat) : Rat) := by
      exact_mod_cast (Nat.sub_add_cancel hge)
    grind
  have hden : (2 : Rat) ^ bits - 1 ≠ 0 := by
    have := two_pow_sub_one_pos_rat h; grind
  rw [hcast, Rat.mul_comm ((2 : Rat) ^ bits - 1), Rat.mul_div_cancel hden]
  grind

/-- A degenerate `Decode` range `[a, a]` maps every sample value to `a`. -/
theorem decoded_const (a : Rat) (bits value : Nat) :
    decoded (a, a) bits value = a := by
  simp [decoded, Rat.div_def, Rat.sub_self, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]

/-- For an ascending `Decode` range, every valid sample decodes into `[range.1, range.2]`. -/
theorem decoded_mem_range (range : Range) {bits value : Nat}
    (hb : 0 < bits) (hr : range.1 ≤ range.2) (hv : value < 2 ^ bits) :
    range.1 ≤ decoded range bits value ∧ decoded range bits value ≤ range.2 := by
  unfold decoded
  have hden_pos : (0 : Rat) < (2 : Rat) ^ bits - 1 := two_pow_sub_one_pos_rat hb
  have hv_le : (value : Rat) ≤ (2 : Rat) ^ bits - 1 := rat_nat_le_two_pow_sub_one hv
  have hdiff : 0 ≤ range.2 - range.1 := by grind
  have hnonneg : 0 ≤ (value : Rat) * (range.2 - range.1) / ((2 : Rat) ^ bits - 1) :=
    rat_div_nonneg (Rat.mul_nonneg (by exact_mod_cast Nat.zero_le value) hdiff) hden_pos
  have hupper : (value : Rat) * (range.2 - range.1) / ((2 : Rat) ^ bits - 1) ≤ range.2 - range.1 := by
    have hmul : (value : Rat) * (range.2 - range.1) ≤ ((2 : Rat) ^ bits - 1) * (range.2 - range.1) :=
      Rat.mul_le_mul_of_nonneg_right hv_le hdiff
    have hdiv := rat_div_le_div_of_le hden_pos hmul
    have hne : (2 : Rat) ^ bits - 1 ≠ 0 := by grind
    rw [Rat.mul_comm ((2 : Rat) ^ bits - 1), Rat.mul_div_cancel hne] at hdiv
    exact hdiv
  constructor <;> grind

/-- For an inverted `Decode` range (`range.2 ≤ range.1`), every valid sample decodes into
    `[range.2, range.1]`. -/
theorem decoded_mem_range_rev (range : Range) {bits value : Nat}
    (hb : 0 < bits) (hr : range.2 ≤ range.1) (hv : value < 2 ^ bits) :
    range.2 ≤ decoded range bits value ∧ decoded range bits value ≤ range.1 := by
  unfold decoded
  have hden_pos : (0 : Rat) < (2 : Rat) ^ bits - 1 := two_pow_sub_one_pos_rat hb
  have hv_le : (value : Rat) ≤ (2 : Rat) ^ bits - 1 := rat_nat_le_two_pow_sub_one hv
  have hdiff : 0 ≤ range.1 - range.2 := by grind
  have hnonneg : 0 ≤ (value : Rat) * (range.1 - range.2) / ((2 : Rat) ^ bits - 1) :=
    rat_div_nonneg (Rat.mul_nonneg (by exact_mod_cast Nat.zero_le value) hdiff) hden_pos
  have hupper : (value : Rat) * (range.1 - range.2) / ((2 : Rat) ^ bits - 1) ≤ range.1 - range.2 := by
    have hmul : (value : Rat) * (range.1 - range.2) ≤ ((2 : Rat) ^ bits - 1) * (range.1 - range.2) :=
      Rat.mul_le_mul_of_nonneg_right hv_le hdiff
    have hdiv := rat_div_le_div_of_le hden_pos hmul
    have hne : (2 : Rat) ^ bits - 1 ≠ 0 := by grind
    rw [Rat.mul_comm ((2 : Rat) ^ bits - 1), Rat.mul_div_cancel hne] at hdiv
    exact hdiv
  have hneg : (value : Rat) * (range.2 - range.1) / ((2 : Rat) ^ bits - 1) =
      -((value : Rat) * (range.1 - range.2) / ((2 : Rat) ^ bits - 1)) := by
    grind
  constructor <;> grind

/-- spec 070 FR13: Regardless of whether `Decode` is ascending or inverted, every valid sample stays within
    `[min range.1 range.2, max range.1 range.2]`. -/
theorem decoded_bounds (range : Range) {bits value : Nat}
    (hb : 0 < bits) (hv : value < 2 ^ bits) :
    min range.1 range.2 ≤ decoded range bits value ∧ decoded range bits value ≤ max range.1 range.2 := by
  if hr : range.1 ≤ range.2 then
    have ⟨h1, h2⟩ := decoded_mem_range range hb hr hv
    exact ⟨by grind, by grind⟩
  else
    have ⟨h1, h2⟩ := decoded_mem_range_rev range hb (by grind) hv
    exact ⟨by grind, by grind⟩

/-- For an ascending `Decode` range, `decoded` is monotone non-decreasing in the sample value. -/
theorem decoded_mono (range : Range) {bits v₁ v₂ : Nat}
    (hb : 0 < bits) (hr : range.1 ≤ range.2) (hv : v₁ ≤ v₂) :
    decoded range bits v₁ ≤ decoded range bits v₂ := by
  unfold decoded
  have hden_pos : (0 : Rat) < (2 : Rat) ^ bits - 1 := two_pow_sub_one_pos_rat hb
  have hv_rat : (v₁ : Rat) ≤ (v₂ : Rat) := by exact_mod_cast hv
  have hmul := Rat.mul_le_mul_of_nonneg_right hv_rat (show 0 ≤ range.2 - range.1 by grind)
  have hdiv := rat_div_le_div_of_le hden_pos hmul
  grind

/-- For an inverted `Decode` range, `decoded` is antitone (non-increasing) in the sample value. -/
theorem decoded_antitone (range : Range) {bits v₁ v₂ : Nat}
    (hb : 0 < bits) (hr : range.2 ≤ range.1) (hv : v₁ ≤ v₂) :
    decoded range bits v₂ ≤ decoded range bits v₁ := by
  unfold decoded
  have hden_pos : (0 : Rat) < (2 : Rat) ^ bits - 1 := two_pow_sub_one_pos_rat hb
  have hv_rat : (v₁ : Rat) ≤ (v₂ : Rat) := by exact_mod_cast hv
  have hmul := Rat.mul_le_mul_of_nonneg_right hv_rat (show 0 ≤ range.1 - range.2 by grind)
  have hdiv := rat_div_le_div_of_le hden_pos hmul
  grind

/-- Reversing `Decode` and complementing the sample value leaves the decoded value unchanged. -/
theorem decoded_flip (range : Range) {bits value : Nat}
    (hb : 0 < bits) (hv : value < 2 ^ bits) :
    decoded (range.2, range.1) bits (2 ^ bits - 1 - value) = decoded range bits value := by
  unfold decoded
  have hden_pos : (0 : Rat) < (2 : Rat) ^ bits - 1 := two_pow_sub_one_pos_rat hb
  have hne : (2 : Rat) ^ bits - 1 ≠ 0 := by grind
  have hcast : ((2 ^ bits - 1 - value : Nat) : Rat) = (2 : Rat) ^ bits - 1 - (value : Rat) := by
    rw [rat_two_pow_eq_nat]
    have hsum : (2 ^ bits - 1 - value) + value + 1 = 2 ^ bits := by omega
    have hsum_rat : ((2 ^ bits - 1 - value : Nat) : Rat) + (value : Rat) + 1 = ((2 ^ bits : Nat) : Rat) := by
      exact_mod_cast hsum
    grind
  rw [hcast]
  grind

/-- Complementary samples decode symmetrically around the midpoint of the `Decode` range. -/
theorem decoded_complement_sum (range : Range) {bits v₁ v₂ : Nat}
    (hb : 0 < bits) (hsum : v₁ + v₂ = 2 ^ bits - 1) :
    decoded range bits v₁ + decoded range bits v₂ = range.1 + range.2 := by
  unfold decoded
  have hden_pos : (0 : Rat) < (2 : Rat) ^ bits - 1 := two_pow_sub_one_pos_rat hb
  have hne : (2 : Rat) ^ bits - 1 ≠ 0 := by grind
  have hcast : (v₁ : Rat) + (v₂ : Rat) = (2 : Rat) ^ bits - 1 := by
    rw [rat_two_pow_eq_nat]
    have h1 : v₁ + v₂ + 1 = 2 ^ bits := by have := two_pow_pos bits; omega
    have h1r : (v₁ : Rat) + (v₂ : Rat) + 1 = ((2 ^ bits : Nat) : Rat) := by exact_mod_cast h1
    grind
  grind

/-- Decoding with the unit range `[0, 1]` yields a value in `[0, 1]`. -/
theorem decoded_unit_bounds {bits value : Nat} (hb : 0 < bits) (hv : value < 2 ^ bits) :
    0 ≤ decoded ColorSpace.unit bits value ∧ decoded ColorSpace.unit bits value ≤ 1 :=
  decoded_mem_range ColorSpace.unit hb (by decide : (0 : Rat) ≤ 1) hv

/-! ### `defaultDecode` and `colorAt` invariants -/

/-- `defaultDecode` always provides exactly one range per color-space component. -/
theorem defaultDecode_length (space : ColorSpace) (bits : Nat) :
    (defaultDecode space bits).length = space.size := by
  cases space <;> simp [defaultDecode, ColorSpace.size, ColorSpace.ranges]

/-- For an indexed color space, `defaultDecode` maps sample values directly onto `[0, 2 ^ bits - 1]`. -/
theorem defaultDecode_indexed (base : ColorSpace) (last : Nat) (table : ByteArray) (bits : Nat) :
    defaultDecode (.indexed base last table) bits = [(0, (2 : Rat) ^ bits - 1)] := by
  simp [defaultDecode]

/-- `colorAt` length equals the minimum of the space size, sample component count, and `Decode` length. -/
theorem colorAt_length (image : Image) (x y : Nat) :
    (image.colorAt x y).length =
      min image.space.size (min image.samples.components image.decode.length) := by
  unfold colorAt ColorSpace.nearest ColorSpace.size
  cases image.space <;> simp [List.length_zip, Samples.at'_length]

/-- When sample components and `Decode` entries match the color space size, `colorAt` preserves
    the exact component count. -/
theorem colorAt_length_eq_size (image : Image)
    (hc : image.samples.components = image.space.size)
    (hd : image.decode.length = image.space.size) (x y : Nat) :
    (image.colorAt x y).length = image.space.size := by
  rw [colorAt_length, hc, hd]
  omega

/-- Every component returned by `colorAt` lies within its corresponding color-space range when
    all ranges of the space are ordered (`low ≤ high`). -/
theorem colorAt_mem_ranges (image : Image)
    (hr : ∀ r ∈ image.space.ranges, r.1 ≤ r.2) (x y : Nat) :
    ∀ p ∈ image.space.ranges.zip (image.colorAt x y), p.1.1 ≤ p.2 ∧ p.2 ≤ p.1.2 := by
  unfold colorAt ColorSpace.nearest
  have hmem : ∀ {rs : List Range} {xs : List Rat} {p : Range × Rat},
      (∀ r ∈ rs, r.1 ≤ r.2) →
      p ∈ rs.zip ((rs.zip xs).map fun (r, v) => r.clip v) →
      p.1.1 ≤ p.2 ∧ p.2 ≤ p.1.2 := by
    intro rs
    induction rs with
    | nil => intro _ _ _ h; simp at h
    | cons r rs ih =>
      intro xs p hrs h
      cases xs with
      | nil => simp at h
      | cons v vs =>
        simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at h
        cases h with
        | inl heq =>
          subst heq
          exact range_clip_bounds (hrs r List.mem_cons_self) v
        | inr htail =>
          exact ih (fun r' hr' => hrs r' (List.mem_cons_of_mem r hr')) htail
  intro p hp
  exact hmem hr hp

/-- For device/CIE-unit/separation/DeviceN spaces, every component of `colorAt` lies in `[0, 1]`. -/
theorem colorAt_mem_unit (image : Image)
    (hspace : match image.space with
      | .gray | .rgb | .cmyk | .calGray .. | .calRgb .. | .separation .. | .deviceN .. => True
      | _ => False) (x y : Nat) :
    ∀ v ∈ image.colorAt x y, 0 ≤ v ∧ v ≤ 1 := by
  have hunit : ∀ r ∈ image.space.ranges, r = ColorSpace.unit := by
    cases h : image.space with
    | gray =>
      intro r hr; simp [ColorSpace.ranges] at hr; exact hr
    | calGray _ _ _ =>
      intro r hr; simp [ColorSpace.ranges] at hr; exact hr
    | separation _ _ _ =>
      intro r hr; simp [ColorSpace.ranges] at hr; exact hr
    | rgb =>
      intro r hr; simp [ColorSpace.ranges] at hr; rcases hr with rfl | rfl | rfl <;> rfl
    | calRgb _ _ _ _ =>
      intro r hr; simp [ColorSpace.ranges] at hr; rcases hr with rfl | rfl | rfl <;> rfl
    | cmyk =>
      intro r hr; simp [ColorSpace.ranges] at hr; rcases hr with rfl | rfl | rfl | rfl <;> rfl
    | deviceN names _ _ _ =>
      intro r hr
      simp only [ColorSpace.ranges, List.mem_map] at hr
      rcases hr with ⟨_, _, rfl⟩
      rfl
    | lab _ _ _ _ | icc _ _ _ | indexed _ _ _ | pattern _ => rw [h] at hspace; cases hspace
  intro v hv
  unfold colorAt ColorSpace.nearest at hv
  simp only [List.mem_map] at hv
  rcases hv with ⟨⟨r, w⟩, hmem, rfl⟩
  have hr : r = ColorSpace.unit := hunit r (zip_mem_left hmem)
  rw [hr]
  exact unit_clip_bounds w

/-! ### `isMaskedOut` invariants -/

/-- An unmasked image never masks out any sample. -/
theorem isMaskedOut_nothing (image : Image) (hm : image.masking = .nothing) (x y : Nat) :
    image.isMaskedOut x y = false := by
  simp [isMaskedOut, hm]

/-- A stencil-masked image is never color-key masked out. -/
theorem isMaskedOut_stencil (image : Image) (mask : Stencil) (hm : image.masking = .stencil mask)
    (x y : Nat) : image.isMaskedOut x y = false := by
  simp [isMaskedOut, hm]

/-- Color-key masking excludes a sample iff every paired component lies in its `[min, max]` range. -/
theorem isMaskedOut_colors_iff (image : Image) (ranges : List (Nat × Nat))
    (hm : image.masking = .colors ranges) (x y : Nat) :
    image.isMaskedOut x y = true ↔
      ∀ p ∈ (image.samples.at' x y).zip ranges, p.2.1 ≤ p.1 ∧ p.1 ≤ p.2.2 := by
  simp [isMaskedOut, hm, List.all_eq_true]

/-! ### `sampleAt?` unit-square invariants -/

/-- Whenever `sampleAt?` succeeds, the returned indices lie strictly inside the image bounds. -/
theorem sampleAt?_bounds (samples : Samples) (p : Point) {x y : Nat}
    (h : sampleAt? samples p = some (x, y)) :
    x < samples.width ∧ y < samples.height := by
  unfold sampleAt? at h
  dsimp only at h
  split at h
  · rename_i hcond
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hx0, hx1⟩, hy0⟩, hy1⟩
    have hfx_nonneg : 0 ≤ (p.x * samples.width).floor := rat_floor_nonneg hx0
    have hfy_nonneg : 0 ≤ ((1 - p.y) * samples.height).floor := rat_floor_nonneg hy0
    have hfx_lt : (p.x * samples.width).floor < samples.width := by
      have h1 : ((p.x * samples.width).floor : Rat) ≤ p.x * samples.width := Rat.floor_le _
      have h2 : ((p.x * samples.width).floor : Rat) < ((samples.width : Nat) : Rat) := by grind
      exact_mod_cast h2
    have hfy_lt : ((1 - p.y) * samples.height).floor < samples.height := by
      have h1 : (((1 - p.y) * samples.height).floor : Rat) ≤ (1 - p.y) * samples.height := Rat.floor_le _
      have h2 : (((1 - p.y) * samples.height).floor : Rat) < ((samples.height : Nat) : Rat) := by grind
      exact_mod_cast h2
    constructor <;> omega
  · cases h

/-- Whenever `sampleAt?` succeeds, the image has positive dimensions and `p ∈ [0, 1) × (0, 1]`. -/
theorem sampleAt?_in_unit_square (samples : Samples) (p : Point) {x y : Nat}
    (h : sampleAt? samples p = some (x, y)) :
    0 < samples.width ∧ 0 < samples.height ∧
      0 ≤ p.x ∧ p.x < 1 ∧ 0 < p.y ∧ p.y ≤ 1 := by
  have ⟨hx_lt, hy_lt⟩ := sampleAt?_bounds samples p h
  have hw_pos : 0 < samples.width := by omega
  have hh_pos : 0 < samples.height := by omega
  have hwr : (0 : Rat) < (samples.width : Rat) := by exact_mod_cast hw_pos
  have hhr : (0 : Rat) < (samples.height : Rat) := by exact_mod_cast hh_pos
  unfold sampleAt? at h
  dsimp only at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hx0, hx1⟩, hy0⟩, hy1⟩
    have hpx0 : 0 ≤ p.x :=
      Rat.le_of_mul_le_mul_right (by simpa using hx0) hwr
    have hpx1 : p.x < 1 :=
      rat_lt_of_mul_lt_of_pos hwr (by simpa using hx1)
    have h1py0 : 0 ≤ 1 - p.y :=
      Rat.le_of_mul_le_mul_right (by simpa using hy0) hhr
    have h1py1 : 1 - p.y < 1 :=
      rat_lt_of_mul_lt_of_pos hhr (by simpa using hy1)
    exact ⟨hw_pos, hh_pos, hpx0, hpx1, by grind, by grind⟩
  · cases h

/-- Outside the half-open unit square `[0, 1) × (0, 1]`, `sampleAt?` always returns `none`. -/
theorem sampleAt?_none_outside (samples : Samples) (p : Point)
    (h : ¬ (0 ≤ p.x ∧ p.x < 1 ∧ 0 < p.y ∧ p.y ≤ 1)) :
    sampleAt? samples p = none := by
  cases hs : sampleAt? samples p with
  | none => rfl
  | some xy =>
    have ⟨_, _, h1, h2, h3, h4⟩ := sampleAt?_in_unit_square samples p hs
    exact absurd ⟨h1, h2, h3, h4⟩ h

/-- A point with `p.x < 0` samples outside the image. -/
theorem sampleAt?_none_of_x_lt_zero (samples : Samples) (p : Point) (hx : p.x < 0) :
    sampleAt? samples p = none :=
  sampleAt?_none_outside samples p (by grind)

/-- A point on or past the right edge (`1 ≤ p.x`) samples outside the image. -/
theorem sampleAt?_none_of_one_le_x (samples : Samples) (p : Point) (hx : 1 ≤ p.x) :
    sampleAt? samples p = none :=
  sampleAt?_none_outside samples p (by grind)

/-- A point on or below the bottom edge (`p.y ≤ 0`) samples outside the image. -/
theorem sampleAt?_none_of_y_le_zero (samples : Samples) (p : Point) (hy : p.y ≤ 0) :
    sampleAt? samples p = none :=
  sampleAt?_none_outside samples p (by grind)

/-- A point strictly above the top edge (`1 < p.y`) samples outside the image. -/
theorem sampleAt?_none_of_one_lt_y (samples : Samples) (p : Point) (hy : 1 < p.y) :
    sampleAt? samples p = none :=
  sampleAt?_none_outside samples p (by grind)

/-- A zero-width image has no sample at any point. -/
theorem sampleAt?_none_of_zero_width (samples : Samples) (hw : samples.width = 0) (p : Point) :
    sampleAt? samples p = none := by
  simp [sampleAt?, hw]

/-- A zero-height image has no sample at any point. -/
theorem sampleAt?_none_of_zero_height (samples : Samples) (hh : samples.height = 0) (p : Point) :
    sampleAt? samples p = none := by
  simp [sampleAt?, hh]

/-- spec 070 FR13: Exact characterization of when `sampleAt?` hits a valid pixel. -/
theorem sampleAt?_isSome_iff (samples : Samples) (p : Point) :
    (sampleAt? samples p).isSome = true ↔
      0 < samples.width ∧ 0 < samples.height ∧
      0 ≤ p.x ∧ p.x < 1 ∧ 0 < p.y ∧ p.y ≤ 1 := by
  constructor
  · intro h
    cases hs : sampleAt? samples p with
    | none => simp [hs] at h
    | some xy => exact sampleAt?_in_unit_square samples p hs
  · rintro ⟨hw, hh, hpx0, hpx1, hpy0, hpy1⟩
    have hwr : (0 : Rat) < (samples.width : Rat) := by exact_mod_cast hw
    have hhr : (0 : Rat) < (samples.height : Rat) := by exact_mod_cast hh
    have hx0 : 0 ≤ p.x * samples.width := Rat.mul_nonneg hpx0 (Rat.le_of_lt hwr)
    have hx1 : p.x * samples.width < samples.width := by
      simpa using Rat.mul_lt_mul_of_pos_right hpx1 hwr
    have hy0 : 0 ≤ (1 - p.y) * samples.height := Rat.mul_nonneg (by grind) (Rat.le_of_lt hhr)
    have hy1 : (1 - p.y) * samples.height < samples.height := by
      have : 1 - p.y < 1 := by grind
      simpa using Rat.mul_lt_mul_of_pos_right this hhr
    unfold sampleAt?
    dsimp only
    have hcond : (0 ≤ p.x * samples.width && p.x * samples.width < samples.width &&
        0 ≤ (1 - p.y) * samples.height && (1 - p.y) * samples.height < samples.height) = true := by
      have d1 : decide (0 ≤ p.x * samples.width) = true := decide_eq_true hx0
      have d2 : decide (p.x * samples.width < samples.width) = true := decide_eq_true hx1
      have d3 : decide (0 ≤ (1 - p.y) * samples.height) = true := decide_eq_true hy0
      have d4 : decide ((1 - p.y) * samples.height < samples.height) = true := decide_eq_true hy1
      simp only [d1, d2, d3, d4, Bool.and_self]
    simp only [hcond, ite_true, Option.isSome_some]

/-- The upper-left corner `(0, 1)` of the unit square maps to the first sample `(0, 0)`. -/
theorem sampleAt?_top_left (samples : Samples) (hw : 0 < samples.width) (hh : 0 < samples.height) :
    sampleAt? samples ⟨0, 1⟩ = some (0, 0) := by
  have hwr : (0 : Rat) < (samples.width : Rat) := by exact_mod_cast hw
  have hhr : (0 : Rat) < (samples.height : Rat) := by exact_mod_cast hh
  have hf0 : Rat.floor 0 = 0 := by simpa using Rat.floor_intCast 0
  unfold sampleAt?
  simp only [Rat.zero_mul, Rat.sub_self, hf0, Int.toNat_zero]
  have d1 : decide ((0 : Rat) ≤ 0) = true := decide_eq_true (by decide)
  have d2 : decide ((0 : Rat) < samples.width) = true := decide_eq_true hwr
  have d3 : decide ((0 : Rat) < samples.height) = true := decide_eq_true hhr
  simp only [d1, d2, d3, Bool.and_self, ite_true]

/-! ### `at?` opacity, masking, and color invariants -/

/-- Outside `[0, 1) × (0, 1]`, `image.at?` returns `none`. -/
theorem at?_none_outside (image : Image) (p : Point)
    (h : ¬ (0 ≤ p.x ∧ p.x < 1 ∧ 0 < p.y ∧ p.y ≤ 1)) :
    image.at? p = none := by
  unfold at?
  rw [sampleAt?_none_outside image.samples p h]
  rfl

/-- A color-key masked-out sample produces `none`. -/
theorem at?_none_of_maskedOut (image : Image) (p : Point) {x y : Nat}
    (hs : sampleAt? image.samples p = some (x, y)) (hm : image.isMaskedOut x y = true) :
    image.at? p = none := by
  simp [at?, hs, hm]

private theorem soft_opacity_bounds (softOpt : Option SoftImage) (p : Point) :
    let part := match softOpt with
      | some soft => ((sampleAt? soft.samples p).map fun (x, y) =>
        ColorSpace.unit.clip (decoded soft.decode soft.samples.bits ((soft.samples.at' x y).headD 0))).getD 1
      | none => 1
    0 ≤ part ∧ part ≤ 1 := by
  cases softOpt with
  | none =>
    simp only
    exact ⟨by decide, by decide⟩
  | some soft =>
    simp only
    cases hss : sampleAt? soft.samples p with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      exact ⟨by decide, by decide⟩
    | some xy =>
      simp only [Option.map_some, Option.getD_some]
      exact unit_clip_bounds _

/-- When a stencil mask does not paint at `p`, `image.at?` returns `none`. -/
theorem at?_none_of_stencil_false (image : Image) (mask : Stencil)
    (hm : image.masking = .stencil mask) (p : Point)
    (hnp : ∀ mx my, sampleAt? mask.samples p = some (mx, my) → mask.paints mx my = false) :
    image.at? p = none := by
  unfold at?
  cases hs : sampleAt? image.samples p with
  | none => rfl
  | some xy =>
    simp only [Bind.bind, Option.bind]
    cases hmo : image.isMaskedOut xy.1 xy.2 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, hm, guard]
      cases hms : sampleAt? mask.samples p with
      | none => simp [failure, Alternative.failure]
      | some mxy =>
        simp [hnp mxy.1 mxy.2 hms, failure, Alternative.failure]

/-- If `image.at? p = some (color, alpha)`, then `alpha` is always in `[0, 1]`, whether or not
    the image carries a soft mask. -/
theorem at?_opacity_bounds (image : Image) (p : Point) {color : List Rat} {alpha : Rat}
    (h : image.at? p = some (color, alpha)) :
    0 ≤ alpha ∧ alpha ≤ 1 := by
  have hsoft_bound := soft_opacity_bounds image.soft p
  unfold at? at h
  cases hs : sampleAt? image.samples p with
  | none => simp [hs] at h
  | some xy =>
    simp only [hs, Bind.bind, Option.bind] at h
    cases hmo : image.isMaskedOut xy.1 xy.2 with
    | true => simp [hmo] at h
    | false =>
      simp only [hmo, Bool.false_eq_true, ite_false] at h
      cases hm : image.masking with
      | nothing =>
        simp only [hm, guard, ite_true, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact hsoft_bound
      | colors ranges =>
        simp only [hm, guard, ite_true, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact hsoft_bound
      | stencil mask =>
        simp only [hm] at h
        cases hms : sampleAt? mask.samples p with
        | none => simp [hms, guard] at h
        | some mxy =>
          cases hp : mask.paints mxy.1 mxy.2 with
          | false => simp [hms, hp, guard] at h
          | true =>
            simp only [hms, Option.any_some, hp, guard, ite_true, Pure.pure,
              Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            exact hsoft_bound

/-- Without a soft mask, every painted pixel has full opacity `1`. -/
theorem at?_opacity_eq_one_of_no_soft (image : Image) (hsoft : image.soft = none)
    (p : Point) {color : List Rat} {alpha : Rat} (h : image.at? p = some (color, alpha)) :
    alpha = 1 := by
  unfold at? at h
  cases hs : sampleAt? image.samples p with
  | none => simp [hs] at h
  | some xy =>
    simp only [hs, Bind.bind, Option.bind] at h
    cases hmo : image.isMaskedOut xy.1 xy.2 with
    | true => simp [hmo] at h
    | false =>
      simp only [hmo, Bool.false_eq_true, ite_false] at h
      cases hm : image.masking with
      | nothing =>
        simp only [hm, guard, ite_true, Pure.pure, hsoft, Option.some.injEq, Prod.mk.injEq] at h
        exact h.2.symm
      | colors ranges =>
        simp only [hm, guard, ite_true, Pure.pure, hsoft, Option.some.injEq, Prod.mk.injEq] at h
        exact h.2.symm
      | stencil mask =>
        simp only [hm] at h
        cases hms : sampleAt? mask.samples p with
        | none => simp [hms, guard] at h
        | some mxy =>
          cases hp : mask.paints mxy.1 mxy.2 with
          | false => simp [hms, hp, guard] at h
          | true =>
            simp only [hms, Option.any_some, hp, guard, ite_true, Pure.pure, hsoft,
              Option.some.injEq, Prod.mk.injEq] at h
            exact h.2.symm

/-- A painted pixel comes from an unmasked sample within bounds and, if stencil-masked, from a
    sample painted by the stencil. -/
theorem at?_spec (image : Image) (p : Point) {color : List Rat} {alpha : Rat}
    (h : image.at? p = some (color, alpha)) :
    ∃ x y, sampleAt? image.samples p = some (x, y) ∧
      x < image.samples.width ∧ y < image.samples.height ∧
      image.isMaskedOut x y = false ∧
      color = image.colorAt x y ∧
      0 ≤ alpha ∧ alpha ≤ 1 ∧
      (∀ mask, image.masking = .stencil mask →
        ∃ mx my, sampleAt? mask.samples p = some (mx, my) ∧ mask.paints mx my = true) := by
  have hop := at?_opacity_bounds image p h
  unfold at? at h
  cases hs : sampleAt? image.samples p with
  | none => simp [hs] at h
  | some xy =>
    have ⟨hx, hy⟩ := sampleAt?_bounds image.samples p hs
    simp only [hs, Bind.bind, Option.bind] at h
    cases hmo : image.isMaskedOut xy.1 xy.2 with
    | true => simp [hmo] at h
    | false =>
      simp only [hmo, Bool.false_eq_true, ite_false] at h
      cases hm : image.masking with
      | nothing =>
        simp only [hm, guard, ite_true, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨xy.1, xy.2, rfl, hx, hy, hmo, h.1.symm, hop.1, hop.2, fun _ hm' => by cases hm'⟩
      | colors ranges =>
        simp only [hm, guard, ite_true, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨xy.1, xy.2, rfl, hx, hy, hmo, h.1.symm, hop.1, hop.2, fun _ hm' => by cases hm'⟩
      | stencil mask =>
        simp only [hm] at h
        cases hms : sampleAt? mask.samples p with
        | none => simp [hms, guard] at h
        | some mxy =>
          cases hp : mask.paints mxy.1 mxy.2 with
          | false => simp [hms, hp, guard] at h
          | true =>
            simp only [hms, Option.any_some, hp, guard, ite_true, Pure.pure,
              Option.some.injEq, Prod.mk.injEq] at h
            refine ⟨xy.1, xy.2, rfl, hx, hy, hmo, h.1.symm, hop.1, hop.2, ?_⟩
            intro mask' hm'
            cases hm'
            exact ⟨mxy.1, mxy.2, hms, hp⟩

/-! ### Reader postconditions (`readSamples`, `readStencil`, `readSoft`, `readImage`) -/

/-- Structural invariants guaranteed whenever `readSamples` succeeds. -/
theorem readSamples_ok_spec {place : Place} {entries : Dictionary} {data : ByteArray}
    {components bits : Nat} {limits : Limits} {s : Samples}
    (h : readSamples place entries data components bits limits = .ok s) :
    0 < s.width ∧ 0 < s.height ∧
      s.components = components ∧ s.bits = bits ∧
      [1, 2, 4, 8, 16].contains bits = true ∧
      s.isWhole = true := by
  unfold readSamples at h
  dsimp only at h
  cases hdec : Pdf.decoded place entries data limits with
  | error e => simp [hdec, Bind.bind, Except.bind] at h
  | ok d =>
    simp only [hdec, Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at h
    have ite_ok : ∀ {c : Prop} [Decidable c] {x : Samples} {e : Stop},
        (if c then Except.ok x else Except.error e) = Except.ok s → c ∧ s = x := by
      intro c _ x e hh
      by_cases hc : c
      · simp [hc] at hh; exact ⟨hc, hh.symm⟩
      · simp [hc] at hh
    obtain ⟨hcond, rfl⟩ := ite_ok h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨hcond.1.1.1, hcond.1.1.2, rfl, rfl, hcond.1.2, hcond.2⟩

/-- Every valid stencil returned by `readStencil` is a 1-component, 1-bit whole sample grid. -/
theorem readStencil_ok_spec {place : Place} {entries : Dictionary} {data : ByteArray}
    {limits : Limits} {st : Stencil}
    (h : readStencil place entries data limits = .ok st) :
    st.samples.components = 1 ∧ st.samples.bits = 1 ∧
      0 < st.samples.width ∧ 0 < st.samples.height ∧
      st.samples.isWhole = true := by
  unfold readStencil at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  cases hfree : Filter.Jpx.withoutFilter place entries data limits with
  | error e => simp only [hfree] at h; cases h
  | ok own =>
  obtain ⟨entries, data, _⟩ := own
  simp only [hfree] at h
  cases hs : readSamples place entries data 1 1 limits with
  | error e =>
    simp only [hs] at h
    split at h
    · cases h
    · split at h <;> cases h
  | ok s =>
    have ⟨hw, hh, hc, hb, _, hwhole⟩ := readSamples_ok_spec hs
    simp only [hs] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨hc, hb, hw, hh, hwhole⟩
      · cases h; exact ⟨hc, hb, hw, hh, hwhole⟩
      · cases h; exact ⟨hc, hb, hw, hh, hwhole⟩
      · cases h

/-- Every valid soft mask returned by `readSoft` is a 1-component whole image with a supported bit depth. -/
theorem readSoft_ok_spec {place : Place} {object : Object} {limits : Limits} {soft : SoftImage}
    (h : readSoft place object limits = .ok soft) :
    soft.samples.components = 1 ∧
      0 < soft.samples.width ∧ 0 < soft.samples.height ∧
      [1, 2, 4, 8, 16].contains soft.samples.bits = true ∧
      soft.samples.isWhole = true := by
  unfold readSoft at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  cases hfol : place.follow object with
  | stream entries data =>
    simp only [hfol] at h
    cases hfree : Filter.Jpx.withoutFilter place entries data limits with
    | error e => simp only [hfree] at h; cases h
    | ok own =>
    obtain ⟨entries, data, colors⟩ := own
    simp only [hfree] at h
    cases hbits_obj : Gen.Image.get place entries Gen.Image.BitsPerComponent with
    | none => simp [hbits_obj] at h
    | some val =>
      cases val with
      | integer bits =>
        simp only [hbits_obj] at h
        cases hs : readSamples place entries data 1 bits.toNat limits with
        | error e =>
          simp only [hs] at h
          split at h
          · cases h
          · split at h <;> cases h
        | ok s =>
          have ⟨hw, hh, hc, hbits, hmem, hwhole⟩ := readSamples_ok_spec hs
          simp only [hs] at h
          split at h
          · cases h
          · split at h
            · cases h; exact ⟨hc, hw, hh, by rw [hbits]; exact hmem, hwhole⟩
            · cases h; exact ⟨hc, hw, hh, by rw [hbits]; exact hmem, hwhole⟩
            · cases h
      | _ => simp [hbits_obj] at h
  | _ => simp [hfol] at h

/-- spec 070 FR13: Structural invariants guaranteed whenever `readImage` succeeds: non-pattern color space,
    matching component and `Decode` counts, supported bit depth, whole buffer, soft-mask precedence
    over explicit/color-key masking, and valid mask invariants. -/
theorem readImage_ok_spec {place : Place} {resources entries : Dictionary} {data : ByteArray}
    {limits : Limits} {img : Image}
    (h : readImage place resources entries data limits = .ok img) :
    ¬ (img.space matches .pattern _) ∧
      0 < img.samples.width ∧ 0 < img.samples.height ∧
      img.samples.components = img.space.size ∧
      img.decode.length = img.space.size ∧
      [1, 2, 4, 8, 16].contains img.samples.bits = true ∧
      img.samples.isWhole = true ∧
      (img.soft.isSome = true → img.masking = .nothing) ∧
      (match img.masking with
        | .nothing => True
        | .stencil st =>
          st.samples.components = 1 ∧ st.samples.bits = 1 ∧
            0 < st.samples.width ∧ 0 < st.samples.height ∧ st.samples.isWhole = true
        | .colors ranges =>
          ranges.length = img.space.size ∧
            ∀ r ∈ ranges, r.1 < 2 ^ img.samples.bits ∧ r.2 < 2 ^ img.samples.bits) := by
  unfold readImage at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  cases hfree : Filter.Jpx.withoutFilter place entries data limits with
  | error e => simp only [hfree] at h; cases h
  | ok own =>
    obtain ⟨entries, data, colors⟩ := own
    simp only [hfree] at h
    · cases hspace : Gen.Image.get place entries Gen.Image.ColorSpace with
      | none => simp only [hspace] at h; cases h
      | some spaceObj =>
        simp only [hspace] at h
        cases hsp : ColorSpace.read place resources spaceObj limits with
        | error e => simp only [hsp] at h; cases h
        | ok space =>
          simp only [hsp] at h
          cases hcol : withColors colors space with
          | error e => simp only [hcol] at h; cases h
          | ok own =>
          cases withColors_ok hcol
          simp only [hcol] at h
          split at h
          · cases h
          · rename_i hnotpat_bool
            have hnotpat : ∀ u, space ≠ .pattern u := by
              intro u heq; subst heq; simp at hnotpat_bool
            cases hbits : Gen.Image.get place entries Gen.Image.BitsPerComponent with
            | none => simp only [hbits] at h; cases h
            | some bitsObj =>
              cases bitsObj with
              | integer bits =>
                simp only [hbits] at h
                cases hsamples : readSamples place entries data space.size bits.toNat limits with
                | error e => simp only [hsamples] at h; cases h
                | ok samples =>
                  have ⟨hw, hh, hcomp, hsb, hbits_ok, hwhole⟩ := readSamples_ok_spec hsamples
                  simp only [hsamples] at h
                  have mk_ok : ∀ (decode : List Range) (soft : Option SoftImage) (masking : ImageMasking)
                      (intent : Option Intent),
                      decode.length = space.size →
                      (soft.isSome = true → masking = .nothing) →
                      (match masking with
                        | .nothing => True
                        | .stencil st =>
                          st.samples.components = 1 ∧ st.samples.bits = 1 ∧
                            0 < st.samples.width ∧ 0 < st.samples.height ∧ st.samples.isWhole = true
                        | .colors ranges =>
                          ranges.length = space.size ∧
                            ∀ r ∈ ranges, r.1 < 2 ^ samples.bits ∧ r.2 < 2 ^ samples.bits) →
                      img = { samples, space, decode, masking, soft, intent,
                              interpolates := flag place entries Gen.Image.Interpolate } →
                      ¬ (img.space matches .pattern _) ∧
                        0 < img.samples.width ∧ 0 < img.samples.height ∧
                        img.samples.components = img.space.size ∧
                        img.decode.length = img.space.size ∧
                        [1, 2, 4, 8, 16].contains img.samples.bits = true ∧
                        img.samples.isWhole = true ∧
                        (img.soft.isSome = true → img.masking = .nothing) ∧
                        (match img.masking with
                          | .nothing => True
                          | .stencil st =>
                            st.samples.components = 1 ∧ st.samples.bits = 1 ∧
                              0 < st.samples.width ∧ 0 < st.samples.height ∧ st.samples.isWhole = true
                          | .colors ranges =>
                            ranges.length = img.space.size ∧
                              ∀ r ∈ ranges, r.1 < 2 ^ img.samples.bits ∧ r.2 < 2 ^ img.samples.bits) := by
                    intro decode soft masking intent hdec_len hsprec hmrec himg
                    subst himg
                    refine ⟨?_, hw, hh, hcomp, hdec_len, by rw [hsb]; exact hbits_ok, hwhole,
                      hsprec, hmrec⟩
                    intro hp
                    cases hs : space with
                    | pattern u => exact hnotpat u hs
                    | _ => simp [hs] at hp
                  cases hdec : (Gen.Image.get place entries Gen.Image.Decode).map (Function.ranges? place) with
                  | none =>
                    simp only [hdec] at h
                    cases hsoft : Option.mapM (fun x => readSoft place x limits) (Gen.Image.get place entries Gen.Image.SMask) with
                    | error e => simp only [hsoft] at h; cases h
                    | ok soft =>
                      simp only [hsoft] at h
                      cases soft with
                      | some s =>
                        cases h
                        exact mk_ok _ (some s) .nothing _ (defaultDecode_length space samples.bits) (fun _ => rfl) trivial rfl
                      | none =>
                        cases hm : (Gen.Image.get place entries Gen.Image.Mask).map place.follow with
                        | none =>
                          simp only [hm] at h; cases h
                          exact mk_ok _ none .nothing _ (defaultDecode_length space samples.bits) (by simp) trivial rfl
                        | some mobj =>
                          cases mobj with
                          | stream mentries mdata =>
                            simp only [hm] at h
                            cases hst : readStencil place mentries mdata limits with
                            | error e => simp only [hst] at h; cases h
                            | ok st =>
                              simp only [hst] at h; cases h
                              exact mk_ok _ none (.stencil st) _ (defaultDecode_length space samples.bits) (by simp) (readStencil_ok_spec hst) rfl
                          | array items =>
                            simp only [hm] at h
                            have ite_img : ∀ {c : Prop} [Decidable c] {x : Image},
                                (if c then Except.ok x else Except.error wrong) = Except.ok img → c ∧ img = x := by
                              intro c _ x hh
                              by_cases hc : c
                              · simp [hc] at hh; exact ⟨hc, hh.symm⟩
                              · simp [hc] at hh
                            obtain ⟨hcond, rfl⟩ := ite_img h
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                            apply mk_ok _ none _ _ (defaultDecode_length space samples.bits) (by simp) _ rfl
                            refine ⟨?_, ?_⟩
                            · rw [readImage_pairs_length]
                              have hlen_eq := hcond.1
                              simp only [Bool.and_eq_true, decide_eq_true_eq]
                              rw [hlen_eq]; omega
                            · intro r hr
                              have ⟨h1, h2'⟩ := readImage_pairs_mem hr
                              have hmem_lt : ∀ {v : Nat},
                                  v ∈ items.filterMap (fun item => match place.follow item with
                                    | .integer n => if (decide (0 ≤ n) && decide (n < 2 ^ samples.bits)) = true then some n.toNat else none
                                    | _ => none) →
                                  v < 2 ^ samples.bits := by
                                intro v hv; simp only [List.mem_filterMap] at hv
                                rcases hv with ⟨item, _, hitem⟩
                                cases hfi : place.follow item with
                                | integer n =>
                                  simp only [hfi] at hitem; split at hitem
                                  · rename_i hn; cases hitem
                                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
                                    have hcast : (2 : Int) ^ samples.bits = ((2 ^ samples.bits : Nat) : Int) := by
                                      simp
                                    have hnat : (n.toNat : Int) < ((2 ^ samples.bits : Nat) : Int) := by
                                      rw [← hcast]; omega
                                    exact_mod_cast hnat
                                  · cases hitem
                                | _ => simp [hfi] at hitem
                              exact ⟨hmem_lt h1, hmem_lt h2'⟩
                          | _ => simp only [hm] at h; cases h
                  | some opt =>
                    cases opt with
                    | none => simp only [hdec] at h; cases h
                    | some ranges =>
                      simp only [hdec] at h
                      by_cases hlen : ranges.length = space.size
                      · simp only [hlen, ite_true] at h
                        cases hsoft : Option.mapM (fun x => readSoft place x limits) (Gen.Image.get place entries Gen.Image.SMask) with
                        | error e => simp only [hsoft] at h; cases h
                        | ok soft =>
                          simp only [hsoft] at h
                          cases soft with
                          | some s =>
                            cases h
                            exact mk_ok ranges (some s) .nothing _ hlen (fun _ => rfl) trivial rfl
                          | none =>
                            cases hm : (Gen.Image.get place entries Gen.Image.Mask).map place.follow with
                            | none =>
                              simp only [hm] at h; cases h
                              exact mk_ok ranges none .nothing _ hlen (by simp) trivial rfl
                            | some mobj =>
                              cases mobj with
                              | stream mentries mdata =>
                                simp only [hm] at h
                                cases hst : readStencil place mentries mdata limits with
                                | error e => simp only [hst] at h; cases h
                                | ok st =>
                                  simp only [hst] at h; cases h
                                  exact mk_ok ranges none (.stencil st) _ hlen (by simp) (readStencil_ok_spec hst) rfl
                              | array items =>
                                simp only [hm] at h
                                have ite_img : ∀ {c : Prop} [Decidable c] {x : Image},
                                    (if c then Except.ok x else Except.error wrong) = Except.ok img → c ∧ img = x := by
                                  intro c _ x hh
                                  by_cases hc : c
                                  · simp [hc] at hh; exact ⟨hc, hh.symm⟩
                                  · simp [hc] at hh
                                obtain ⟨hcond, rfl⟩ := ite_img h
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                                apply mk_ok ranges none _ _ hlen (by simp) _ rfl
                                refine ⟨?_, ?_⟩
                                · rw [readImage_pairs_length]
                                  have hlen_eq := hcond.1
                                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                                  rw [hlen_eq]; omega
                                · intro r hr
                                  have ⟨h1, h2'⟩ := readImage_pairs_mem hr
                                  have hmem_lt : ∀ {v : Nat},
                                      v ∈ items.filterMap (fun item => match place.follow item with
                                        | .integer n => if (decide (0 ≤ n) && decide (n < 2 ^ samples.bits)) = true then some n.toNat else none
                                        | _ => none) →
                                      v < 2 ^ samples.bits := by
                                    intro v hv; simp only [List.mem_filterMap] at hv
                                    rcases hv with ⟨item, _, hitem⟩
                                    cases hfi : place.follow item with
                                    | integer n =>
                                      simp only [hfi] at hitem; split at hitem
                                      · rename_i hn; cases hitem
                                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
                                        have hcast : (2 : Int) ^ samples.bits = ((2 ^ samples.bits : Nat) : Int) := by
                                          simp
                                        have hnat : (n.toNat : Int) < ((2 ^ samples.bits : Nat) : Int) := by
                                          rw [← hcast]; omega
                                        exact_mod_cast hnat
                                      · cases hitem
                                    | _ => simp [hfi] at hitem
                                  exact ⟨hmem_lt h1, hmem_lt h2'⟩
                              | _ => simp only [hm] at h; cases h
                      · simp only [hlen, ite_false] at h; cases h
              | _ => simp only [hbits] at h; cases h

/-- spec 070 FR13: Corollary: any pixel sampled from an image accepted by `readImage` has exact component count
    `img.space.size` and opacity in `[0, 1]`. -/
theorem readImage_at?_spec {place : Place} {resources entries : Dictionary} {data : ByteArray}
    {limits : Limits} {img : Image}
    (himg : readImage place resources entries data limits = .ok img)
    {p : Point} {color : List Rat} {alpha : Rat} (hat : img.at? p = some (color, alpha)) :
    color.length = img.space.size ∧ 0 ≤ alpha ∧ alpha ≤ 1 := by
  have ⟨_, _, _, hc, hd, _, _, _, _⟩ := readImage_ok_spec himg
  have ⟨x, y, _, _, _, _, hcolor, hlo, hhi, _⟩ := at?_spec img p hat
  refine ⟨?_, hlo, hhi⟩
  rw [hcolor]
  exact colorAt_length_eq_size img hc hd x y

/-! ### Inline image filters -/

/-- An inline image forbids exactly `JBIG2Decode`, `Crypt`, and `JPXDecode`. -/
theorem isForInline_false_iff (filter : String) :
    isForInline filter = false ↔
      filter = "JBIG2Decode" ∨ filter = "Crypt" ∨ filter = "JPXDecode" := by
  unfold isForInline
  simp only [Bool.not_eq_false', List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq]

end Image

end Pdf
