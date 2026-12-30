import Images.Png.Animation

/-!
# What the formulas of the text say, on whole numbers (PNG 3 §11.3.6.2, §12.4, §13.12, §13.16)

The formulas are about rational numbers, and an image has whole ones. Here both are the same.
-/

namespace Images.Png

open Images.Gen.Png

theorem floor_div (a b : Nat) (hb : 0 < b) : ((a : Rat) / b).floor = ((a / b : Nat) : Int) := by
  have hb' : (0 : Rat) < b := by exact_mod_cast hb
  have h1 : a / b * b ≤ a := Nat.div_mul_le_self ..
  have h2 : a < (a / b + 1) * b := by
    have := Nat.lt_div_mul_add (a := a) hb
    rw [Nat.succ_mul]; omega
  apply Int.le_antisymm
  · apply Int.lt_add_one_iff.1
    rw [Rat.floor_lt_iff, Rat.div_lt_iff hb']
    exact_mod_cast h2
  · rw [Rat.le_floor_iff]
    have : ((a / b : Nat) : Rat) * b ≤ a := by exact_mod_cast h1
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (Rat.inv_pos.2 hb'))
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hb'), Rat.mul_one] at this
    rw [Rat.div_def]
    exact_mod_cast this

/-- The nearest whole number to a fraction, the larger one of two. -/
theorem floor_half (a b : Nat) (hb : 0 < b) : ((a : Rat) / b + 1 / 2).floor = (((2 * a + b) / (2 * b) : Nat) : Int) := by
  have hb' : (b : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast hb)
  have h : (a : Rat) / b + 1 / 2 = ((2 * a + b : Nat) : Rat) / ((2 * b : Nat) : Rat) := by
    push_cast
    grind
  rw [h, floor_div _ _ (by omega)]

/-- spec 066 FR1: `scale` is the linear equation of the text (§12.4). -/
theorem scaled_eq (sample mostIn mostOut : Nat) (h : 0 < mostIn) : scaled sample mostOut mostIn = scale sample mostIn mostOut := by
  unfold scaled scale
  have := floor_half (sample * mostOut) mostIn h
  rw [show 2 * (sample * mostOut) = 2 * sample * mostOut by rw [Nat.mul_assoc]] at this
  push_cast at this ⊢
  exact this

/-- The same is said for a viewer (§13.12). -/
theorem viewer_scaled_eq (sample mostIn mostOut : Nat) (h : 0 < mostIn) : Viewer.scaled sample mostOut mostIn = scale sample mostIn mostOut :=
  scaled_eq sample mostIn mostOut h

/-! ## One pixel over another -/

/-- A sample of a pixel over an opaque one. -/
private theorem mix_opaque {most : Nat} (alpha : Nat) (h : 0 < most) (f b : Nat) :
    (2 * (alpha * most * f + most * (most - alpha) * b) + most * most) / (2 * (most * most)) = (2 * (alpha * f + (most - alpha) * b) + most) / (2 * most) := by
  rw [show 2 * (alpha * most * f + most * (most - alpha) * b) + most * most = most * (2 * (alpha * f + (most - alpha) * b) + most) by grind,
    show 2 * (most * most) = most * (2 * most) by grind, Nat.mul_div_mul_left _ _ h]

/-- The formula of the text, to the nearest sample. -/
private theorem composited_eq {most alpha : Nat} (h : 0 < most) (ha : alpha ≤ most) (f b : Nat) :
    (composited ((alpha : Rat) / most) f b + 1 / 2).floor = (((2 * (alpha * f + (most - alpha) * b) + most) / (2 * most) : Nat) : Int) := by
  rw [← floor_half _ _ h]
  have hm : (most : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast h)
  congr 1
  unfold composited
  obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_sub_cancel_left]
  push_cast at hm ⊢
  grind

/-- spec 066 FR1: over an opaque pixel, `Pixel.over` is the text's "output = alpha * foreground + (1-alpha) * background" (§13.16), to the nearest sample,
and the pixel stays opaque. -/
theorem Pixel.over_opaque {most : Nat} (h : 0 < most) (front back : Pixel) (hf : front.alpha ≤ most) (hb : back.alpha = most) :
    (front.over most back).alpha = most ∧
    ((front.over most back).red : Int) = (composited ((front.alpha : Rat) / most) front.red back.red + 1 / 2).floor ∧
    ((front.over most back).green : Int) = (composited ((front.alpha : Rat) / most) front.green back.green + 1 / 2).floor ∧
    ((front.over most back).blue : Int) = (composited ((front.alpha : Rat) / most) front.blue back.blue + 1 / 2).floor := by
  have hw : front.alpha * most + back.alpha * (most - front.alpha) = most * most := by
    rw [hb, Nat.mul_comm front.alpha, ← Nat.mul_add]; congr 1; omega
  have hp : most * most ≠ 0 := Nat.ne_of_gt (Nat.mul_pos h h)
  simp only [composited_eq h hf, over, hw, hp, ite_false]
  rw [hb]
  refine ⟨?_, congrArg Int.ofNat (mix_opaque _ h ..), congrArg Int.ofNat (mix_opaque _ h ..), congrArg Int.ofNat (mix_opaque _ h ..)⟩
  rw [show 2 * (most * most) + most = 2 * most * most + most by grind, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]

/-- spec 066 FR1: over a fully transparent pixel, one that is not fully transparent stays what it is: "Note that for the first frame, the two blend modes are functionally
equivalent due to the clearing of the output buffer at the beginning of each play." (§11.3.6.2) -/
theorem Pixel.over_transparent {most : Nat} (h : 0 < most) (front : Pixel) (hf : 0 < front.alpha) : front.over most .transparentBlack = front := by
  have hp : 0 < front.alpha * most := Nat.mul_pos hf h
  have mix (f : Nat) : (2 * (front.alpha * most * f) + front.alpha * most) / (2 * (front.alpha * most)) = f := by
    rw [show 2 * (front.alpha * most * f) = 2 * (front.alpha * most) * f by grind, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have alpha : (2 * (front.alpha * most) + most) / (2 * most) = front.alpha := by
    rw [show 2 * (front.alpha * most) = 2 * most * front.alpha by grind, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  simp only [over, transparentBlack, Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.ne_of_gt hp, ite_false, mix, alpha]

/-- spec 066 FR1: a pixel that is opaque covers what is behind it, and one that is fully transparent leaves it: "Note that the second variation of the sample code is applicable."
(§11.3.6.2) "If the sample depths of the output file, foreground file, and background file are all the same, and the three gamma values also match, then the no-compositing code in lines 14-23
reduces to copying pixel values from the input file to the output file if alpha is one, or copying pixel values from background to output file if alpha is zero." (§13.16) -/
theorem Pixel.over_copies {most : Nat} (h : 0 < most) (front back : Pixel) :
    (front.alpha = most → front.over most back = front) ∧ (front.alpha = 0 → 0 < back.alpha → front.over most back = back) := by
  constructor
  · intro ha
    have hp : 0 < most * most := Nat.mul_pos h h
    have mix (f : Nat) : (2 * (most * most * f) + most * most) / (2 * (most * most)) = f := by
      rw [show 2 * (most * most * f) = 2 * (most * most) * f by grind, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have alpha : (2 * (most * most) + most) / (2 * most) = most := by
      rw [show 2 * (most * most) = 2 * most * most by grind, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    obtain ⟨r, g, b, a⟩ := front
    subst ha
    simp only [over, Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.ne_of_gt hp, ite_false, mix, alpha]
  · intro ha hb
    have hp : 0 < back.alpha * most := Nat.mul_pos hb h
    have mix (f : Nat) : (2 * (back.alpha * most * f) + back.alpha * most) / (2 * (back.alpha * most)) = f := by
      rw [show 2 * (back.alpha * most * f) = 2 * (back.alpha * most) * f by grind, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have alpha : (2 * (back.alpha * most) + most) / (2 * most) = back.alpha := by
      rw [show 2 * (back.alpha * most) = 2 * most * back.alpha by grind, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    simp only [over, ha, Nat.zero_mul, Nat.sub_zero, Nat.zero_add, Nat.ne_of_gt hp, ite_false, mix, alpha]

end Images.Png
