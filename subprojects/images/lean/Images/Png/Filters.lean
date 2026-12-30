import Images.Gen.Png.Filters

/-!
# What the filters of PNG do to a byte, undone

The formulas are those of the text (`Images.Gen.Png.Filters`, PNG 3 §9.2). "Unsigned arithmetic modulo 256 is used, so that both the inputs and outputs fit into bytes."
(PNG 3 §9.2) That is the arithmetic of `UInt8`.
-/

namespace Images.Gen.Png

/-- spec 066 FR17: a byte is again what it was before it was filtered, when the bytes around it are the same: "Exactly the same PaethPredictor
function is used by both encoder and decoder" (PNG 3 §9.4). -/
theorem FilterType.recon_filt (type : FilterType) (x a b c : UInt8) : type.recon (type.filt x a b c) a b c = x := by
  cases type
  · rfl
  all_goals exact UInt8.sub_add_cancel ..

/-- spec 066 FR17: and the other way round: every byte is what the filter gives for some byte. -/
theorem FilterType.filt_recon (type : FilterType) (x a b c : UInt8) : type.filt (type.recon x a b c) a b c = x := by
  cases type
  · rfl
  all_goals exact UInt8.add_sub_cancel ..

/-- spec 066 FR1: the average is that of the numbers, and nothing of it is lost when it becomes a byte: "The sum Orig(a) + Orig(b) shall be performed without overflow (using at
least nine-bit arithmetic). floor() indicates that the result of the division is rounded to the next lower integer if fractional; in other words, it is an integer division or
right shift operation." (PNG 3 §9.3) -/
theorem average_fits (a b : UInt8) : ((a.toNat + b.toNat) / 2).toUInt8.toNat = (a.toNat + b.toNat) / 2 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  show (a.toNat + b.toNat) / 2 % 256 = _
  omega

/-- spec 066 FR1: "The Paeth filter type computes a simple linear function of the three neighboring pixels (left, above, upper left), then chooses as predictor the neighboring
pixel closest to the computed value." (PNG 3 §9.4) -/
theorem paethPredictor_closest (a b c : UInt8) :
    let distance (one : UInt8) := ((a.toNat + b.toNat - c.toNat : Int) - one.toNat).natAbs
    let predictor := paethPredictor a b c
    (predictor = a ∨ predictor = b ∨ predictor = c) ∧ distance predictor ≤ distance a ∧ distance predictor ≤ distance b ∧
      distance predictor ≤ distance c := by
  dsimp only [paethPredictor]
  split
  · exact ⟨.inl rfl, by omega⟩
  · split
    · exact ⟨.inr (.inl rfl), by omega⟩
    · exact ⟨.inr (.inr rfl), by omega⟩

end Images.Gen.Png
