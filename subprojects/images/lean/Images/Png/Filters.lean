import Images.Gen.Png.Filters

/-!
# What the filters of PNG do to a byte, undone

The formulas are those of the text (`Images.Gen.Png.Filters`, PNG 3 §9.2).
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

end Images.Gen.Png
