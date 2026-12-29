import Raster.Conversion

/-!
# What the theorems about conversions refuse

For both, a conversion that is right for almost every number, and that its statement refuses (spec 005 FR13).
-/

namespace Raster.ConversionTest

/-- `widen` by the bits for every number, as it is right for normal ones. -/
def widenAll (x : Float32) : Float :=
  let b := x.toBits.toUInt64
  .ofBits (b / 0x80000000 * 0x8000000000000000 + (b % 0x80000000 * 0x20000000 + 0x3800000000000000))

/-- spec 065 FR12: `widen_eq` refuses it, for the smallest number above 0. -/
theorem widenAll_is_wrong : ¬ @widen = @widenAll := fun h =>
  absurd (congrArg Float.toBits (congrFun h (.ofBits 1))) (by decide +kernel)

/-- `narrow` without a rounding: the bits that are too many are cut off. -/
def narrowCut (x : Float) : Float32 :=
  let b := x.toBits
  let (sign, rest) := (b / 0x8000000000000000, b % 0x8000000000000000)
  if 0x3810000000000000 ≤ rest ∧ rest < 0x47E0000000000000 then
    .ofBits (sign * 0x80000000 + (rest / 0x20000000 - 0x1C0000000)).toUInt32
  else narrowQuickly x

/-- spec 065 FR12: `narrow_eq` refuses it, for a number that is nearer to the next one. -/
theorem narrowCut_is_wrong : ¬ @narrow = @narrowCut := fun h =>
  absurd (congrArg Float32.toBits (congrFun h (.ofBits 0x3FF0000010000001))) (by decide +kernel)

end Raster.ConversionTest
