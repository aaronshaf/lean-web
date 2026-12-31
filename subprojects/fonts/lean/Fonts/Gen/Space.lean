-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# `fvar` and `avar`

The axes of a font and its named instances, and how the coordinates of an axis are bent, as they are stored. What is done with
them is in `Fonts.Variations.Space`.
-/

namespace Fonts

/-- An axis. Values are in 1/65536, and `flags` are of `AxisFlag`. -/
record VariationAxisRecord in "fvar" "VariationAxisRecord" where
  axisTag : Tag
  minValue : Fixed
  defaultValue : Fixed
  maxValue : Fixed
  flags : uint16
  axisNameID : uint16

/-- A place in the variation space, in the units of the axes. -/
record UserTuple (axisCount : Nat) in "fvar" "UserTuple record" where
  coordinates : Fixed[axisCount]

/-- An instance that the font has a name for. The last field is there only when the records are long enough. -/
record InstanceRecord (axisCount instanceSize : Nat) in "fvar" "InstanceRecord" where
  subfamilyNameID : uint16
  flags : uint16
  coordinates : UserTuple(axisCount)
  postScriptNameID : uint16 if (instanceSize ≥ 4 * axisCount + 6)

/-- The axes and the instances. The sizes of the records are those that the font gives. -/
record FvarArrays (axisCount axisSize instanceCount instanceSize : Nat) in "fvar" "'fvar' Header" where
  axes "axes[axisCount]" : VariationAxisRecord[axisCount; axisSize]
  instances "instances[instanceCount]" : InstanceRecord(axisCount, instanceSize)[instanceCount; instanceSize]

/-- The table `fvar`. -/
record Fvar in "fvar" "Font variations header" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  axesArrayOffset : Offset16 → FvarArrays(axisCount, axisSize, instanceCount, instanceSize)
  reserved₁ "(reserved)" : uint16
  axisCount : uint16
  axisSize : uint16
  instanceCount : uint16
  instanceSize : uint16

/-- One correspondence of `avar`: a value before and after. -/
record AxisValueMap in "avar" "AxisValueMap record" where
  fromCoordinate : F2DOT14
  toCoordinate : F2DOT14

/-- The correspondences of an axis. -/
record SegmentMaps in "avar" "SegmentMaps record" where
  positionMapCount : uint16
  axisValueMaps : AxisValueMap[positionMapCount]

/-- The table `avar`. -/
record Avar in "avar" "Axis variation table" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  reserved₁ "(reserved)" : uint16
  axisCount : uint16
  axisSegmentMaps : each SegmentMaps[axisCount]

end Fonts
