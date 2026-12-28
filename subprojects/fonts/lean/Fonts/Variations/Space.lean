import Fonts.Sfnt

/-!
# The axes of a variable font

`fvar` says which axes a font has and from where to where each goes, in the units that a user picks a value in, and
`avar` bends them. A place on an axis is normalized before anything else uses it: the lowest value is -1, the default 0
and the highest 1 (OpenType, "OpenType Font Variations overview", Coordinate Scales and Normalization).
-/

namespace Fonts

/-- The table `fvar`. -/
record Fvar in "fvar" "Font variations header" where
  majorVersion : uint16
  minorVersion : uint16
  axesArrayOffset : Offset16
  reserved₁ "(reserved)" : uint16
  axisCount : uint16
  axisSize : uint16
  instanceCount : uint16
  instanceSize : uint16

/-- An axis. Values are in 1/65536. -/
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

/-- "Implementations must use the axisSize and instanceSize fields to determine the start of each record." -/
def InstanceRecord.shape (axisCount instanceSize : Nat) : Shape InstanceRecord :=
  ⟨instanceSize, fun b offset => InstanceRecord.read axisCount instanceSize b offset⟩

/-- The arrays after the header. -/
record FvarArrays (axisCount instanceCount instanceSize : Nat) in "fvar" "'fvar' Header" where
  axes : VariationAxisRecord[axisCount]
  instances : InstanceRecord(axisCount, instanceSize)[instanceCount]

/-- The header of `fvar`, if the font has one, with the bytes of the table. -/
def Font.fvar? (f : Font) : Read (Option (Fvar × Bytes)) := do
  let some b ← f.table? (.of "fvar") | return none
  let header ← Fvar.read b
  if header.majorVersion ≠ 1 then throw "an unknown version of fvar"
  return some (header, b)

/-- How many axes the font has. -/
def Font.axisCount (f : Font) : Read Nat := return ((← f.fvar?).map (·.1.axisCount)).getD 0

/-- A table that is about variations, and how many axes there are. "If axisCount is zero, then the font […] must be treated as
a non-variable font; any variation-specific tables or data is ignored." -/
def Font.variationTable? (f : Font) (tag : Tag) : Read (Option (Bytes × Nat)) := do
  let axisCount ← f.axisCount
  if axisCount = 0 then return none
  return (← f.table? tag).map (·, axisCount)

/-- What a table says of the number of axes "must be the same number as axisCount in the 'fvar' table". -/
def sameAxes (axisCount said : Nat) : Read Unit := do
  unless said = axisCount do throw "a table for another number of axes than fvar has"

/-- The axes of a font and its named instances. -/
structure VariationSpace where
  axes : Array VariationAxisRecord
  instances : Elems InstanceRecord
deriving Inhabited

/-- The table `fvar`, if the font has one with axes. -/
def Font.variationSpace? (f : Font) : Read (Option VariationSpace) := do
  let some (header, b) ← f.fvar? | return none
  if header.axisCount = 0 then return none
  if header.axisSize < VariationAxisRecord.shape.size then throw "the axes of fvar are too short"
  let axes ← (← Elems.of { VariationAxisRecord.shape with size := header.axisSize } b header.axesArrayOffset
    header.axisCount).toArray
  let instances ← Elems.of (InstanceRecord.shape header.axisCount header.instanceSize) b
    (header.axesArrayOffset + header.axisCount * header.axisSize) header.instanceCount
  return some { axes, instances }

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
  majorVersion : uint16
  minorVersion : uint16
  reserved₁ "(reserved)" : uint16
  axisCount : uint16
  axisSegmentMaps : each SegmentMaps[axisCount]

/-- The table `avar`, if the font has one. -/
def Font.avar? (f : Font) : Read (Option Avar) := do
  let some (b, axisCount) ← f.variationTable? (.of "avar") | return none
  if (← b.u16 0) = 2 then unsupported "version 2 of avar (boring-expansion-spec, avar2.md)"
  let table ← Avar.read b
  if table.majorVersion ≠ 1 then throw "an unknown version of avar"
  sameAxes axisCount table.axisCount
  return some table

/-! ## Normalization

"The math calculations for normalization … are done in 16.16": the values here count in 1/65536. How a quotient is
rounded to 16.16 the standard does not say. It is rounded to the nearest here, halves away from zero, as FreeType
does. -/

/-- A quotient of integers rounded to the nearest one, halves away from zero. -/
def roundedQuotient (a b : Int) : Int :=
  let q : Int := ((2 * a.natAbs + b.natAbs) / (2 * b.natAbs) : Nat)
  if (decide (a < 0) ^^ decide (b < 0)) then -q else q

/-- Into the range from -1 to 1. -/
def clampNormalized (x : Int) : Int := max (-0x10000) (min 0x10000 x)

/-- The default normalization of a value on an axis. -/
def VariationAxisRecord.normalize (a : VariationAxisRecord) (userValue : Int) : Int :=
  let userValue := max a.minValue (min a.maxValue userValue)
  if userValue < a.defaultValue then
    clampNormalized (roundedQuotient (-(a.defaultValue - userValue) * 0x10000) (a.defaultValue - a.minValue))
  else if userValue > a.defaultValue then
    clampNormalized (roundedQuotient ((userValue - a.defaultValue) * 0x10000) (a.maxValue - a.defaultValue))
  else 0

/-- What `avar` makes of a normalized value: between two correspondences it goes from one to the other in a straight
line. -/
def bend (maps : List AxisValueMap) (value : Int) : Int :=
  let of (x : Int) := x * 4  -- from 1/16384 to 1/65536
  -- "If any of these is missing, then no modification to axis coordinate values will be made for that axis."
  if [-0x4000, 0, 0x4000].all fun x => maps.any fun m => m.fromCoordinate = x ∧ m.toCoordinate = x then
    go of maps value
  else value
where
  go (of : Int → Int) : List AxisValueMap → Int → Int
    | start :: end_ :: rest, value =>
      if of end_.fromCoordinate < value then go of (end_ :: rest) value
      else if of end_.fromCoordinate = value then of end_.toCoordinate
      else if of start.fromCoordinate ≥ value then of start.toCoordinate
      else of start.toCoordinate + roundedQuotient
        ((value - of start.fromCoordinate) * (of end_.toCoordinate - of start.toCoordinate))
        (of end_.fromCoordinate - of start.fromCoordinate)
    | _, value => value

/-- "Convert the final, normalized 16.16 coordinate value to 2.14 by this method: add 0x00000002, and sign-extend shift
to the right by 2." -/
def toF2Dot14 (x : Int) : Int := (x + 2) / 4

/-- The normalized coordinates of an instance, in 1/16384. `value` is what is asked for on each axis, by its place among
the axes: nothing is the default. -/
def normalizeEach (space : VariationSpace) (avar? : Option Avar) (value : Nat → Option Int) : Read (Array Int) :=
  (Array.range space.axes.size).mapM fun i => do
    let some value := value i | return 0
    let value := space.axes[i]!.normalize value
    match avar?.bind (·.axisSegmentMaps[i]?) with
    | some maps => return toF2Dot14 (clampNormalized (bend (← maps.axisValueMaps.toArray).toList value))
    | none => return toF2Dot14 value

/-- The normalized coordinates of an instance, for values by the tags of axes. The last value for a tag counts, and it is
for every axis that has the tag. -/
def normalize (space : VariationSpace) (avar? : Option Avar) (values : List (Tag × Int)) : Read (Array Int) :=
  normalizeEach space avar? fun i => (values.reverse.find? (·.1 = space.axes[i]!.axisTag)).map (·.2)

/-- The axis of the standard's example ("'avar' normalization example"). -/
def exampleAxis : VariationAxisRecord :=
  ⟨.of "wght", 100 * 0x10000, 400 * 0x10000, 900 * 0x10000, 0, 0⟩

/-- What `avar` has in that example, in 1/16384, rounded down. -/
def exampleMaps : List AxisValueMap :=
  [⟨-0x4000, -0x4000⟩, ⟨-0x3000, -0x2000⟩, ⟨0, 0⟩, ⟨6553, 6553⟩, ⟨9830, 14745⟩, ⟨0x4000, 0x4000⟩]

/-- spec 064 FR3: the standard's example. 250 is halfway from the default 400 to the lowest value 100, `avar` makes that
a third, and the ends and the default stay where they are. -/
theorem avar_example_of_the_standard :
    exampleAxis.normalize (250 * 0x10000) = -0x8000 ∧ bend exampleMaps (-0x8000) = -21845 ∧
    toF2Dot14 (bend exampleMaps (-0x8000)) = -5461 ∧
    bend exampleMaps 0x10000 = 0x10000 ∧ bend exampleMaps (-0x10000) = -0x10000 ∧ bend exampleMaps 0 = 0 ∧
    exampleAxis.normalize (10000 * 0x10000) = 0x10000 ∧ exampleAxis.normalize 0 = -0x10000 := by
  decide +kernel

end Fonts
