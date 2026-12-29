import Fonts.Variations.Store
import Fonts.Table.Os2

/-!
# Metrics of an instance

What the metrics of a font change by at an instance: `HVAR` and `VVAR` for the advances and bearings of glyphs, `MVAR`
for the values of the whole font.
-/

namespace Fonts

/-- The table `HVAR`. -/
record Hvar in "hvar" "Horizontal metrics variations table" where
  majorVersion : uint16
  minorVersion : uint16
  itemVariationStoreOffset : Offset32
  advanceWidthMappingOffset : Offset32
  lsbMappingOffset : Offset32
  rsbMappingOffset : Offset32

/-- The table `VVAR`. -/
record Vvar in "vvar" "Vertical metrics variations table" where
  majorVersion : uint16
  minorVersion : uint16
  itemVariationStoreOffset : Offset32
  advanceHeightMappingOffset : Offset32
  tsbMappingOffset : Offset32
  bsbMappingOffset : Offset32
  vOrgMappingOffset : Offset32

/-- The variations of advances and bearings, in one direction. -/
structure MetricsVariations where
  store : ItemVariations
  /-- The rows of the advances. Without a map, a glyph's row is its own number, in the first part. -/
  advances? : Option DeltaSetIndexMap
  /-- The rows of the bearings on the left, or on the top. Without a map there are none. -/
  bearings? : Option DeltaSetIndexMap
  /-- The rows of the bearings on the right, or at the bottom, in the same way. -/
  farBearings? : Option DeltaSetIndexMap := none
  /-- The rows of the vertical origins. -/
  origins? : Option DeltaSetIndexMap := none
deriving Inhabited

/-- A map at an offset, unless the offset is 0. -/
def readMap? (b : Bytes) (offset : Nat) : Read (Option DeltaSetIndexMap) :=
  if offset = 0 then return none else some <$> DeltaSetIndexMap.read b offset

/-- The table `HVAR`, if the font has one. -/
def Font.hvar? (f : Font) : Read (Option MetricsVariations) := do
  let some (b, axisCount) ← f.variationTable? (.of "HVAR") | return none
  let t ← Hvar.read b
  if t.majorVersion ≠ 1 then throw "an unknown version of HVAR"
  return some {
    store := ← ItemVariations.read (← b.drop t.itemVariationStoreOffset) axisCount
    advances? := ← readMap? b t.advanceWidthMappingOffset
    bearings? := ← readMap? b t.lsbMappingOffset
    farBearings? := ← readMap? b t.rsbMappingOffset }

/-- The table `VVAR`, if the font has one. -/
def Font.vvar? (f : Font) : Read (Option MetricsVariations) := do
  let some (b, axisCount) ← f.variationTable? (.of "VVAR") | return none
  let t ← Vvar.read b
  if t.majorVersion ≠ 1 then throw "an unknown version of VVAR"
  return some {
    store := ← ItemVariations.read (← b.drop t.itemVariationStoreOffset) axisCount
    advances? := ← readMap? b t.advanceHeightMappingOffset
    bearings? := ← readMap? b t.tsbMappingOffset
    farBearings? := ← readMap? b t.bsbMappingOffset
    origins? := ← readMap? b t.vOrgMappingOffset }

/-- The row of a glyph's advance. -/
def MetricsVariations.advanceRow (m : MetricsVariations) (glyph : Nat) : Read (Nat × Nat) :=
  match m.advances? with
  | some map => map.get glyph
  | none => return (0, glyph)

/-- What a font-wide value changes by. -/
record ValueRecord in "mvar" "ValueRecord" where
  valueTag : Tag
  deltaSetOuterIndex : uint16
  deltaSetInnerIndex : uint16

/-- The table `MVAR`. -/
record Mvar in "mvar" "Metrics variations table" where
  majorVersion : uint16
  minorVersion : uint16
  reserved₁ "(reserved)" : uint16
  valueRecordSize : uint16
  valueRecordCount : uint16
  itemVariationStoreOffset : Offset16
  valueRecords : ValueRecord[valueRecordCount]

/-- The variations of font-wide values. -/
structure ValueVariations where
  records : Array ValueRecord
  store : ItemVariations
deriving Inhabited

/-- The table `MVAR`, if the font has one with values. -/
def Font.mvar? (f : Font) : Read (Option ValueVariations) := do
  let some (b, axisCount) ← f.variationTable? (.of "MVAR") | return none
  let t ← Mvar.read b
  if t.majorVersion ≠ 1 then throw "an unknown version of MVAR"
  if t.valueRecordCount = 0 then return none
  -- each record begins so many bytes after the one before it as `valueRecordSize` says (`mvar#table-formats:1`)
  if t.valueRecordSize < ValueRecord.shape.size then throw "the values of MVAR are too short"
  let records ← Elems.of { ValueRecord.shape with size := t.valueRecordSize } b t.valueRecords.start t.valueRecordCount
  return some { records := ← records.toArray, store := ← ItemVariations.read (← b.drop t.itemVariationStoreOffset) axisCount }

/-- What the value of a tag changes by at an instance. -/
def ValueVariations.delta (v : ValueVariations) (tag : Tag) (instance_ : Array Int) (mostBits : Nat := mostBits) : Read Rat :=
  match v.records.find? (·.valueTag = tag) with
  | some r => v.store.delta r.deltaSetOuterIndex r.deltaSetInnerIndex instance_ mostBits
  | none => return 0

end Fonts
