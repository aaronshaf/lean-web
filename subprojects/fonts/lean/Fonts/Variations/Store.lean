import Fonts.Variations.Region
import Fonts.Variations.Space

/-!
# Item variation stores

Where a font keeps the deltas of single values: advances, metrics, anchors, paints (`otvarcommonformats#item-variation-store`). An item
has a row of deltas, one for each region that its part of the store names. A value finds its row by two numbers, or through a map. -/

namespace Fonts

/-- A region of the variation space. -/
record VariationRegion (axisCount : Nat) in "otvarcommonformats" "VariationRegion record" where
  regionAxes : RegionAxisCoordinates[axisCount]

/-- The regions of a store. -/
record VariationRegionList in "otvarcommonformats" "VariationRegionList" where
  axisCount : uint16
  regionCount : uint16
  variationRegions : VariationRegion(axisCount)[regionCount]

/-- The header of a store. -/
record ItemVariationStore in "otvarcommonformats" "ItemVariationStore table" where
  format : uint16
  variationRegionListOffset : Offset32
  itemVariationDataCount : uint16
  itemVariationDataOffsets : Offset32[itemVariationDataCount]

/-- The deltas of an item, in the order of the regions. The first ones have more bytes than the others. -/
structure DeltaSet where
  deltaData : Array Int
  /-- How many of them are the longer ones, and how many bytes the others have. -/
  words : Nat
  bytes : Nat
deriving Inhabited

namespace DeltaSet

/-- How a row is stored: `wordDeltaCount` has the number of the longer deltas, and in its highest bit whether both
kinds are twice as long. -/
def shape (wordDeltaCount regionIndexCount : Nat) : Shape DeltaSet :=
  let long := has wordDeltaCount 0x8000
  let words := wordDeltaCount &&& 0x7FFF
  let unit := if long then 2 else 1
  { size := (regionIndexCount + words) * unit
    read bytes offset := (DeltaSet.mk · words unit) <$> (Array.range regionIndexCount).mapM fun k =>
      if k < words then
        if long then bytes.i32 (offset + 4 * k) else bytes.i16 (offset + 2 * k)
      else if long then bytes.i16 (offset + 2 * (words + k)) else bytes.i8 (offset + words + k) }

/-- The row of the standard's table. -/
def layouts : List Layout :=
  [{ page := "otvarcommonformats", caption := "DeltaSet record", name := "DeltaSet",
     rows := [("int16 and int8 or int32 and int16", "deltaData[regionIndexCount]")] }]

def tree (x : DeltaSet) : Tree := .fields "DeltaSet" [("deltaData", .list x.deltaData.size 0 fun k =>
  let size := if k < x.words then 2 * x.bytes else x.bytes
  .ok (.number s!"int{8 * size}" size x.deltaData[k]!))]

end DeltaSet

/-- A part of a store: rows for the same regions. -/
record ItemVariationData in "otvarcommonformats" "ItemVariationData subtable" where
  itemCount : uint16
  wordDeltaCount : uint16
  regionIndexCount : uint16
  regionIndexes : uint16[regionIndexCount]
  deltaSets : DeltaSet(wordDeltaCount, regionIndexCount)[itemCount]

/-- A store. A part whose offset is 0 is not there. -/
structure ItemVariations where
  regions : VariationRegionList
  data : Array (Option ItemVariationData)
deriving Inhabited

namespace ItemVariations

/-- Read a store of a font with so many axes. In `CFF2` the rows are not there, since the deltas are in the charstrings. -/
def read (b : Bytes) (axisCount : Nat) : Read ItemVariations := do
  let header ← ItemVariationStore.read b
  if header.format ≠ 1 then throw "an unknown format of an item variation store"
  let regions ← VariationRegionList.read b header.variationRegionListOffset
  -- a font without axes has no use for the regions
  unless axisCount = 0 do sameAxes axisCount regions.axisCount
  let data ← (← header.itemVariationDataOffsets.toArray).mapM fun offset =>
    if offset = 0 then pure none else some <$> ItemVariationData.read b offset
  return { regions, data }

/-- The regions of one part, by its number. -/
def regionsOf (v : ItemVariations) (outer : Nat) : Read (Array Nat) := do
  let some (some part) := v.data[outer]? | throw "no such part of an item variation store"
  part.regionIndexes.toArray

/-- The deltas of an item, each with the number of its region. The numbers 0xFFFF and 0xFFFF stand for an item that
does not vary. An item that is not in the store does not vary either: the standard says so where a part is not there,
and nothing where a number is too large. -/
def row (v : ItemVariations) (outer inner : Nat) : Read (Array (Nat × Int)) := do
  let some (some part) := v.data[outer]? | return #[]
  if inner ≥ part.itemCount then return #[]
  return (← part.regionIndexes.toArray).zip (← part.deltaSets.get inner).deltaData

/-- A region of the store. -/
def region (v : ItemVariations) (k : Nat) : Read (Array RegionAxisCoordinates) := do
  (← v.regions.variationRegions.get k).regionAxes.toArray

/-- What an item changes by at an instance: the sum of its deltas, each by the scalar of its region. A row can name a region many
times, so its deltas are added up first, and each region is looked at once. -/
def delta (v : ItemVariations) (outer inner : Nat) (instance_ : Array Int) (mostBits : Nat := mostBits) : Read Rat := do
  let sums ← (← v.row outer inner).foldlM (init := Array.replicate v.regions.regionCount (0 : Int)) fun sums (k, d) =>
    if k < sums.size then .ok (sums.modify k (· + d)) else throw "no such region in an item variation store"
  (List.range sums.size).foldlM (init := 0) fun sum k => do
    if sums[k]! = 0 then return sum
    bounded mostBits (sum + (← readScalar (← v.region k).toList instance_.toList mostBits) * sums[k]!)

/-- What a store adds to a value at the default: nothing, if it can be read. -/
def AddsNothingAtDefault (delta : ItemVariations → Nat → Nat → Array Int → Read Rat) : Prop :=
  ∀ v outer inner instance_, instance_.toList.all (· = 0) = true → ∀ d, delta v outer inner instance_ = .ok d → d = 0

/-- spec 064 FR3: at the default instance no item of a store changes. -/
theorem delta_default (most : Nat) : AddsNothingAtDefault (delta (mostBits := most)) := by
  intro v outer inner instance_ h d hd
  have hd : v.delta outer inner instance_ most = .ok d := hd
  unfold delta at hd
  -- one region more adds nothing
  have step : ∀ (total : Int) (k : Nat) (r : Rat), (do
      if total = 0 then return (0 : Rat)
      bounded most (0 + (← readScalar (← v.region k).toList instance_.toList most) * total) : Read Rat) = .ok r → r = 0 := by
    intro total k r hr
    split at hr
    next => cases hr; rfl
    next =>
      cases hk : v.region k with
      | error e => rw [hk] at hr; cases hr
      | ok region =>
        rw [hk] at hr
        cases hs : readScalar region.toList instance_.toList most with
        | error e =>
          have hr : (do bounded most (0 + (← readScalar region.toList instance_.toList most) * total) : Read Rat) = .ok r := hr
          rw [hs] at hr
          cases hr
        | ok s =>
          have hr : (do bounded most (0 + (← readScalar region.toList instance_.toList most) * total) : Read Rat) = .ok r := hr
          rw [hs, readScalar_default h hs] at hr
          have hr : bounded most (0 + 0 * (total : Rat)) = .ok r := hr
          rw [Rat.zero_mul, Rat.add_zero] at hr
          unfold bounded at hr
          split at hr
          next => cases hr; rfl
          next => cases hr
  have go : ∀ (sums : Array Int) (l : List Nat) (d : Rat), (l.foldlM (init := (0 : Rat)) fun sum k => do
      if sums[k]! = 0 then return sum
      bounded most (sum + (← readScalar (← v.region k).toList instance_.toList most) * sums[k]!) : Read Rat) = .ok d → d = 0 := by
    intro sums l
    induction l with
    | nil => intro d hl; cases hl; rfl
    | cons k l ih =>
      intro d hl
      rw [List.foldlM_cons] at hl
      cases hr : (do
          if sums[k]! = 0 then return (0 : Rat)
          bounded most (0 + (← readScalar (← v.region k).toList instance_.toList most) * sums[k]!) : Read Rat) with
      | error e => rw [hr] at hl; cases hl
      | ok r =>
        rw [hr] at hl
        cases step _ k r hr
        exact ih d hl
  cases hr : v.row outer inner with
  | error e => rw [hr] at hd; cases hd
  | ok row =>
    rw [hr] at hd
    cases hs : (row.foldlM (init := Array.replicate v.regions.regionCount (0 : Int)) fun sums (k, d) =>
        if k < sums.size then .ok (sums.modify k (· + d)) else throw "no such region in an item variation store" : Read (Array Int)) with
    | error e =>
      have hd : (do
        let sums ← (row.foldlM (init := Array.replicate v.regions.regionCount (0 : Int)) fun sums (k, d) =>
          if k < sums.size then .ok (sums.modify k (· + d)) else throw "no such region in an item variation store" : Read (Array Int))
        (List.range sums.size).foldlM (init := (0 : Rat)) fun sum k => do
          if sums[k]! = 0 then return sum
          bounded most (sum + (← readScalar (← v.region k).toList instance_.toList most) * sums[k]!) : Read Rat) = .ok d := hd
      rw [hs] at hd
      cases hd
    | ok sums =>
      have hd : (do
        let sums ← (row.foldlM (init := Array.replicate v.regions.regionCount (0 : Int)) fun sums (k, d) =>
          if k < sums.size then .ok (sums.modify k (· + d)) else throw "no such region in an item variation store" : Read (Array Int))
        (List.range sums.size).foldlM (init := (0 : Rat)) fun sum k => do
          if sums[k]! = 0 then return sum
          bounded most (sum + (← readScalar (← v.region k).toList instance_.toList most) * sums[k]!) : Read Rat) = .ok d := hd
      rw [hs] at hd
      exact go sums _ d hd

end ItemVariations

/-! ## Maps to the rows of a store -/

/-- A map with a number of entries of 16 bits. -/
record DeltaSetIndexMapFormat0 in "otvarcommonformats" "DeltaSetIndexMap format 0" where
  format : uint8
  entryFormat : uint8
  mapCount : uint16
  mapData "mapData[variable]" : uint8[mapCount * (entryFormat / 0x10 % 4 + 1)]

/-- A map with a number of entries of 32 bits. -/
record DeltaSetIndexMapFormat1 in "otvarcommonformats" "DeltaSetIndexMap format 1" where
  format : uint8
  entryFormat : uint8
  mapCount : uint32
  mapData "mapData[variable]" : uint8[mapCount * (entryFormat / 0x10 % 4 + 1)]

/-- Which row of a store each value of a table uses. -/
structure DeltaSetIndexMap where
  entryFormat : Nat
  mapCount : Nat
  mapData : Elems Nat
deriving Inhabited

namespace DeltaSetIndexMap

def read (b : Bytes) (offset : Nat := 0) : Read DeltaSetIndexMap := do
  match ← b.u8 offset with
  | 0 => let m ← DeltaSetIndexMapFormat0.read b offset; return { m with }
  | 1 => let m ← DeltaSetIndexMapFormat1.read b offset; return { m with }
  | _ => throw "an unknown format of a delta-set index map"

/-- The two numbers of the row that a value uses. An index beyond the end uses the last entry. -/
def get (m : DeltaSetIndexMap) (index : Nat) : Read (Nat × Nat) := do
  if m.mapCount = 0 then throw "an empty delta-set index map"
  let index := min index (m.mapCount - 1)
  let size := m.entryFormat / 0x10 % 4 + 1
  let mut entry := 0
  for k in [0:size] do entry := entry * 0x100 + (← m.mapData.get (index * size + k))
  let bits := m.entryFormat % 0x10 + 1
  return (entry / 2 ^ bits, entry % 2 ^ bits)

end DeltaSetIndexMap

end Fonts
