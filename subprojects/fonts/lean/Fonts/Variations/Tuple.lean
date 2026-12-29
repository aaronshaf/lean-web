import Fonts.Table.Head
import Fonts.Variations.Region
import Fonts.Variations.Space

/-!
# Tuple variation stores

Where a font keeps the deltas of all points of a glyph (`gvar`), or of the values that its instructions use (`cvar`): for each region the
numbers of the points that move, and how far each one does (`otvarcommonformats#tuple-variation-store`). -/

namespace Fonts

/-- A place in the variation space. -/
record Tuple (axisCount : Nat) in "otvarcommonformats" "Tuple record" where
  coordinates : F2DOT14[axisCount]

/-- What the deltas of one region begin with. `tupleIndex` says whether the peak is here or among the tuples that the
glyphs share, whether the region has its own start and end, and whether the deltas have their own numbers of points. -/
record TupleVariationHeader (axisCount : Nat) in "otvarcommonformats" "TupleVariationHeader" where
  variationDataSize : uint16
  tupleIndex : uint16
  peakTuple : Tuple(axisCount) if (tupleIndex / 0x8000 = 1)
  intermediateStartTuple : Tuple(axisCount) if (tupleIndex / 0x4000 % 2 = 1)
  intermediateEndTuple : Tuple(axisCount) if (tupleIndex / 0x4000 % 2 = 1)

/-- The deltas of a glyph. -/
record GlyphVariationData (axisCount : Nat) in "otvarcommonformats" "GlyphVariationData header" where
  tupleVariationCount : uint16
  dataOffset : Offset16
  tupleVariationHeaders "tupleVariationHeaders[tupleVariationCount]" :
    each TupleVariationHeader(axisCount)[tupleVariationCount % 0x1000]

/-- The table `cvar`. -/
record Cvar (axisCount : Nat) in "cvar" "'cvar' table header" where
  majorVersion : uint16
  minorVersion : uint16
  tupleVariationCount : uint16
  dataOffset : Offset16
  tupleVariationHeaders "tupleVariationHeaders[tupleVariationCount]" :
    each TupleVariationHeader(axisCount)[tupleVariationCount % 0x1000]

/-! ## Packed numbers -/

/-- Numbers of points: a count, then runs of differences. `none` stands for all points. Gives the offset after them. -/
def readPackedPoints (b : Bytes) (offset : Nat) : Read (Option (Array Nat) × Nat) := do
  let first ← b.u8 offset
  if first = 0 then return (none, offset + 1)
  let (count, offset) ← if first < 0x80 then pure (first, offset + 1)
    else pure ((first - 0x80) * 0x100 + (← b.u8 (offset + 1)), offset + 2)
  let mut points := Array.emptyWithCapacity count
  let mut offset := offset
  let mut last := 0
  for _ in [0:count] do
    if points.size ≥ count then break
    let control ← b.u8 offset
    offset := offset + 1
    let words := control ≥ 0x80
    for _ in [0:min (control % 0x80 + 1) (count - points.size)] do
      last := last + (← if words then b.u16 offset else b.u8 offset)
      offset := offset + if words then 2 else 1
      points := points.push last
  return (some points, offset)

/-- `count` deltas, in runs, and the offset after them. -/
def readPackedDeltas (b : Bytes) (offset count : Nat) : Read (Array Int × Nat) := do
  let mut deltas := Array.emptyWithCapacity count
  let mut offset := offset
  for _ in [0:count] do
    if deltas.size ≥ count then break
    let control ← b.u8 offset
    offset := offset + 1
    let run := min (control % 0x40 + 1) (count - deltas.size)
    if control ≥ 0x80 then
      deltas := deltas ++ Array.replicate run 0
    else
      let words := control ≥ 0x40
      for _ in [0:run] do
        deltas := deltas.push (← if words then b.i16 offset else b.i8 offset)
        offset := offset + if words then 2 else 1
  return (deltas, offset)

/-- spec 064 FR3: the standard's own example of packed deltas. -/
theorem packed_deltas_of_the_standard :
    (readPackedDeltas (.ofFile ⟨#[0x03, 0x0A, 0x97, 0x00, 0xC6, 0x87, 0x41, 0x10, 0x22, 0xFB, 0x34]⟩) 0 14).toOption =
      some (#[10, -105, 0, -58, 0, 0, 0, 0, 0, 0, 0, 0, 4130, -1228], 11) := by
  decide +kernel

/-! ## The store -/

/-- One region with what moves in it. -/
structure TupleVariation where
  /-- Where the region has its peak, and where it starts and ends if the peak alone does not say it. -/
  peak : Tuple
  ends? : Option (Tuple × Tuple) := none
  /-- The bytes of the points and the deltas. -/
  data : Bytes
  /-- The numbers of the points, if they are not in `data`; `none` for all points. -/
  shared : Option (Option (Array Nat))
deriving Inhabited

/-- The region, axis by axis. -/
def TupleVariation.region (v : TupleVariation) : Read (Array RegionAxisCoordinates) := do
  let peak ← v.peak.coordinates.toArray
  match v.ends? with
  | some (start, end_) =>
    let start ← start.coordinates.toArray
    let end_ ← end_.coordinates.toArray
    return (Array.range peak.size).map fun i => ⟨start[i]!, peak[i]!, end_[i]!⟩
  | none => return peak.map .ofPeak

/-- The variations of a store: its headers, and where its serialized data is. The numbers of points that several share
come first in the data, if there are any. -/
def readTupleVariations (b : Bytes) (count dataOffset : Nat) (headers : Array TupleVariationHeader)
    (sharedTuples : Elems Tuple) : Read (Array TupleVariation) := do
  let mut offset := dataOffset
  let mut shared : Option (Array Nat) := none
  if count / 0x8000 = 1 then (shared, offset) ← readPackedPoints b offset
  let mut all := Array.emptyWithCapacity headers.size
  for h in headers do
    all := all.push {
      peak := ← match h.peakTuple with
        | some peak => pure peak
        | none => sharedTuples.get (h.tupleIndex % 0x1000)
      ends? := h.intermediateStartTuple.bind fun start => h.intermediateEndTuple.map (start, ·)
      data := ← b.sub offset h.variationDataSize
      shared := if h.tupleIndex / 0x2000 % 2 = 1 then none else some shared }
    offset := offset + h.variationDataSize
  return all

namespace TupleVariation

/-- The points of a variation, `none` for all of them, and its deltas: `lists` lists, the second one after the first (x and y in `gvar`).
They are one sequence, twice as many numbers as there are points, so a run can go on from one list to the next. -/
def deltas (v : TupleVariation) (pointCount lists : Nat) : Read (Option (Array Nat) × Array (Array Int)) := do
  let (points, offset) ← match v.shared with
    | some points => pure (points, 0)
    | none => readPackedPoints v.data 0
  let count := (points.map (·.size)).getD pointCount
  let (all, _) ← readPackedDeltas v.data offset (lists * count)
  return (points, (Array.range lists).map fun k => all.extract (k * count) ((k + 1) * count))

end TupleVariation

/-! ## The table `gvar` -/

/-- Where the deltas of a glyph are, and how it is stored: half of it, in the short format. -/
structure GlyphVariationOffset where
  offset : Nat
  long : Bool
deriving Inhabited

/-- How such an offset is stored: bit 0 of the flags says that it is long. -/
def GlyphVariationOffset.shape (flags : Nat) : Shape GlyphVariationOffset :=
  if flags % 2 = 1 then Offset32.map (⟨·, true⟩) else Offset16.map (⟨2 * ·, false⟩)

/-- What is stored. -/
def GlyphVariationOffset.tree (o : GlyphVariationOffset) : Tree :=
  if o.long then .number "Offset32" 4 o.offset else .number "Offset16" 2 (o.offset / 2 : Nat)

/-- The table `gvar`. -/
record Gvar in "gvar" "'gvar' header" where
  majorVersion : uint16
  minorVersion : uint16
  axisCount : uint16
  sharedTupleCount : uint16
  sharedTuplesOffset : Offset32
  glyphCount : uint16
  flags : uint16
  glyphVariationDataArrayOffset : Offset32
  glyphVariationDataOffsets : "Offset16 or Offset32" GlyphVariationOffset(flags)[glyphCount + 1]

/-- The tuples that the glyphs share. -/
record SharedTuples (axisCount sharedTupleCount : Nat) in "gvar" "Shared tuples array" where
  sharedTuples : Tuple(axisCount)[sharedTupleCount]

/-- The variations of a font's glyphs. -/
structure GlyphVariations where
  bytes : Bytes
  header : Gvar
  sharedTuples : Elems Tuple
deriving Inhabited

/-- The table `gvar`, if the font has one. -/
def Font.glyphVariations? (f : Font) : Read (Option GlyphVariations) := do
  let some (bytes, axisCount) ← f.variationTable? (.of "gvar") | return none
  let header ← Gvar.read bytes
  if header.majorVersion ≠ 1 then throw "an unknown version of gvar"
  sameAxes axisCount header.axisCount
  -- the number of glyphs is that of the font (`gvar/'gvar' header:2`)
  unless header.glyphCount = (← f.numGlyphs) do throw "gvar has another number of glyphs than maxp"
  let shared ← SharedTuples.read header.axisCount header.sharedTupleCount bytes header.sharedTuplesOffset
  return some { bytes, header, sharedTuples := shared.sharedTuples }

/-- The bytes that a glyph has. -/
def GlyphVariations.data (v : GlyphVariations) (glyph : Nat) : Read Bytes := do
  let first := (← v.header.glyphVariationDataOffsets.get glyph).offset
  let last := (← v.header.glyphVariationDataOffsets.get (glyph + 1)).offset
  if last < first then throw "the offsets of gvar are not in order"
  if last = first then return .empty
  v.bytes.sub (v.header.glyphVariationDataArrayOffset + first) (last - first)

/-- The variations that such bytes describe. A glyph without bytes has none. -/
def GlyphVariations.read (v : GlyphVariations) (b : Bytes) : Read (Array TupleVariation) := do
  if b.size = 0 then return #[]
  let data ← GlyphVariationData.read v.header.axisCount b
  readTupleVariations b data.tupleVariationCount data.dataOffset data.tupleVariationHeaders v.sharedTuples

end Fonts
