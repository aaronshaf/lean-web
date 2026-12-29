import Fonts.Gen.Head
import Fonts.Sfnt

/-!
# The headers of a font, and the metrics of its glyphs

`head`, `maxp`, `hhea` with `hmtx`, and `vhea` with `vmtx` and `VORG`.
-/

namespace Fonts

/-- The advance of a glyph and its bearing on the side where it starts, in font design units. -/
structure Metric where
  advance : Nat
  bearing : Int
deriving Repr, DecidableEq, Inhabited

/-- `hmtx` and `vmtx`: advances with bearings for the first glyphs, and bearings alone for the rest, whose advance is
the last one. -/
structure Metrics where
  long : Elems Metric
  bearings : Elems Int
deriving Inhabited

namespace Metrics

/-- `hmtx`, in a font whose first `numberOfHMetrics` glyphs have an advance of their own. -/
def ofHmtx (b : Bytes) (numGlyphs numberOfHMetrics : Nat) : Read Metrics := do
  let t ← Hmtx.read numGlyphs numberOfHMetrics b
  return ⟨t.hMetrics.map fun r => ⟨r.advanceWidth, r.lsb⟩, t.leftSideBearings⟩

/-- `vmtx`, the same for heights. -/
def ofVmtx (b : Bytes) (numGlyphs numOfLongVerMetrics : Nat) : Read Metrics := do
  let long ← Elems.of LongVerMetric.shape b 0 numOfLongVerMetrics
  let rest ← TopSideBearings.read (numGlyphs - numOfLongVerMetrics) b (numOfLongVerMetrics * LongVerMetric.shape.size)
  return ⟨long.map fun r => ⟨r.advanceHeight, r.topSideBearing⟩, rest.topSideBearing⟩

/-- The metrics of a glyph. -/
def get (m : Metrics) (glyph : Nat) : Read Metric := do
  if glyph < m.long.count then m.long.get glyph
  else if m.long.count = 0 then throw "metrics without an advance"
  else
    let last ← m.long.get (m.long.count - 1)
    return ⟨last.advance, ← m.bearings.get (glyph - m.long.count)⟩

end Metrics

/-! ## The tables of a font

The version of a table is looked at before the table is read (`otff#table-version-numbers:1`). One with a major version that is known is
read, whatever its minor version is. One with another major version is not read, and counts as missing (`otff#table-version-numbers:5,6`):
here that is a fault with a name, so that nobody takes such a font for one without the table, and who wants to go on can
(`docs/open-points.md`).

Numbers and bits that are reserved are read, and nothing asks for them (`otff#table-version-numbers:2`). Who writes a font has 0 there,
and who checks one says so (`otff#table-version-numbers:3,4`). -/

namespace Font

/-- The font header. The numbers of units for an em that the standard allows are from 16 on. Another one has a meaning, but 0 has
none. -/
def head (f : Font) : Read Head := do
  let t ← Head.read (← f.table (.of "head"))
  if t.majorVersion ≠ 1 then throw "an unknown version of head"
  if t.unitsPerEm = 0 then throw "a font without units for its em"
  return t

/-- The table `maxp` and its major version: 0 for version 0.5, and 1. -/
def maxpBytes (f : Font) : Read (Bytes × Nat) := do
  let b ← f.table (.of "maxp")
  let version := (← b.u32 0) / 0x10000
  if version > 1 then throw "an unknown version of maxp"
  return (b, version)

/-- How many glyphs the font has. -/
def numGlyphs (f : Font) : Read Nat := do return (← Maxp05.read (← f.maxpBytes).1).numGlyphs

/-- The maximum profile, if the table has one: version 1.0. -/
def maxp? (f : Font) : Read (Option Maxp) := do
  let (b, version) ← f.maxpBytes
  if version = 1 then some <$> Maxp.read b else return none

def hhea (f : Font) : Read Hhea := do
  let t ← Hhea.read (← f.table (.of "hhea"))
  if t.majorVersion ≠ 1 then throw "an unknown version of hhea"
  return t

def horizontalMetrics (f : Font) : Read Metrics := do
  Metrics.ofHmtx (← f.table (.of "hmtx")) (← f.numGlyphs) (← f.hhea).numberOfHMetrics

def vhea? (f : Font) : Read (Option Vhea) := do
  let some b ← f.table? (.of "vhea") | return none
  let t ← Vhea.read b
  if t.version / 0x10000 ≠ 1 then throw "an unknown version of vhea"
  return some t

/-- The vertical metrics, if the font has `vhea` and `vmtx`. -/
def verticalMetrics? (f : Font) : Read (Option Metrics) := do
  let some header ← f.vhea? | return none
  let some b ← f.table? (.of "vmtx") | return none
  return some (← Metrics.ofVmtx b (← f.numGlyphs) header.numOfLongVerMetrics)

end Font

end Fonts
