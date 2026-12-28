import Fonts.Sfnt

/-!
# The headers of a font, and the metrics of its glyphs

`head`, `maxp`, `hhea` with `hmtx`, and `vhea` with `vmtx` and `VORG`.
-/

namespace Fonts

/-- The font header. -/
record Head in "head" "" where
  majorVersion : uint16
  minorVersion : uint16
  fontRevision : Fixed
  checksumAdjustment : uint32
  magicNumber : uint32
  flags : uint16
  /-- The size of the em in font design units, from 16 to 16384. -/
  unitsPerEm : uint16
  created : LONGDATETIME
  modified : LONGDATETIME
  xMin : int16
  yMin : int16
  xMax : int16
  yMax : int16
  macStyle : uint16
  lowestRecPPEM : uint16
  fontDirectionHint : int16
  /-- 0 for short offsets in `loca`, 1 for long ones. -/
  indexToLocFormat : int16
  glyphDataFormat : int16

/-- The maximum profile of a font without TrueType outlines. -/
record Maxp05 in "maxp" "Version 0.5" where
  version : Version16Dot16
  numGlyphs : uint16

/-- The maximum profile of a font with TrueType outlines. -/
record Maxp in "maxp" "Version 1.0" where
  version : Version16Dot16
  numGlyphs : uint16
  maxPoints : uint16
  maxContours : uint16
  maxCompositePoints : uint16
  maxCompositeContours : uint16
  /-- 1 if instructions do not use the twilight zone, 2 if they do. -/
  maxZones : uint16
  maxTwilightPoints : uint16
  maxStorage : uint16
  maxFunctionDefs : uint16
  maxInstructionDefs : uint16
  maxStackElements : uint16
  maxSizeOfInstructions : uint16
  maxComponentElements : uint16
  maxComponentDepth : uint16

/-- The horizontal header. -/
record Hhea in "hhea" "" where
  majorVersion : uint16
  minorVersion : uint16
  ascender : FWORD
  descender : FWORD
  lineGap : FWORD
  advanceWidthMax : UFWORD
  minLeftSideBearing : FWORD
  minRightSideBearing : FWORD
  xMaxExtent : FWORD
  caretSlopeRise : int16
  caretSlopeRun : int16
  caretOffset : int16
  reserved₁ "(reserved)" : int16
  reserved₂ "(reserved)" : int16
  reserved₃ "(reserved)" : int16
  reserved₄ "(reserved)" : int16
  metricDataFormat : int16
  numberOfHMetrics : uint16

/-- The advance width and the left side bearing of a glyph. -/
record LongHorMetric in "hmtx" "LongHorMetric Record" where
  advanceWidth : UFWORD
  lsb : FWORD

/-- The horizontal metrics. The last advance width holds for every glyph after it too. -/
record Hmtx (numGlyphs numberOfHMetrics : Nat) in "hmtx" "Horizontal Metrics Table" where
  hMetrics : LongHorMetric[numberOfHMetrics]
  leftSideBearings : FWORD[numGlyphs - numberOfHMetrics]

/-- The vertical header, version 1.0. -/
record Vhea10 in "vhea" "VheaHeader, version 1.0" where
  version : Version16Dot16
  ascent : FWORD
  descent : FWORD
  lineGap : FWORD
  advanceHeightMax : UFWORD
  minTopSideBearing : FWORD
  minBottomSideBearing : FWORD
  yMaxExtent : FWORD
  caretSlopeRise : int16
  caretSlopeRun : int16
  caretOffset : int16
  reserved₁ "reserved" : int16
  reserved₂ "reserved" : int16
  reserved₃ "reserved" : int16
  reserved₄ "reserved" : int16
  metricDataFormat : int16
  numOfLongVerMetrics : uint16

/-- The vertical header, version 1.1: version 1.0 with other names and meanings for three fields. -/
record Vhea in "vhea" "VheaHeader, version 1.1" where
  version : Version16Dot16
  vertTypoAscender : FWORD
  vertTypoDescender : FWORD
  vertTypoLineGap : FWORD
  advanceHeightMax : UFWORD
  minTopSideBearing : FWORD
  minBottomSideBearing : FWORD
  yMaxExtent : FWORD
  caretSlopeRise : int16
  caretSlopeRun : int16
  caretOffset : int16
  reserved₁ "reserved" : int16
  reserved₂ "reserved" : int16
  reserved₃ "reserved" : int16
  reserved₄ "reserved" : int16
  metricDataFormat : int16
  numOfLongVerMetrics : uint16

/-- The advance height and the top side bearing of a glyph. -/
record LongVerMetric in "vmtx" "Table formats" where
  advanceHeight : UFWORD
  topSideBearing : FWORD

/-- What follows the entries of `vmtx`: a bearing for each glyph without an advance of its own. -/
record TopSideBearings (count : Nat) in "vmtx" "Table formats (2)" where
  topSideBearing "topSideBearing[]" : FWORD[count]

/-- The y coordinate of a glyph's vertical origin. -/
record VertOriginYMetrics in "vorg" "VertOriginYMetrics record" where
  glyphIndex : uint16
  vertOriginY : int16

/-- The vertical origins of a font with CFF outlines. -/
record Vorg in "vorg" "VerticalOrigin table" where
  majorVersion : uint16
  minorVersion : uint16
  defaultVertOriginY : int16
  numVertOriginYMetrics : uint16
  vertOriginYMetrics : VertOriginYMetrics[numVertOriginYMetrics]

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

"Implementations reading tables must include code to check version numbers": a table with a major version that is known is read,
whatever its minor version is, and one with another is a fault ("Table Version Numbers"). -/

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
