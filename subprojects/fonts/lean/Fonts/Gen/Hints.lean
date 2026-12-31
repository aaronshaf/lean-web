-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# Tables for hinting: `cvt `, `fpgm`, `prep`, `gasp`, `hdmx`, `LTSH` and `VDMX`

How the tables are stored (OpenType, the chapters of these names). What instructions do is in `Fonts.TrueType.Interpreter`.
-/

namespace Fonts.Hints

/-- The table `cvt `: values that instructions use. -/
record ControlValues in "cvt" "" where
  controlValues "" : "FWORD[ n ]" FWORD[..]

/-- The table `fpgm`: instructions that are run once for a font. -/
record FontProgram in "fpgm" "" where
  instructions "" : "uint8[ n ]" uint8[..]

/-- What is done at sizes up to `rangeMaxPPEM` that no record before is for. -/
record GaspRange in "gasp" "GaspRange Record" where
  rangeMaxPPEM : uint16
  rangeGaspBehavior : uint16

/-- The table `gasp`, in the order of the sizes. -/
record GaspHeader in "gasp" "'gasp' Header" where
  version : uint16
  numRanges : uint16
  gaspRanges : GaspRange[numRanges]

/-- The advances of all glyphs at one size, in pixels. -/
record DeviceRecord (numGlyphs : Nat) in "hdmx" "DeviceRecord" where
  pixelSize : uint8
  maxWidth : uint8
  widths : uint8[numGlyphs]

/-- The table `hdmx`, in the order of the sizes. -/
record HdmxHeader (numGlyphs : Nat) in "hdmx" "HdmxHeader" where
  version : uint16
  numRecords : uint16
  sizeDeviceRecord : uint32
  records "records[numRecords]" : DeviceRecord(numGlyphs)[numRecords; sizeDeviceRecord]

/-- The table `LTSH`: the size from which on the advance of each glyph scales as it does without instructions. -/
record Ltsh in "ltsh" "" where
  version : uint16
  numGlyphs : uint16
  yPixels : uint8[numGlyphs]

/-- The table `prep`: instructions that are run when the size changes. -/
record ControlValueProgram in "prep" "" where
  instructions "" : "uint8[ n ]" uint8[..]

/-- A range of ratios of the horizontal and the vertical resolution. -/
record RatioRange in "vdmx" "RatioRange record" where
  bCharSet : uint8
  xRatio : uint8
  yStartRatio : uint8
  yEndRatio : uint8

/-- How far all glyphs reach up and down at one size. -/
record VTable in "vdmx" "vTable record" where
  yPelHeight : uint16
  yMax : int16
  yMin : int16

/-- The same for each size, in their order. -/
record VDMXGroup in "vdmx" "VDMXGroup table" where
  recs : uint16
  startsz : uint8
  endsz : uint8
  entry : "vTable" VTable[recs]

/-- The table `VDMX`. -/
record VdmxHeader in "vdmx" "VdmxHeader" where
  version : uint16
  numRecs : uint16
  numRatios : uint16
  ratRange : RatioRange[numRatios]
  vdmxGroupOffsets : Offset16[numRatios] → VDMXGroup

end Fonts.Hints
