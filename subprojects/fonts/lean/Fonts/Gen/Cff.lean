-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# The structures of `CFF2`

What is done with them is in `Fonts.Cff.Table`.
-/

namespace Fonts

/-- The start of the `CFF2` table. -/
record Cff2Header in "cff2" "CFF2 Header" where
  majorVersion : uint8 known 2
  minorVersion : uint8
  headerSize : uint8
  topDICTSize : uint16

/-- The Font DICT of each glyph. -/
record FontDICTSelectFormat0 (numGlyphs : Nat) in "cff2" "FontDICTSelectFormat0 table" where
  format : uint8
  fontDICTIDs : uint8[numGlyphs]

/-- Glyphs from `first` to the next range's have one Font DICT. -/
record Range3 in "cff2" "Range3 record" where
  first : uint16
  fontDICTID : uint8

/-- Ranges of glyphs. -/
record FontDICTSelectFormat3 in "cff2" "FontDICTSelectFormat3 table" where
  format : uint8
  numRanges : uint16
  ranges : Range3[numRanges]
  sentinel : uint16

/-- Glyphs from `first` to the next range's have one Font DICT. -/
record Range4 in "cff2" "Range4 record" where
  first : uint32
  fontDICTID : uint16

/-- Ranges of glyphs, in wider numbers. -/
record FontDICTSelectFormat4 in "cff2" "FontDICTSelectFormat4 table" where
  format : uint8
  numRanges : uint32
  ranges : Range4[numRanges]
  sentinel : uint32

/-- The regions that charstrings blend by: an item variation store after its length. -/
record Cff2VariationStore in "cff2" "VariationStore table" where
  length : uint16
  data : uint8[length]

end Fonts
