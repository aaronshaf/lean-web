-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Table.Parts
import Fonts.Gen.Numbers

/-!
# `cmap`: from characters to glyphs

How the table is stored, with all its formats (the page `cmap` of the OpenType specification).
-/

namespace Fonts.Cmap

/-- A glyph for each byte. -/
record SubtableFormat0 in "cmap" "'cmap' Subtable Format 0" where
  format : uint16
  length : uint16
  language : uint16
  glyphIdArray : uint8[256]

/-- The second bytes from `firstCode` on that go with some first byte, and where their glyphs are. -/
record SubHeader in "cmap" "SubHeader Record" where
  firstCode : uint16
  entryCount : uint16
  idDelta : int16
  idRangeOffset : uint16

/-- Characters of one or two bytes, as in the older encodings of East Asia. `length` is that of the subtable, so what is behind its other
fields goes up to there. -/
record SubtableFormat2 in "cmap" "'cmap' Subtable Format 2" where
  format : uint16
  length : uint16
  language : uint16
  subHeaderKeys : uint16[256]
  subHeaders "subHeaders[ ]" : SubHeader[subHeaderCount subHeaderKeys]
  glyphIdArray "glyphIdArray[ ]" : uint16[(length - 518 - 8 * subHeaderCount subHeaderKeys) / 2]

/-- Ranges of characters up to U+FFFF, in the order of their ends. The glyphs of a range follow from `idDelta` alone when its
`idRangeOffset` is 0; otherwise they are in `glyphIdArray`, which ends where the subtable does, by its `length`. -/
record SubtableFormat4 in "cmap" "'cmap' Subtable Format 4" where
  format : uint16
  length : uint16
  language : uint16
  segCountX2 : uint16
  searchRange : uint16
  entrySelector : uint16
  rangeShift : uint16
  endCode "endCode[segCount]" : uint16[segCountX2 / 2]
  reservedPad : uint16
  startCode "startCode[segCount]" : uint16[segCountX2 / 2]
  idDelta "idDelta[segCount]" : int16[segCountX2 / 2]
  idRangeOffset "idRangeOffset[segCount]" : uint16[segCountX2 / 2]
  glyphIdArray "glyphIdArray[ ]" : uint16[(length - 16 - 8 * (segCountX2 / 2)) / 2]

/-- A glyph for each character of one range, up to U+FFFF. -/
record SubtableFormat6 in "cmap" "'cmap' Subtable Format 6" where
  format : uint16
  length : uint16
  language : uint16
  firstCode : uint16
  entryCount : uint16
  glyphIdArray : uint16[entryCount]

/-- Characters in a row whose glyphs are in a row, too. -/
record SequentialMapGroup in "cmap" "SequentialMapGroup Record" where
  startCharCode : uint32
  endCharCode : uint32
  startGlyphID : uint32

/-- Characters of 16 and of 32 bits together. A bit of `is32` says of the first 16 bits that others follow. The standard discourages its
use. -/
record SubtableFormat8 in "cmap" "'cmap' Subtable Format 8" where
  format : uint16
  reserved : uint16
  length : uint32
  language : uint32
  is32 : uint8[8192]
  numGroups : uint32
  groups : SequentialMapGroup[numGroups]

/-- A glyph for each character of one range. -/
record SubtableFormat10 in "cmap" "'cmap' Subtable Format 10" where
  format : uint16
  reserved : uint16
  length : uint32
  language : uint32
  startCharCode : uint32
  numChars : uint32
  glyphIdArray "glyphIdArray[]" : uint16[numChars]

/-- Ranges of all characters, in their order. -/
record SubtableFormat12 in "cmap" "'cmap' Subtable Format 12" where
  format : uint16
  reserved : uint16
  length : uint32
  language : uint32
  numGroups : uint32
  groups : SequentialMapGroup[numGroups]

/-- Characters in a row that all have the same glyph. -/
record ConstantMapGroup in "cmap" "ConstantMapGroup Record" where
  startCharCode : uint32
  endCharCode : uint32
  glyphID : uint32

/-- Ranges of characters that share a glyph: a font of last resort. -/
record SubtableFormat13 in "cmap" "'cmap' Subtable Format 13" where
  format : uint16
  reserved : uint16
  length : uint32
  language : uint32
  numGroups : uint32
  groups : ConstantMapGroup[numGroups]

/-- A character, and how many follow it. -/
record UnicodeRange in "cmap" "UnicodeRange Record" where
  startUnicodeValue : uint24
  additionalCount : uint8

/-- Characters that keep their glyph when the variation selector follows them. -/
record DefaultUVS in "cmap" "DefaultUVS Table" where
  numUnicodeValueRanges : uint32
  ranges : UnicodeRange[numUnicodeValueRanges]

/-- A character, and its glyph with the variation selector. -/
record UVSMapping in "cmap" "UVSMapping Record" where
  unicodeValue : uint24
  glyphID : uint16

/-- Characters that have another glyph when the variation selector follows them. -/
record NonDefaultUVS in "cmap" "NonDefaultUVS Table" where
  numUVSMappings : uint32
  uvsMappings : UVSMapping[numUVSMappings]

/-- A variation selector, and the characters that it goes with. -/
record VariationSelector (table : Bytes) in "cmap" "VariationSelector Record" where
  varSelector : uint24
  defaultUVSOffset : Offset32 → DefaultUVS from table
  nonDefaultUVSOffset : Offset32 → NonDefaultUVS from table

/-- What variation selectors do. It is only for platform 0 with encoding 5, beside another subtable. -/
record SubtableFormat14 in "cmap" "'cmap' Subtable Format 14" where
  format : uint16
  length : uint32
  numVarSelectorRecords : uint32
  varSelector : VariationSelector(here)[numVarSelectorRecords]

/-- A mapping from characters to glyphs. -/
variants Subtable by uint16 where
  | 0 => format0 : SubtableFormat0
  | 2 => format2 : SubtableFormat2
  | 4 => format4 : SubtableFormat4
  | 6 => format6 : SubtableFormat6
  | 8 => format8 : SubtableFormat8
  | 10 => format10 : SubtableFormat10
  | 12 => format12 : SubtableFormat12
  | 13 => format13 : SubtableFormat13
  | 14 => format14 : SubtableFormat14

/-- What a mapping is for: a platform, and one of its encodings. -/
record EncodingRecord (table : Bytes) in "cmap" "EncodingRecord" where
  platformID : uint16
  encodingID : uint16
  subtableOffset : Offset32 → Subtable from table

/-- The start of the table. -/
record Header in "cmap" "'cmap' Header" where
  version : uint16
  numTables : uint16
  encodingRecords : EncodingRecord(here)[numTables]

end Fonts.Cmap
