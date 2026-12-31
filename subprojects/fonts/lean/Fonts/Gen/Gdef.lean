-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Common
import Fonts.Table.Device
import Fonts.Gen.Store
import Fonts.Gen.Numbers

/-!
# `GDEF`: what kinds of glyphs there are

How the table is stored (the page `gdef` of the OpenType specification). It also has the item variation store for the corrections
of `GDEF`, `GPOS` and `JSTF`.
-/

namespace Fonts.Gdef

/-- The points of a glyph where others can be attached. -/
record AttachPoint in "gdef" "AttachPoint table" where
  pointCount : uint16
  pointIndices : uint16[pointCount]

/-- These points for each glyph, in the order of the coverage table. -/
record AttachList in "gdef" "AttachList table" where
  coverageOffset : Offset16 → Common.Coverage
  glyphCount : uint16
  attachPointOffsets : Offset16[glyphCount] → AttachPoint

/-- A place in design units. -/
record CaretValueFormat1 in "gdef" "CaretValueFormat1 table: Design units only" where
  format : uint16
  coordinate : int16

/-- A point of the outline. -/
record CaretValueFormat2 in "gdef" "CaretValueFormat2 table: Contour point" where
  format : uint16
  caretValuePointIndex : uint16

/-- A place in design units, with corrections for sizes or instances. -/
record CaretValueFormat3 in "gdef" "CaretValueFormat3 table: Design units plus Device or VariationIndex table" where
  format : uint16
  coordinate : int16
  deviceOffset : Offset16 → Common.DeviceTable

/-- Where a caret can stand in a ligature. -/
variants CaretValue by uint16 where
  | 1 => format1 : CaretValueFormat1
  | 2 => format2 : CaretValueFormat2
  | 3 => format3 : CaretValueFormat3

/-- The carets of a ligature, one less than it has parts. -/
record LigGlyph in "gdef" "LigGlyph table" where
  caretCount : uint16
  caretValueOffsets : Offset16[caretCount] → CaretValue

/-- The carets of ligatures, in the order of the coverage table. -/
record LigCaretList in "gdef" "LigCaretList table" where
  coverageOffset : Offset16 → Common.Coverage
  ligGlyphCount : uint16
  ligGlyphOffsets : Offset16[ligGlyphCount] → LigGlyph

/-- Sets of marks for lookups that go over some marks only (`LookupFlag.USE_MARK_FILTERING_SET`). -/
record MarkGlyphSets in "gdef" "MarkGlyphSets table" where
  format : uint16
  markGlyphSetCount : uint16
  coverageOffsets : Offset32[markGlyphSetCount] → Common.Coverage

/-- The start of the table. -/
record Header in "gdef" "GDEF Header, version 1.0" to markAttachClassDefOffset,
    "gdef" "GDEF Header, version 1.2" to markGlyphSetsDefOffset,
    "gdef" "GDEF Header, version 1.3" where
  majorVersion : uint16 known 1
  minorVersion : uint16
  glyphClassDefOffset : Offset16 → Common.ClassDef
  attachListOffset : Offset16 → AttachList
  ligCaretListOffset : Offset16 → LigCaretList
  markAttachClassDefOffset : Offset16 → Common.ClassDef
  markGlyphSetsDefOffset : Offset16 → MarkGlyphSets if (minorVersion ≥ 2)
  itemVarStoreOffset : Offset32 → ItemVariationStore if (minorVersion ≥ 3)

end Fonts.Gdef
