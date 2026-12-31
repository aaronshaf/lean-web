-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# `kern`: kerning

How the table is stored (the page `kern` of the OpenType specification). Apple has other versions and formats of it, which are not
here.
-/

namespace Fonts.Kern

/-- The start of the table. -/
record KernHeader in "kern" "KernHeader" where
  version : uint16
  nTables : uint16

/-- The start of a subtable, and its length with this header. `coverage` has its format in the upper byte. -/
record KernSubtableHeader in "kern" "" where
  version : uint16
  length : uint16
  coverage : uint16

/-- Two glyphs, and by how much they are moved apart. -/
record KernPair in "kern" "KernPair record" where
  left : uint16
  right : uint16
  value : FWORD

/-- Pairs of glyphs, in their order. -/
record KernSubtableFormat0 in "kern" "KernSubtableFormat0" where
  nPairs : uint16
  searchRange : uint16
  entrySelector : uint16
  rangeShift : uint16
  kernPairs : KernPair[nPairs]

/-- The classes of some glyphs with numbers in a row, one `uint16` for each, which follow. They are multiplied already: a class of a glyph
on the left is the offset of its row. -/
record KernClassTable in "kern" "Format 2" where
  firstGlyph : uint16
  nGlyphs : uint16

/-- Pairs of classes. `table` is the subtable with its header, for the offsets count from its start. -/
record KernSubtableFormat2 (table : Bytes) in "kern" "KernSubtableFormat2" where
  rowWidth : uint16
  leftClassOffset : Offset16 → KernClassTable from table
  rightClassOffset : Offset16 → KernClassTable from table
  kerningArrayOffset : Offset16 → "kerning array" from table

end Fonts.Kern
