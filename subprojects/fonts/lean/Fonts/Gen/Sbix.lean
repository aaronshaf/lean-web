-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# `sbix`: glyphs as images

How the table is stored (the page `sbix` of the OpenType specification).
-/

namespace Fonts.Sbix

/-- The images for one size. `glyphDataOffsets` count from here: an image goes from its offset to the next one, and one of length 0 is none.
-/
record Strike (numGlyphs : Nat) in "sbix" "Strikes" where
  ppem : uint16
  ppi : uint16
  glyphDataOffsets : Offset32[numGlyphs+1]

/-- The start of the table. Bit 1 of `flags` says that the outline is drawn, too. -/
record Header (numGlyphs : Nat) in "sbix" "sbixHeader" where
  version : uint16
  flags : uint16
  numStrikes : uint32
  strikeOffsets : Offset32[numStrikes] → Strike(numGlyphs)

/-- An image, and where its lower left corner is. A `dupe` has the number of a glyph whose image is taken instead. -/
record GlyphData in "sbix" "Glyph data" where
  originOffsetX : int16
  originOffsetY : int16
  graphicType : Tag
  data "data[]" : uint8[..]

end Fonts.Sbix
