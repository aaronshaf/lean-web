-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# Glyphs as bitmaps: `EBDT`, `EBLC` and `EBSC`, and `CBDT` with `CBLC`

How the tables are stored (the pages of these names in the OpenType specification). `CBLC` is `EBLC` with another version and one
more bit depth, and `CBDT` is `EBDT` with three more formats. What `EBLC` calls an offset of image data counts from the start of
`EBDT`, another table, so these are plain numbers here.
-/

namespace Fonts.Bitmap

/-- The size of a bitmap and where it is, for text in one direction. -/
record SmallGlyphMetrics in "ebdt" "SmallGlyphMetrics record",
    "cbdt" "SmallGlyphMetrics record",
    "eblc" "SmallGlyphMetrics record" where
  height : uint8
  width : uint8
  bearingX : int8
  bearingY : int8
  advance : uint8

/-- A PNG image with small metrics. -/
record GlyphBitmapFormat17 in "cbdt" "GlyphBitmapFormat17 table" where
  glyphMetrics : "smallGlyphMetrics" SmallGlyphMetrics
  dataLen : uint32
  data : uint8[dataLen]

/-- The size of a bitmap and where it is, for text in both directions. -/
record BigGlyphMetrics in "ebdt" "BigGlyphMetrics record",
    "cbdt" "BigGlyphMetrics record",
    "eblc" "BigGlyphMetrics record" where
  height : uint8
  width : uint8
  horiBearingX : int8
  horiBearingY : int8
  horiAdvance : uint8
  vertBearingX : int8
  vertBearingY : int8
  vertAdvance : uint8

/-- A PNG image with big metrics. -/
record GlyphBitmapFormat18 in "cbdt" "GlyphBitmapFormat18 table" where
  glyphMetrics : "bigGlyphMetrics" BigGlyphMetrics
  dataLen : uint32
  data : uint8[dataLen]

/-- A PNG image whose metrics are in `CBLC`. -/
record GlyphBitmapFormat19 in "cbdt" "GlyphBitmapFormat19 table" where
  dataLen : uint32
  data : uint8[dataLen]

/-- The start of `EBDT`. -/
record EbdtHeader in "ebdt" "EBDT Header" where
  majorVersion : uint16 known 2
  minorVersion : uint16

/-- The start of `CBDT`. -/
record CbdtHeader in "cbdt" "CbdtHeader" where
  majorVersion : uint16 known 3
  minorVersion : uint16

/-- A bitmap that is a part of another one, and where it is put. -/
record EbdtComponent in "ebdt" "EbdtComponent record" where
  glyphID : uint16
  xOffset : int8
  yOffset : int8

/-- Small metrics, and rows that each begin with a new byte. -/
record GlyphBitmapFormat1 in "ebdt" "GlyphBitmapFormat1 table" where
  smallMetrics : SmallGlyphMetrics
  imageData "imageData[variable]" : uint8[..]

/-- Small metrics, and rows without anything between them. -/
record GlyphBitmapFormat2 in "ebdt" "GlyphBitmapFormat2 table" where
  smallMetrics : SmallGlyphMetrics
  imageData "imageData[variable]" : uint8[..]

/-- Rows without anything between them. The metrics are in `EBLC`. -/
record GlyphBitmapFormat5 in "ebdt" "GlyphBitmapFormat5 table" where
  imageData "imageData[variable]" : uint8[..]

/-- Big metrics, and rows that each begin with a new byte. -/
record GlyphBitmapFormat6 in "ebdt" "GlyphBitmapFormat6 table" where
  bigMetrics : BigGlyphMetrics
  imageData "imageData[variable]" : uint8[..]

/-- Big metrics, and rows without anything between them. -/
record GlyphBitmapFormat7 in "ebdt" "GlyphBitmapFormat7 table" where
  bigMetrics : BigGlyphMetrics
  imageData "imageData[variable]" : uint8[..]

/-- A bitmap that is put together from others, with small metrics. -/
record GlyphBitmapFormat8 in "ebdt" "GlyphBitmapFormat8 table" where
  smallMetrics : SmallGlyphMetrics
  pad : uint8
  numComponents : uint16
  components : EbdtComponent[numComponents]

/-- A bitmap that is put together from others, with big metrics. -/
record GlyphBitmapFormat9 in "ebdt" "GlyphBitmapFormat9 table" where
  bigMetrics : BigGlyphMetrics
  numComponents : uint16
  components : EbdtComponent[numComponents]

/-- How a range of glyphs is stored: the format of the subtable, the format of the bitmaps, and where they begin. -/
record IndexSubHeader in "eblc" "IndexSubHeader record" where
  indexFormat : uint16
  imageFormat : uint16
  imageDataOffset : Offset32

/-- Glyphs of different sizes, with 32-bit offsets. The last one is where the last bitmap ends. -/
record IndexSubtableFormat1 (numOffsets : Nat) in "eblc" "IndexSubtableFormat1 table" where
  header : IndexSubHeader
  sbitOffsets : Offset32[numOffsets]

/-- Glyphs that all have the same size and metrics. -/
record IndexSubtableFormat2 in "eblc" "IndexSubtableFormat2 table" where
  header : IndexSubHeader
  imageSize : uint32
  bigMetrics : BigGlyphMetrics

/-- Glyphs of different sizes, with 16-bit offsets. -/
record IndexSubtableFormat3 (numOffsets : Nat) in "eblc" "IndexSubtableFormat3 table" where
  header : IndexSubHeader
  sbitOffsets : Offset16[numOffsets]

/-- A glyph, and where its bitmap is. -/
record GlyphIdOffsetPair in "eblc" "GlyphIdOffsetPair record" where
  glyphID : uint16
  sbitOffset : Offset16

/-- Glyphs of different sizes that are not in a row. The last pair is where the last bitmap ends. -/
record IndexSubtableFormat4 in "eblc" "IndexSubtableFormat4 table" where
  header : IndexSubHeader
  numGlyphs : uint32
  glyphArray : GlyphIdOffsetPair[numGlyphs + 1]

/-- Glyphs that all have the same size and metrics, and are not in a row. -/
record IndexSubtableFormat5 in "eblc" "IndexSubtableFormat5 table" where
  header : IndexSubHeader
  imageSize : uint32
  bigMetrics : BigGlyphMetrics
  numGlyphs : uint32
  glyphIdArray : uint16[numGlyphs]

/-- Where the bitmaps of a range of glyphs are. `numOffsets` is one more than the range has glyphs: the last offset is the end. -/
variants IndexSubtable (numOffsets : Nat) by uint16 where
  | 1 => format1 : IndexSubtableFormat1(numOffsets)
  | 2 => format2 : IndexSubtableFormat2
  | 3 => format3 : IndexSubtableFormat3(numOffsets)
  | 4 => format4 : IndexSubtableFormat4
  | 5 => format5 : IndexSubtableFormat5

/-- A range of glyphs, the last one included, and where its subtable is. -/
record IndexSubtableRecord (table : Bytes) in "eblc" "IndexSubtableRecord" where
  firstGlyphIndex : uint16
  lastGlyphIndex : uint16
  indexSubtableOffset : Offset32 → IndexSubtable(lastGlyphIndex + 2 - firstGlyphIndex) from table

/-- The ranges of a strike, in the order of their first glyph. -/
record IndexSubtableList (numberOfIndexSubtables : Nat) in "eblc" "IndexSubtableList table" where
  indexSubtableRecords "indexSubtableRecords[numberOfIndexSubtables ]" : IndexSubtableRecord(here)[numberOfIndexSubtables]

/-- The metrics of a line at one size. -/
record SbitLineMetrics in "eblc" "SbitLineMetrics record" where
  ascender : int8
  descender : int8
  widthMax : uint8
  caretSlopeNumerator : int8
  caretSlopeDenominator : int8
  caretOffset : int8
  minOriginSB : int8
  minAdvanceSB : int8
  maxBeforeBL : int8
  minAfterBL : int8
  pad1 : int8
  pad2 : int8

/-- A strike: the bitmaps for one size. -/
record BitmapSize (table : Bytes) in "eblc" "BitmapSize record",
    "cblc" "BitmapSize record" where
  indexSubtableListOffset : Offset32 → IndexSubtableList(numberOfIndexSubtables) from table
  indexSubtableListSize : uint32
  numberOfIndexSubtables : uint32
  colorRef : uint32
  hori : SbitLineMetrics
  vert : SbitLineMetrics
  startGlyphIndex : uint16
  endGlyphIndex : uint16
  ppemX : uint8
  ppemY : uint8
  bitDepth : uint8
  flags : int8

/-- The start of `EBLC`. -/
record EblcHeader in "eblc" "EBLC Header" where
  majorVersion : uint16 known 2
  minorVersion : uint16
  numSizes : uint32
  bitmapSizes : BitmapSize(here)[numSizes]

/-- The start of `CBLC`. -/
record CblcHeader in "cblc" "CblcHeader" where
  majorVersion : uint16 known 3
  minorVersion : uint16
  numSizes : uint32
  bitmapSizes : BitmapSize(here)[numSizes]

/-- A size whose bitmaps are made from those of another size. -/
record BitmapScale in "ebsc" "BitmapScale record" where
  hori : SbitLineMetrics
  vert : SbitLineMetrics
  ppemX : uint8
  ppemY : uint8
  substitutePpemX : uint8
  substitutePpemY : uint8

/-- The table `EBSC`: sizes that are made by scaling. -/
record ScalingTable in "ebsc" "EBSC table" where
  majorVersion : uint16 known 2
  minorVersion : uint16
  numSizes : uint32
  strikes : BitmapScale[numSizes]

end Fonts.Bitmap
