-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Store
import Fonts.Gen.Numbers

/-!
# `COLR`: glyphs in color

How the table is stored (the page `colr` of the OpenType specification), in both versions. A `varIndexBase` names the rows of the
item variation store by which the fields of a variable table change, the first of them for the first field that can (0xFFFFFFFF is
none).
-/

namespace Fonts.Colr

/-- A color glyph of version 0: some layers in a row. -/
record BaseGlyph in "colr" "BaseGlyph record" where
  glyphID : uint16
  firstLayerIndex : uint16
  numLayers : uint16

/-- A glyph that is filled with one color of the palette. 0xFFFF is the color of the text. -/
record Layer in "colr" "Layer record" where
  glyphID : uint16
  paletteIndex : uint16

/-- A color glyph, and its paint. -/
record BaseGlyphPaintRecord (table : Bytes) in "colr" "BaseGlyphPaintRecord" where
  glyphID : uint16
  paintOffset : Offset32 → "Paint table" from table

/-- The color glyphs of version 1, in the order of their numbers. -/
record BaseGlyphList in "colr" "BaseGlyphList table" where
  numBaseGlyphPaintRecords : uint32
  baseGlyphPaintRecords : BaseGlyphPaintRecord(here)[numBaseGlyphPaintRecords]

/-- Paints that `PaintColrLayers` puts on top of each other. -/
record LayerList in "colr" "LayerList table" where
  numLayers : uint32
  paintOffsets : Offset32[numLayers] → "Paint table"

/-- The box outside of which nothing of a glyph is drawn. -/
record ClipBoxFormat1 in "colr" "ClipBoxFormat1 table, static clip box" where
  format : uint8
  xMin : FWORD
  yMin : FWORD
  xMax : FWORD
  yMax : FWORD

/-- The same box, when it changes with the instance. -/
record ClipBoxFormat2 in "colr" "ClipBoxFormat2 table, variable clip box" where
  format : uint8
  xMin : FWORD
  yMin : FWORD
  xMax : FWORD
  yMax : FWORD
  varIndexBase : uint32

/-- The box outside of which nothing of a glyph is drawn. -/
variants ClipBox by uint8 where
  | 1 => format1 : ClipBoxFormat1
  | 2 => format2 : ClipBoxFormat2

/-- A range of glyphs with one box. -/
record Clip (table : Bytes) in "colr" "Clip record" where
  startGlyphID : uint16
  endGlyphID : uint16
  clipBoxOffset : Offset24 → ClipBox from table

/-- The boxes, in the order of their glyphs. -/
record ClipList in "colr" "ClipList table" where
  format : uint8
  numClips : uint32
  clips : Clip(here)[numClips]

/-- The start of the table. Version 0 has layers of one color each; version 1 can have them too, and has paints beside them. -/
record Header in "colr" "COLR version 0" to numLayerRecords,
    "colr" "COLR version 1" where
  version : uint16
  numBaseGlyphRecords : uint16
  baseGlyphRecordsOffset : Offset32 → BaseGlyph[numBaseGlyphRecords]
  layerRecordsOffset : Offset32 → Layer[numLayerRecords]
  numLayerRecords : uint16
  baseGlyphListOffset : Offset32 → BaseGlyphList if (version ≥ 1)
  layerListOffset : Offset32 → LayerList if (version ≥ 1)
  clipListOffset : Offset32 → ClipList if (version ≥ 1)
  varIndexMapOffset : Offset32 → DeltaSetIndexMap if (version ≥ 1)
  itemVariationStoreOffset : Offset32 → ItemVariationStore if (version ≥ 1)

/-- A color at a place of a color line. -/
record ColorStop in "colr" "ColorStop record" where
  stopOffset : F2DOT14
  paletteIndex : uint16
  alpha : F2DOT14

/-- A color at a place of a color line. Both change with the instance. -/
record VarColorStop in "colr" "VarColorStop record" where
  stopOffset : F2DOT14
  paletteIndex : uint16
  alpha : F2DOT14
  varIndexBase : uint32

/-- The colors of a gradient. -/
record ColorLine in "colr" "ColorLine table" where
  extend_ "extend" : uint8
  numStops : uint16
  colorStops : ColorStop[numStops]

/-- The colors of a gradient that changes with the instance. -/
record VarColorLine in "colr" "VarColorLine table" where
  extend_ "extend" : uint8
  numStops : uint16
  colorStops : VarColorStop[numStops]

/-- Some paints of the layer list on top of each other, the first one at the bottom. -/
record PaintColrLayers in "colr" "PaintColrLayers table (format 1)" where
  format : uint8
  numLayers : uint8
  firstLayerIndex : uint32

/-- One color. -/
record PaintSolid in "colr" "PaintSolid table (format 2)" where
  format : uint8
  paletteIndex : uint16
  alpha : F2DOT14

/-- One color whose alpha changes with the instance. -/
record PaintVarSolid in "colr" "PaintVarSolid table (format 3)" where
  format : uint8
  paletteIndex : uint16
  alpha : F2DOT14
  varIndexBase : uint32

/-- Colors along the line from p₀ to p₁, the same in the direction from p₀ to p₂. -/
record PaintLinearGradient in "colr" "PaintLinearGradient table (format 4)" where
  format : uint8
  colorLineOffset : Offset24 → ColorLine
  x0 : FWORD
  y0 : FWORD
  x1 : FWORD
  y1 : FWORD
  x2 : FWORD
  y2 : FWORD

/-- The same, when it changes with the instance. -/
record PaintVarLinearGradient in "colr" "PaintVarLinearGradient table (format 5)" where
  format : uint8
  colorLineOffset : Offset24 → VarColorLine
  x0 : FWORD
  y0 : FWORD
  x1 : FWORD
  y1 : FWORD
  x2 : FWORD
  y2 : FWORD
  varIndexBase : uint32

/-- Colors from one circle to another one. -/
record PaintRadialGradient in "colr" "PaintRadialGradient table (format 6)" where
  format : uint8
  colorLineOffset : Offset24 → ColorLine
  x0 : FWORD
  y0 : FWORD
  radius0 : UFWORD
  x1 : FWORD
  y1 : FWORD
  radius1 : UFWORD

/-- The same, when it changes with the instance. -/
record PaintVarRadialGradient in "colr" "PaintVarRadialGradient table (format 7)" where
  format : uint8
  colorLineOffset : Offset24 → VarColorLine
  x0 : FWORD
  y0 : FWORD
  radius0 : UFWORD
  x1 : FWORD
  y1 : FWORD
  radius1 : UFWORD
  varIndexBase : uint32

/-- Colors around a point. -/
record PaintSweepGradient in "colr" "PaintSweepGradient table (format 8)" where
  format : uint8
  colorLineOffset : Offset24 → ColorLine
  centerX : FWORD
  centerY : FWORD
  startAngle : F2DOT14
  endAngle : F2DOT14

/-- The same, when it changes with the instance. -/
record PaintVarSweepGradient in "colr" "PaintVarSweepGradient table (format 9)" where
  format : uint8
  colorLineOffset : Offset24 → VarColorLine
  centerX : FWORD
  centerY : FWORD
  startAngle : F2DOT14
  endAngle : F2DOT14
  varIndexBase : uint32

/-- A paint inside of the outline of a glyph. -/
record PaintGlyph in "colr" "PaintGlyph table (format 10)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  glyphID : uint16

/-- Another color glyph. -/
record PaintColrGlyph in "colr" "PaintColrGlyph table (format 11)" where
  format : uint8
  glyphID : uint16

/-- An affine transformation: x becomes `xx`·x + `xy`·y + `dx`, and y becomes `yx`·x + `yy`·y + `dy`. -/
record Affine2x3 in "colr" "Affine2x3 table" where
  xx : Fixed
  yx : Fixed
  xy : Fixed
  yy : Fixed
  dx : Fixed
  dy : Fixed

/-- A paint after a transformation. -/
record PaintTransform in "colr" "PaintTransform table (format 12)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  transformOffset : Offset24 → Affine2x3

/-- A transformation that changes with the instance. -/
record VarAffine2x3 in "colr" "VarAffine2x3 table" where
  xx : Fixed
  yx : Fixed
  xy : Fixed
  yy : Fixed
  dx : Fixed
  dy : Fixed
  varIndexBase : uint32

/-- A paint after a transformation that changes with the instance. -/
record PaintVarTransform in "colr" "PaintVarTransform table (format 13)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  transformOffset : Offset24 → VarAffine2x3

/-- A paint that is moved. -/
record PaintTranslate in "colr" "PaintTranslate table (format 14)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  dx : FWORD
  dy : FWORD

/-- A paint that is moved, by what the instance says. -/
record PaintVarTranslate in "colr" "PaintVarTranslate table (format 15)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  dx : FWORD
  dy : FWORD
  varIndexBase : uint32

/-- A paint that is scaled from the origin. -/
record PaintScale in "colr" "PaintScale table (format 16)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  scaleX : F2DOT14
  scaleY : F2DOT14

/-- The same, by what the instance says. -/
record PaintVarScale in "colr" "PaintVarScale table (format 17)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  scaleX : F2DOT14
  scaleY : F2DOT14
  varIndexBase : uint32

/-- A paint that is scaled from a point. -/
record PaintScaleAroundCenter in "colr" "PaintScaleAroundCenter table (format 18)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  scaleX : F2DOT14
  scaleY : F2DOT14
  centerX : FWORD
  centerY : FWORD

/-- The same, by what the instance says. -/
record PaintVarScaleAroundCenter in "colr" "PaintVarScaleAroundCenter table (format 19)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  scaleX : F2DOT14
  scaleY : F2DOT14
  centerX : FWORD
  centerY : FWORD
  varIndexBase : uint32

/-- A paint that is scaled from the origin, in both directions alike. -/
record PaintScaleUniform in "colr" "PaintScaleUniform table (format 20)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  scale : F2DOT14

/-- The same, by what the instance says. -/
record PaintVarScaleUniform in "colr" "PaintVarScaleUniform table (format 21)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  scale : F2DOT14
  varIndexBase : uint32

/-- A paint that is scaled from a point, in both directions alike. -/
record PaintScaleUniformAroundCenter in "colr" "PaintScaleUniformAroundCenter table (format 22)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  scale : F2DOT14
  centerX : FWORD
  centerY : FWORD

/-- The same, by what the instance says. -/
record PaintVarScaleUniformAroundCenter in "colr" "PaintVarScaleUniformAroundCenter table (format 23)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  scale : F2DOT14
  centerX : FWORD
  centerY : FWORD
  varIndexBase : uint32

/-- A paint that is turned about the origin, counter-clockwise. -/
record PaintRotate in "colr" "PaintRotate table (format 24)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  angle : F2DOT14

/-- The same, by what the instance says. -/
record PaintVarRotate in "colr" "PaintVarRotate table (format 25)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  angle : F2DOT14
  varIndexBase : uint32

/-- A paint that is turned about a point. -/
record PaintRotateAroundCenter in "colr" "PaintRotateAroundCenter table (format 26)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  angle : F2DOT14
  centerX : FWORD
  centerY : FWORD

/-- The same, by what the instance says. -/
record PaintVarRotateAroundCenter in "colr" "PaintVarRotateAroundCenter table (format 27)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  angle : F2DOT14
  centerX : FWORD
  centerY : FWORD
  varIndexBase : uint32

/-- A paint that is slanted from the origin. -/
record PaintSkew in "colr" "PaintSkew table (format 28)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  xSkewAngle : F2DOT14
  ySkewAngle : F2DOT14

/-- The same, by what the instance says. -/
record PaintVarSkew in "colr" "PaintVarSkew table (format 29)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  xSkewAngle : F2DOT14
  ySkewAngle : F2DOT14
  varIndexBase : uint32

/-- A paint that is slanted from a point. -/
record PaintSkewAroundCenter in "colr" "PaintSkewAroundCenter table (format 30)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  xSkewAngle : F2DOT14
  ySkewAngle : F2DOT14
  centerX : FWORD
  centerY : FWORD

/-- The same, by what the instance says. -/
record PaintVarSkewAroundCenter in "colr" "PaintVarSkewAroundCenter table (format 31)" where
  format : uint8
  paintOffset : Offset24 → "Paint table"
  xSkewAngle : F2DOT14
  ySkewAngle : F2DOT14
  centerX : FWORD
  centerY : FWORD
  varIndexBase : uint32

/-- Two paints that are put together by a mode. -/
record PaintComposite in "colr" "PaintComposite table (format 32)" where
  format : uint8
  sourcePaintOffset : Offset24 → "Paint table"
  compositeMode : uint8
  backdropPaintOffset : Offset24 → "Paint table"

/-- A step of how a color glyph is drawn. The steps make a graph, which is walked over with a limit: a font can have a cycle in it. -/
variants Paint by uint8 where
  | 1 => paintColrLayers : PaintColrLayers
  | 2 => paintSolid : PaintSolid
  | 3 => paintVarSolid : PaintVarSolid
  | 4 => paintLinearGradient : PaintLinearGradient
  | 5 => paintVarLinearGradient : PaintVarLinearGradient
  | 6 => paintRadialGradient : PaintRadialGradient
  | 7 => paintVarRadialGradient : PaintVarRadialGradient
  | 8 => paintSweepGradient : PaintSweepGradient
  | 9 => paintVarSweepGradient : PaintVarSweepGradient
  | 10 => paintGlyph : PaintGlyph
  | 11 => paintColrGlyph : PaintColrGlyph
  | 12 => paintTransform : PaintTransform
  | 13 => paintVarTransform : PaintVarTransform
  | 14 => paintTranslate : PaintTranslate
  | 15 => paintVarTranslate : PaintVarTranslate
  | 16 => paintScale : PaintScale
  | 17 => paintVarScale : PaintVarScale
  | 18 => paintScaleAroundCenter : PaintScaleAroundCenter
  | 19 => paintVarScaleAroundCenter : PaintVarScaleAroundCenter
  | 20 => paintScaleUniform : PaintScaleUniform
  | 21 => paintVarScaleUniform : PaintVarScaleUniform
  | 22 => paintScaleUniformAroundCenter : PaintScaleUniformAroundCenter
  | 23 => paintVarScaleUniformAroundCenter : PaintVarScaleUniformAroundCenter
  | 24 => paintRotate : PaintRotate
  | 25 => paintVarRotate : PaintVarRotate
  | 26 => paintRotateAroundCenter : PaintRotateAroundCenter
  | 27 => paintVarRotateAroundCenter : PaintVarRotateAroundCenter
  | 28 => paintSkew : PaintSkew
  | 29 => paintVarSkew : PaintVarSkew
  | 30 => paintSkewAroundCenter : PaintSkewAroundCenter
  | 31 => paintVarSkewAroundCenter : PaintVarSkewAroundCenter
  | 32 => paintComposite : PaintComposite

end Fonts.Colr
