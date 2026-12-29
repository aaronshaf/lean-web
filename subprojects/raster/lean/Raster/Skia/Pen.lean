import Init

/-!
# Pens

What a path is stroked with: how wide it is, what is at the ends of an open path, and what is at its corners.
-/

namespace Raster.Skia

/-- What an open path has at its ends. -/
inductive Cap where
  | butt
  | round
  | square
deriving DecidableEq, Repr, Inhabited

/-- What a path has at its corners. -/
inductive Join where
  | miter
  | round
  | bevel
deriving DecidableEq, Repr, Inhabited

/-- How a path is stroked (`SkStrokeRec`). -/
structure Pen where
  width : Float32 := 1
  cap : Cap := .butt
  join : Join := .miter
  /-- Up to how many widths a corner may be long before it is cut off. -/
  miterLimit : Float32 := 4
  /-- `kStrokeAndFill_Style`: whether what is inside of the path belongs to it. -/
  isFilled : Bool := false
deriving Repr, Inhabited

end Raster.Skia
