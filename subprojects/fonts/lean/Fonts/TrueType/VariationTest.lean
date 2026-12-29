import Fonts.TrueType.Test

/-!
# Composite glyphs and points that vary
-/

namespace Fonts.TrueType.Test

open Fonts.FileTest Fonts.VariationsTest

/-- spec 064 FR3: the phantom points of a composite glyph vary too, the first two across only: their y does not count
(`gvar#point-numbers-and-processing-for-composite-glyphs`). A component that is placed by such a point goes with it. -/
theorem phantom_points_of_composites :
    -- deltas of 40 across and 7 up for the point 3 of the glyph 1: two components, and where the next glyph starts
    let deltas : List UInt8 := words [1, 10, 7, 0xA000 - 0x10000, 0x4000] ++ [1, 0, 3, 0, 40, 0, 7, 0]
    let data := font [triangle, composite [(offsets, 0, [0, 0]), (0, 0, [4, 1])]] [
      ("fvar", axes 1),
      ("gvar", words [1, 0, 1, 0, 0, 26, 2, 0, 0, 26, 0, 0, 9] ++ deltas)]
    points (get data 1) = some [(0, 0), (10, 0), (0, 20), (91, 0), (101, 0), (91, 20)] ∧
    points (get data 1 #[0x2000]) = some [(0, 0), (10, 0), (0, 20), (111, 0), (121, 0), (111, 20)] ∧
    points (get data 1 #[0x4000]) = some [(0, 0), (10, 0), (0, 20), (131, 0), (141, 0), (131, 20)] := by
  decide +kernel

/-- spec 064 FR3: the vertical phantom points of a composite glyph vary up and down only
(`gvar#point-numbers-and-processing-for-composite-glyphs`). -/
theorem vertical_phantom_points_of_composites :
    let deltas : List UInt8 := words [1, 10, 7, 0xA000 - 0x10000, 0x4000] ++ [1, 0, 4, 0, 40, 0, 7, 0]
    let data := font [triangle, composite [(offsets, 0, [0, 0]), (0, 0, [5, 0])]] ([
      ("fvar", axes 1),
      ("gvar", words [1, 0, 1, 0, 0, 26, 2, 0, 0, 26, 0, 0, 9] ++ deltas)] ++ vertical)
    (points (get data 1)).map (·.drop 3) = some [(0, 27), (10, 27), (0, 47)] ∧
    (points (get data 1 #[0x4000])).map (·.drop 3) = some [(0, 34), (10, 34), (0, 54)] := by
  decide +kernel

/-- spec 064 FR3: deltas that have no points of their own, when there are none that several share, are for all points. -/
theorem deltas_without_points :
    let data (index : Int) (deltas : List UInt8) : List (String × List UInt8) := [("fvar", axes 1),
      ("gvar", words [1, 0, 1, 0, 0, 24, 1, 0, 0, 24, 0, 11] ++ words [1, 10, 12, index, 0x4000] ++ deltas)]
    let get (index : Int) (deltas : List UInt8) := points (get (font [triangle] (data index deltas)) 0 #[0x4000])
    -- 5 across for each of the three points
    get (0x8000 - 0x10000) [2, 5, 5, 5, 0x83, 0x86, 0, 0, 0, 0, 0, 0] = some [(5, 0), (15, 0), (5, 20)] ∧
    -- the same with a list of its own, for the point 1
    get (0xA000 - 0x10000) [1, 0, 1, 0, 5, 0x80, 0, 0, 0, 0, 0, 0] = some [(5, 0), (15, 0), (5, 20)] := by
  decide +kernel

/-- spec 064 FR3: a point that is named twice gets both of its deltas (`otvarcommonformats#packed-point-numbers:1`). -/
theorem points_that_are_named_twice :
    let v : TupleVariation := { peak := tuple [10], data := window [2, 1, 1, 0, 3, 3, 4, 5, 6], shared := none }
    (glyphDeltas #[v] #[10] #[] (.replicate 3 0) (.replicate 3 0) 100).toOption.map (·.1) = some #[(0, 0), (7, 11), (0, 0)] := by
  decide +kernel

end Fonts.TrueType.Test
