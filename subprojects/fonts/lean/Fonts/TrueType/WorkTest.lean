import Fonts.TrueType.Test

/-!
# How much work a glyph can be, and how long its numbers
-/

namespace Fonts.TrueType.Test

open Fonts.FileTest Fonts.VariationsTest

/-- spec 064 FR10: the numbers of regions, of axes, of points and of deltas are all work for a glyph, and numbers have a length. -/
theorem work_of_deltas :
    let v : TupleVariation := { peak := tuple [10, 10], data := window [2, 1, 1, 0, 3, 3, 4, 5, 6], shared := none }
    let read (work : Nat) (mostBits : Nat := mostBits) :=
      glyphDeltas #[v, v] #[7, 9] #[] (.replicate 3 0) (.replicate 3 0) work mostBits
    -- for each of the two regions 2 axes, 3 points, and 2 deltas in each direction
    (read 18).toOption.map (·.2) = some 0 ∧ fault (read 17) = some (.limit "work for a glyph") ∧
    (read 18).toOption.map (·.1[1]!) = some (441 / 50, 693 / 50) ∧ fault (read 18 9) = some (.limit "digits of a number") := by
  decide +kernel

/-- spec 064 FR10: a glyph takes 1 for itself and 1 for each point, for its variations their bytes, and what `work_of_deltas` says;
and 8 for each point of a component. -/
theorem work_of_glyphs :
    let left (glyph work : Nat) := do
      let .trueType s ← (← Font.ofFile triangles).outlines #[0x2000] | throw "no TrueType outlines"
      return (← s.glyph 9 [] glyph work).2
    -- 3 points, 18 bytes, a region with an axis for 3 points and 4 phantom points, and 4 deltas
    (left 1 (1 + 3 + 18 + 8 + 4)).toOption = some 0 ∧ fault (left 1 33) = some (.limit "work for a glyph") ∧
    (left 2 (1 + 2 * (34 + 24))).toOption = some 0 ∧ fault (left 2 116) = some (.limit "work for a glyph") := by
  decide +kernel

/-- spec 064 FR10: a coordinate can get too long by its deltas, and by the scales of components. -/
theorem lengths_of_coordinates :
    let ends (read : Nat → Option Fault) (most : Nat) : Bool := read most = none ∧ read (most - 1) = some (.limit "digits of a number")
    -- 99 × 0.63 = 6237 / 100, which has 13 bits and 7, less the first one of each
    let delta (dx dy : UInt8) (most : Nat) :=
      let v : TupleVariation := { peak := tuple [10, 10], data := window [1, 0, 1, 1, dx, dy], shared := none }
      fault (glyphDeltas #[v] #[7, 9] #[] (.replicate 3 0) (.replicate 3 0) 100 most)
    let scaled (x y : Int) (most : Nat) := fault (made [(offsets + twoScales, 0, [3, 4, x, y])] 1 { mostBits := most })
    ends (delta 99 0) 18 ∧ ends (delta 0 99) 18 ∧ ends (scaled 0x2001 0x4000) 29 ∧ ends (scaled 0x4000 0x2001) 27 ∧
    ends (fun most => fault (get triangles 1 #[0x1FFF] { mostBits := most })) 27 := by
  decide +kernel

end Fonts.TrueType.Test
