import Raster.Integral
import Raster.Winding

/-!
# Exact coverage

The coverage of a pixel by a region with straight edges: the area of the part of the pixel's square that is inside
(spec 065 FR2). The pixel (i, j) is the square from (i, j) to (i + 1, j + 1).

A horizontal line at height `y` crosses some of the sides, and what is inside on it changes only there. So the length that
is inside, within the pixel, is a sum over the sides crossed. As `y` moves, that length is a straight line, except at the
heights where a side ends, where two sides cross, and where a side goes through the left or the right edge of the pixel.
The coverage is the exact integral between those heights.

`Raster.Area` proves that this number is the area.
-/

namespace Raster

/-- `x`, moved to the nearest place in [l, r]. -/
def clamp (l r x : Rat) : Rat := if x < l then l else if r < x then r else x

/-- The sides that the horizontal line at height `y` crosses. -/
def crossed (sides : List Side) (y : Rat) : List Side := sides.filter (·.meets y)

/-- A side put in its place among sides that are in order from left to right at height `y`. -/
def insertSide (y : Rat) (s : Side) : List Side → List Side
  | [] => [s]
  | t :: rest => if s.xAt y ≤ t.xAt y then s :: t :: rest else t :: insertSide y s rest

/-- Sides in order from left to right at height `y`. -/
def sortSides (y : Rat) : List Side → List Side
  | [] => []
  | s :: rest => insertSide y s (sortSides y rest)

/-- The winding number to the left of all these sides, when nothing else is on the right. -/
def turns : List Side → Int
  | [] => 0
  | s :: rest => s.dir + turns rest

/-- The length of what is inside, from `l` to `r` on the horizontal line at height `y`, by the sides it crosses in
order from left to right. What is inside just left of a side counts from `l` to the side, and what is inside just right of
it is taken back from there: over all sides that leaves the lengths between neighbours. -/
def filledLength (rule : FillRule) (l r y : Rat) : List Side → Rat
  | [] => 0
  | s :: rest =>
    (one (rule.fills (s.dir + turns rest)) - one (rule.fills (turns rest))) * (clamp l r (s.xAt y) - l) +
      filledLength rule l r y rest

/-- The length of what is inside, from `l` to `r` on the horizontal line at height `y`. -/
def slice (rule : FillRule) (sides : List Side) (l r y : Rat) : Rat :=
  filledLength rule l r y (sortSides y (crossed sides y))

/-- The height where the straight line `x = base + slope * y` is at `x`, if it is there at one height only. -/
def reaches (base slope x : Rat) : List Rat := if slope = 0 then [] else [(x - base) / slope]

/-- The height where the straight lines of two sides cross, if they do. -/
def meetings (s t : Side) : List Rat := reaches (s.base - t.base) (s.slope - t.slope) 0

/-- The heights between which a slice from `l` to `r` is a straight line. -/
def heights (sides : List Side) (l r : Rat) : List Rat :=
  sides.flatMap fun s =>
    s.top :: s.bottom :: (reaches s.base s.slope l ++ reaches s.base s.slope r ++ sides.flatMap (meetings s))

/-- The heights strictly between two others, in ascending order. -/
def cutsWithin (cuts : List Rat) (above below : Rat) : List Rat :=
  (cuts.filter fun c => decide (above < c) && decide (c < below)).mergeSort

/-- The sides that have a part strictly between two heights. -/
def sidesWithin (sides : List Side) (above below : Rat) : List Side :=
  sides.filter fun s => decide (s.top < below) && decide (above < s.bottom)

/-- The part of the pixel (i, j) that is inside what the edges bound, from 0 to 1. -/
def coverage (rule : FillRule) (edges : List Edge) (i j : Int) : Rat :=
  let sides := sidesWithin (sidesOf edges) j (j + 1)
  integral (slice rule sides i (i + 1)) (cutsWithin (heights sides i (i + 1)) j (j + 1)) j (j + 1)

end Raster
