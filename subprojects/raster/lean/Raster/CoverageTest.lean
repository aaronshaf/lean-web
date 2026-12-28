import Raster.Curve

/-!
# Coverage, by hand

Shapes whose coverage is known without a program.
-/

namespace Raster.CoverageTest

/-- A closed path through some points. -/
def polygon : List Point → Path
  | [] => []
  | p :: ps => [{ start := p, segments := ps.map .line }]

def rectangle (left top right bottom : Rat) : Path :=
  polygon [⟨left, top⟩, ⟨right, top⟩, ⟨right, bottom⟩, ⟨left, bottom⟩]

/-- What a path covers of the pixels (0, 0) to (n - 1, n - 1), row by row. -/
def grid (rule : FillRule) (path : Path) (n : Nat) : List (List Rat) :=
  (List.range n).map fun j : Nat => (List.range n).map fun i : Nat => Raster.coverage rule (path.flatten 0) i j

/-- spec 065 FR2: what a region with straight edges covers of each pixel. -/
def coverage_cases : Bool :=
  -- a rectangle from the middle of one pixel to the middle of another
  grid .nonzero (rectangle (1 / 2) (1 / 2) (3 / 2) (5 / 2)) 3 == [[1 / 4, 1 / 4, 0], [1 / 2, 1 / 2, 0], [1 / 4, 1 / 4, 0]] &&
  -- the other way round, the same
  grid .nonzero (polygon [⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨2, 0⟩]) 2 == [[1, 1], [0, 0]] &&
  -- a triangle below the diagonal of three pixels
  grid .nonzero (polygon [⟨0, 0⟩, ⟨3, 3⟩, ⟨0, 3⟩]) 3 == [[1 / 2, 0, 0], [1, 1 / 2, 0], [1, 1, 1 / 2]] &&
  -- a thin triangle inside one pixel, with corners that are on no grid
  grid .nonzero (polygon [⟨1 / 7, 1 / 5⟩, ⟨6 / 7, 2 / 5⟩, ⟨1 / 7, 3 / 5⟩]) 1 == [[1 / 7]]

#guard coverage_cases

/-- spec 065 FR2: the two fill rules, where a path goes around a point twice and where it crosses itself. -/
def fill_rule_cases : Bool :=
  let square := rectangle 0 0 3 3
  let hole := rectangle 1 1 2 2
  let opposite := polygon [⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 2⟩, ⟨2, 1⟩]
  let bow := polygon [⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩]
  let full := [[1, 1, 1], [1, 1, 1], [1, 1, 1]]
  let ring := [[1, 1, 1], [1, 0, 1], [1, 1, 1]]
  grid .nonzero (square ++ hole) 3 == full && grid .evenodd (square ++ hole) 3 == ring &&
  grid .nonzero (square ++ opposite) 3 == ring && grid .evenodd (square ++ opposite) 3 == ring &&
  grid .nonzero bow 2 == [[1 / 2, 1 / 2], [1 / 2, 1 / 2]] && grid .evenodd bow 2 == [[1 / 2, 1 / 2], [1 / 2, 1 / 2]]

#guard fill_rule_cases

/-- spec 065 FR2: a curve covers two thirds of what its control triangle does, and the bounds close on that by 4 at least. -/
def curve_cases : Bool :=
  let arch : Path := [{ start := ⟨0, 1⟩, segments := [.quad ⟨1 / 2, 0⟩ ⟨1, 1⟩] }]
  let cubic : Path := [{ start := ⟨0, 1⟩, segments := [.cubic ⟨1 / 3, 1 / 3⟩ ⟨2 / 3, 1 / 3⟩ ⟨1, 1⟩] }]
  (List.range 7).all fun n =>
    let bounds := arch.coverage .nonzero 0 0 n
    bounds.1 ≤ 1 / 3 && 1 / 3 ≤ bounds.2 && bounds.2 - bounds.1 ≤ (1 / 4) ^ n &&
      -- the same curve written as a cubic one
      cubic.coverage .nonzero 0 0 n == bounds

#guard curve_cases

end Raster.CoverageTest
