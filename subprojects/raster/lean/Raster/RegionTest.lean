import Raster.Region

/-!
# What the theorems about coverage refuse

For each theorem that says what coverage is, a function that is wrong and that its statement refuses (spec 005 FR13), so that the
statement does not only say something true. They are wrong for the halves of a pixel, or for an arch that reaches from the bottom of a
pixel to its top.
-/

namespace Raster.RegionTest

/-- A closed path through some points. -/
def polygon : List Point → Path
  | [] => []
  | p :: ps => [{ start := p, segments := ps.map .line }]

/-- The left and the right half of the pixel (0, 0). -/
def left : Path := polygon [⟨0, 0⟩, ⟨1 / 2, 0⟩, ⟨1 / 2, 1⟩, ⟨0, 1⟩]
def right : Path := polygon [⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1 / 2, 1⟩]

/-- What is below a quadratic curve in the same pixel: two thirds of it. -/
def arch : Path := [{ start := ⟨0, 1⟩, segments := [.quad ⟨1 / 2, -1⟩ ⟨1, 1⟩] }]

/-- The halves have no point in common. -/
theorem halves_are_apart (p : Point) (m n : Nat) :
    ¬ (inside .nonzero (left.flatten m) p = true ∧ inside .nonzero (right.flatten n) p = true) := by
  have l : sidesOf (left.flatten m) = [⟨0, 1, 1 / 2, 0, 1⟩, ⟨0, 1, 0, 0, -1⟩] := by
    show sidesOf (left.flatten 0) = _; decide +kernel
  have r : sidesOf (right.flatten n) = [⟨0, 1, 1, 0, 1⟩, ⟨0, 1, 1 / 2, 0, -1⟩] := by
    show sidesOf (right.flatten 0) = _; decide +kernel
  simp only [inside, l, r, winding, Side.meets, Side.xAt, FillRule.fills, bne_iff_ne]
  grind

/-! ## Regions with straight edges -/

/-- Whether the middle of the pixel is inside, in the place of its coverage. -/
def middleOnly (rule : FillRule) (edges : List Edge) (i j : Int) : Rat := one (inside rule edges ⟨i + 1 / 2, j + 1 / 2⟩)

/-- spec 065 FR2: `exact_coverage_is_area` refuses one point for all of a pixel. -/
theorem middleOnly_is_wrong : ¬ IsArea middleOnly := fun h =>
  absurd (congrFun (congrFun (congrFun (congrFun h.eq_coverage .nonzero) (left.flatten 0)) 0) 0) (by decide +kernel)

/-- The area of a polygon by its corners, which is below 0 when it goes around the other way. -/
def byCorners (_ : FillRule) (edges : List Edge) (_ _ : Int) : Rat :=
  edges.foldl (fun sum e => sum + (e.a.x * e.b.y - e.b.x * e.a.y) / 2) 0

/-- spec 065 FR2: `coverage_between_0_and_1` refuses a number that depends on the direction of the path. -/
theorem byCorners_is_wrong : ¬ IsShare byCorners := fun h =>
  absurd (h .nonzero ((left.flatten 0).map fun e => ⟨e.b, e.a⟩) 0 0).1 (by decide +kernel)

/-- All of each pixel that has something of the region. -/
def wholePixels (rule : FillRule) (edges : List Edge) (i j : Int) : Rat := if coverage rule edges i j = 0 then 0 else 1

/-- spec 065 FR2: `coverage_adds` refuses whole pixels, for both halves have the same one. They are between 0 and 1. -/
theorem wholePixels_is_wrong : ¬ AddsUp wholePixels := fun h =>
  absurd (h .nonzero (left.flatten 0) (right.flatten 0) (fun p => halves_are_apart p 0 0) 0 0) (by decide +kernel)

/-! ## Paths with curves -/

/-- The coverage of straight edges in the place of the curves, as if it were that of the path. -/
def chordsOnly : Bounds := fun rule path i j n =>
  let c := Raster.coverage rule (path.flatten n) i j
  (c, c)

/-- spec 065 FR2: `curved_coverage_is_area` refuses to take the chords for the curve: the one of the arch has nothing below it. -/
theorem chordsOnly_is_wrong : ¬ BoundsArea chordsOnly := by
  intro h
  obtain ⟨m, hm⟩ := h .nonzero arch 0 0 0 (ε := 1 / 10) (by decide +kernel)
  obtain ⟨n, hn⟩ := curved_coverage_is_area .nonzero arch 0 0 1 (ε := 1 / 10) (by decide +kernel)
  have most := (hm (m + n + 1) (by omega) (by omega)).2
  have least := (hn (m + n + 1) (by omega) (by omega)).1
  have a : (chordsOnly .nonzero arch 0 0 0).2 = 0 := by decide +kernel
  have b : (arch.coverage .nonzero 0 0 1).1 = 1 / 3 := by decide +kernel
  rw [a] at most
  dsimp only at least
  rw [b] at least
  grind

/-- Bounds that are true of every path. -/
def fromNothingToAll : Bounds := fun _ _ _ _ _ => (0, 1)

/-- spec 065 FR2: `coverage_bounds_close` refuses bounds that say nothing. -/
theorem fromNothingToAll_is_wrong : ¬ BoundsClose fromNothingToAll := fun h =>
  absurd (h .nonzero left 0 0 0).1 (by decide +kernel)

/-- The bounds without a thought for what a pixel can have. -/
def uncut : Bounds := fun rule path i j n =>
  let c := Raster.coverage rule (path.flatten n) i j
  let slack := slackOf i j (path.piecesAt n)
  (c - slack, c + slack)

/-- spec 065 FR2: `curved_coverage_between_0_and_1` refuses a lower bound below 0. -/
theorem uncut_is_wrong : ¬ BoundsShare uncut := fun h => absurd (h .nonzero arch 0 0 0).1 (by decide +kernel)

/-- All of each pixel that the chords have something of. -/
def wholeOnes : Bounds := fun rule path i j n => let c := wholePixels rule (path.flatten n) i j; (c, c)

/-- spec 065 FR2: `curved_coverage_adds` refuses whole pixels, too. -/
theorem wholeOnes_is_wrong : ¬ BoundsAddUp wholeOnes := fun h =>
  absurd (h .nonzero left right (fun p ⟨⟨m, a⟩, ⟨n, b⟩⟩ => halves_are_apart p m n ⟨a m (Nat.le_refl m), b n (Nat.le_refl n)⟩) 0 0 0).1
    (by decide +kernel)

end Raster.RegionTest
