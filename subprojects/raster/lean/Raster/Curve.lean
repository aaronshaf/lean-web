import Raster.Coverage

/-!
# Paths with curves

A region with curved edges is what its flattenings come to. Halving a Bézier curve (de Casteljau's construction, exact on
rational numbers) and putting a chord in the place of each part gives straight edges, whose coverage is exact; each halving
brings the edges closer to the curve.

A finer flattening differs from a coarser one by triangles, each near its part of the curve, so only the parts that come near
a pixel matter to it. `Path.coverage` gives a lower and an upper bound of a pixel's coverage, which close on it as the parts
get smaller. The number itself is not rational in general: where a curve leaves a pixel depends on a square or a cube root.

`Raster.Region` proves that the bounds close on the area of what is inside the path.
-/

namespace Raster

/-- A cubic Bézier curve, by its ends and control points. -/
structure Cubic where
  p₀ : Point
  p₁ : Point
  p₂ : Point
  p₃ : Point
deriving DecidableEq, Repr, Inhabited

/-- A rectangle, by the places of its edges. -/
structure Box where
  left : Rat
  right : Rat
  top : Rat
  bottom : Rat
deriving DecidableEq, Repr, Inhabited

/-- Whether a rectangle has no part in the pixel (i, j), its edges aside. -/
def Box.misses (b : Box) (i j : Int) : Bool :=
  decide (b.right ≤ i) || decide ((i : Rat) + 1 ≤ b.left) || decide (b.bottom ≤ j) || decide ((j : Rat) + 1 ≤ b.top)

namespace Cubic

/-- The point of the curve halfway. -/
def middle (c : Cubic) : Point :=
  ((c.p₀.middle c.p₁).middle (c.p₁.middle c.p₂)).middle ((c.p₁.middle c.p₂).middle (c.p₂.middle c.p₃))

/-- The first half of the curve. -/
def left (c : Cubic) : Cubic := ⟨c.p₀, c.p₀.middle c.p₁, (c.p₀.middle c.p₁).middle (c.p₁.middle c.p₂), c.middle⟩

/-- The second half of the curve. -/
def right (c : Cubic) : Cubic := ⟨c.middle, (c.p₁.middle c.p₂).middle (c.p₂.middle c.p₃), c.p₂.middle c.p₃, c.p₃⟩

/-- The curve in 2 ^ n parts, in order. -/
def parts : Nat → Cubic → List Cubic
  | 0, c => [c]
  | n + 1, c => c.left.parts n ++ c.right.parts n

/-- The straight line between the ends. -/
def chord (c : Cubic) : Edge := ⟨c.p₀, c.p₃⟩

/-- The quadratic curve from `p` to `r` with the control point `q`: the same curve as a cubic one. -/
def ofQuad (p q r : Point) : Cubic :=
  ⟨p, ⟨p.x + 2 / 3 * (q.x - p.x), p.y + 2 / 3 * (q.y - p.y)⟩, ⟨r.x + 2 / 3 * (q.x - r.x), r.y + 2 / 3 * (q.y - r.y)⟩, r⟩

/-- The smallest rectangle around the control points. The curve is in it. -/
def box (c : Cubic) : Box where
  left := min (min c.p₀.x c.p₁.x) (min c.p₂.x c.p₃.x)
  right := max (max c.p₀.x c.p₁.x) (max c.p₂.x c.p₃.x)
  top := min (min c.p₀.y c.p₁.y) (min c.p₂.y c.p₃.y)
  bottom := max (max c.p₀.y c.p₁.y) (max c.p₂.y c.p₃.y)

/-- Three determinants of the steps from one control point to the next: the first and the second, the first and the
third, the second and the third. -/
def α (c : Cubic) : Rat := (c.p₁.x - c.p₀.x) * (c.p₂.y - c.p₁.y) - (c.p₁.y - c.p₀.y) * (c.p₂.x - c.p₁.x)
def β (c : Cubic) : Rat := (c.p₁.x - c.p₀.x) * (c.p₃.y - c.p₂.y) - (c.p₁.y - c.p₀.y) * (c.p₃.x - c.p₂.x)
def γ (c : Cubic) : Rat := (c.p₂.x - c.p₁.x) * (c.p₃.y - c.p₂.y) - (c.p₂.y - c.p₁.y) * (c.p₃.x - c.p₂.x)

/-- How much the curve bends: 0 for control points on a straight line. The area between a quadratic curve and its chord is
3/2 of it, and between a cubic one and its chord no more than that. -/
def bend (c : Cubic) : Rat := max (max c.α.abs c.γ.abs) (max (c.γ - c.β).abs (c.α - c.β).abs)

end Cubic

/-- A piece of a contour with both of its ends: straight, or curved. -/
inductive Piece where
  | line (e : Edge)
  | curve (c : Cubic)
deriving DecidableEq, Repr, Inhabited

/-- The pieces of a contour from a point on, and the straight line that closes it. -/
def piecesFrom (start : Point) : Point → List Segment → List Piece
  | p, [] => [.line ⟨p, start⟩]
  | p, .line q :: rest => .line ⟨p, q⟩ :: piecesFrom start q rest
  | p, .quad c q :: rest => .curve (.ofQuad p c q) :: piecesFrom start q rest
  | p, .cubic c₁ c₂ q :: rest => .curve ⟨p, c₁, c₂, q⟩ :: piecesFrom start q rest

/-- What bounds the region that filling a path fills: every contour, closed. -/
def Path.pieces (path : Path) : List Piece := path.flatMap fun c => piecesFrom c.start c.start c.segments

/-- The piece in smaller pieces: a curve halved `n` times. -/
def Piece.split (n : Nat) : Piece → List Piece
  | line e => [line e]
  | curve c => (c.parts n).map curve

/-- The straight edges in the place of a piece: a curve halved `n` times, then the chords of its parts. -/
def Piece.flatten (n : Nat) : Piece → List Edge
  | line e => [e]
  | curve c => (c.parts n).map (·.chord)

/-- Straight edges in the place of some pieces. -/
def flattenAll (n : Nat) (ps : List Piece) : List Edge := ps.flatMap (·.flatten n)

/-- Straight edges in the place of a path: each curve halved `n` times, then the chords of its parts. -/
def Path.flatten (n : Nat) (path : Path) : List Edge := flattenAll n path.pieces

/-- How much a piece can change the coverage of the pixel (i, j) when its chord takes its place. -/
def Piece.slack (i j : Int) : Piece → Rat
  | line _ => 0
  | curve c => if c.box.misses i j then 0 else 3 / 2 * c.bend

def slackOf (i j : Int) : List Piece → Rat
  | [] => 0
  | p :: ps => p.slack i j + slackOf i j ps

/-- A lower and an upper bound of the part of the pixel (i, j) that is inside the path, by its curves halved `n` times. When
the path has straight edges only, both are the coverage. -/
def Path.coverage (rule : FillRule) (path : Path) (i j : Int) (n : Nat) : Rat × Rat :=
  let c := Raster.coverage rule (path.flatten n) i j
  let slack := slackOf i j (path.pieces.flatMap (·.split n))
  (max 0 (c - slack), min 1 (c + slack))

end Raster
