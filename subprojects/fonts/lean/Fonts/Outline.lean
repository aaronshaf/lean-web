/-!
# Outlines

The outline of a glyph: closed contours of points. A point is on the curve, or a control point of a quadratic curve
(TrueType) or of a cubic one (CFF). Between two control points of quadratic curves there is a point on the curve that
the font does not list, halfway between them ("TrueType Fundamentals").
-/

namespace Fonts

/-- What a point is to the curve. -/
inductive PointKind where
  /-- On the curve. -/
  | on
  /-- The control point of a quadratic curve. -/
  | quadratic
  /-- One of the two control points of a cubic curve. -/
  | cubic
deriving DecidableEq, Repr, Inhabited

/-- A point of an outline, with coordinates in `α`; y grows upwards. -/
structure OutlinePoint (α : Type) where
  x : α
  y : α
  kind : PointKind
deriving DecidableEq, Repr, Inhabited

/-- The outline of a glyph. -/
structure Outline (α : Type) where
  points : Array (OutlinePoint α) := #[]
  /-- For each contour the index of its last point. -/
  ends : Array Nat := #[]
deriving Repr, Inhabited, DecidableEq

namespace Outline

variable {α β : Type}

/-- Another outline's contours after those of this one, whose arrays grow in place if nothing else holds them. -/
def append (a b : Outline α) : Outline α :=
  let { points, ends } := a
  let n := points.size
  { points := points ++ b.points, ends := ends ++ b.ends.map (· + n) }

/-- Every point moved by `f`. -/
def map (f : α → α → β × β) (o : Outline α) : Outline β where
  points := o.points.map fun p => let (x, y) := f p.x p.y; { x, y, kind := p.kind }
  ends := o.ends

end Outline

end Fonts
