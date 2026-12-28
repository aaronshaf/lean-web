/-!
# Points, transforms and paths

What the drawing APIs hand to a rasterizer (spec 065 FR1). Coordinates are rational numbers, so geometry is exact: the
Numbers of a canvas, the lengths of CSS and the units of a font are all rational.

One unit is a pixel. x grows to the right and y down, as in CSS, SVG and canvas.
-/

namespace Raster

/-- A point of the plane. -/
structure Point where
  x : Rat
  y : Rat
deriving DecidableEq, Repr, Inhabited

namespace Point

/-- The point halfway between two points. -/
def middle (p q : Point) : Point := ⟨(p.x + q.x) / 2, (p.y + q.y) / 2⟩

end Point

/-- An affine transform, with the letters that SVG, CSS and canvas give its numbers: (x, y) goes to
(a x + c y + e, b x + d y + f). -/
structure Transform where
  a : Rat := 1
  b : Rat := 0
  c : Rat := 0
  d : Rat := 1
  e : Rat := 0
  f : Rat := 0
deriving DecidableEq, Repr, Inhabited

namespace Transform

/-- Where a point goes. -/
def apply (t : Transform) (p : Point) : Point :=
  ⟨t.a * p.x + t.c * p.y + t.e, t.b * p.x + t.d * p.y + t.f⟩

/-- `u` first, then `t`: the product of their matrices in this order. -/
def after (t u : Transform) : Transform where
  a := t.a * u.a + t.c * u.b
  b := t.b * u.a + t.d * u.b
  c := t.a * u.c + t.c * u.d
  d := t.b * u.c + t.d * u.d
  e := t.a * u.e + t.c * u.f + t.e
  f := t.b * u.e + t.d * u.f + t.f

theorem apply_after (t u : Transform) (p : Point) : (t.after u).apply p = t.apply (u.apply p) := by
  simp only [apply, after, Point.mk.injEq]
  constructor <;> grind

end Transform

/-- A piece of a contour, which starts at the point before it. -/
inductive Segment where
  /-- A straight line to `p`. -/
  | line (p : Point)
  /-- A quadratic Bézier curve to `p` with the control point `c`. -/
  | quad (c p : Point)
  /-- A cubic Bézier curve to `p` with the control points `c₁` and `c₂`. -/
  | cubic (c₁ c₂ p : Point)
deriving DecidableEq, Repr, Inhabited

/-- What HTML and SVG call a subpath: pieces, each from where the one before it ends. -/
structure Contour where
  start : Point
  segments : List Segment
  /-- Whether the end is joined to the start. Only strokes ask: filling takes every contour as closed. -/
  closed : Bool := true
deriving DecidableEq, Repr, Inhabited

abbrev Path := List Contour

namespace Segment

/-- The point where a piece ends. -/
def stop : Segment → Point
  | line p => p
  | quad _ p => p
  | cubic _ _ p => p

def map (f : Point → Point) : Segment → Segment
  | line p => line (f p)
  | quad c p => quad (f c) (f p)
  | cubic c₁ c₂ p => cubic (f c₁) (f c₂) (f p)

end Segment

/-- A path with every point moved by an affine transform: that also moves every point of its curves. -/
def Path.transform (t : Transform) (path : Path) : Path :=
  path.map fun c => { c with start := t.apply c.start, segments := c.segments.map (·.map t.apply) }

end Raster
