import Raster.Geometry

/-!
# Inside and outside

A path bounds a region by the direction of its edges. "The value "nonzero" value indicates the nonzero winding rule,
wherein a point is considered to be outside a shape if the number of times a half-infinite straight line drawn from
that point crosses the shape's path going in one direction is equal to the number of times it crosses the path going
in the other direction." With "evenodd", a point is outside "if the number of times a half-infinite straight line drawn
from that point crosses the shape's path is even" (HTML, CanvasFillRule).

The half line here goes to the right. A side of the path holds its upper end and not its lower one, so a half line through
a corner of the path crosses it once where the path goes on up or down, and an even number of times where it turns back.
-/

namespace Raster

/-- A straight edge, from `a` to `b`. -/
structure Edge where
  a : Point
  b : Point
deriving DecidableEq, Repr, Inhabited

/-- An edge that is not horizontal, as the function that gives its x at each height. -/
structure Side where
  /-- The height of its upper end, which is on it. -/
  top : Rat
  /-- The height of its lower end, which is not. -/
  bottom : Rat
  /-- The x of its straight line at height 0. -/
  base : Rat
  /-- How far x moves in one unit down. -/
  slope : Rat
  /-- 1 when the path goes down here, -1 when it goes up. -/
  dir : Int
deriving DecidableEq, Repr, Inhabited

namespace Side

/-- The x of the side's straight line at height `y`. -/
def xAt (s : Side) (y : Rat) : Rat := s.base + s.slope * y

/-- The side from `p` down to `q`. -/
def between (p q : Point) (dir : Int) : Side :=
  let slope := (q.x - p.x) / (q.y - p.y)
  { top := p.y, bottom := q.y, base := p.x - slope * p.y, slope, dir }

/-- Whether the horizontal line at height `y` crosses the side. -/
def meets (s : Side) (y : Rat) : Bool := decide (s.top ≤ y) && decide (y < s.bottom)

end Side

/-- The side that an edge is. A horizontal edge is none: no horizontal line crosses it. -/
def Edge.side? (e : Edge) : Option Side :=
  if e.a.y < e.b.y then some (.between e.a e.b 1)
  else if e.b.y < e.a.y then some (.between e.b e.a (-1))
  else none

/-- How many times the half line from (x, y) to the right crosses the sides, those that go down less those that go up. -/
def winding : List Side → Rat → Rat → Int
  | [], _, _ => 0
  | s :: sides, x, y => (if s.meets y && decide (x < s.xAt y) then s.dir else 0) + winding sides x y

/-- The rule by which a path is filled: `CanvasFillRule` in HTML, `fill-rule` in SVG. -/
inductive FillRule where
  | nonzero
  | evenodd
deriving DecidableEq, Repr, Inhabited

/-- Whether points with this winding number are inside. -/
def FillRule.fills : FillRule → Int → Bool
  | nonzero, w => w != 0
  | evenodd, w => w % 2 != 0

theorem FillRule.fills_zero (rule : FillRule) : rule.fills 0 = false := by cases rule <;> rfl

/-- The sides of a path that is made of straight edges. -/
def sidesOf (edges : List Edge) : List Side := edges.filterMap Edge.side?

/-- Whether a point is inside what the edges bound. -/
def inside (rule : FillRule) (edges : List Edge) (p : Point) : Bool :=
  rule.fills (winding (sidesOf edges) p.x p.y)

end Raster
