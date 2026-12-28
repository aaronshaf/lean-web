import Raster.Skia.Geometry
import Raster.Winding

/-!
# Paths, as Skia keeps them

A path is a list of steps, and Skia decides from their shape how to draw it: a convex one is walked along two edges, a
rectangle is not walked along at all (`src/core/SkPathPriv.cpp`). Both decisions are made here, for the ways differ in their
last bits.
-/

namespace Raster.Skia

/-- A step of a path, with its points but the one that it starts at. -/
inductive Verb where
  | move (p : FPoint)
  | line (p : FPoint)
  | quad (p₁ p₂ : FPoint)
  | conic (p₁ p₂ : FPoint) (w : Float32)
  | cubic (p₁ p₂ p₃ : FPoint)
  | close
deriving Inhabited, Repr, BEq

/-- The points of a step. -/
def Verb.points : Verb → List FPoint
  | move p | line p => [p]
  | quad p₁ p₂ | conic p₁ p₂ _ => [p₁, p₂]
  | cubic p₁ p₂ p₃ => [p₁, p₂, p₃]
  | close => []

/-- A path. It begins with a `move`, there is one after each `close`, and there are no two of them in a row, as
`SkPathBuilder` sees to (`Path.add`). -/
structure Path where
  verbs : List Verb
  rule : FillRule := .nonzero
deriving Inhabited, Repr

/-- A segment of a path, with the point that it starts at. -/
inductive Segment where
  | line (p₀ p₁ : FPoint)
  | quad (q : Quad)
  | conic (c : Conic)
  | cubic (c : Cubic)
deriving Inhabited, Repr

/-- A rectangle by its edges. -/
structure FRect where
  left : Float32
  top : Float32
  right : Float32
  bottom : Float32
deriving Inhabited, Repr, BEq

/-- The part of a rectangle that is inside of another one, if there is one (`SkRect::intersect`). -/
def FRect.inter (r s : FRect) : Option FRect :=
  let larger (a b : Float32) : Float32 := if a < b then b else a
  let smaller (a b : Float32) : Float32 := if b < a then b else a
  let t : FRect := ⟨larger r.left s.left, larger r.top s.top, smaller r.right s.right, smaller r.bottom s.bottom⟩
  if t.left < t.right && t.top < t.bottom then some t else none

/-- The rectangle between two corners. -/
def FRect.of (p q : FPoint) : FRect :=
  let (l, r) := if q.x < p.x then (q.x, p.x) else (p.x, q.x)
  let (t, b) := if q.y < p.y then (q.y, p.y) else (p.y, q.y)
  ⟨l, t, r, b⟩

namespace Path

/-! ## Making paths -/

/-- What `SkPathBuilder` does with a step: a `move` takes the place of the one before it, and anything else that has no `move`
before it goes on from where the last part of the path began. A conic whose weight makes it something simpler becomes that. -/
def step (verbs : Array Verb) (v : Verb) : Array Verb :=
  let steps : Array Verb := match v with
    | .conic p₁ p₂ w =>
      if w ≤ 0 then #[.line p₂] else if w == 1 then #[.quad p₁ p₂] else if w.isFinite then #[v] else #[.line p₁, .line p₂]
    | v => #[v]
  match v, verbs.back? with
  | .move _, some (.move _) => verbs.pop.push v
  | .move _, _ => verbs.push v
  | .close, none | .close, some .close => verbs
  | _, none => verbs.push (.move ⟨0, 0⟩) ++ steps
  | _, some .close =>
    let start := verbs.foldl (init := ⟨0, 0⟩) fun start v => match v with
      | .move p => p
      | _ => start
    verbs.push (.move start) ++ steps
  | _, _ => verbs ++ steps

/-- The path that some calls of `SkPathBuilder` make. -/
def ofSteps (steps : List Verb) (rule : FillRule := .nonzero) : Path :=
  ⟨(steps.foldl step #[]).toList, rule⟩

/-- The path with every point (x, y) at (x · scale + dx, y + dy). -/
def place (p : Path) (scale dx dy : Float32) : Path :=
  let move (q : FPoint) : FPoint := ⟨q.x * scale + dx, q.y + dy⟩
  { p with
    verbs := p.verbs.map fun
      | .move q => .move (move q)
      | .line q => .line (move q)
      | .quad q r => .quad (move q) (move r)
      | .conic q r w => .conic (move q) (move r) w
      | .cubic q r s => .cubic (move q) (move r) (move s)
      | .close => .close }

/-! ## The segments of a path -/



/-- `SkPathEdgeIter`: the segments of some steps, with a line that closes each part of the path. `start` is where the part
began, `here` where the last segment ended, and `isOpen` says that there is one that is not closed yet. -/
def segmentsFrom (start here : FPoint) (isOpen : Bool) : List Verb → List Segment
  | [] => if isOpen then [.line here start] else []
  | .move p :: vs => if isOpen then .line here start :: segmentsFrom p p false vs else segmentsFrom p p false vs
  | .close :: vs => if isOpen then .line here start :: segmentsFrom start here false vs else segmentsFrom start here false vs
  | .line p :: vs => .line here p :: segmentsFrom start p true vs
  | .quad p₁ p₂ :: vs => .quad ⟨here, p₁, p₂⟩ :: segmentsFrom start p₂ true vs
  | .conic p₁ p₂ w :: vs => .conic ⟨here, p₁, p₂, w⟩ :: segmentsFrom start p₂ true vs
  | .cubic p₁ p₂ p₃ :: vs => .cubic ⟨here, p₁, p₂, p₃⟩ :: segmentsFrom start p₃ true vs

def segments (p : Path) : List Segment :=
  segmentsFrom ⟨0, 0⟩ ⟨0, 0⟩ false p.verbs

def points (p : Path) : List FPoint :=
  p.verbs.flatMap Verb.points

/-- Whether all steps but `move` and `close` are lines. -/
def isPolygon (p : Path) : Bool :=
  p.verbs.all fun
    | .quad .. | .conic .. | .cubic .. => false
    | _ => true

/-! ## Bounds -/

/-- `SkPathPriv::TrimmedBounds`: the smallest rectangle around the points, a last `move` aside. Nothing if a coordinate is not
finite: Skia draws no such path. -/
def bounds (p : Path) : Option FRect :=
  let points := p.points
  if points.all FPoint.isFinite then
    let points := match p.verbs.getLast? with
      | some (.move _) => if p.verbs.length == 1 then points else points.dropLast
      | _ => points
    match points with
    | [] => some ⟨0, 0, 0, 0⟩
    | p :: ps =>
      some (ps.foldl (init := ⟨p.x, p.y, p.x, p.y⟩) fun r p =>
        ⟨if p.x < r.left then p.x else r.left, if p.y < r.top then p.y else r.top,
          if r.right < p.x then p.x else r.right, if r.bottom < p.y then p.y else r.bottom⟩)
  else none

/-! ## Convexity -/

/-- `IsConcaveBySign`: whether the directions along the points change their signs more often than a convex path's do. -/
def turnsTooOften (points : List FPoint) : Bool :=
  match points with
  | p :: _ :: _ :: _ :: _ =>
    let rec go (here : FPoint) (lastX lastY : Option Bool) (changesX changesY : Nat) : List FPoint → Bool
      | [] => false
      | q :: qs =>
        let v := q - here
        if v.x == 0 && v.y == 0 then go q lastX lastY changesX changesY qs
        else if !v.isFinite then true
        else
          let left := some (decide (v.x < 0))
          let up := some (decide (v.y < 0))
          let changesX := if left == lastX then changesX else changesX + 1
          let changesY := if up == lastY then changesY else changesY + 1
          if 3 < changesX || 3 < changesY then true else go q left up changesX changesY qs
    go p none none 0 0 (points.tail ++ [p])
  | _ => false

/-- Where a walk along a path's points is that looks for a turn the other way (`Convexicator`). -/
structure Turns where
  start : FPoint := ⟨0, 0⟩
  first : FPoint := ⟨0, 0⟩
  here : FPoint := ⟨0, 0⟩
  last : FPoint := ⟨0, 0⟩
  /-- Whether the path turned to the right (its product was positive) when it turned first. -/
  right : Option Bool := none
  reversals : Nat := 0

/-- `Convexicator::addVec`: the walk after another direction, or nothing if the path is not convex. -/
def Turns.go (t : Turns) (v : FPoint) : Option Turns :=
  let cross := t.last.cross v
  if !cross.isFinite then none
  else if cross == 0 then
    -- a path may go back on itself twice
    if t.last.dot v < 0 then
      if 2 ≤ t.reversals then none else some { t with last := v, reversals := t.reversals + 1 }
    else some t
  else
    let right := decide (0 < cross)
    match t.right with
    | none => some { t with right := some right, last := v }
    | some r => if r == right then some { t with last := v } else none

/-- `Convexicator::addPt`. -/
def Turns.add (t : Turns) (p : FPoint) : Option Turns :=
  if t.here == p then some t
  else
    let v := p - t.here
    if t.start == t.here && t.right.isNone && t.last == ⟨0, 0⟩ then some { t with last := v, first := v, here := p }
    else (t.go v).map ({ · with here := p })

/-- `Convexicator::close`. -/
def Turns.close (t : Turns) : Option Turns :=
  (t.add t.start).bind fun t => t.go t.first

/-- `SkPathPriv::ComputeConvexity`: whether the path has one part, which turns only one way. This is what Skia asks, not
geometry: a path can be convex and not be called so. -/
def isConvex (p : Path) : Bool :=
  let verbs := (p.verbs.reverse.dropWhile fun | .move _ => true | _ => false).reverse
  if turnsTooOften (verbs.flatMap Verb.points) then false
  else
    let rec before (t : Turns) : List Verb → Bool
      | [] => true
      | .move q :: vs => before { t with start := q, here := q, right := none } vs
      | vs => inside t vs
    before {} verbs
where
  /-- In the first part. -/
  inside (t : Turns) : List Verb → Bool
    | [] => t.close.isSome
    | .move _ :: vs | .close :: vs => t.close.isSome && vs.all fun | .move _ => true | _ => false
    | v :: vs => match v.points.foldlM Turns.add t with
      | some t => inside t vs
      | none => false

/-! ## Rectangles -/

/-- The directions of a side: whether it is horizontal, and whether it goes right or down (`rect_make_dir`). -/
def direction (v : FPoint) : Bool × Bool := (v.x != 0, decide (0 < v.x) || decide (0 < v.y))

/-- Whether two sides go opposite ways. -/
def opposite (a b : Bool × Bool) : Bool := a.1 == b.1 && a.2 != b.2

/-- Where the search for a rectangle is (`SkPathPriv::IsRectContour`). -/
structure Corners where
  /-- The directions of the sides so far, the last one first. -/
  sides : List (Bool × Bool) := []
  /-- Where the last side began. -/
  here : FPoint := ⟨0, 0⟩
  first : FPoint := ⟨0, 0⟩
  last : FPoint := ⟨0, 0⟩
  firstCorner : FPoint := ⟨0, 0⟩
  thirdCorner : FPoint := ⟨0, 0⟩
  closedOrMoved : Bool := false
  closed : Bool := false

/-- A line to `p`, or the one that closes the path. -/
def Corners.line (c : Corners) (p : FPoint) (closes : Bool) : Option Corners :=
  let v := p - c.here
  if (v.x != 0 && v.y != 0) || !v.isFinite then none
  else if c.here == p then some c
  else
    let d := direction v
    match c.sides.head? with
    | none => some { c with sides := [d], closedOrMoved := false, here := p }
    | some e =>
      if c.closedOrMoved then none
      else if c.closed && c.sides.getLast? == some d then some c
      else
        let c := { c with closedOrMoved := c.closed }
        if e == d then some { c with here := p, thirdCorner := if c.sides.length == 3 && !closes then p else c.thirdCorner }
        else match c.sides with
          | [_] => some { c with sides := d :: c.sides, firstCorner := c.here, here := p }
          | [_, a] => if opposite a d then some { c with sides := d :: c.sides, thirdCorner := p, here := p } else none
          | [_, b, _] => if opposite b d then some { c with sides := d :: c.sides, here := p } else none
          | _ => none

/-- Whether two points are on one horizontal or vertical line. -/
def inLine (p q : FPoint) : Bool := (p.x - q.x) == 0 || (p.y - q.y) == 0

/-- A step of the path. -/
def Corners.step (c : Corners) : Verb → Option Corners
  | .move p =>
    if c.sides.isEmpty then some { c with first := p, here := p, closedOrMoved := true }
    else if inLine c.first c.last then some { c with here := p, closedOrMoved := true }
    else none
  | .line p => { c with last := p }.line p false
  | .close => { c with closed := true }.line c.first true
  | _ => none



/-- `SkPathRaw::isRect`: the rectangle that the path is, if it is one. -/
def rect? (p : Path) : Option FRect :=
  if p.isPolygon && 4 ≤ p.points.length && 4 ≤ p.verbs.length then
    match p.verbs.foldlM Corners.step {} with
    | some c =>
      if (c.sides.length == 3 || c.sides.length == 4) && inLine c.first c.last then some (.of c.firstCorner c.thirdCorner)
      else none
    | none => none
  else none

end Path

end Raster.Skia
