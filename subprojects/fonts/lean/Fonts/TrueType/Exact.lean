import Fonts.TrueType.Glyph
import Fonts.Variations.Metrics
import Fonts.Variations.Tuple

/-!
# TrueType glyphs, exactly

What `glyf`, `gvar` and the metrics of a font say a glyph is at an instance: coordinates are rational numbers in units
of the font, and nothing is rounded. An engine rounds along the way, so what it makes of the same tables is another function.
-/

namespace Fonts.TrueType

/-! ## Deltas -/

/-- The delta that a point without one gets in one direction, from the nearest points before and after it that have one, each with its
coordinate and its delta (`gvar#inferred-deltas-for-un-referenced-point-numbers`). -/
def inferredDelta (before after : Int × Int) (coord : Int) : Rat :=
  if before.1 = after.1 then if before.2 = after.2 then before.2 else 0
  else
    let (low, high) := if before.1 < after.1 then (before, after) else (after, before)
    if coord ≤ low.1 then low.2
    else if coord ≥ high.1 then high.2
    else low.2 + ((coord - low.1 : Int) : Rat) / (high.1 - low.1 : Int) * (high.2 - low.2 : Int)

/-- The deltas of all points in one direction: `explicit` for those that have one, and what follows from them for the
others of their contour. `ends` are the last points of the contours. -/
def inferDeltas (ends : Array Nat) (coords : Array Int) (explicit : Array (Option Int)) : Array Rat := Id.run do
  let mut deltas : Array Rat := explicit.map fun d => (d.getD 0 : Int)
  let mut first := 0
  for last in ends do
    let touched := (Array.range (last + 1 - first)).filterMap fun k =>
      (explicit[first + k]?.join).map fun d => (first + k, coords[first + k]!, d)
    if let (some lowest, some highest) := (touched[0]?, touched.back?) then
      -- how many points with a delta are behind
      let mut passed := 0
      for p in [first : last + 1] do
        if (touched[passed]?.map (·.1)) = some p then passed := passed + 1
        else
          let before := if passed = 0 then highest else touched[passed - 1]!
          let after := (touched[passed]?).getD lowest
          deltas := deltas.set! p (inferredDelta before.2 after.2 coords[p]!)
    first := last + 1
  return deltas

/-- What the variations of a glyph move its points by at an instance: `xs` and `ys` are the coordinates of the points,
the phantom points last. Points without deltas follow the others of their contour in a simple glyph, whose contours
end at `ends`; the components of a composite glyph do not, which has no such ends. It takes some `work`, and gives what is left of
it: each region is looked at for each axis, and has something for each point. -/
def glyphDeltas (variations : Array TupleVariation) (instance_ : Array Int) (ends : Array Nat) (xs ys : Array Int) (work : Nat)
    (mostBits : Nat := mostBits) : Read (Array (Rat × Rat) × Nat) := do
  let mut work := work
  let mut sum : Array (Rat × Rat) := xs.map fun _ => (0, 0)
  for v in variations do
    let region ← v.region
    work ← spend work (region.size + xs.size)
    let scalar ← readScalar region.toList instance_.toList mostBits
    if scalar = 0 then continue
    let (points, deltas) ← v.deltas xs.size 2
    work ← spend work (2 * deltas[0]!.size)
    let all (coords deltas : Array Int) : Array Rat := match points with
      | none => deltas.map fun (d : Int) => (d : Rat)
      | some points => Id.run do
        let mut explicit : Array (Option Int) := coords.map fun _ => none
        for p in points, d in deltas do
          if p < explicit.size then explicit := explicit.set! p (some (explicit[p]!.getD 0 + d))
        return inferDeltas ends coords explicit
    let dx := all xs deltas[0]!
    let dy := all ys deltas[1]!
    sum ← sum.mapIdxM fun k (x, y) => do
      return (← bounded mostBits (x + scalar * dx[k]!), ← bounded mostBits (y + scalar * dy[k]!))
  return (sum, work)

/-! ## Glyphs -/

/-- What the glyphs of a font are read from, and the instance: normalized coordinates in 1/16384, none of them for the
default. -/
structure Source where
  glyphs : Glyphs
  horizontal : Metrics
  vertical? : Option Metrics
  variations? : Option GlyphVariations
  instance_ : Array Int
  /-- How long a number can get. -/
  mostBits : Nat := mostBits
deriving Inhabited

/-- A glyph in units of the font. -/
structure ExactGlyph where
  outline : Outline Rat := {}
  /-- The phantom points: where the glyph starts and where the next one does, horizontally and then vertically. -/
  phantoms : Array (Rat × Rat)
deriving Inhabited

/-- A point of a glyph by its number: the phantom points come after the others. -/
def ExactGlyph.point? (g : ExactGlyph) (k : Nat) : Option (Rat × Rat) :=
  match g.outline.points[k]? with
  | some p => some (p.x, p.y)
  | none => g.phantoms[k - g.outline.points.size]?

namespace Source

/-- The phantom points of a glyph as its metrics give them. Without vertical metrics the vertical ones are at 0: what
they are then, the standard leaves open. -/
def phantoms (s : Source) (glyph : Nat) (xMin yMax : Int) : Read (Array (Int × Int)) := do
  let h ← s.horizontal.get glyph
  let x := xMin - h.bearing
  let vertical ← match s.vertical? with
    | some m =>
      let v ← m.get glyph
      let y := yMax + v.bearing
      pure #[(0, y), (0, y - v.advance)]
    | none => pure #[(0, 0), (0, 0)]
  return #[(x, 0), (x + h.advance, 0)] ++ vertical

/-- Points of a glyph and its phantom points, at the instance, and what is left of `work`. -/
def vary (s : Source) (glyph : Nat) (ends : Array Nat) (points : Array (Int × Int)) (work : Nat) :
    Read (Array (Rat × Rat) × Nat) := do
  let plain : Array (Rat × Rat) := points.map fun (x, y) => (x, y)
  let some v := s.variations? | return (plain, work)
  if s.instance_.all (· = 0) then return (plain, work)
  let b ← v.data glyph
  let work ← spend work b.size
  let (deltas, work) ← glyphDeltas (← v.read b) s.instance_ ends (points.map (·.1)) (points.map (·.2)) work s.mostBits
  return (plain.mapIdx fun k (x, y) => (x + deltas[k]!.1, y + deltas[k]!.2), work)

/-- A component where the composite glyph wants it: `whole` is that glyph so far, and `offset` is where the instance has the
component, if the font gives an offset. -/
def place (c : Component) (offset : Rat × Rat) (whole part : ExactGlyph) (mostBits : Nat := Fonts.mostBits) : Read (Outline Rat) := do
  let unit (x : Int) : Rat := mkRat x 0x4000
  let turn (x y : Rat) : Rat × Rat :=
    (unit c.xscale * x + unit c.scale10 * y, unit c.scale01 * x + unit c.yscale * y)
  let (dx, dy) ← match c.placement with
    | .offset .. =>
      -- with both flags it is as with none, which is not to scale (`glyf#composite-glyph-description:7`)
      pure (if c.scaledComponentOffset ∧ !c.unscaledComponentOffset then turn offset.1 offset.2 else offset)
    | .points inParent inChild =>
      match whole.point? inParent, part.point? inChild with
      | some p, some q =>
        let q := turn q.1 q.2
        pure (p.1 - q.1, p.2 - q.2)
      | _, _ => throw "a component is placed by a point that is not there"
  let points ← part.outline.points.mapM fun p => do
    let (x, y) := turn p.x p.y
    return { p with x := ← bounded mostBits (x + dx), y := ← bounded mostBits (y + dy) }
  return { part.outline with points }

/-- Whether a component is turned: the x axis does not stay where it is, or both axes point the other way. -/
def isTurned (c : Component) : Bool := c.scale01 ≠ 0 ∨ c.xscale < 0 ∧ c.yscale < 0

/-- The glyph, and what is left of `work`, which counts numbers that are read and computed: 1 for a glyph and for each point that is read,
what its variations take, and 8 for each point of a component when it is placed. `nesting` is how many glyphs can still be inside of each
other, and `parents` are those around this one: none of them is inside of itself (`glyf#composite-glyph-description:2`). -/
def glyph (s : Source) : (nesting : Nat) → (parents : List Nat) → (glyph work : Nat) → Read (ExactGlyph × Nat)
  | 0, _, _, _ => .error (.limit "composite glyphs inside of each other")
  | nesting + 1, parents, glyph, work => do
    let work ← spend work 1
    if parents.contains glyph then throw "a composite glyph inside of itself"
    match ← s.glyphs.get glyph with
    | none =>
      let (phantoms, work) ← s.vary glyph #[] (← s.phantoms glyph 0 0) work
      return ({ phantoms }, work)
    | some ⟨header, shape, _⟩ =>
      let own ← s.phantoms glyph header.xMin header.yMax
      match shape with
      | .simple g =>
        let n := g.points.size
        let work ← spend work n
        let (points, work) ← s.vary glyph g.endPtsOfContours (g.points.map (fun p => (p.x, p.y)) ++ own) work
        return ({
          outline := {
            points := g.points.mapIdx fun k p =>
              { x := points[k]!.1, y := points[k]!.2, kind := if p.onCurve then .on else .quadratic }
            ends := g.endPtsOfContours }
          phantoms := points.extract n (n + 4) }, work)
      | .composite g =>
        -- the numbers of points are those of the components (`gvar#point-numbers-and-processing-for-composite-glyphs`)
        let offsets := g.components.map fun c => match c.placement with
          | .offset x y => (x, y)
          | .points .. => (0, 0)
        let (moved, work) ← s.vary glyph #[] (offsets ++ own) work
        let n := offsets.size
        -- the first two phantom points move across only, and the other two up and down only
        -- (`gvar#point-numbers-and-processing-for-composite-glyphs`)
        let phantoms := own.mapIdx fun k (x, y) => if k < 2 then (moved[n + k]!.1, (y : Rat)) else ((x : Rat), moved[n + k]!.2)
        let mut whole : ExactGlyph := { phantoms }
        let mut work := work
        for h : k in [0:g.components.size] do
          let c := g.components[k]
          -- the text leaves open what USE_MY_METRICS does with a component that is turned
          if c.useMyMetrics ∧ isTurned c then throw "the metrics of a component that is turned"
          let (part, left) ← s.glyph nesting (glyph :: parents) c.glyph work
          work ← spend left (8 * part.outline.points.size)
          let placed ← place c moved[k]! whole part s.mostBits
          -- apart, so that nothing else holds the arrays while they grow
          let { outline, phantoms } := whole
          whole := { outline := outline.append placed, phantoms := if c.useMyMetrics then part.phantoms else phantoms }
        return (whole, work)

/-- The same font without the variations of its glyphs. -/
def withoutVariations (s : Source) : Source := { s with variations? := none }

/-- What reads the glyphs of a font gives at its default instance what it gives for the font without variations: the same glyph, or
the same reason why there is none. -/
def IsPlainAtDefault (glyph : Source → Nat → List Nat → Nat → Nat → Read (ExactGlyph × Nat)) : Prop :=
  ∀ s : Source, s.instance_.all (· = 0) = true → ∀ nesting, glyph s nesting = glyph s.withoutVariations nesting

/-- spec 064 FR3: a glyph at the default instance is the glyph without its variations, whatever its deltas are. A `gvar` that does not
fit to the font is refused before, at every instance (`Font.glyphVariations?`, FR1). -/
theorem glyph_default : IsPlainAtDefault glyph := by
  intro s h nesting
  have vary : s.vary = s.withoutVariations.vary := by
    funext glyph ends points work
    unfold Source.vary withoutVariations
    cases s.variations? <;> simp only [h, ite_true]
  induction nesting with
  | zero => funext parents glyph work; unfold Source.glyph; rfl
  | succ nesting ih =>
    funext parents glyph work
    unfold Source.glyph
    rw [ih, vary]
    rfl

end Source

end Fonts.TrueType
