import Fonts.Glyph
import Fonts.Variations.Test

/-!
# Small TrueType fonts, in the kernel

Whole font files of a few hundred bytes, and what their glyphs are: contours, what varies, and how the parts of a glyph are
placed, whose metrics they have, and which ones are refused.
-/

namespace Fonts.TrueType.Test

open Fonts.FileTest Fonts.VariationsTest

/-- What a glyph of a font is, with values for its axes in whole units. -/
def outline (data : ByteArray) (values : List (String × Int)) (glyph : Nat) : Option (Outline Rat) := Except.toOption do
  let f ← Font.ofFile data
  f.outline (← f.instance (values.map fun (tag, value) => (.of tag, value * 0x10000))) glyph

/-- Three glyphs: none, a triangle with a side that bends, and the triangle beside itself at half its size. The font has
an axis from 0 to 100 that makes the triangle wider by 40. -/
def triangles : ByteArray :=
  let triangle : List UInt8 := words [1, 0, 0, 100, 200, 2, 0] ++ [0x31, 0x33, 0x26, 100, 50, 200]
  let pair := words [-1, 0, 0, 150, 200, 0x23, 1, 0, 0, 0x0B, 1, 100, 10, 0x2000]
  -- the points 0 and 1 have deltas, and 2 has to follow them
  let wider : List UInt8 := words [1, 10, 8, 0xA000 - 0x10000, 0x4000] ++ [2, 1, 0, 1, 1, 0, 40, 0x81]
  fontFile 0x00010000 [
    ("fvar", axes 1),
    ("glyf", triangle ++ pair),
    ("gvar", words [1, 0, 1, 0, 0, 28, 3, 0, 0, 28, 0, 0, 9, 9] ++ wider),
    ("head", headTable 1000 150),
    ("hhea", words [1, 0, 800, -200, 0, 500, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3]),
    ("hmtx", words [500, 0, 120, 0, 170, 0]),
    ("loca", words [0, 0, 10, 24]),
    ("maxp", words [0, 0x5000, 3])]

/-- spec 064 FR2, FR24: contours with points on and off the curve, and a composite glyph with a component that is moved
and made smaller. -/
theorem triangles_outlines :
    outline triangles [] 0 = some {} ∧
    outline triangles [] 1 = some { points := #[⟨0, 0, .on⟩, ⟨100, 0, .on⟩, ⟨50, 200, .quadratic⟩], ends := #[2] } ∧
    outline triangles [] 2 = some {
      points := #[⟨0, 0, .on⟩, ⟨100, 0, .on⟩, ⟨50, 200, .quadratic⟩,
        ⟨100, 10, .on⟩, ⟨150, 10, .on⟩, ⟨125, 110, .quadratic⟩]
      ends := #[2, 5] } ∧
    outline triangles [] 3 = none := by
  decide +kernel

/-- spec 064 FR3, FR24: halfway along the axis the triangle is wider by half of 40, and the point without a delta goes
with the two that have one. A component is varied like the glyph it is. -/
theorem triangles_instance :
    outline triangles [("wght", 50)] 1 =
      some { points := #[⟨0, 0, .on⟩, ⟨120, 0, .on⟩, ⟨60, 200, .quadratic⟩], ends := #[2] } ∧
    outline triangles [("wght", 1000)] 2 = some {
      points := #[⟨0, 0, .on⟩, ⟨140, 0, .on⟩, ⟨70, 200, .quadratic⟩,
        ⟨100, 10, .on⟩, ⟨170, 10, .on⟩, ⟨135, 110, .quadratic⟩]
      ends := #[2, 5] } := by
  decide +kernel

/-! ## The deltas of points -/

/-- spec 064 FR3: the standard's example of two regions ("Interpolation Example"): where one axis is at 0.2 and the other one at
0.7, the deltas of the one region count 0.2 and those of the other 0.7. Coordinates count in tenths here. -/
theorem deltas_of_the_standard :
    let variation (peak xs ys : List Int) : TupleVariation := {
      peak := tuple peak, data := window (0x45 :: words xs ++ 0x45 :: words ys)
      shared := some none }
    let weight := variation [10, 0] [234, -26, -26, 234, 0, 209] [-135, -135, 175, 175, 0, 0]
    let width := variation [0, 10] [165, 20, 20, 165, 0, 187] [-2, -2, 2, 2, 0, 0]
    (glyphDeltas #[weight, width] #[2, 7] #[3] (.replicate 6 0) (.replicate 6 0) 100).toOption.map (·.1) =
      some #[(1623 / 10, -284 / 10), (88 / 10, -284 / 10), (88 / 10, 364 / 10), (1623 / 10, 364 / 10), (0, 0), (1727 / 10, 0)] := by
  decide +kernel

/-- spec 064 FR3: the deltas for y follow those for x in one sequence, so a run can have some of both. -/
theorem runs_of_x_and_y :
    let deltas (bytes : List UInt8) :=
      let v : TupleVariation := { peak := tuple [10], data := window bytes, shared := some none }
      (glyphDeltas #[v] #[10] #[0] (.replicate 2 0) (.replicate 2 0) 100).toOption.map (·.1)
    deltas [1, 40, 30, 1, 0xF8, 5] = some #[(40, -8), (30, 5)] ∧ deltas [3, 40, 30, 0xF8, 5] = some #[(40, -8), (30, 5)] ∧
    deltas [0, 40, 1, 30, 0xF8, 0, 5] = some #[(40, -8), (30, 5)] := by
  decide +kernel

/-- spec 064 FR3: a point without a delta, in the standard's example between the two that have one in x, and beyond the second one
in y; it is the same the other way round. Where both are at one place it has their delta if they have the same, and otherwise
none. -/
theorem inferred_deltas :
    inferredDelta (245, 28) (305, -42) 260 = 21 / 2 ∧ inferredDelta (305, -42) (245, 28) 260 = 21 / 2 ∧
    inferredDelta (10, -62) (20, -57) 30 = -57 ∧ inferredDelta (20, -57) (10, -62) 5 = -62 ∧
    inferredDelta (10, 7) (10, 7) 30 = 7 ∧ inferredDelta (10, 7) (10, 8) 30 = 0 := by
  decide +kernel

/-- spec 064 FR3: which points a point without a delta follows: the nearest ones before and after it in its own contour, also around
its end. One point with a delta moves its whole contour, and none leaves it where it is. -/
theorem inferred_deltas_of_contours :
    -- three contours of 4, 3 and 2 points
    inferDeltas #[3, 6, 8] #[0, 10, 20, 30, 0, 10, 20, 0, 10] #[some 8, none, some 4, none, none, some 5, none, none, none] =
      #[8, 6, 4, 4, 5, 5, 5, 0, 0] ∧
    inferDeltas #[3] #[10, 0, 20, 30] #[none, some 4, none, some 1] = #[3, 4, 2, 1] ∧
    -- a point that is in no contour, as the phantom points are, has only the delta that it is given
    inferDeltas #[1] #[0, 5, 9, 9] #[some 3, none, none, some 2] = #[3, 3, 0, 2] := by
  decide +kernel

/-! ## Descriptions of glyphs -/

/-- spec 064 FR2: a flag that stands for several points, coordinates of no byte, of one with its sign in the flag, and of two; and
descriptions that do not fit together. -/
theorem descriptions_of_glyphs :
    let read (numbers : List Int) (bytes : List UInt8) := do
      let some g ← TrueType.readGlyph (window (words numbers ++ bytes)) | throw "no glyph"
      let .simple g := g.shape | throw "no simple glyph"
      return (g.points.toList.map fun p => (p.x, p.y, p.onCurve), g.endPtsOfContours.toList)
    let header : List Int := [1, 0, 0, 100, 100]
    -- four points: the first two have one flag, both coordinates of one byte, the first positive and the second negative
    (read (header ++ [3, 0]) ([0x1F, 1, 0x30, 0x01] ++ [10, 20] ++ words [300] ++ [1, 2] ++ words [-7])).toOption =
      some ([(10, -1, true), (30, -3, true), (30, -3, false), (330, -10, true)], [3]) ∧
    fault (read [2, 0, 0, 9, 9, 3, 1, 0] [1, 1, 1, 1]) = some (.broken "a contour ends before it begins") ∧
    fault (read (header ++ [0, 0]) [0x39, 1]) = some (.broken "flags for more points than there are") ∧
    fault (read (header ++ [0, 0]) [0x01, 0, 0, 0]) = some (.broken "a read beyond the end") ∧
    -- without contours nothing has to follow the header, and without bytes there is no glyph
    (read [0, 0, 0, 0, 0] []).toOption = some ([], []) ∧ (TrueType.readGlyph .empty).toOption.map (·.isNone) = some true := by
  decide +kernel

/-- The outlines of that font at its default. -/
def trianglesSource : Source :=
  let read : Read Source := do
    let .trueType s ← (← Font.ofFile triangles).outlines #[0] | throw "no TrueType outlines"
    return s
  read.toOption.getD default

/-- spec 064 FR3: `glyph_default` refuses a reader that takes the instance one step beside the one it is asked for (spec 005
FR13). -/
theorem moved_glyph_is_wrong :
    ¬ Source.IsPlainAtDefault fun s => ({ s with instance_ := s.instance_.map (· + 1) } : Source).glyph := by
  intro h
  have h := congrArg (fun read => (read [] 1 10).toOption.map fun g => g.1.outline.points.toList.map (·.x))
    (h trianglesSource (by decide +kernel) 1)
  revert h
  decide +kernel

/-! ## Composite glyphs -/

/-- A font `glyf` with these glyphs, all of them with an advance of 100 and their left edge at 0, and other tables, which count in
place of its own when they have the same tag. -/
def font (glyphs : List (List UInt8)) (others : List (String × List UInt8) := []) (version : Nat := 0x00010000) : ByteArray :=
  let ends := glyphs.foldl (init := [0]) fun ends g => ends ++ [ends.getLast! + g.length / 2]
  let count := glyphs.length
  let tables := others ++ [
    ("glyf", glyphs.flatten),
    ("head", headTable 1000 100),
    ("hhea", words [1, 0, 800, -200, 0, 100, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, count]),
    ("hmtx", words ((List.range count).flatMap fun (k : Nat) => [(100 + k : Int), 0])),
    ("loca", words (ends.map Int.ofNat)),
    ("maxp", words [0, 0x5000, count])]
  fontFile version tables

/-- A triangle: (0, 0), (10, 0), (0, 20). -/
def triangle : List UInt8 := words [1, 0, 0, 10, 20, 2, 0] ++ [0x31, 0x33, 0x27, 10, 10, 20]

/-- A composite glyph of these components, each its flags, its glyph and the numbers after them. All but the last have
MORE_COMPONENTS, and all have words for arguments. -/
def composite (components : List (Nat × Nat × List Int)) : List UInt8 :=
  words [-1, 0, 0, 10, 20] ++ (components.zipIdx.flatMap fun ((flags, glyph, numbers), k) =>
    words ((((flags + 1 + if k + 1 < components.length then 0x20 else 0 : Nat) : Int)) :: (glyph : Int) :: numbers))

/-- The flags of components (`glyf`, "Component Glyph flags"). -/
def offsets := 0x0002
def oneScale := 0x0008
def twoScales := 0x0040
def fourScales := 0x0080
def useMyMetrics := 0x0200
def scaledOffset := 0x0800
def unscaledOffset := 0x1000

/-- What a glyph of a font is. -/
def get (data : ByteArray) (glyph : Nat) (instance_ : Coordinates := #[]) (options : OutlineOptions := {}) :
    Read (Outline Rat) := do
  (← Font.ofFile data).outline instance_ glyph options

def points (r : Read (Outline Rat)) : Option (List (Rat × Rat)) :=
  r.toOption.map fun o => o.points.toList.map fun p => (p.x, p.y)

/-- The glyph after the triangle, which has these components. -/
def made (components : List (Nat × Nat × List Int)) (glyph : Nat := 1) (options : OutlineOptions := {}) : Read (Outline Rat) :=
  get (font [triangle, composite components]) glyph #[] options

/-- spec 064 FR2: the three forms of scale: one number, one for each axis, and four. -/
theorem scales_of_components :
    points (made [(offsets, 0, [3, 4])]) = some [(3, 4), (13, 4), (3, 24)] ∧
    points (made [(offsets + oneScale, 0, [3, 4, 0x2000])]) = some [(3, 4), (8, 4), (3, 14)] ∧
    points (made [(offsets + twoScales, 0, [3, 4, 0x2000, -0x4000])]) = some [(3, 4), (8, 4), (3, -16)] ∧
    -- a quarter turn
    points (made [(offsets + fourScales, 0, [3, 4, 0, 0x4000, -0x4000, 0])]) = some [(3, 4), (3, 14), (-17, 4)] := by
  decide +kernel

/-- spec 064 FR2: offsets are scaled with the component or not. Both flags at once are invalid, and mean what neither does. -/
theorem offsets_of_components :
    points (made [(offsets + oneScale + scaledOffset, 0, [3, 4, 0x2000])]) = some [(3/2, 2), (13/2, 2), (3/2, 12)] ∧
    points (made [(offsets + oneScale + unscaledOffset, 0, [3, 4, 0x2000])]) = some [(3, 4), (8, 4), (3, 14)] ∧
    points (made [(offsets + oneScale + scaledOffset + unscaledOffset, 0, [3, 4, 0x2000])]) =
      some [(3, 4), (8, 4), (3, 14)] := by
  decide +kernel

/-- spec 064 FR2: a component can be placed by two points that come to lie on each other: one of the glyph so far and one of its
own. The four phantom points have the numbers after the others in both. -/
theorem components_by_points :
    -- the point 0 of the second triangle comes to the point 2 of the first one
    points (made [(offsets, 0, [0, 0]), (0, 0, [2, 0])]) = some [(0, 0), (10, 0), (0, 20), (0, 20), (10, 20), (0, 40)] ∧
    -- the point 1 of the component comes to where the next glyph starts, at 101
    points (made [(offsets, 0, [0, 0]), (0, 0, [4, 1])]) = some [(0, 0), (10, 0), (0, 20), (91, 0), (101, 0), (91, 20)] ∧
    -- where the component's next glyph would start, at 100, comes to the point 1
    points (made [(offsets, 0, [0, 0]), (0, 0, [1, 4])]) = some [(0, 0), (10, 0), (0, 20), (-90, 0), (-80, 0), (-90, 20)] ∧
    fault (made [(offsets, 0, [0, 0]), (0, 0, [7, 0])]) = some (.broken "a component is placed by a point that is not there") := by
  decide +kernel

/-- spec 064 FR2: with USE_MY_METRICS a glyph has the phantom points of the component. By the metrics of the glyph the next one
starts at 101, and by those of the component at 100. -/
theorem metrics_of_a_component :
    points (made [(offsets, 0, [0, 0]), (0, 0, [4, 1])]) = some [(0, 0), (10, 0), (0, 20), (91, 0), (101, 0), (91, 20)] ∧
    points (made [(offsets + useMyMetrics, 0, [0, 0]), (0, 0, [4, 1])]) =
      some [(0, 0), (10, 0), (0, 20), (90, 0), (100, 0), (90, 20)] := by
  decide +kernel

/-- spec 064 FR2: of two components with USE_MY_METRICS "the last component" counts (`glyf`). The glyph 0 has an advance of 100, and the
glyph 1 one of 101. -/
theorem metrics_of_the_last_component :
    let get (first second : Nat) := points (get (font [triangle, triangle, composite [
      (offsets + useMyMetrics, first, [0, 0]), (offsets + useMyMetrics, second, [0, 0]), (0, 0, [7, 0])]]) 2)
    (get 0 1).map (·.drop 6) = some [(101, 0), (111, 0), (101, 20)] ∧
    (get 1 0).map (·.drop 6) = some [(100, 0), (110, 0), (100, 20)] := by
  decide +kernel

/-- spec 064 FR2: a component is scaled before it is placed by one of its own phantom points: at half its size its next glyph would
start at 50. -/
theorem phantom_points_that_are_scaled :
    points (made [(offsets, 0, [0, 0]), (oneScale, 0, [1, 4, 0x2000])]) =
      some [(0, 0), (10, 0), (0, 20), (-40, 0), (-35, 0), (-40, 10)] := by
  decide +kernel

/-- Vertical metrics for two glyphs: an advance of 300, and 7 from the top to where the glyph begins. -/
def vertical : List (String × List UInt8) := [("vhea", metricsHeader 2), ("vmtx", words [300, 7, 300, 7])]

/-- spec 064 FR2, FR14: the glyph begins 7 above its highest point, at 27, and the next one 300 below that. -/
theorem vertical_phantom_points :
    let get (parent : Nat) := points (get (font [triangle, composite [(offsets, 0, [0, 0]), (0, 0, [parent, 0])]] vertical) 1)
    (get 5).map (·.drop 3) = some [(0, 27), (10, 27), (0, 47)] ∧ (get 6).map (·.drop 3) = some [(0, -273), (10, -273), (0, -253)] := by
  decide +kernel

/-- spec 064 FR2: what the vertical phantom points of a font without vertical metrics are, the standard leaves open: they are at 0. -/
theorem phantom_points_without_vertical_metrics :
    ∀ point ∈ [5, 6], points (made [(offsets, 0, [0, 0]), (0, 0, [point, 2])]) =
      some [(0, 0), (10, 0), (0, 20), (0, -20), (10, -20), (0, 0)] := by
  decide +kernel

/-- spec 064 FR2: a composite glyph has instructions when its last component says so, whatever the others say. -/
theorem instructions_of_composites :
    let read (first last : Nat) (after : List UInt8) := do
      let glyph := words [-1, 0, 0, 10, 20, 0x0022 + first, 0, 0, 0x0002 + last, 0, 0] ++ after
      let some g ← readGlyph (window glyph) | throw "no glyph"
      let .composite g := g.shape | throw "no composite glyph"
      return (g.components.size, g.instructions.toByteArray.data.toList)
    (read 0 0x0100 [0, 2, 7, 8]).toOption = some (2, [7, 8]) ∧ (read 0x0100 0 [0, 2, 7, 8]).toOption = some (2, []) ∧
    fault (read 0 0x0100 [0, 2, 7]) = some (.broken "a part reaches beyond the end") := by
  decide +kernel

/-- spec 064 FR2, FR14: a glyph is moved until its lowest x is its left side bearing, here 4, and its phantom points go with it. -/
theorem left_bearings :
    let get (components : List (Nat × Nat × List Int)) (glyph : Nat) := points
      (get (font [triangle, composite components] [("hmtx", words [100, 4, 101, 4])]) glyph)
    get [] 0 = some [(4, 0), (14, 0), (4, 20)] ∧
    get [(offsets, 0, [0, 0]), (0, 0, [4, 1])] 1 = some [(4, 0), (14, 0), (4, 20), (91, 0), (101, 0), (91, 20)] := by
  decide +kernel

/-- spec 064 FR2: USE_MY_METRICS is "undefined" for a component that is turned, so it is refused. One that is only mirrored has not
been turned. -/
theorem metrics_of_a_turned_component :
    points (made [(offsets + useMyMetrics + twoScales, 0, [0, 0, -0x4000, 0x4000])]) = some [(0, 0), (-10, 0), (0, 20)] ∧
    ∀ scale ∈ [[0, 0x4000, -0x4000, 0], [-0x4000, 0, 0, -0x4000], [0x4000, 1, 0, 0x4000]],
      fault (made [(offsets + useMyMetrics + fourScales, 0, [0, 0] ++ scale)]) =
        some (.broken "the metrics of a component that is turned") := by
  decide +kernel

/-- spec 064 FR3: the phantom points of a composite glyph vary too, the first two across only: their y does not count (`gvar`, "the
net X delta adjustments, and ignore Y deltas"). A component that is placed by such a point goes with it. -/
theorem phantom_points_of_composites :
    -- deltas of 40 across and 7 up for the point 3 of the glyph 1: two components, and where the next glyph starts
    let deltas : List UInt8 := words [1, 10, 7, 0xA000 - 0x10000, 0x4000] ++ [1, 0, 3, 0, 40, 0, 7, 0]
    let data := font [triangle, composite [(offsets, 0, [0, 0]), (0, 0, [4, 1])]] [
      ("fvar", axes 1),
      ("gvar", words [1, 0, 1, 0, 0, 26, 2, 0, 0, 26, 0, 0, 9] ++ deltas)]
    points (get data 1) = some [(0, 0), (10, 0), (0, 20), (91, 0), (101, 0), (91, 20)] ∧
    points (get data 1 #[0x2000]) = some [(0, 0), (10, 0), (0, 20), (111, 0), (121, 0), (111, 20)] ∧
    points (get data 1 #[0x4000]) = some [(0, 0), (10, 0), (0, 20), (131, 0), (141, 0), (131, 20)] := by
  decide +kernel

/-- spec 064 FR3: the vertical phantom points of a composite glyph vary up and down only ("For AH and TSB points, apply the net Y
delta adjustments, and ignore X deltas"). -/
theorem vertical_phantom_points_of_composites :
    let deltas : List UInt8 := words [1, 10, 7, 0xA000 - 0x10000, 0x4000] ++ [1, 0, 4, 0, 40, 0, 7, 0]
    let data := font [triangle, composite [(offsets, 0, [0, 0]), (0, 0, [5, 0])]] ([
      ("fvar", axes 1),
      ("gvar", words [1, 0, 1, 0, 0, 26, 2, 0, 0, 26, 0, 0, 9] ++ deltas)] ++ vertical)
    (points (get data 1)).map (·.drop 3) = some [(0, 27), (10, 27), (0, 47)] ∧
    (points (get data 1 #[0x4000])).map (·.drop 3) = some [(0, 34), (10, 34), (0, 54)] := by
  decide +kernel

/-- spec 064 FR3: deltas that have no points of their own, when there are none that several share, are for all points. -/
theorem deltas_without_points :
    let data (index : Int) (deltas : List UInt8) : List (String × List UInt8) := [("fvar", axes 1),
      ("gvar", words [1, 0, 1, 0, 0, 24, 1, 0, 0, 24, 0, 11] ++ words [1, 10, 12, index, 0x4000] ++ deltas)]
    let get (index : Int) (deltas : List UInt8) := points (get (font [triangle] (data index deltas)) 0 #[0x4000])
    -- 5 across for each of the three points
    get (0x8000 - 0x10000) [2, 5, 5, 5, 0x83, 0x86, 0, 0, 0, 0, 0, 0] = some [(5, 0), (15, 0), (5, 20)] ∧
    -- the same with a list of its own, for the point 1
    get (0xA000 - 0x10000) [1, 0, 1, 0, 5, 0x80, 0, 0, 0, 0, 0, 0] = some [(5, 0), (15, 0), (5, 20)] := by
  decide +kernel

/-- spec 064 FR3: a point that is named twice gets both of its deltas ("applied cumulatively to the given point"). -/
theorem points_that_are_named_twice :
    let v : TupleVariation := { peak := tuple [10], data := window [2, 1, 1, 0, 3, 3, 4, 5, 6], shared := none }
    (glyphDeltas #[v] #[10] #[] (.replicate 3 0) (.replicate 3 0) 100).toOption.map (·.1) = some #[(0, 0), (7, 11), (0, 0)] := by
  decide +kernel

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

/-! ## Tables that need each other -/

/-- spec 064 FR1: of `glyf` and `CFF ` in one font its version says which one counts, and one that is alone counts whatever the
version is. -/
theorem outlines_by_the_version :
    let get (others : List (String × List UInt8)) (version : String) :=
      get (font [triangle] others (if version = "1.0" then 0x00010000 else (Tag.of version).code)) 0
    let all := some [(0, 0), (10, 0), (0, 20)]
    points (get [("CFF ", [])] "1.0") = all ∧ points (get [("CFF ", [])] "true") = all ∧ points (get [] "OTTO") = all ∧
    fault (get [("CFF ", [])] "OTTO") = some (.broken "a read beyond the end") := by
  decide +kernel

/-- Tables without any variations, for so many axes and glyphs. -/
def gvar (axisCount glyphCount : Int) : String × List UInt8 := ("gvar", words ([1, 0, axisCount, 0, 0, 22 + 2 * glyphCount,
  glyphCount, 0, 0, 22 + 2 * glyphCount] ++ List.replicate (glyphCount.toNat + 1) 0))
def avar (axisCount : Int) : String × List UInt8 := ("avar", words ([1, 0, 0, axisCount] ++ List.replicate axisCount.toNat 0))

/-- Why the triangle of a font with some more tables has no outline. -/
def refused (others : List (String × List UInt8)) : Option Fault := fault do
  let f ← Font.ofFile (font [triangle] others)
  f.outline (← f.instance []) 0

/-- spec 064 FR1, FR3: `gvar` and `avar` have as many axes as `fvar`, and `gvar` as many glyphs as `maxp`. -/
theorem outlines_and_axes_agree :
    refused [("fvar", axes 2), avar 2, gvar 2 1] = none ∧ refused [("fvar", axes 2), gvar 1 1] = some otherAxes ∧
    refused [("fvar", axes 2), avar 3] = some otherAxes ∧
    refused [("fvar", axes 2), gvar 2 2] = some (.broken "gvar has another number of glyphs than maxp") := by
  decide +kernel

/-- spec 064 FR1: a font whose `fvar` has a major version that is not known has no outlines at any instance. -/
theorem unknown_fvar :
    refused [("fvar", words [2] ++ (axes 1).drop 2)] = some (.broken "an unknown version of fvar") ∧
    fault (get (font [triangle] [("fvar", words [2] ++ (axes 1).drop 2), gvar 1 1]) 0) =
      some (.broken "an unknown version of fvar") := by
  decide +kernel

/-- spec 064 FR3: "If axisCount is zero, then the font is not functional as a variable font", and what is about variations "is
ignored". It is in a font without `fvar`, too. -/
theorem variations_without_axes :
    refused [("fvar", axes 0), avar 3, gvar 1 2] = none ∧ refused [avar 3, gvar 1 2] = none := by
  decide +kernel

/-! ## What is refused, and why -/

/-- spec 064 FR1, FR10: what is wrong with `loca`, and which glyphs a font has. One of bitmaps alone has empty ones. -/
theorem faults_of_locations :
    let get (others : List (String × List UInt8)) (glyph : Nat) := get (font [triangle, triangle] others) glyph
    -- the format of `loca`, which is the last number of `head` but one
    let head (format : Int) := ("head", (headTable 1000 100).take 50 ++ words [format, 0])
    let all := some [(0, 0), (10, 0), (0, 20)]
    points (get [head 0] 1) = all ∧ points (get [head 1, ("loca", long 0 ++ long 20 ++ long 40)] 1) = all ∧
    fault (get [head 2] 1) = some (.broken "an unknown format of loca") ∧
    fault (get [("loca", words [0, 20, 10])] 1) = some (.broken "the locations of glyphs are not in order") ∧
    fault (get [] 2) = some (.broken "an index beyond the end of an array") ∧
    let drawn (tables : List (String × List UInt8)) (glyph : Nat) := do
      (← Font.ofFile (fontFile 0x00010000 (("maxp", words [0, 0x5000, 2]) :: tables))).outline #[] glyph
    fault (drawn [("glyf", triangle)] 0) = some (.broken "no table loca") ∧
    points (drawn [("CBDT", [])] 1) = some [] ∧ fault (drawn [("CBDT", [])] 2) = some (.broken "no glyph with this number") ∧
    fault (drawn [] 1) = some (.broken "a font without outlines and bitmaps") := by
  decide +kernel

/-- spec 064 FR1, FR3, FR10: an unknown version of `gvar` is a fault of all glyphs, and what is wrong with the variations of one glyph is
a fault of that glyph alone, and not at the default. -/
theorem faults_of_gvar :
    let get (major : Int) (offsets : List Int) (glyph : Nat) (coordinate : Int) := fault <| get (font [triangle, triangle, triangle]
      [("fvar", axes 1), ("gvar", words ([major, 0, 1, 0, 0, 28, 3, 0, 0, 28] ++ offsets))]) glyph #[coordinate]
    get 1 [0, 0, 0, 0] 1 5 = none ∧ get 2 [0, 0, 0, 0] 1 5 = some (.broken "an unknown version of gvar") ∧
    get 1 [0, 1, 0, 0] 1 5 = some (.broken "the offsets of gvar are not in order") ∧ get 1 [0, 1, 0, 0] 1 0 = none ∧
    get 1 [0, 1, 0, 0] 2 5 = none := by
  decide +kernel

/-- spec 064 FR10: a glyph inside of itself is refused, and the limits on work and on nesting are named and can be set. -/
theorem faults_of_composites :
    let inside := font [triangle, composite [(offsets, 2, [0, 0])], composite [(offsets, 1, [0, 0])]]
    fault (get inside 1) = some (.broken "a composite glyph inside of itself") ∧
    fault (get inside 2) = some (.broken "a composite glyph inside of itself") ∧
    -- the glyph, its two components with three points each, and 8 for each of these when it is placed
    points (made [(offsets, 0, [0, 0]), (offsets, 0, [0, 0])] 1 { mostWork := 57 }) =
      some [(0, 0), (10, 0), (0, 20), (0, 0), (10, 0), (0, 20)] ∧
    fault (made [(offsets, 0, [0, 0]), (offsets, 0, [0, 0])] 1 { mostWork := 56 }) = some (.limit "work for a glyph") ∧
    points (made [(offsets, 0, [0, 0])] 1 { mostNesting := 2 }) = some [(0, 0), (10, 0), (0, 20)] ∧
    fault (made [(offsets, 0, [0, 0])] 1 { mostNesting := 1 }) = some (.limit "composite glyphs inside of each other") ∧
    ∀ table ∈ [("GLYF", "beyond-64k.md"), ("VARC", "VARC.md")], fault (get (font [triangle] [(table.1, [])]) 0) =
      some (.unsupported s!"the table {table.1} (boring-expansion-spec, {table.2})") := by
  decide +kernel

end Fonts.TrueType.Test
