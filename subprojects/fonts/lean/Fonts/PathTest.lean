import Fonts.Contour
import Fonts.Cff.Test
import Fonts.TrueType.Test
import Raster.Curve

/-!
# Outlines as paths
-/

namespace Fonts.PathTest

open Raster

/-- A point of a small outline: on the curve, or a control point of a quadratic or of a cubic one. -/
def on (x y : Rat) : OutlinePoint Rat := ⟨x, y, .on⟩
def q (x y : Rat) : OutlinePoint Rat := ⟨x, y, .quadratic⟩
def c (x y : Rat) : OutlinePoint Rat := ⟨x, y, .cubic⟩

/-- The start of a contour and its segments; nothing for a fault. -/
def drawn (points : List (OutlinePoint Rat)) : Option (Point × List Segment) :=
  (Outline.exact.contour points).toOption.map fun contour => (contour.start, contour.segments)

/-- spec 064 FR2: where a contour starts, by whether its first and its last point are on the curve. y grows downwards in the path. -/
theorem starts_of_contours :
    -- both, the first one only, the last one only, and neither of them
    drawn [on 0 0, on 4 0, on 4 4] = some (⟨0, 0⟩, [.line ⟨4, 0⟩, .line ⟨4, -4⟩]) ∧
    drawn [on 0 0, on 4 0, q 4 4] = some (⟨0, 0⟩, [.line ⟨4, 0⟩, .quad ⟨4, -4⟩ ⟨0, 0⟩]) ∧
    drawn [q 4 4, on 0 0, on 4 0] = some (⟨4, 0⟩, [.quad ⟨4, -4⟩ ⟨0, 0⟩]) ∧
    drawn [q 4 4, on 0 0, q 4 0] = some (⟨4, -2⟩, [.quad ⟨4, -4⟩ ⟨0, 0⟩, .quad ⟨4, 0⟩ ⟨4, -2⟩]) := by
  decide +kernel

/-- spec 064 FR2: two control points of cubic curves belong together, and between two such pairs the curve goes halfway. -/
theorem pairs_of_control_points :
    drawn [on 0 0, c 1 0, c 2 0, on 3 0] = some (⟨0, 0⟩, [.cubic ⟨1, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩]) ∧
    drawn [on 0 0, c 1 0, c 2 0] = some (⟨0, 0⟩, [.cubic ⟨1, 0⟩ ⟨2, 0⟩ ⟨0, 0⟩]) ∧
    drawn [on 0 0, c 1 0, c 2 0, c 4 0, c 5 0] = some (⟨0, 0⟩, [.cubic ⟨1, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩, .cubic ⟨4, 0⟩ ⟨5, 0⟩ ⟨0, 0⟩]) ∧
    drawn [c 1 0, c 2 0, c 4 0, c 5 0] = some (⟨3, 0⟩, [.cubic ⟨1, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩, .cubic ⟨4, 0⟩ ⟨5, 0⟩ ⟨3, 0⟩]) := by
  decide +kernel

/-- The words of a fault. -/
def fault {α : Type} (r : Read α) : Option Fault := match r with | .ok _ => none | .error f => some f

/-- spec 064 FR2, FR10: what is no contour. Curves of both kinds need a point on the curve between them, also where the contour closes, and a
cubic curve has two control points. -/
theorem faults_of_contours :
    let mixed := some (Fault.broken "a quadratic curve and a cubic one without a point between them")
    let alone := some (Fault.broken "a cubic curve with one control point")
    let contour := Outline.exact.contour
    fault (contour []) = some (.broken "a contour without points") ∧
    fault (contour [on 0 0, q 1 0, c 2 0, c 3 0]) = mixed ∧ fault (contour [on 0 0, c 1 0, c 2 0, q 3 0]) = mixed ∧
    fault (contour [q 1 0, on 0 0, c 2 0, c 3 0]) = mixed ∧ fault (contour [c 2 0, c 3 0, on 0 0, q 1 0]) = mixed ∧
    fault (contour [on 0 0, c 1 0, on 2 0]) = alone ∧ fault (contour [on 0 0, c 1 0]) = alone ∧
    fault (contour [on 0 0, c 1 0, q 2 0]) = alone ∧ fault (contour [c 1 0, c 2 0, c 3 0]) = alone ∧
    fault (contour [on 0 0, c 1 0, c 2 0, c 3 0]) = alone := by
  decide +kernel

/-- spec 064 FR2, FR10: a path has each contour of an outline. One without points is a fault, and so is one that goes on beyond them. -/
theorem paths_of_outlines :
    let points := #[on 0 0, on 4 0, q 4 4, on 9 9]
    (Outline.path { points, ends := #[2, 3] }).toOption =
      some [{ start := ⟨0, 0⟩, segments := [.line ⟨4, 0⟩, .quad ⟨4, -4⟩ ⟨0, 0⟩] }, { start := ⟨9, -9⟩, segments := [] }] ∧
    (Outline.path {}).toOption = some [] ∧
    (∀ ends ∈ [#[2, 2], #[2, 1]], fault (Outline.path { points, ends }) = some (.broken "a contour without points")) ∧
    fault (Outline.path { points, ends := #[4] }) = some (.broken "a contour beyond the last point") := by
  decide +kernel

/-- For each point of a contour written first, whether what bounds it is the same as from its first one; nothing where that is a fault. -/
def starts (points : List (OutlinePoint Rat)) : List (Option Bool) :=
  let bounds (k : Nat) := (Outline.exact.contour (points.drop k ++ points.take k)).toOption.map boundsOf
  (List.range points.length).map fun k => return isTurned (← bounds 0) (← bounds k)
where
  isTurned (a b : List Piece) : Bool := (List.range a.length).any fun k => b = a.drop k ++ a.take k

/-- spec 064 FR2: a contour of each kind bounds the same from every start. It is a fault to begin between the two control points of one
cubic curve, and where there are no other points the start says which two belong together. The kernel does not get through these fractions,
so it is run. -/
def contours_from_every_start : Bool :=
  let same := some true
  starts [on 0 0, on 4 0, q 5 5, q 1 7] = [same, same, same, same] ∧ starts [q 0 0, q 4 0, q 5 5] = [same, same, same] ∧
  starts [on 0 0, c 1 2, c 3 4, on 5 5, on 2 1] = [same, same, none, same, same] ∧
  starts [on 0 0, c 1 2, c 3 4, c 5 5, c 2 1] = [same, same, none, same, none] ∧
  starts [c 1 2, c 3 4, c 5 5, c 2 1] = [same, some false, same, some false]

#guard contours_from_every_start

/-! ## Wrong ones

`curves_of_contour_closed` refuses each of these but the last, which `contour_of_quadratics` refuses (spec 005 FR13). -/

/-- What one list has and the other does not is in no way of turning it. -/
theorem not_turned {β : Type} {a b : List β} {x : β} (ha : x ∈ a) (hb : x ∉ b) : ¬Turned a b := by
  rintro ⟨s, t, rfl, rfl⟩
  exact hb (by simpa [or_comm] using ha)

/-- A contour that begins at its first point, as if that were always on the curve. -/
def fromTheFirst (points : List (OutlinePoint Rat)) : Read Contour := match points with
  | first :: rest => do
    let start := Outline.exact.at_ first
    return { start, segments := ← Outline.exact.segments start .none [] rest }
  | [] => throw "a contour without points"

/-- spec 064 FR2: a control point is not on the curve, so a contour cannot begin there. -/
theorem from_the_first_point_is_wrong : ¬AnyStart fromTheFirst := fun h =>
  not_turned (x := .line ⟨⟨4, 0⟩, ⟨4, -4⟩⟩) (by decide +kernel) (by decide +kernel)
    (h [q 4 4] [on 0 0, on 4 0] _ _ rfl rfl ⟨on 0 0, by simp, by decide⟩)

/-- A contour that leaves out its last curve, and is closed by a straight line. -/
def withoutTheLast (points : List (OutlinePoint Rat)) : Read Contour := do
  let contour ← Outline.exact.contour points
  return match points.getLast? with
    | some { kind := .on, .. } | none => contour
    | _ => { contour with segments := contour.segments.dropLast }

/-- spec 064 FR2: the control points at the end of a contour bend the way to its start. -/
theorem without_the_last_curve_is_wrong : ¬AnyStart withoutTheLast := fun h =>
  not_turned (x := .line ⟨⟨4, 0⟩, ⟨0, 0⟩⟩) (by decide +kernel) (by decide +kernel)
    (h [on 0 0, on 4 0] [q 4 4] _ _ rfl rfl ⟨on 0 0, by simp, by decide⟩)

/-- spec 064 FR2: of a contour with only control points of cubic curves the first point says which two belong together, so the theorem
leaves these out. -/
theorem pairs_depend_on_the_start :
    ¬∀ l m c c', Outline.exact.contour (l ++ m) = .ok c → Outline.exact.contour (m ++ l) = .ok c' → Turned (boundsOf c) (boundsOf c') :=
  fun h => not_turned (x := .curve ⟨⟨3 / 2, -3 / 2⟩, ⟨1, -2⟩, ⟨3, -4⟩, ⟨4, -9 / 2⟩⟩) (by decide +kernel) (by decide +kernel)
    (h [c 1 2] [c 3 4, c 5 5, c 2 1] _ _ rfl rfl)

/-- spec 064 FR2: a function that finds a fault in every contour gives no two that differ, and still reads none. -/
theorem never_reading_is_wrong :
    let never (_ : List (OutlinePoint Rat)) : Read Contour := throw "a contour"
    AnyStart never ∧ ¬ReadsQuadratics never :=
  ⟨fun _ _ _ _ h _ _ => (nomatch h), fun h => (h [on 0 0] (by simp) (by simp [on])).elim fun _ h => nomatch h⟩

/-! ## Glyphs at a size -/

/-- A glyph as a path at a size. -/
def path (data : ByteArray) (glyph : Nat) (pixelsPerEm : Rat) (options : OutlineOptions := {}) : Option Path :=
  (Font.ofFile data >>= fun f => f.path #[] glyph pixelsPerEm options).toOption

/-- spec 064 FR2: a glyph as a path in pixels: at 20 pixels per em a unit of 1,000 in an em is a fiftieth, and y grows downwards. -/
theorem paths_of_glyphs :
    path TrueType.Test.triangles 1 20 = some [{ start := ⟨0, 0⟩, segments := [.line ⟨2, 0⟩, .quad ⟨1, -4⟩ ⟨0, 0⟩] }] ∧
    path TrueType.Test.triangles 0 20 = some [] ∧
    path (Cff.Test.cff [[14], Cff.Test.triangle]) 1 100 =
      some [{ start := ⟨0, 0⟩, segments := [.line ⟨9 / 10, 0⟩, .line ⟨9 / 10, -9 / 10⟩, .line ⟨0, -9 / 10⟩] }] := by
  decide +kernel

/-- spec 064 FR2: the font says how many units are in an em: with 2,048, a unit is half a pixel at 1,024 pixels per em. A size of 0 draws
everything in one point, and one below 0 turns the glyph over. -/
theorem sizes_of_glyphs :
    let triangle := FileTest.words [1, 0, 0, 100, 200, 2, 0] ++ [0x31, 0x33, 0x26, 100, 50, 200]
    let drawn := path (TrueType.Test.font [[], triangle] [("head", FileTest.headTable 2048 100)]) 1
    drawn 1024 = some [{ start := ⟨0, 0⟩, segments := [.line ⟨50, 0⟩, .quad ⟨25, -100⟩ ⟨0, 0⟩] }] ∧
    drawn 0 = some [{ start := ⟨0, 0⟩, segments := [.line ⟨0, 0⟩, .quad ⟨0, 0⟩ ⟨0, 0⟩] }] ∧
    drawn (-1024) = some [{ start := ⟨0, 0⟩, segments := [.line ⟨-50, 0⟩, .quad ⟨-25, 100⟩ ⟨0, 0⟩] }] := by
  decide +kernel

/-- A charstring with a flex that is less deep than half a pixel until 100 pixels per em: `0 0 rmoveto 100 0 100 5 100 0 100 0 100 -5 100 0
50 flex endchar`. -/
def flex : List UInt8 :=
  let n := Cff.Test.n
  [n 0, n 0, 21, n 100, n 0, n 100, n 5, n 100, n 0, n 100, n 0, n 100, n (-5), n 100, n 0, n 50, 12, 35, 14]

/-- spec 064 FR2: whether a flex is drawn as a line depends on the size. A path has the one that it is made for, unless somebody asks for
another one. -/
theorem flexes_at_a_size :
    let count (pixelsPerEm : Rat) (options : OutlineOptions := {}) :=
      (path (Cff.Test.cff [[14], flex]) 1 pixelsPerEm options).map (·.map (·.segments.length))
    count 99 = some [1] ∧ count 101 = some [2] ∧ count 99 { size? := some (101, 101) } = some [2] := by
  decide +kernel

/-- spec 064 FR8: how much of a pixel a glyph covers, exactly. At 20 pixels per em this triangle has its corners at (0, 0), (2, 0) and
(2, -2), so half of the two pixels that its long side goes through is covered, all of the one below it, and nothing of the one above. -/
theorem coverage_of_a_glyph :
    let corner : List UInt8 := let n := Cff.Test.n; [n 0, 22, n 100, n 100, 6, 14]
    let covered (column row : Int) := (path (Cff.Test.cff [[14], corner]) 1 20).map (·.coverage .nonzero column row 0)
    covered 0 (-1) = some (1 / 2, 1 / 2) ∧ covered 1 (-2) = some (1 / 2, 1 / 2) ∧ covered 1 (-1) = some (1, 1) ∧
    covered 0 (-2) = some (0, 0) ∧ covered 0 0 = some (0, 0) := by
  decide +kernel

end Fonts.PathTest
