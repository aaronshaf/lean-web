import Raster.Blink.Canvas
import Raster.Skia.Test

/-!
# Paths of a canvas, by hand

Paths with the pixels that Chromium 159.0.8154.112 fills for them on a canvas, at least one for each call and each way that it can
go. `cargo xtask differential raster/chromium` compares any others.
-/

namespace Raster.Blink.Test

/-- A canvas with a path, whose matrix has moved it already. -/
def canvas (width height : Nat) (path : CanvasPath) (t : Transform := {}) (slow : Nat := 0) : Canvas :=
  { width, height, path, state := { matrix := t }, recording := { matrix := t.toSkia, slow } }

/-- What is drawn in each row of a canvas, in two hexadecimal digits for each pixel. -/
def drawn (canvas : Except Skia.Gap Canvas) : List String :=
  match canvas with
  | .ok c => Skia.Test.written c.width c.alphas Skia.Test.digits
  | .error _ => []

/-- What is drawn when a canvas fills its path. -/
def rows (width height : Nat) (path : CanvasPath) (rule : FillRule := .nonzero) (t : Transform := {}) : List String :=
  drawn ((canvas width height path t).fill rule)

/-- What only some calls answer with: nothing was thrown. -/
def _root_.Raster.Blink.Outcome.path (o : Outcome) : CanvasPath := o.1

/-- 2π, as a script has it. -/
def whole : Float32 := number 6.283185307179586

/-- spec 065 FR1: an arc by itself, which is drawn as a segment of a circle, closed or not; a whole circle that goes
counterclockwise from 0 to 2π; one with a small radius; and arcs that go on from where the path is, in both directions. -/
def arcs : Bool :=
  let segment := ["00000000000000000000", "00000000000000000000", "00000000000000000000", "00470500000000000000",
    "04f8e469080000000000", "20ffffffe7740b000000", "00b8ffffffffec7c0f00", "0024dbfffffffff02700", "000016adfdffec4e0000",
    "000000000f2f02000000"]
  let arc := (({} : CanvasPath).arc ⟨5, 5⟩ 4 0.5 3.5 false).path
  rows 10 10 arc == segment && rows 10 10 arc.closePath == segment &&
  rows 10 10 (({} : CanvasPath).arc ⟨5, 5⟩ 4 3.5 0.5 true).path ==
    ["00000000000000000000", "00000000000000000000", "00000000000000000000", "00470500000000000000", "09fae469080000000000",
      "20ffffffe7740b000000", "00c8ffffffffec7c0f00", "0052f6fffffffff12a00", "00001dabf7f7d54d0000", "00000000000000000000"] &&
  rows 10 10 (({} : CanvasPath).arc ⟨5, 5⟩ 4.25 0 whole true).path ==
    ["00000006303006000000", "00005cf3fffff35c0000", "0050ffffffffffff5000", "02e2ffffffffffffe202", "28ffffffffffffffff28",
      "28ffffffffffffffff28", "03f2fffffffffffff302", "0060ffffffffffff6000", "00005cf3fffff35c0000", "00000006303006000000"] &&
  rows 4 4 (({} : CanvasPath).arc ⟨2.25, 1.75⟩ 0.875 1 5.5 false).path == ["00031700", "0085cb00", "00388200", "00000000"] &&
  rows 10 10 ((((({} : CanvasPath).arc ⟨5, 5⟩ 4 0 7 false).path.moveTo ⟨7, 5⟩).arc ⟨5, 5⟩ 2 0 (-7) true).path) .evenodd ==
    ["00000000000000000000", "00004fc5f0f0c54b0000", "004cffffffffffff4a00", "00c5ffab2a2aabffc500", "00ecff2900002affed00",
      "00edff2a00002affed00", "00c5ffab282aabffc500", "004cffffffffffff4900", "00004cc6f1eec44a0000", "00000000000000000000"]

#guard arcs

/-- spec 065 FR1: an arc from an angle to itself, and one without a radius, are lines to their start. -/
def arcs_that_are_points : Bool :=
  let path := ((({} : CanvasPath).moveTo ⟨1, 1⟩).arc ⟨6, 6⟩ 3 2 2 false).path
  rows 10 10 (path.arc ⟨3, 8⟩ 0 1 2 false).path.closePath ==
    ["00000000000000000000", "00180000000000000000", "00480000000000000000", "00473200000000000000", "0007a900000000000000",
      "0000b732000000000000", "000070a8000000000000", "000028fb250000000000", "000000344f0000000000", "00000000000000000000"]

#guard arcs_that_are_points

/-- spec 065 FR1: ellipses that are turned, a whole one and a part, and one without a width, which is lines. -/
def ellipses : Bool :=
  rows 12 10 (({} : CanvasPath).ellipse ⟨6, 5⟩ 5 3 0.5 0 whole false).path ==
    ["000000000000000000000000", "00002f6f74470e0000000000", "004dfdfffffffbac1f000000", "009afffffffffffff4360000",
      "0068ffffffffffffffdf0e00", "000ed2ffffffffffffff7400", "00001cd8ffffffffffff9800", "0000000eaafffffffffd4d00",
      "00000000002b7d806f2f0000", "000000000000000000000000"] &&
  rows 12 10 ((({} : CanvasPath).ellipse ⟨6, 5⟩ 5.5 2 (-0.75) 1 4 false).path.lineTo ⟨11, 9⟩) ==
    ["000000000000000000000000", "000000000000000000000000", "000000000000000000000000", "000000000000000000000000",
      "000000000000000010480000", "0000000000000006c9c20000", "00009162120002b1ffff1d00", "0034fffffd8262e4ffff7500",
      "003bf6e0580000003586a900", "000000000000000000000000"] &&
  rows 12 10 ((({} : CanvasPath).moveTo ⟨11, 1⟩).ellipse ⟨6, 5⟩ 0 4 0.5 1 5 false).path ==
    ["000000000000000000000000", "00000000000000136ba66900", "00000000000000a2ff9a0000", "0000000000002cffa8010000",
      "000000000000beaf03000000", "000000000046bb0400000000", "00000000029b080000000000", "00000000320c000000000000",
      "000000000100000000000000", "000000000000000000000000"]

#guard ellipses

/-- spec 065 FR1: arcs between two lines, the last of which has no second line. -/
def arcs_between_lines : Bool :=
  let path := ((({} : CanvasPath).moveTo ⟨1, 1⟩).arcTo ⟨11, 1⟩ ⟨11, 9⟩ 5).path
  let path := ((path.arcTo ⟨11, 9⟩ ⟨1, 9⟩ 2).path.arcTo ⟨3, 9⟩ ⟨3, 9⟩ 2).path
  rows 12 10 (path.lineTo ⟨1, 9⟩) ==
    ["000000000000000000000000", "00ffffffffffefcd49000000", "00fffffffffffffffe830300", "00fffffffffffffffffd4400",
      "00ffffffffffffffffffb800", "00ffffffffffffffffffe800", "00ffffffffffffffffffff00", "00ffffffffffffffffffd800",
      "00ffffffffffffffffd85600", "000000000000000000000000"]

#guard arcs_between_lines

/-- spec 065 FR1: a rectangle with negative sides, and one that is a point, from which the path goes on. -/
def rectangles : Bool :=
  rows 12 8 (({} : CanvasPath).rect 10.5 6.25 (-9) (-5)) ==
    ["000000000000000000000000", "005fbfbfbfbfbfbfbfbf5f00", "007fffffffffffffffff7f00", "007fffffffffffffffff7f00",
      "007fffffffffffffffff7f00", "007fffffffffffffffff7f00", "001f3f3f3f3f3f3f3f3f1f00", "000000000000000000000000"] &&
  rows 12 8 (((({} : CanvasPath).rect 1 1 0 0).lineTo ⟨10, 1⟩).lineTo ⟨10, 7⟩) ==
    ["000000000000000000000000", "0054eaffffffffffffff0000", "000015abffffffffffff0000", "0000000054eaffffffff0000",
      "000000000015abffffff0000", "0000000000000054eaff0000", "000000000000000015ab0000", "000000000000000000000000"]

#guard rectangles

/-- spec 065 FR1: rounded rectangles with one radius to four, turned over by a negative width, and with radii that are too large
together. -/
def round_rectangles : Bool :=
  rows 12 8 (({} : CanvasPath).roundRect 1 1 10 6 [⟨3, 3⟩]).path ==
    ["000000000000000000000000", "0018a2e8ffffffffe8a21800", "00a7ffffffffffffffffa700", "00f0fffffffffffffffff000",
      "00f0fffffffffffffffff000", "00a7ffffffffffffffffa700", "0018a2e8ffffffffe8a21800", "000000000000000000000000"] &&
  rows 12 8 (({} : CanvasPath).roundRect 1 1 10 6 [⟨20, 20⟩, ⟨5, 5⟩]).path ==
    ["000000000000000000000000", "00000063d3f5ffffffffa900", "000087ffffffffffffffed00", "004bffffffffffffffffbe00",
      "00c2ffffffffffffffff4600", "00eefffffffffffffe7d0000", "00abffffffffeba836000000", "000000000000000000000000"] &&
  rows 12 8 (({} : CanvasPath).roundRect 1 1 10 6 [⟨3, 3⟩, ⟨1, 1⟩, ⟨2, 2⟩]).path ==
    ["000000000000000000000000", "0018a2e8ffffffffffffc200", "00a7ffffffffffffffffff00", "00f0ffffffffffffffffff00",
      "00ffffffffffffffffffff00", "00ffffffffffffffffffd800", "00beffffffffffffffd65600", "000000000000000000000000"] &&
  rows 12 8 (({} : CanvasPath).roundRect 11 1 (-10) 6 [⟨4, 1⟩, ⟨0.5, 2⟩, ⟨2, 3⟩, ⟨1, 1⟩]).path ==
    ["000000000000000000000000", "00ccfffffffffff6e1c88800", "00f8ffffffffffffffffff00", "00ffffffffffffffffffff00",
      "00f0ffffffffffffffffff00", "00c1ffffffffffffffffff00", "003bdbffffffffffffffc200", "000000000000000000000000"]

#guard round_rectangles

/-- spec 065 FR1: a canvas's matrix moves the path that is filled. -/
def matrices : Bool :=
  rows 10 10 (({} : CanvasPath).arc ⟨3, 4⟩ 2.5 0.5 5.5 false).path (t := ⟨1.5, 0.25, -0.5, 1, 2, 0.5⟩) ==
    ["00000000000000000000", "00000000000000000000", "00000244745d1a000000", "003fd8fffffffd9d0000", "3ffbffffffffffe60000",
      "98ffffffffffff9b0000", "2df1ffffffffff510000", "002bc7fff5c459020000", "00000000000000000000", "00000000000000000000"] &&
  rows 10 10 (({} : CanvasPath).roundRect 2 2 6 5 [⟨2, 2⟩]).path (t := ⟨0, 1.25, -1.25, 0, 11, -1⟩) ==
    ["00000000000000000000", "00000024718064140000", "000042faffffffe81400", "0000a8ffffffffff7000", "0000bfffffffffff8000",
      "0000bfffffffffff8000", "0000bfffffffffff8000", "00008cffffffffff5400", "000020b0f1ffe49c0400", "00000000000000000000"]

#guard matrices

/-- spec 065 FR13: a last `moveTo` that a matrix takes beyond binary32 is not looked at when the matrix keeps rectangles, for only
the rectangle around the path is moved then. Under any other matrix the path is not drawn. -/
def far_last_moves : Bool :=
  let path := (({} : CanvasPath).rect (number 0.15) 1.5 (number 0.6) 3).moveTo ⟨number 1e38, 0⟩
  rows 10 6 path (t := ⟨10, 0, 0, 1, 0, 0⟩) ==
    ["00000000000000000000", "003f7f7f7f7f7f3f0000", "007fffffffffff7f0000", "007fffffffffff7f0000", "003f7f7f7f7f7f3f0000",
      "00000000000000000000"] &&
  rows 10 6 path (t := ⟨10, 0, 1, 1, 0, 0⟩) == .replicate 6 "00000000000000000000"

#guard far_last_moves

/-- What a call threw. -/
def thrown (o : Outcome) : Option String := o.2.map fun | .radius _ => "IndexSizeError" | _ => "RangeError"

/-- spec 065 FR13: a radius below 0 throws, and so does the wrong number of radii; a number that is not finite makes a canvas pass
over the call, and what comes first counts; a script's number beyond binary32 is such a one. -/
def calls_that_do_nothing : Bool :=
  let path := ({} : CanvasPath).moveTo ⟨1, 2⟩
  let nan : Float32 := number (0 / 0)
  let infinite : Float32 := number 3.5e38
  let isSame (o : Outcome) : Bool := o.1.bounds.x == 1 && o.1.bounds.y == 2 && o.1.bounds.width == 0 && o.1.bounds.height == 0
  let calls : List (Outcome × Option String) := [
    (path.arc ⟨0, 0⟩ (-1) 0 1 false, some "IndexSizeError"), (path.arc ⟨0, nan⟩ (-1) 0 1 false, none),
    (path.ellipse ⟨0, 0⟩ 1 (-1) 0 0 1 false, some "IndexSizeError"), (path.ellipse ⟨0, 0⟩ (-1) 1 0 0 infinite false, none),
    (path.arcTo ⟨0, 0⟩ ⟨5, 5⟩ (-0.5), some "IndexSizeError"), (path.arcTo ⟨0, 0⟩ ⟨5, 5⟩ (-infinite), none),
    (path.roundRect 0 0 5 5 [⟨1, 1⟩, ⟨0, -1⟩], some "RangeError"), (path.roundRect 0 0 5 5 [⟨nan, 1⟩, ⟨0, -1⟩], none),
    (path.roundRect 0 0 5 5 [], some "RangeError"), (path.roundRect nan 0 5 5 (.replicate 5 ⟨1, 1⟩), some "RangeError"),
    (path.roundRect nan 0 5 5 [⟨-1, 1⟩], none), ((path.rect 0 0 infinite 1, none), none), ((path.lineTo ⟨nan, 1⟩, none), none),
    ((path.moveTo ⟨3, infinite⟩, none), none), ((path.quadraticCurveTo ⟨nan, 1⟩ ⟨3, 3⟩, none), none),
    ((path.bezierCurveTo ⟨1, 1⟩ ⟨1, 1⟩ ⟨3, nan⟩, none), none)]
  calls.all fun (o, error) => thrown o == error && isSame o

#guard calls_that_do_nothing

/-- spec 065 FR13: under a matrix without inverse the points of lines and curves are moved at once, arcs and rectangles are not
added, and nothing is drawn. -/
def matrices_without_inverse : Bool :=
  let t : Transform := ⟨0, 0, 1, 2, 3, 4⟩
  let path := (({ flat := some t } : CanvasPath).moveTo ⟨5, 6⟩).lineTo ⟨7, 1⟩
  let path := ((path.arc ⟨0, 0⟩ 9 0 1 false).path.rect 0 0 9 9)
  !t.isInvertible && path.bounds.x == 4 && path.bounds.y == 6 && path.bounds.width == 5 && path.bounds.height == 10 &&
    rows 9 9 path (t := t) == .replicate 9 "000000000000000000"

#guard matrices_without_inverse

/-- spec 065 FR12: a path that is convex only after its matrix has moved it: rounding does that. It is asked before, as long as
Chromium counts slow paths, and its answer is remembered. So a path that is new after six others that are not convex is drawn
in another way. -/
def convexity_is_remembered : Bool :=
  let path := (({} : CanvasPath).quadraticCurveTo ⟨number (-35.4842950548431), number 31.69882737201884⟩
    ⟨number (-28.02082410985691), number 8.9967132042004⟩).quadraticCurveTo
    ⟨number (-26.449147579246493), number 4.2160447597459125⟩ ⟨-24, 1⟩ |>.lineTo ⟨-5, -2⟩
  let t : Transform := ⟨1, 0, 0, 1, 34, 9⟩
  let last (slow : Nat) (path : CanvasPath) : Option (List String × Canvas) :=
    (canvas 19 9 path t slow).fill.toOption.map fun c => ((drawn (.ok c)).drop 8, c)
  match last 0 path, last 6 path with
  | some (rows, c), some (others, _) =>
    rows == ["00000000000000000000000000000000083969"] && others == ["00000000000000000000000000000000093969"] &&
      c.recording.slow == 1 && (last 6 c.path).map (·.1) == some rows
  | _, _ => false

#guard convexity_is_remembered

/-- spec 065 FR12: whether a small path that is not convex counts as a slow one: a new canvas's first path does, unless something
has started its steps anew, which `lineTo` does also where nothing is before it. The last row of a canvas after such a path, five
large ones and one whose convexity Chromium asks for only as long as it counts. -/
def slow_paths_are_counted : Bool :=
  let t : Transform := ⟨1, 0, 0, 1, 34, 9⟩
  let lines (path : CanvasPath) (points : List Skia.FPoint) : CanvasPath := points.foldl .lineTo path
  let small (first : CanvasPath) : CanvasPath := lines first [⟨-20, -6⟩, ⟨-25, -7⟩, ⟨-20, -1⟩]
  let large (path : CanvasPath) : CanvasPath := lines (path.moveTo ⟨-134, -109⟩) [⟨66, -109⟩, ⟨-34, -99⟩, ⟨-134, -8.5⟩]
  let last (path : CanvasPath) : CanvasPath :=
    (path.quadraticCurveTo ⟨number (-35.4842950548431), number 31.69882737201884⟩
      ⟨number (-28.02082410985691), number 8.9967132042004⟩).quadraticCurveTo
      ⟨number (-26.449147579246493), number 4.2160447597459125⟩ ⟨-24, 1⟩ |>.lineTo ⟨-5, -2⟩
  let row (first : CanvasPath) : List String :=
    let fill (c : Canvas) (path : CanvasPath → CanvasPath) : Except Skia.Gap Canvas :=
      { c with path := path c.path.clear }.fill
    (drawn ([fun _ => small first, large, large, large, large, large, last].foldlM fill (canvas 19 9 {} t))).drop 8
  row (({} : CanvasPath).lineTo ⟨-30, -8⟩) == ["00000000000000000000000000000000083969"] &&
  row (({} : CanvasPath).moveTo ⟨-30, -8⟩) == ["00000000000000000000000000000000083969"] &&
  row (({} : CanvasPath).moveTo ⟨-30, -8⟩).closePath == ["00000000000000000000000000000000093969"]

#guard slow_paths_are_counted

end Raster.Blink.Test
