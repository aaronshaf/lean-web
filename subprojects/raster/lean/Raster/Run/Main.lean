import Protocol.Batch
import Raster.Blink.CanvasPath
import Raster.Skia.Device

/-!
# The program that draws

It answers what `crates/raster-tests` asks (spec 065 FR7): calls on a canvas of some size, which make paths and fill them with
black on nothing. The path that is there in the end is filled, too. It gives the coverage of each pixel in hexadecimal digits, as a
browser's canvas has it, and what the calls threw. Numbers are the bits of binary64 numbers, for JSON has only integers here.
-/

namespace Raster.Run

open Protocol (Json)

/-- A call, such as `["L", x, y]`: its name and its numbers. -/
abbrev Call := String × List Float

def readNumbers (js : List Json) : Except String (List Float) :=
  match js.mapM Json.nat? with
  | some numbers => .ok (numbers.map fun n => .ofBits n.toUInt64)
  | none => .error "numbers are integers"

def readCall (j : Json) : Except String Call := do
  let some (name :: numbers) := j.arr? | .error "a call is a list"
  let some name := name.str? | .error "a call has a name"
  return (name, ← readNumbers numbers)

/-- A path of Skia after a step. -/
def draw (b : Skia.PathBuilder) (step : Call) : Except String Skia.PathBuilder :=
  match step.1, step.2.map narrow with
  | "M", [x, y] => return b.moveTo ⟨x, y⟩
  | "L", [x, y] => return b.lineTo ⟨x, y⟩
  | "Q", [x₁, y₁, x, y] => return b.quadTo ⟨x₁, y₁⟩ ⟨x, y⟩
  | "C", [x₁, y₁, x₂, y₂, x, y] => return b.cubicTo ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x, y⟩
  | "Z", [] => return b.close
  | name, _ => .error s!"no step `{name}` with these numbers"

/-- Points by their coordinates, one after the other. -/
def points : List Float32 → List Skia.FPoint
  | x :: y :: rest => ⟨x, y⟩ :: points rest
  | _ => []

/-- A number of a script as a boolean. -/
def isTrue (x : Float32) : Bool := !(x == 0 || x.isNaN)

/-- A canvas's path after a call. -/
def call (c : Blink.CanvasPath) (call : Call) : Except String Blink.Outcome :=
  match call.1, call.2.map Blink.number with
  | "M", [x, y] => return (c.moveTo ⟨x, y⟩, none)
  | "L", [x, y] => return (c.lineTo ⟨x, y⟩, none)
  | "Q", [x₁, y₁, x, y] => return (c.quadraticCurveTo ⟨x₁, y₁⟩ ⟨x, y⟩, none)
  | "C", [x₁, y₁, x₂, y₂, x, y] => return (c.bezierCurveTo ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x, y⟩, none)
  | "Z", [] => return (c.closePath, none)
  | "arc", [x, y, r, start, stop, back] => return c.arc ⟨x, y⟩ r start stop (isTrue back)
  | "ellipse", [x, y, rx, ry, turn, start, stop, back] => return c.ellipse ⟨x, y⟩ rx ry turn start stop (isTrue back)
  | "arcTo", [x₁, y₁, x₂, y₂, r] => return c.arcTo ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ r
  | "rect", [x, y, w, h] => return (c.rect x y w h, none)
  | "roundRect", x :: y :: w :: h :: radii => return c.roundRect x y w h (points radii)
  | name, _ => .error s!"no call `{name}` with these numbers"

/-- A canvas while calls are made on it. -/
structure Canvas where
  path : Blink.CanvasPath
  /-- How many slow paths it has recorded. -/
  slow : Nat := 0
  blits : Array Skia.Blit := #[]
  /-- What the calls threw. -/
  thrown : List String := []

/-- The exception of a call. -/
def thrown : Blink.Refusal → String
  | .radius _ => "IndexSizeError"
  | .corner _ | .corners _ => "RangeError"

/-- A canvas after a call: one that fills its path, one that makes the path, or `beginPath`. -/
def step (fill : Canvas → Except Skia.Gap Canvas) (canvas : Except Skia.Gap Canvas) (step : Call) :
    Except String (Except Skia.Gap Canvas) :=
  match canvas, step with
  | .error gap, _ => .ok (.error gap)
  | .ok canvas, ("beginPath", []) => .ok (.ok { canvas with path := canvas.path.clear })
  | .ok canvas, ("fill", []) => .ok (fill canvas)
  | .ok canvas, step => (call canvas.path step).map fun (path, error) =>
    .ok { canvas with path, thrown := canvas.thrown ++ (error.map thrown).toList }

/-- What is drawn, and what the calls threw. -/
def answer (request : Json) : Except String (IO Json) := do
  let width ← request.get "width" Json.nat?
  let height ← request.get "height" Json.nat?
  let rule ← match ← request.get "rule" Json.str? with
    | "nonzero" => pure FillRule.nonzero
    | "evenodd" => pure FillRule.evenodd
    | rule => .error s!"no rule `{rule}`"
  let calls ← (← request.get "path" Json.arr?).mapM readCall
  let (blits, errors) ←
    if ← request.getD "aliased" Json.bool? false then
      -- the path of an SVG image, whose steps are those of Skia
      let made := (← calls.foldlM draw {}).path rule |>.drawOnCanvas width height false
      pure (made.map fun (coats, _) => coats.flatMap (·.blits), [])
    else
      let matrix ← match ← readNumbers (← request.getD "matrix" Json.arr? []) with
        | [] => pure {}
        | [a, b, c, d, e, f] => pure ((Blink.Transform.ofScript a b c d e f).getD {})
        | _ => .error "a matrix has six numbers"
      let flat := if matrix.isInvertible then none else some matrix
      let fill (canvas : Canvas) : Except Skia.Gap Canvas := do
        let filled ← canvas.path.fill rule matrix width height canvas.slow
        return { canvas with path := filled.path, slow := filled.slow, blits := canvas.blits ++ filled.blits }
      pure (match (← calls.foldlM (step fill) (.ok { path := { flat } })).bind fill with
        | .ok canvas => (.ok canvas.blits, canvas.thrown)
        | .error gap => (.error gap, []))
  return match blits with
    | .ok blits =>
      let coverage := Skia.Device.argb32.coverage ⟨0, 0, width, height⟩ blits
      pure (.obj [("coverage", .ofHex coverage), ("thrown", .arr (errors.map .str))])
    | .error .tooManySteps => pure (Protocol.limit "steps")
    | .error .tooLongAnOutline => pure (Protocol.limit "outline of a stroke")

end Raster.Run

def main : IO UInt32 := Protocol.serve Raster.Run.answer
