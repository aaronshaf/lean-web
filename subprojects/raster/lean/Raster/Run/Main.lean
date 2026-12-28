import Protocol.Batch
import Raster.Skia.Device

/-!
# The program that draws

It answers what `crates/raster-tests` asks (spec 065 FR7): a path to fill with black on nothing, with antialiasing or without
it, and the size of the area. It gives the coverage of each pixel in hexadecimal digits, as a browser's canvas has it. Numbers are the bits of binary32
numbers, for JSON has only integers here.
-/

namespace Raster.Run

open Protocol (Json)

/-- A step of a path, such as `["L", x, y]`. -/
def readStep (j : Json) : Except String Skia.Verb := do
  let some (name :: numbers) := j.arr? | .error "a step is a list"
  let numbers := numbers.filterMap fun j => j.nat?.map fun n => Float32.ofBits n.toUInt32
  match name.str?, numbers with
  | some "M", [x, y] => return .move ⟨x, y⟩
  | some "L", [x, y] => return .line ⟨x, y⟩
  | some "Q", [a, b, c, d] => return .quad ⟨a, b⟩ ⟨c, d⟩
  | some "C", [a, b, c, d, e, f] => return .cubic ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
  | some "Z", [] => return .close
  | _, _ => .error "no such step"

def answer (request : Json) : Except String (IO Json) := do
  let width ← request.get "width" Json.nat?
  let height ← request.get "height" Json.nat?
  let rule ← match ← request.get "rule" Json.str? with
    | "nonzero" => pure FillRule.nonzero
    | "evenodd" => pure FillRule.evenodd
    | rule => .error s!"no rule `{rule}`"
  let isAliased ← request.getD "aliased" Json.bool? false
  let steps ← (← request.get "path" Json.arr?).mapM readStep
  let area : Skia.IRect := ⟨0, 0, width, height⟩
  return match (Skia.Path.ofSteps steps rule).draw width height !isAliased with
    | .ok blits => pure (.obj [("coverage", .ofHex (Skia.Device.argb32.coverage area blits))])

    | .error .tooManySteps => pure (Protocol.limit "steps")

end Raster.Run

def main : IO UInt32 := Protocol.serve Raster.Run.answer
