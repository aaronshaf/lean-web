import Fonts.Run.Structures
import Fonts.Run.Walk

/-!
# The program of the suites

`lean-web-fonts` answers each request of the suites of `subprojects/fonts/crates/fonts-check` (spec 064 FR9): a line of
JSON for a line of JSON.
-/

namespace Fonts.Run

open Protocol

def answer (request : Json) : Except String (IO Json) := do
  let pair (j : Json) : Except String (String × String) := match j with
    | .arr [.str page, .str caption] => .ok (page, caption)
    | _ => .error "a structure is a page and a caption"
  if let some one := request.field? "structure" then
    let (page, caption) ← pair one
    return pure (rowsOf page caption)
  if let some one := request.field? "values" then
    let (page, caption) ← pair one
    return pure (valuesOf page caption)
  if let some (.arr all) := request.field? "structures" then
    return pure (unknown (structures.map fun s => (s.page, s.caption)) (← all.mapM pair))
  if let some (.arr all) := request.field? "allValues" then
    return pure (unknown (values.map fun s => (s.page, s.caption)) (← all.mapM pair))
  if let some (.arr starts) := request.field? "walk" then
    let some bytes := (request.field? "bytes").bind Json.hex? | throw "bytes to walk over, in hexadecimal digits"
    return pure (← walkFrom structures (.ofFile bytes) starts)
  throw "nothing that is asked"

end Fonts.Run

def main : IO UInt32 := Protocol.serve Fonts.Run.answer
