import Fonts.Run.Structures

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
  let some (.arr all) := request.field? "structures" | throw "neither a structure nor structures"
  let all ← all.mapM pair
  return pure (unknownStructures all)

end Fonts.Run

def main : IO UInt32 := Protocol.serve Fonts.Run.answer
