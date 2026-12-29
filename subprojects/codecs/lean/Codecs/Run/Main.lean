import Codecs.Gen.Av1.Index
import Codecs.Notation.Signs
import Protocol.Batch

/-!
# The program of the suites

`lean-web-codecs` answers the suites of `subprojects/codecs/crates/codecs-tests`: a line of JSON for a line of JSON.
-/

namespace Codecs.Run

open Protocol Codecs.Notation

/-- What the library has of a text. -/
structure Text where
  functions : List Function
  tables : List Table
  constants : List Constant

def texts : List (String × Text) :=
  [("av1", { functions := Av1.functions, tables := Av1.tables, constants := Av1.constants })]

/-- What a text writes, with its section. -/
def written (own : Option (String × List String)) : Json := match own with
  | some («section», signs) => .obj [("section", .str «section»), ("signs", .arr (signs.map .str))]
  | none => unsupported "nothing with this name"

def answer (request : Json) : Except String (IO Json) := do
  let text ← match request.field? "text" with
    | some (.str name) => match texts.lookup name with
      | some text => pure text
      | none => throw s!"no text is called {name}"
    | _ => throw "a text"
  if let some (.str name) := request.field? "function" then
    return pure (written ((text.functions.find? (·.name == name)).map fun own => (own.section, own.signs)))
  if let some (.str name) := request.field? "table" then
    return pure (written ((text.tables.find? (·.name == name)).map fun own => (own.section, own.signs)))
  if let some (.str name) := request.field? "constant" then
    return pure (written ((text.constants.find? (·.name == name)).map fun own => (own.section, own.value.signs [])))
  if (request.field? "names").isSome then
    let names := text.functions.map (·.name) ++ text.tables.map (·.name) ++ text.constants.map (·.name)
    return pure (.arr ((names.toArray.qsort (· < ·)).toList.map .str))
  throw "nothing that is asked"

end Codecs.Run

def main : IO UInt32 := Protocol.serve Codecs.Run.answer
