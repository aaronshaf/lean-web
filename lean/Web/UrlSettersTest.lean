import Ecma.Gen.Es2026.Program
import Web.Gen.Encoding.R202612.Program
import Web.Gen.Url.R202608.Program
import Web.InfraRun

/-!
# The setters of `URL`

The steps of a setter run here on a `URL` object as its constructor leaves it, and what is compared is the object's URL and the list of its `searchParams` after that.
-/

namespace Web.UrlSettersTest

open Ecma Machine Notation Web.InfraTest

/-- `Main ( value )`: a `URL` object for a new URL with the query “q”, whose `search` is set to `value`. It gives the URL's query and the list of the query object. -/
def main : Alg :=
  let x (name : Name) : Expr := .var name
  let object (p : StepPath) (name : Name) (slots : List (Name × Expr)) : List Step :=
    .let_ p name (.call n%"MakeBasicObject" [.list (slots.map fun one => .lit (.field one.1))]) :: slots.map fun one => .set p (.field (x name) one.1) one.2
  { id := n%"Main", clause := n%"case", params := [{ name := n%"value" }]
    body := .steps (
      [.let_ 1 n%"url" (.call n%"a new URL" [.record n%"URL" [] []]), .set 1 (.field (x n%"url") n%"query") (.lit (.string u%"q"))] ++
      object 2 n%"query" [(n%"list", .list []), (n%"URL object", .lit .null)] ++
      object 3 n%"object" [(n%"URL", x n%"url"), (n%"query object", x n%"query")] ++
      [.perform 4 (.call n%"set URL.search" [x n%"object", x n%"value"]),
       .return_ 5 (.list [.field (x n%"url") n%"query", .field (x n%"query") n%"list"])]) }

/-- URL, Encoding and Infra, with what they call here of ES2026. -/
def program : Machine.Program :=
  let es := Ecma.Gen.Es2026.program
  let used := [n%"MakeBasicObject", n%"StringToCodePoints", n%"CodePointsToString", n%"CodePointAt", n%"UTF16EncodeCodePoint", n%"UTF16SurrogatePairToCodePoint", n%"Completion"]
  let texts := [Gen.Url.R202608.program, Gen.Encoding.R202612.program, Gen.Infra.R202607.program]
  let given := main :: used.filterMap es.algs.find?
  lower { es with
    algs := .ofEntries (given.map (fun a => (a.id, a)) ++ texts.flatMap fun one => one.algs.toList)
    schemas := .ofEntries (es.schemas.toList ++ texts.flatMap fun one => one.schemas.toList), fills := [], sdos := .leaf, earlyErrors := .leaf, productions := .leaf }
    { parse := fun _ _ _ _ => .error .limit }

/-- The query and the list after `search` is set, or why the run stops. -/
def searched (value : Utf16) : V :=
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll [.s value] σ with
    | (vs, σ) => match activate program n%"Main" vs σ with
      | .error why => .stops why
      | .ok (frame, σ) => match Machine.run 100000 program (Web.environment M).toOps ⟨[frame], [], agent, σ, ({} : Web.State M), 0⟩ [] with
        | .done v c _ => show_ c.store 8 v
        | .stop why _ _ => .stops why
        | _ => .goesOn

/-- A tuple of a name and a value, as the list has it. -/
def pair (name value : Utf16) : V := .r n%"Record" [(n%"name", .s name), (n%"value", .s value)]

/-- spec 020 FR10 (URL §6.1): what `searchParams` has after `search` was set is what the URL's query says. The parser takes tabs and newlines out of the query (§4.4, step 3), so they are in neither
(`docs/spec-issues/search-setter-parses-the-input.md`). -/
theorem search_sets_what_the_query_says : same (searched u%"\ta") (.xs [.s u%"a", .xs [pair u%"a" u%""]]) = true := by decide +kernel

/-- spec 020 FR10 (URL §6.1): the empty String takes the query away, and all that `searchParams` had. -/
theorem search_is_taken_away : same (searched u%"") (.xs [.null, .xs []]) = true := by decide +kernel

end Web.UrlSettersTest
