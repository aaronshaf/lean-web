import Net.Gen.Names
import Net.Http.Structured
import Net.Run.Read

/-!
# Structures, rules and tables, by the names that their texts give them

`ask` is one of these; a name has the module's short one in front, `Http2.HttpFrame` or `Http.Accept`:

- `names` lists all names of a `kind`: `structures`, each with what it depends on, `rules`, `tables`, `ranges` or `codes`.
- `read` reads `bytes`, in hexadecimal digits, as the structure `name` with its `arguments`, which are numbers or words, and
  says the value, how many of the bytes it has, and whether it is written as the same ones again.
- `find` says how `value` is a text of the rule `name`, by all rules inside of it, each with how deep it stands; `deep` is how
  often a rule may stand in itself.
- `table` shows the list or example `name`, `code` gives the number of the code `name`, and `isIn` says whether a `code` is in
  the range `name`.
-/

namespace Net.Run

open Protocol (Json)

/-- What was found under a name. -/
def named? {α : Type} (all : List (String × α)) (r : Json) : Except String α := do
  let name ← r.get "name" Json.str?
  match all.lookup name with
  | some own => return own
  | none => throw s!"no `{name}`"

def shownJson : Shown → Json
  | .wrong why => .obj [("wrong", .str (toString (repr why)))]
  | .value own size isWrittenAgain =>
    .obj [("value", .str own), ("size", ofNat size), ("isWrittenAgain", .bool isWrittenAgain)]

def read (r : Json) : Answer := do
  let own ← named? (Names.structures.map fun own => (own.name, own)) r
  let some arguments := (← r.getD "arguments" Json.arr? []).mapM (fun
    | .str own => some own
    | .num (.ofNat n) => some (toString n)
    | _ => none) | throw "an argument is a number or a word"
  match own.read arguments (← r.get "bytes" Json.hex?) with
  | some shown => return shownJson shown
  | none => throw s!"`{own.name}` goes by {own.arguments}"

def find (r : Json) : Answer := do
  let rule ← named? Names.rules r
  let value ← bytes r "value"
  -- A rule with a name of its own begins with itself.
  return ofOption (fun all => .arr (all.flatMap fun (own : Found) => (own.flat value).map fun (deep, name, text) =>
    .arr [ofNat deep, .str name, .ofBytes text])) (rule.find value (← r.getD "deep" Json.nat? 0))

def namesOf (r : Json) : Answer := do
  match ← r.get "kind" Json.str? with
  | "structures" => return .arr (Names.structures.map fun own => .arr [.str own.name, .arr (own.arguments.map .str)])
  | "rules" => return .arr (Names.rules.map fun (name, _) => .str name)
  | "tables" => return .arr (Names.tables.map fun (name, _) => .str name)
  | "ranges" => return .arr (Names.ranges.map fun (name, _) => .str name)
  | "codes" => return .arr (Names.codes.map fun (name, _) => .str name)
  | other => throw s!"no kind `{other}`"

def byName : List (String × (Json → Answer)) := [
  ("names", namesOf), ("read", read), ("find", find),
  ("table", fun r => return .str ((← named? Names.tables r) ())), ("code", fun r => return ofNat (← named? Names.codes r)),
  ("isIn", fun r => return .bool ((← named? Names.ranges r) (← nat r "code")))]

end Net.Run
