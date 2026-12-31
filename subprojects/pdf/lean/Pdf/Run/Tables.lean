import Pdf.Gen.Tables
import Pdf.Run.Words

/-!
# The tables of entries for their comparison with the Arlington PDF model (spec 070 FR3, FR21)

`{"entry": {"tables": ["166", "172"], "key": "Rect"}}` asks what these tables say of a key, and `{"entry": {}}` for the numbers of all
tables with their keys. A condition is a list whose first element says what is asked, such as `["is", "Subtype", "/Link"]`, and so is what
an entry needs.
-/

namespace Pdf.Run.Tables

open Protocol (Json)

def ofKind : Kind → Json
  | .arrayOf kind => .arr [.str "arrayOf", ofKind kind]
  | kind => .str (wordOf kind)

def term (name : String) (keys : List String) : Json := .arr (.str name :: keys.map .str)

def ofCondition : Condition → Json
  | .has key => term "has" [key]
  | .lacks key => term "lacks" [key]
  | .hasAny keys => term "hasAny" keys
  | .hasAll keys => term "hasAll" keys
  | .lacksAll keys => term "lacksAll" keys
  | .is key values => .arr ([.str "is", .str key] ++ values.map ofObject)
  | .above key number => .arr [.str "above", .str key, .num number]
  | .hasKind key kind => .arr [.str "hasKind", .str key, ofKind kind]
  | .hasItem key kind => .arr [.str "hasItem", .str key, ofKind kind]
  | .from version => .arr [.str "from", ofVersion version]
  | .versions first last => .arr [.str "versions", ofVersion first, ofVersion last]
  | .fact fact => term "fact" [wordOf fact]
  | .not condition => .arr [.str "not", ofCondition condition]
  | .and a b => .arr [.str "and", ofCondition a, ofCondition b]
  | .or a b => .arr [.str "or", ofCondition a, ofCondition b]

def ofNeed : Need → Json
  | .required => term "required" []
  | .optional => term "optional" []
  | .requiredIf condition => .arr [.str "requiredIf", ofCondition condition]
  | .optionalIf condition => .arr [.str "optionalIf", ofCondition condition]
  | .absentIf condition => .arr [.str "absentIf", ofCondition condition]
  | .onlyIf condition => .arr [.str "onlyIf", ofCondition condition]
  | .mayBeRequired condition => .arr [.str "mayBeRequired", ofCondition condition]
  | .recommended => term "recommended" []
  | .recommendedIf condition => .arr [.str "recommendedIf", ofCondition condition]
  | .discouragedIf condition => .arr [.str "discouragedIf", ofCondition condition]
  | .since version => .arr [.str "since", ofVersion version]
  | .sinceIf version condition => .arr [.str "sinceIf", ofVersion version, ofCondition condition]
  | .deprecated version => .arr [.str "deprecated", ofVersion version]
  | .kindDeprecated kind version => .arr [.str "kindDeprecated", ofKind kind, ofVersion version]
  | .lowerCaseDeprecated version => .arr [.str "lowerCaseDeprecated", ofVersion version]
  | .amended key version => .arr [.str "amended", .str key, ofVersion version]
  | .indirect => term "indirect" []
  | .direct => term "direct" []
  | .prefersIndirect => term "prefersIndirect" []
  | .inheritable => term "inheritable" []
  | .notInheritable => term "notInheritable" []
  | .inheritableIf fact => term "inheritableIf" [wordOf fact]
  | .seeText => term "seeText" []

def ofValue (value : Value) : Json :=
  .obj ([("is", ofObject value.object)] ++ (value.since.map fun version => ("since", ofVersion version)).toList
    ++ (value.deprecated.map fun version => ("deprecated", ofVersion version)).toList)

def ofDefault : Default → Json
  | .value object => .arr [.str "value", ofObject object]
  | .entry key => term "entry" [key]
  | .pair first key => .arr [.str "pair", ofObject first, .str key]
  | .viewers => term "viewers" []
  | .none => term "none" []

/-- The keys that a row is about, and what it says of others that it doesn't name. -/
def keysOf (entry : Entry) : List Json := match entry.key with
  | .every kind => [.str s!"* {wordOf kind}"]
  | key => key.names.map .str

def ofEntry (table : Table) (entry : Entry) : Json :=
  .obj [("table", .str table.number), ("keys", .arr (keysOf entry)), ("kinds", .arr (entry.kinds.map ofKind)),
    ("needs", .arr (entry.needs.map ofNeed)),
    ("values", .arr (entry.values.map ofValue)), ("isClosed", .bool entry.isClosed), ("default", (entry.default.map ofDefault).getD .null)]

def answer (request : Json) : Except String Json := do
  let some (.str key) := request.field? "key" |
    return .arr (Gen.tables.map fun table => .obj [("table", .str table.number), ("clause", .str table.clause),
      ("keys", .arr (table.entries.flatMap keysOf))])
  let some (.arr numbers) := request.field? "tables" | throw "no `tables`"
  let isNamed (table : Table) : Bool := numbers.any fun | .str number => number == table.number | _ => false
  let named := Gen.tables.filter isNamed
  -- A row about all others is about a key that no row names.
  let own := named.filterMap fun table => (table.entry? key).map (table, ·)
  let found := if own.isEmpty then named.flatMap fun table => (table.entries.filter (·.key matches .every _)).map (table, ·) else own
  return .arr (found.map fun (table, entry) => ofEntry table entry)

end Pdf.Run.Tables
