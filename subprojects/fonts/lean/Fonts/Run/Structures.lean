import Protocol.Batch
import Fonts.Gen.Index
import Fonts.Table.Device

/-!
# The structures that are written here, for the comparison with the standard's

The suite `fonts/structures` asks for every structure of the OpenType specification by its page and its caption, and
compares the rows (spec 064 FR23). It also asks which of the structures here the specification does not have. The structures come from
the pages themselves, through `spec-data/opentype/`; what a page has now is compared with what the library reads.
-/

namespace Fonts.Run

open Protocol

/-- The structures. A `Device` table is shown with its corrections, one by one. -/
def structures : List Layout := Gen.structures.flatten.map fun s =>
  if s.name = "Device" then { s with read? := some fun b => Common.DeviceTable.tree <$> Common.DeviceTable.read b } else s

/-- The tables of masks and of other numbers with a meaning. -/
def values : List Values := Gen.numbers.flatten

/-- The answer to `{"structure": [<page>, <caption>]}`: the rows, each with a type and a name. -/
def rowsOf (page caption : String) : Json :=
  match structures.find? fun s => s.page = page ∧ s.caption = caption with
  | some s => .obj [("rows", .arr (s.rows.map fun (type, name) => .arr [.str type, .str name]))]
  | none => Protocol.unsupported "not written yet"

/-- The answer to `{"values": [<page>, <caption>]}`: the rows, each with the first and the last number and what they stand for. -/
def valuesOf (page caption : String) : Json :=
  match values.find? fun s => s.page = page ∧ s.caption = caption with
  | some s => .obj [("rows", .arr (s.rows.map fun (first, last, words) => .arr [.num first, .num last, .str words]))]
  | none => Protocol.unsupported "not written yet"

/-- The answer to `{"structures": [[<page>, <caption>], …]}` and to `{"allValues": …}`, which are all of the standard's: the ones
here that are none of them. -/
def unknown (here standard : List (String × String)) : Json :=
  .obj [("unknown", .arr ((here.filter (!standard.contains ·)).map fun (page, caption) => .arr [.str page, .str caption]))]

end Fonts.Run
