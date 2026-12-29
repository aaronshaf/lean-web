import Std.Data.HashSet
import Protocol.Batch
import Fonts.Record

/-!
# All that some bytes say

Structures with everything they lead to, each number with where it is: what the suite `fonts/examples` compares with the examples
of the specification, and what is compared with another reader for whole fonts (spec 064 FR1, FR23).
-/

namespace Fonts.Run

open Protocol

/-- A number or a tag, with the names that lead to it in its structure, such as `scriptRecords[1].scriptOffset`. -/
structure Found.Field where
  path : String
  type : String
  /-- Where it is, and how many bytes it has. What is made of the bytes of several has none. -/
  position : Nat
  size : Nat
  value : Json
  /-- For an offset the name of what it leads to, and where that is. -/
  target : Option (String × Nat) := none

/-- A structure that is there, or what is wrong with it. -/
structure Found where
  name : String
  start : Nat
  fields : Except Fault (Array Found.Field)

/-- The fields of the structures around something, the innermost first. -/
abbrev Around := List (String × Tree)

/-- What is at a place that a record has only words for, by these words and by what is around it: how it is read, and a name that is
another one when it is read otherwise. -/
abbrev Knows := Around → String → Option (String × (Bytes → Read Tree))

/-- What is still to be looked at. -/
structure Ahead where
  name : String
  start : Nat
  around : Around
  get : Unit → Read Tree

/-- The fields of a structure at a position, and the position after it. What its offsets lead to is put aside. -/
partial def fieldsOf (knows : Knows) (around : Around) (path : String) (start : Nat) :
    Tree → StateT (Array Found.Field × Array Ahead) (Except Fault) Nat
  | .number type size n => put { path, type, position := start, size, value := .num n }
  | .tag t => put { path, type := "Tag", position := start, size := 4, value := .str (toString t) }
  | .place type size place to => do
    if let some (name, read) := knows around to then
      link place.offset ⟨name, place.base.start + place.offset, around, fun _ => place.bytes >>= read⟩
    put { path, type, position := start, size, value := .num place.offset, target := some (to, place.base.start + place.offset) }
  | .link type size offset base to get => do
    link offset ⟨to, base + offset, around, get⟩
    put { path, type, position := start, size, value := .num offset, target := some (to, base + offset) }
  | .list count stride get => do
    -- bytes are one field, however many they are
    if count > 0 ∧ stride = 1 then
      if let .number "uint8" 1 _ ← get 0 then
        return ← put { path, type := "uint8[]", position := start, size := count, value := .null }
    let mut position := start
    for k in [0:count] do
      let after ← fieldsOf knows around s!"{path}[{k}]" position (← get k)
      position := if stride = 0 then after else start + (k + 1) * stride
    return position
  | .fields _ all => all.foldlM (init := start) fun position (name, tree) =>
      fieldsOf knows (all ++ around) (if path = "" then name else s!"{path}.{name}") position tree
  | .absent => return start
where
  put (field : Found.Field) : StateT (Array Found.Field × Array Ahead) (Except Fault) Nat := do
    modify fun (fields, ahead) => (fields.push field, ahead)
    return field.position + field.size
  -- an offset of 0 leads nowhere (`otff#data-types`)
  link (offset : Nat) (next : Ahead) : StateT (Array Found.Field × Array Ahead) (Except Fault) Unit := do
    unless offset = 0 do modify fun (fields, ahead) => (fields, ahead.push next)

/-- Everything that some structures lead to. What several lead to is looked at once: `known` has the names and the places. -/
partial def walk (knows : Knows) (ahead : Array Ahead) : StateM (Std.HashSet (String × Nat) × Array Found) Unit := do
  let some next := ahead.back? | return
  let mut ahead := ahead.pop
  let (known, found) ← getModify fun _ => ({}, #[])
  if known.contains (next.name, next.start) then set (known, found)
  else
    let read : Read (String × Array Found.Field × Array Ahead) := do
      let tree ← next.get ()
      let name := match tree with
        | .fields name _ => name
        | _ => next.name
      let (_, fields, ahead) ← (fieldsOf knows next.around "" next.start tree).run (#[], #[])
      return (name, fields, ahead)
    let known := known.insert (next.name, next.start)
    match read with
    | .error fault => set (known, found.push { name := next.name, start := next.start, fields := .error fault })
    | .ok (name, fields, more) =>
      set (known, found.push { name, start := next.start, fields := .ok fields })
      ahead := ahead ++ more
  walk knows ahead

/-- All that a tree has, which begins at a position. -/
def found (knows : Knows) (name : String) (start : Nat) (get : Unit → Read Tree) : Array Found :=
  ((walk knows #[⟨name, start, [], get⟩]).run ({}, #[])).2.2

/-- The words for a fault. -/
def words : Fault → String
  | .broken why => why
  | .version of => s!"an unknown version of {of}"
  | .unsupported what => s!"unsupported: {what}"
  | .limit which => s!"limit: {which}"

def Found.Field.json (f : Found.Field) : Json :=
  .obj ([("path", .str f.path), ("type", .str f.type), ("position", .num f.position), ("size", .num f.size), ("value", f.value)] ++
    match f.target with
    | some (to, target) => [("to", .str to), ("target", .num target)]
    | none => [])

def Found.json (f : Found) : Json := .obj [("name", .str f.name), ("start", .num f.start), match f.fields with
  | .ok fields => ("fields", .arr (fields.toList.map Found.Field.json))
  | .error fault => ("fault", .str (words fault))]

/-- The answer to `{"walk": [[<page>, <caption>, <position>], …], "bytes": "<hexadecimal digits>"}`, where the first ones are places in
these bytes at which a structure begins: the names of these structures here, and all that is read. A structure to which another one
leads is only read from there; one that has to be told something else cannot be read otherwise. -/
def walkFrom (structures : List Layout) (bytes : Bytes) (starts : List Json) : Except String Json := do
  let mut names := #[]
  let mut state : Std.HashSet (String × Nat) × Array Found := ({}, #[])
  for start in starts do
    let .arr [.str page, .str caption, .num position] := start | throw "a start is a page, a caption and a position"
    let some layout := structures.find? fun s => s.page = page ∧ s.caption = caption
      | throw s!"no structure `{caption}` of `{page}`"
    names := names.push layout.name
    let position := position.toNat
    if let some read := layout.read? then
      unless state.2.any (·.start = position) do
        let next : Ahead := ⟨layout.name, position, [], fun _ => bytes.drop position >>= read⟩
        state := ((walk (fun _ _ => none) #[next]).run state).2
  return .obj [("names", .arr (names.toList.map .str)), ("found", .arr (state.2.toList.map Found.json))]

end Fonts.Run
