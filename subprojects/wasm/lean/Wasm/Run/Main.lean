import Protocol.Batch
import Wasm.Names.Text
import Wasm.Run.Module
import Wasm.Run.Threads

/-!
# WebAssembly, for its suites and comparisons (spec 016 FR8)

`lean-web-wasm` answers a line of JSON for each line of JSON. It is asked

* `{"script": "<file>", "before": "<commands>", "command": <n>}`: what came of the command `n` of a script, when the commands `before` ran first, which define what every script finds there. The commands of a script build on each
  other, so the first question runs all of them, and the answers are kept until another script is asked for. The commands in a thread are counted behind the one that starts it. `"features"` has the names of the proposals that
  are on, with a space between them, and with `"annotations": true` a module also has to have right annotations and names;
* `{"modules": ["<hexadecimal digits>"]}`, and may be told `"features"`: whether these bytes are valid modules. With `"calls": [{"name": "<export>", "args": ["i32:5"]}]` they are instantiated one after the other, each with what the
  one before exports, and exports of the last one are called (`ofModules`). `"pages"` says how many pages a memory has room for, `"relaxed"`, from 0 to 3, that an operator may give any of its results, and which choice the
  relaxed operators make, and `"last": true` that the last one of several results is taken and not the first one;
* `{"decode": "<hexadecimal digits>"}`, and may be told `"locals"`, the most that a function can have, and `"features"`. It answers `{"module": true}`, if the bytes are a module in the binary format, whether or not it
  is valid, `{"malformed": "<the condition>", "place": <the byte>}`, if they are none, `{"needs": "<a proposal>"}`, if they need one that is off, and `{"limit": "locals"}`, if a function has more;
* `{"names": "<hexadecimal digits>"}` or `{"names of": "<a text>"}`, the second also with `"identifiers": true` if these are names, too: what is named in a module, by its name section or by the annotations of its text.
  It answers `{"names": {"functions": [[0, "f"]], "locals": [[0, [[1, "x"]]]], …}}` with the subsections that are there, `{"malformed names": "<the condition>"}` or `{"invalid names": "<the condition>"}`, if a module has names
  that are none or do not fit it, and what `decode` answers, if there is no module.

A condition is said by its name (FR12), as in `unknown "type" 3`. Values are written with their type and their bits.
-/

namespace Wasm.Run

open Protocol (Json)
open Script (Said nameOf)

/-- The answers to the commands of the last script. -/
structure Kept where
  file : String := ""
  features : Features := {}
  notes : Bool := false
  answers : Array Json := #[]

/-- What comes of all commands of a script. -/
def answers (f : Features) (notes : Bool) (before file : String) : IO (Except String (Array Json)) := do
  let some text := String.fromUTF8? (← IO.FS.readBinFile file) | return .error s!"{file} is no text"
  match Script.commandsOf before.toList, Script.commandsOf text.toList notes with
  | .error e, _ => return .error s!"what comes first is no script: {e.why.text}"
  | _, .error e => return .error s!"{file} is no script: {e.why.text}"
  | .ok first, .ok commands =>
    let (start, _) := ({ features := f } : Script.State).script first
    -- What comes first is only known by what it has registered.
    let start := { start with notes := notes, modules := [], instances := [] }
    return .ok ((start.script commands).2.map answer)

def decode (request : Json) : Except String Json := do
  let bytes ← request.get "decode" Json.hex?
  let most ← match request.field? "locals" with
    | none => pure none
    | some _ => some <$> request.get "locals" Json.nat?
  let f ← featuresOf request
  return match Binary.decode bytes { locals := most } f with
    | .ok _ => .obj [("module", .bool true)]
    | .error why => answerBytes why

/-! ## Names -/

/-- A name map as pairs of an index and a name. -/
def writeMap (m : NameMap) : Json := .arr (m.map fun (x, nm) => .arr [.num x.toNat, .str (String.ofList nm)])

/-- The subsections of a name section that are there, each under the word for it. -/
def writeNames (n : Extended.NameSection) : Json :=
  let one (word : String) (o : Option NameMap) : List (String × Json) := o.toList.map fun m => (word, writeMap m)
  let each (word : String) (o : Option IndirectNameMap) : List (String × Json) := o.toList.map fun m => (word, .arr (m.map fun (x, inner) => .arr [.num x.toNat, writeMap inner]))
  .obj (n.module.toList.map (fun nm => ("module", .str (String.ofList nm))) ++ one "functions" n.functions ++ each "locals" n.locals ++ each "labels" n.labels ++ one "types" n.types ++
    one "tables" n.tables ++ one "memories" n.memories ++ one "globals" n.globals ++ one "elems" n.elems ++ one "datas" n.datas ++ each "fields" n.fields ++ one "tags" n.tags ++
    each "parameters" n.parameters ++ each "tag parameters" n.tagParameters)

/-- The names in the bytes of a module: of its first name section, or nothing if it has none. -/
def namesOfBytes (request : Json) : Except String Json := do
  let bytes ← request.get "names" Json.hex?
  let f ← featuresOf request
  match Binary.decode bytes {} f with
  | .error why => return answerBytes why
  | .ok m => return match Extended.ofBytes m bytes with
    | [] => .obj [("names", .obj [])]
    | .ok n :: _ => .obj [("names", writeNames n)]
    | .error (.malformed why place) :: _ => .obj [("malformed names", .str (nameOf why)), ("place", .num place)]
    | .error (.invalid why) :: _ => .obj [("invalid names", .str (nameOf why))]

/-- The names that the annotations of a text give, and its identifiers if somebody asks for those. -/
def namesOfText (request : Json) : Except String Json := do
  let source := (← request.get "names of" Json.str?).toList
  let f ← featuresOf request
  let ids := match request.field? "identifiers" with
    | some (.bool true) => true
    | _ => false
  return match Text.parse (String.ofList source) f with
    | .error e => .obj [("malformed", .str (nameOf e.why)), ("place", .num e.place)]
    | .ok _ => match Extended.ofText source f ids with
      | .ok (_, n) => .obj [("names", writeNames n)]
      | .error e => .obj [("malformed names", .str (nameOf e.why)), ("place", .num (source.length - e.source.length))]

def respond (kept : Kept) (request : Json) : Except String (IO (Json × Kept)) := do
  if (request.field? "script").isNone then
    let has (name : String) : Bool := (request.field? name).isSome
    let out ← if has "modules" then ofModules request else if has "names" then namesOfBytes request else if has "names of" then namesOfText request else decode request
    return pure (out, kept)
  let file ← request.get "script" Json.str?
  let before ← request.get "before" Json.str?
  let n ← request.get "command" Json.nat?
  let f ← featuresOf request
  let notes ← request.getD "annotations" Json.bool? false
  return do
    let kept ← if kept.file = file ∧ kept.features = f ∧ kept.notes = notes then pure kept else match ← answers f notes before file with
      | .ok all => pure ⟨file, f, notes, all⟩
      | .error why => throw (IO.userError why)
    return ((kept.answers[n]?).getD (.obj [("broken", .str "the script has fewer commands")]), kept)

end Wasm.Run

def main : IO UInt32 := Protocol.serveFrom {} Wasm.Run.respond
