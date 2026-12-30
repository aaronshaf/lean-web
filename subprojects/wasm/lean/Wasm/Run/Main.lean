import Protocol.Batch
import Wasm.Run.Script

/-!
# WebAssembly, for its suites (spec 016 FR8)

`lean-web-wasm` answers a line of JSON for each line of JSON. It is asked

* `{"script": "<file>", "before": "<commands>", "command": <n>}`: what came of the command `n` of a script of the core suite, when the commands `before` ran first, which define what every script finds there. The commands of a
  script build on each other, so the first question runs all of them, and the answers are kept until another script is asked for;
* `{"decode": "<hexadecimal digits>"}`, and may be told `"locals"`, the most that a function can have. It answers `{"module": true}`, if the bytes are a module in the binary format, whether or not it is valid,
  `{"malformed": "<the condition>", "place": <the byte>}`, if they are none, and `{"limit": "locals"}`, if a function has more.

A condition is said by its name (FR12), as in `unknown "type" 3`. Values are written with their type and their bits.
-/

namespace Wasm.Run

open Protocol (Json)
open Script (Said nameOf)

/-- A value as its type and its bits. -/
def write : Val → String
  | .CONST .I32 c => s!"i32:{c.toNat}"
  | .CONST .I64 c => s!"i64:{c.toNat}"
  | .CONST .F32 c => s!"f32:{(Machine.bitsOf .F32 c).getD 0}"
  | .CONST .F64 c => s!"f64:{(Machine.bitsOf .F64 c).getD 0}"
  | .VCONST _ c => s!"v128:{c.toNat}"
  | .REF_NULL_ADDR => "ref.null"
  | .REF_I31_NUM i => s!"ref.i31:{i.toNat}"
  | .REF_STRUCT_ADDR _ => "ref.struct"
  | .REF_ARRAY_ADDR _ => "ref.array"
  | .REF_FUNC_ADDR _ => "ref.func"
  | .REF_EXN_ADDR _ => "ref.exn"
  | .REF_HOST_ADDR a => s!"ref.host:{a}"
  | .REF_EXTERN (.REF_HOST_ADDR a) => s!"ref.extern:{a}"
  | .REF_EXTERN _ => "ref.extern"

def answer : Said → Json
  | .done => .obj [("done", .bool true)]
  | .values vs => .obj [("values", .arr (vs.map fun v => .str (write v)))]
  | .trap why => .obj [("trap", .str (nameOf why))]
  | .exhausted => .obj [("exhausted", .bool true)]
  | .exception => .obj [("exception", .bool true)]
  | .malformed why source => .obj [("malformed", .str why), ("at", .str (String.ofList (source.take 8)))]
  | .invalid why => .obj [("invalid", .str (nameOf why))]
  | .unlinkable why => .obj [("unlinkable", .str (nameOf why))]
  | .tooLong => Protocol.limit "steps"
  | .broken what => .obj [("broken", .str what)]

/-- The answers to the commands of the last script. -/
structure Kept where
  file : String := ""
  answers : Array Json := #[]

/-- What comes of all commands of a script. -/
def answers (before file : String) : IO (Except String (Array Json)) := do
  let some text := String.fromUTF8? (← IO.FS.readBinFile file) | return .error s!"{file} is no text"
  match Script.commandsOf before.toList, Script.commandsOf text.toList with
  | .error e, _ => return .error s!"what comes first is no script: {e.why.text}"
  | _, .error e => return .error s!"{file} is no script: {e.why.text}"
  | .ok first, .ok commands =>
    let start := first.foldl (init := ({} : Script.State)) fun st c => (st.command c).1
    -- What comes first is only known by what it has registered.
    let start := { start with modules := [], instances := [] }
    return .ok (commands.foldl (init := (start, #[])) fun (st, out) c => let (st, said) := st.command c; (st, out.push (answer said))).2

def decode (request : Json) : Except String Json := do
  let bytes ← request.get "decode" Json.hex?
  let most ← match request.field? "locals" with
    | none => pure none
    | some _ => some <$> request.get "locals" Json.nat?
  return match Binary.decode bytes { locals := most } with
    | .ok _ => .obj [("module", .bool true)]
    | .error (.malformed why place) => .obj [("malformed", .str (nameOf why)), ("place", .num place)]
    | .error .tooManyLocals => Protocol.limit "locals"

def respond (kept : Kept) (request : Json) : Except String (IO (Json × Kept)) := do
  if (request.field? "script").isNone then
    let out ← decode request
    return pure (out, kept)
  let file ← request.get "script" Json.str?
  let before ← request.get "before" Json.str?
  let n ← request.get "command" Json.nat?
  return do
    let kept ← if kept.file = file then pure kept else match ← answers before file with
      | .ok all => pure ⟨file, all⟩
      | .error why => throw (IO.userError why)
    return ((kept.answers[n]?).getD (.obj [("broken", .str "the script has fewer commands")]), kept)

end Wasm.Run

def main : IO UInt32 := Protocol.serveFrom {} Wasm.Run.respond
