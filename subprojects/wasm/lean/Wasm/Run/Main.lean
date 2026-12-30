import Protocol.Batch
import Wasm.Binary.Modules

/-!
# WebAssembly, for its suites (spec 016 FR8)

`lean-web-wasm` answers a line of JSON for each line of JSON. It is asked `{"decode": "<hexadecimal digits>"}`, and may be told `"locals"`, the most
that a function can have. It answers

* `{"module": true}`, if the bytes are a module in the binary format, whether or not it is valid;
* `{"malformed": "<why>", "place": <the byte>}`, if they are none. The words are those that the core suite expects (FR12);
* `{"limit": "locals"}`, if a function has more.

A command of a script that nothing here can do yet is asked as `{"needs": "<what>"}`, and is answered with `{"unsupported": "<what>"}`. With
`"decode"` beside it the bytes are read first, and an error in them is the answer.
-/

namespace Wasm.Run

open Protocol (Json)

def respond (request : Json) : Except String (IO Json) := do
  let needs := request.field? "needs" >>= Json.str?
  if let (some what, none) := (needs, request.field? "decode") then return pure (Protocol.unsupported what)
  let bytes ← request.get "decode" Json.hex?
  let most ← match request.field? "locals" with
    | none => pure none
    | some _ => some <$> request.get "locals" Json.nat?
  return pure (match Binary.decode bytes { locals := most } with
    | .ok _ => match needs with
      | some what => Protocol.unsupported what
      | none => .obj [("module", .bool true)]
    | .error (.malformed why place) => .obj [("malformed", .str why.text), ("place", .num place)]
    | .error .tooManyLocals => Protocol.limit "locals")

end Wasm.Run

def main : IO UInt32 := Protocol.serve Wasm.Run.respond
