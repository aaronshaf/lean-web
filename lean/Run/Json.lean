import EcmaParse.Json.Valid
import Protocol.Batch

/-!
# Files of JSON, one per line

`lean-web-json` says of each file whether it is a JSON text, for the suite `json` (spec 015 FR9, spec 006 FR16). It asks the parser that `JSON.parse` asks, which is made from the productions
of ECMA-404 (`EcmaParse.Json.valid_iff`).

A request is `{"bytes": "5b5d"}`, the bytes of a file in hexadecimal digits. The answer is `{"is": "a text"}`, `{"is": "no text"}`, or `{"is": "no code points"}` for bytes that are not UTF-8: ECMA-404 is
about "a sequence of Unicode code points" (§2), and says nothing of how they are written.
-/

namespace Run.Json

open EcmaParse Ecma.Notation

/-- The value of a hexadecimal digit. -/
def digit? (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 0x30).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 0x57).toUInt8
  else none

/-- The bytes that these digits spell, behind those of `done`. -/
def bytes (done : ByteArray) : List Char → Option ByteArray
  | [] => some done
  | a :: b :: rest => do bytes (done.push ((← digit? a) * 16 + (← digit? b))) rest
  | [_] => none

/-- What these bytes are. -/
def what (file : ByteArray) : Protocol.Json :=
  match String.fromUTF8? file with
  | none => says "no code points"
  | some text => match Json.lexer.whole n%"JSONText" 0 (Json.places (text.toList.map (·.toNat))) with
    | some (.ok (some _)) => says "a text"
    | some (.ok none) => says "no text"
    | _ => Protocol.unsupported "the parser gave no answer"
where
  says (it : String) : Protocol.Json := .obj [("is", .str it)]

/-- The answer to a request. -/
def respond (request : Protocol.Json) : Except String (IO Protocol.Json) := do
  let digits ← request.get "bytes" Protocol.Json.str?
  match bytes .empty digits.toList with
  | some file => return pure (what file)
  | none => .error "`bytes` are two hexadecimal digits for each byte"

end Run.Json

def main : IO UInt32 := Protocol.serve Run.Json.respond
