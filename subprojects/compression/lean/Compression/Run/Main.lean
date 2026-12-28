import Compression.Gzip
import Compression.Zlib
import Protocol.Batch

/-!
# The decoders, for the suites (spec 062 FR5)

`lean-web-compression` answers a line of JSON for each line of JSON:

* it is asked `{"format": …, "data": "<hexadecimal digits>"}`, and may be told `"rules": "zlib"`, where the text and zlib are not
  the same, `"dictionary": "<digits>"` and `"output": <most bytes>`;
* it answers `{"ended": …, "used": …, "seen": …, "size": …, "crc32": …}`: how the run ended (`done`, `needsInput`, `limit.` and
  its name, `error.` and its name), how many bytes were used, how many it takes to see that end, and the size and the CRC-32 of
  the output.
-/

namespace Compression.Run

open Protocol (Json)

/-- The name of a value without arguments, or of one inside of another, with a dot between the words. -/
def nameOf {α : Type} [Repr α] (a : α) : String :=
  let words := (toString (repr a)).splitOn " " |>.map fun word => (word.splitOn ".").getLastD word
  ".".intercalate (words.map fun word => (word.replace "(" "").replace ")" "")

/-- How a run ended. -/
def ending {ε : Type} [Repr ε] : End ε → String
  | .done => "done"
  | .needsInput => "needsInput"
  | .limit l => s!"limit.{nameOf l}"
  | .error e => s!"error.{nameOf e}"

/-- The fewest bytes from `low` on with which a decoder does not ask for more, if `high` are enough. That they decide what
follows is `Format.decode_same`, and for errors `Format.runFrom_error`. -/
def fewest {ε : Type} (decode : ByteArray → Decoded ε) (data : ByteArray) : (fuel low high : Nat) → Nat
  | 0, _, high => high
  | fuel + 1, low, high =>
    if low ≥ high then high
    else
      let middle := (low + high) / 2
      match (decode (data.extract 0 middle)).ended with
      | .needsInput => fewest decode data fuel (middle + 1) high
      | _ => fewest decode data fuel low middle

/-- What a decoder makes of some bytes. -/
def answer {ε : Type} [Repr ε] (decode : ByteArray → Decoded ε) (data : ByteArray) : Json :=
  let d := decode data
  let seen := match d.ended with
    | .done => d.used
    | .needsInput => data.size
    | .limit _ | .error _ => fewest decode data 64 0 data.size
  .obj [("ended", .str (ending d.ended)), ("used", .num d.used), ("seen", .num seen), ("size", .num d.output.size),
    ("crc32", .num (Crc32.of d.output).toNat)]

/-- A field that may be missing. -/
def optional {α : Type} (name : String) (as : Json → Option α) (request : Json) : Except String (Option α) :=
  match request.field? name with
  | none => .ok none
  | some _ => some <$> request.get name as

/-- The answer to a request. -/
def respond (request : Json) : Except String (IO Json) := do
  let format ← request.get "format" Json.str?
  let data ← request.get "data" Json.hex?
  let limits : Limits := { output := ← optional "output" Json.nat? request }
  let dictionary ← optional "dictionary" Json.hex? request
  let rules ← match ← optional "rules" Json.str? request with
    | none | some "standard" => pure Deflate.Rules.standard
    | some "zlib" => pure Deflate.Rules.zlib
    | some other => .error s!"no rules `{other}`"
  match format with
  | "deflate" => return pure (answer (Deflate.decode · limits rules (dictionary.getD .empty)) data)
  | "zlib" => return pure (answer (Zlib.decode · limits rules dictionary.toList) data)
  | "gzip" => return pure (answer (Gzip.decode · limits rules) data)
  | "gzip-file" => return pure (answer (Gzip.decodeFile · limits rules) data)
  | _ => return pure (Protocol.unsupported format)

end Compression.Run

def main : IO UInt32 := Protocol.serve Compression.Run.respond
