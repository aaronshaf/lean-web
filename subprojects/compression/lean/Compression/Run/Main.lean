import Compression.Brotli.Stream
import Compression.Gzip
import Compression.Lzw.Expand
import Compression.Zlib
import Compression.Zstd.Frame
import Protocol.Batch

/-!
# The decoders, for the suites (spec 062 FR5)

`lean-web-compression` answers a line of JSON for each line of JSON:

* it is asked `{"format": …, "data": "<hexadecimal digits>"}`, and may be told `"rules": "reference"`, where the text and the
  reference decoder are not the same, `"dictionary": "<digits>"`, and the limits `"output": <bytes>` and `"window": <bytes>`. LZW
  has no reference decoder, and takes the rules `"wuffs"`, `"firefox"` and `"webkit"`; the minimum code size of an image is its
  `"size"`. The format `"gif"` has the `"images"` of a file, each with a `"size"`, its `"data"` and how many values it has, its
  `"area"`;
* it answers `{"ended": …, "used": …, "seen": …, "size": …, "crc32": …}`: how the run ended (`done`, `needsInput`, `limit.` and
  its name, `error.` and its name), how many bytes were used, how many it takes to see that end, and the size and the CRC-32 of
  the output. With `"crc64": true` it gives the CRC-64 too, which the names of some published streams have, and with
  `"show": <bytes>` the `"output"` itself, if it is no longer than that. Each of the images of a file has an answer of its own
  in `"images"`.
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

/-- The fewest bytes from `low` on with which a decoder says what is wrong, if `high` are enough: an error stays one whatever
follows (`Format.decode_refused`). A part of a file may be a whole file. -/
def fewest {ε : Type} (decode : ByteArray → Decoded ε) (data : ByteArray) : (fuel low high : Nat) → Nat
  | 0, _, high => high
  | fuel + 1, low, high =>
    if low ≥ high then high
    else
      let middle := (low + high) / 2
      match (decode (data.extract 0 middle)).ended with
      | .needsInput | .done => fewest decode data fuel (middle + 1) high
      | _ => fewest decode data fuel low middle

/-- The CRC-64 that the .xz format uses, bit after bit, in hexadecimal digits. -/
def crc64 (bytes : ByteArray) : String :=
  let step (crc : UInt64) := if crc &&& 1 = 0 then crc >>> 1 else crc >>> 1 ^^^ 0xC96C5795D7870F42
  let crc := bytes.foldl (init := (0 : UInt64) - 1) fun crc b =>
    step (step (step (step (step (step (step (step (crc ^^^ b.toUInt64))))))))
  let digits := String.ofList (Nat.toDigits 16 (crc ^^^ ((0 : UInt64) - 1)).toNat)
  "".pushn '0' (16 - digits.length) ++ digits

/-- What a decoder makes of some bytes. An output of up to `shown` bytes is shown. -/
def answer {ε : Type} [Repr ε] (decode : ByteArray → Decoded ε) (data : ByteArray) (hasCrc64 : Bool) (shown : Option Nat) :
    Json :=
  let d := decode data
  let seen := match d.ended with
    | .done => d.used
    | .needsInput => data.size
    | .limit _ | .error _ => fewest decode data 64 0 data.size
  .obj ([("ended", .str (ending d.ended)), ("used", .num d.used), ("seen", .num seen), ("size", .num d.output.size),
    ("crc32", .num (Crc32.of d.output).toNat)] ++ (if hasCrc64 then [("crc64", .str (crc64 d.output))] else []) ++
    if shown.any (d.output.size ≤ ·) then [("output", .ofHex d.output)] else [])

/-- What the images of a GIF come to, one after the other: how each ends, and its values. The table goes from one to the next, for
Firefox has only one; whether the next image sees it is in the rules. -/
def images (rules : Lzw.Rules) : List (Nat × ByteArray × Nat) → Lzw.Table → List Json
  | [], _ => []
  | (size, codes, area) :: rest, table =>
    let d := Lzw.expand size codes {} rules table (some area)
    .obj [("ended", .str (ending d.ended)), ("output", .ofHex d.output)] ::
      images rules rest (if rules.startsAnew then #[] else d.table)

/-- A field that may be missing. -/
def optional {α : Type} (name : String) (as : Json → Option α) (request : Json) : Except String (Option α) :=
  match request.field? name with
  | none => .ok none
  | some _ => some <$> request.get name as

/-- An image of a request: its minimum code size, its codes, and how many values it has. -/
def image? (image : Json) : Option (Nat × ByteArray × Nat) := do
  return (← image.field? "size" >>= Json.nat?, ← image.field? "data" >>= Json.hex?, ← image.field? "area" >>= Json.nat?)

/-- The answer to a request. -/
def respond (request : Json) : Except String (IO Json) := do
  let format ← request.get "format" Json.str?
  let data ← if format = "gif" then pure .empty else request.get "data" Json.hex?
  let limits : Limits := { output := ← optional "output" Json.nat? request, window := ← optional "window" Json.nat? request }
  let dictionary ← optional "dictionary" Json.hex? request
  let named := (← optional "rules" Json.str? request).getD "standard"
  let lzw ← match named with
    | "wuffs" => pure Lzw.Rules.wuffs
    | "firefox" => pure Lzw.Rules.firefox
    | "webkit" => pure Lzw.Rules.webkit
    | "standard" | "reference" => pure Lzw.Rules.standard
    | other => .error s!"no rules `{other}`"
  let isReference := named == "reference"
  let rules : Deflate.Rules := if isReference then .zlib else .standard
  let hasCrc64 := (request.field? "crc64").isSome
  let shown ← optional "show" Json.nat? request
  let answer {ε : Type} [Repr ε] (decode : ByteArray → Decoded ε) : Except String (IO Json) :=
    pure (pure (answer decode data hasCrc64 shown))
  match format with
  | "deflate" => answer (Deflate.decode · limits rules (dictionary.getD .empty))
  | "zlib" => answer (Zlib.decode · limits rules dictionary.toList)
  | "gzip" => answer (Gzip.decode · limits rules)
  | "gzip-file" => answer (Gzip.decodeFile · limits rules)
  | "brotli" => answer (Brotli.decode · limits (if isReference then .reference else .standard) (dictionary.getD .empty))
  | "brotli-large" =>
    answer (Brotli.decode · limits (if isReference then .referenceLarge else .shared) (dictionary.getD .empty))
  | "lzw" =>
    let size ← request.get "size" Json.nat?
    answer (Lzw.decode size · limits lzw)
  | "gif" =>
    let all ← request.get "images" fun images => images.arr? >>= (·.mapM image?)
    return pure (.obj [("images", .arr (images lzw all #[]))])
  | "zstd" | "zstd-file" =>
    let rules : Zstd.Rules := if isReference then .reference else .standard
    let known : Except Zstd.Error Zstd.Dictionary := match dictionary with
      | none => .ok .none
      | some bytes => Zstd.Dictionary.of bytes rules
    match known with
    | .error e => answer fun _ => ⟨.empty, 0, .error e⟩
    | .ok dictionary =>
      if format = "zstd" then answer (Zstd.decode · limits rules dictionary)
      else answer (Zstd.decodeFrames · limits rules dictionary)
  | _ => return pure (Protocol.unsupported format)

end Compression.Run

def main : IO UInt32 := Protocol.serve Compression.Run.respond
