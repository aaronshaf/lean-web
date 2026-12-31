import Codecs.H264.Check
import Codecs.H264.Read
import Codecs.Notation.Trace
import Protocol.Batch

/-!
# The headers of a stream, element by element

The answer to `{"headers": "h264", "stream": "<hexadecimal digits>"}`, a byte stream: for each NAL unit how its reading ended, and its elements in the order in which
they stand, each with its value. With `"elements"`, a list of names, it is what these stand for behind the last unit, whether they are written there or inferred, or why
the headers are not what the text allows. With `"h264-check"` it is everything that the text asks of these headers and they do not keep to.
-/

namespace Codecs.Run

open Protocol

namespace H264

open Codecs.H264 Codecs.Notation

def traced : Except String (Linked × Array String) := do
  let (program, names) := program.traced
  return (← program.link, names)


def headers (stream : ByteArray) : Except String Json := do
  let (l, names) ← traced
  let (_, all) := (units stream).foldl (init := ((start : Codecs.H264.State), ([] : List Json))) fun (s, all) data =>
    let (s, left) := unit l data { s with own := { s.own with shown := #[] } }
    let own := (elements names left).map fun (name, value) => .arr [.str name, .num value]
    (s, .obj [("ended", .str (ending left)), ("elements", .arr own)] :: all)
  return .obj [("units", .arr all.reverse)]

/-- What these names stand for behind the last NAL unit that is read, or why there is none. -/
def ofNames (stream : ByteArray) (names : List String) : Json := match valuesOf stream names with
  | .error why => .obj [("error", .str why)]
  | .ok all => .obj ((names.zip all).map fun (name, value) => (name, value.elim .null .num))

/-- What the text asks of the headers and does not hold: the units by their numbers, each with its sentences. -/
def wrong (stream : ByteArray) : Except String Json := do
  let all ← problems stream
  return .obj [("problems", .arr (all.map fun (number, own) => .arr (.num number :: own.map .str)))]

end H264

/-- The answer to `{"headers": …, "stream": …}`. -/
def ofHeaders (name : String) (request : Json) : Except String Json := do
  let stream ← request.get "stream" Json.hex?
  match name with
  | "h264" => match (request.field? "elements").bind (·.arr?) with
    | some names => return H264.ofNames stream (names.filterMap (·.str?))
    | none => H264.headers stream
  | "h264-check" => H264.wrong stream
  | _ => return unsupported name

end Codecs.Run
