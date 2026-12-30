import Images.Jpeg.Files
import Images.Jpeg.Libjpeg.Shown
import Images.Webp.Decode
import Images.Ico.File
import Crypto.Hash.Function
import Protocol.Batch

/-!
# Images, decoded, for the suites (spec 066 FR10)

`lean-web-images` answers a line of JSON for each line of JSON. `{"format": "jpeg", "data": "<hexadecimal digits>"}` asks for an image, and may say

* `"profile": "browser"`, for what browsers show of it, by libjpeg-turbo's rules, in the place of what the text says;
* `"side"` and `"pixels"`, the largest image that is decoded (FR9);
* `"samples": <bytes>`, by the text, for the samples of each component as hexadecimal digits, if it has no more bytes of them.

The answer has `"ended"`, `done` or the name of what stopped it, and then `"profile"`, `"width"`, `"height"` and `"bits"` for a sample. By the text it has also `"process"`, `"arithmetic"`, `"problems"`, `"whole"`, whether the end
of the image was there, and `"components"`: of each one its identifier, its size and the MD5 of its samples row by row, two bytes for each when it has more than 8 bits, the higher one first. For a browser it has `"colors"`, what the
components are, and `"shown"`: of each line of the image the MD5 of its pixels, each with its samples beside each other, and of all these sums the MD5.
-/

namespace Images.Run

open Protocol (Json)

/-- Bytes as hexadecimal digits, and the MD5 sum of some. -/
def digitsOf (bytes : ByteArray) : String := bytes.foldl (init := "") fun out b => (out.push (Nat.digitChar (b.toNat / 16))).push (Nat.digitChar (b.toNat % 16))
def sum (bytes : ByteArray) : String := digitsOf (Crypto.Hash.md5.digest bytes)

/-- A name with what stands behind it: `noTable 0 1` of `Images.Jpeg.Stop.noTable 0 1`. -/
def nameOf {α : Type} [Repr α] (a : α) : String :=
  let words := (((repr a).pretty 100000).splitOn " ").map fun word =>
    let last := (word.splitOn ".").getLastD word
    String.ofList (last.toList.filter fun c => c ≠ '(' && c ≠ ')')
  " ".intercalate words

namespace Jpeg

open Images.Jpeg
open Images.Gen.Jpeg (FrameComponent)
/-- A sample as one byte or two. -/
def add (bits : Nat) (out : ByteArray) (v : Int) : ByteArray := if bits ≤ 8 then out.push v.toNat.toUInt8 else (out.push (v.toNat / 256).toUInt8).push v.toNat.toUInt8

/-- The components, each with its samples when there are no more than `most` bytes of them. -/
def componentsOf (bits most : Nat) (components : Array (FrameComponent × Plane)) : Json :=
  .arr <| components.toList.map fun (own, plane) =>
    let bytes := plane.values.foldl (add bits) .empty
    .obj <| [("id", .num own.C), ("width", .num plane.width), ("height", .num plane.height), ("md5", .str (sum bytes))] ++ if bytes.size ≤ most then [("samples", .str (digitsOf bytes))] else []

/-- What the text says of a file. -/
def byText (data : ByteArray) (limits : Limits) (most : Nat) : Json := match decode data limits with
  | .error why => .obj [("ended", .str (nameOf why)), ("profile", .str "text")]
  | .ok d => .obj [
    ("ended", .str "done"), ("profile", .str "text"), ("width", .num d.width), ("height", .num d.height), ("bits", .num d.precision), ("components", componentsOf d.precision most d.components),
    ("process", .str (nameOf d.coding.process)), ("arithmetic", .bool d.coding.isArithmetic), ("problems", .arr (d.problems.toList.map fun one => .str (nameOf one))), ("whole", .bool d.isWhole)]

/-- What browsers show of it. -/
def inBrowsers (data : ByteArray) (limits : Limits) : Json := match Libjpeg.show_ data limits with
  | .error why => .obj [("ended", .str (nameOf why)), ("profile", .str "browser")]
  | .ok d =>
    let sums := d.runs.foldl (init := .empty) fun out (count, line) =>
      let own := Crypto.Hash.md5.digest line
      Nat.fold count (init := out) fun _ _ out => out ++ own
    .obj [
      ("ended", .str "done"), ("profile", .str "browser"), ("width", .num d.width), ("height", .num d.height), ("bits", .num d.precision), ("colors", .str (nameOf d.colors)), ("shown", .str (sum sums))]

end Jpeg

namespace Webp

open Images.Webp

/-- The pixels of a picture as red, green, blue and alpha. -/
def bytesOf (p : Picture) : ByteArray :=
  p.pixels.foldl (init := .emptyWithCapacity (4 * p.pixels.size)) fun out pixel => (((out.push (RED pixel)).push (GREEN pixel)).push (BLUE pixel)).push (ALPHA pixel)

/-- What a file shows: its picture, or each canvas of an animation, over a background that is transparent for `browser`. -/
def shown (data : ByteArray) (limits : Limits) (inBrowser : Bool) : Json := match read data with
  | .error why => .obj [("ended", .str (nameOf (Stop.file why)))]
  | .ok file =>
    if file.animation.isSome then match file.play (if inBrowser then some 0 else none) none limits with
      | .error why => .obj [("ended", .str (nameOf why))]
      | .ok a => .obj [
        ("ended", .str ((a.stopped.map nameOf).getD "done")), ("width", .num ((file.canvas?.map (·.1)).getD 0)), ("height", .num ((file.canvas?.map (·.2)).getD 0)), ("plays", .num (a.plays.getD 0)),
        ("frames", .arr (a.shown.toList.map fun one => .obj [("duration", .num one.duration), ("md5", .str (sum (bytesOf one.canvas)))]))]
    else match file.picture limits with
      | .error why => .obj [("ended", .str (nameOf why))]
      | .ok p => .obj [("ended", .str ((p.stopped.map nameOf).getD "done")), ("width", .num p.width), ("height", .num p.height), ("rows", .num p.rows), ("md5", .str (sum (bytesOf p)))]

end Webp

namespace Bmp

open Images.Bmp

def shownOf (p : Picture) : List (String × Json) :=
  [("ended", .str "done"), ("width", .num p.width), ("height", .num p.height), ("md5", .str (sum (Webp.bytesOf { width := p.width, height := p.height, pixels := p.pixels })))]

/-- What a bitmap file shows. -/
def shown (data : ByteArray) (limits : Limits) : Json := match picture data limits with
  | .error why => .obj [("ended", .str (nameOf why))]
  | .ok p => .obj (shownOf p)

/-- What each entry of an icon or cursor file shows. -/
def icons (data : ByteArray) (limits : Limits) : Json := match Ico.read data with
  | .error why => .obj [("ended", .str (nameOf why))]
  | .ok f => .obj [("ended", .str "done"), ("entries", .arr (f.entries.toList.map fun e => match Ico.picture (f.bytes e) limits with
    | .error why => .obj [("ended", .str (nameOf why))]
    | .ok p => .obj (shownOf p)))]

end Bmp

def answer (request : Json) : Except String (IO Json) := do
  let data ← request.get "data" Json.hex?
  let limits : Limits := { side := ← request.getD "side" (Option.map some ∘ Json.nat?) none, pixels := ← request.getD "pixels" (Option.map some ∘ Json.nat?) none }
  let most ← request.getD "samples" Json.nat? 0
  match ← request.get "format" Json.str?, ← request.getD "profile" Json.str? "text" with
  | "jpeg", "text" => return pure (Jpeg.byText data limits most)
  | "jpeg", "browser" => return pure (Jpeg.inBrowsers data limits)
  | "jpeg", other => throw s!"no profile `{other}`"
  | "bmp", _ => return pure (Bmp.shown data (if limits = {} then Images.Bmp.usual else limits))
  | "ico", _ => return pure (Bmp.icons data (if limits = {} then Images.Bmp.usual else limits))
  | "webp", profile => return pure (Webp.shown data limits (profile = "browser"))
  | other, _ => throw s!"no format `{other}`"

end Images.Run

def main : IO UInt32 := Protocol.serve Images.Run.answer
