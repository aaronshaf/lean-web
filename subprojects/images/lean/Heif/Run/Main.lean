import Crypto.Hash.Function
import Heif.Sequence
import Protocol.Batch

/-!
# Images in files of boxes, decoded, for the suites (spec 066 FR10)

`lean-web-heif` answers a line of JSON for each line of JSON. `{"format": "avif", "data": "<hexadecimal digits>"}` asks for what an image element shows of a file, and may say

* `"show"`: `"any"`, `"still"` or `"moving"`, or `{"item": 2}` and `{"track": 1}` for one of them (ISO/IEC 23000-22, 6.6);
* `"side"` and `"pixels"`, the largest image that is decoded, and `"frames"`, the longest sequence (FR9);
* `"samples": <bytes>`, for the samples of each plane and the colors of each pixel as hexadecimal digits, if there are no more bytes of them.

The answer has `"ended"`, `done` or the name of what stopped it, and then `"item"`, the identifier of the item that is shown, and what a renderer gets (`Heif.Item.picture`): `"width"`, `"height"`, `"space"`, what
its colors mean, with `"icc"`, the MD5 of a profile, `"matrix"` and `"full"`, `"alpha"`, how it is stored, `"display"`, the size that it is meant to have when its pixels are no squares, `"light"`, the largest light level and the
largest average, and `"planes"`: of each its channel, how many bits a sample has, its size, by how much it is smaller, where its first sample is, and the MD5 of its samples row by row, two bytes for each when it has more than 8 bits,
the lower one first. `"rgba"` has the colors in 8 bits each, by the matrix alone.

A sequence has `"track"`, its number, `"plays"`, how often it is shown, or null for without end, `"parts"`, what is shown one after the other, each a sample by its number or null and for how many seconds, and in `"pictures"` what a
renderer gets for each sample that is shown, by the same names, with `"sample"`.
-/

namespace Heif.Run

open Raster
open Protocol (Json)

def digitsOf (bytes : ByteArray) : String := bytes.foldl (init := "") fun out b => (out.push (Nat.digitChar (b.toNat / 16))).push (Nat.digitChar (b.toNat % 16))
def sum (bytes : ByteArray) : String := digitsOf (Crypto.Hash.md5.digest bytes)

/-- A name with what stands behind it, without where it is defined. -/
def nameOf {α : Type} [Repr α] (a : α) : String :=
  let words := (((repr a).pretty 100000).splitOn " ").map fun word => String.ofList (((word.splitOn ".").getLastD word).toList.filter fun c => c ≠ '(' && c ≠ ')')
  " ".intercalate words

/-- The color of a pixel in 8 bits each, by the matrix of the image and the nearest sample of chroma, and its transparency. None for a matrix that needs the transfer function. -/
def color? (own : Item) (x y : Nat) : Option (List UInt8) := do
  let image := own.image
  let byte (v : Rat) : UInt8 := (roundAway (max 0 (min 1 v) * 255)).toNat.toUInt8
  let one (p : Nat) : Nat := (image.sample p x y).toNat
  let (r, g, b) ← if image.isMonochrome then let v := Luma.unscaled image.bitDepth own.colors.isFull (one 0); some (v, v, v)
    else Luma.color? own.colors.matrix (Luma.weights? own.colors.matrix) image.bitDepth own.colors.isFull (one 0) (one 1) (one 2)
  let alpha : Rat := match image.alpha? with
    | some (bits, p) => ((p.sample x y).toNat : Rat) / ((2 ^ bits : Nat) - 1)
    | none => 1
  let back (v : Rat) : Rat := if own.isPremultiplied then (if alpha = 0 then 0 else v / alpha) else v
  return [byte (back r), byte (back g), byte (back b), byte alpha]

def ratio (r : Rat) : Json := .str (toString r)

/-- What a renderer gets, with so many bytes of samples and colors at most. -/
def pictured (own : Item) (most : Nat) : List (String × Json) :=
    let p := own.picture
    let pair (a b : Json) : Json := .arr [a, b]
    let plane (one : SampledPlane) : Json := .obj <|
      [("channel", .str (nameOf ((one.plane.format.parts.map (·.channel)).headD .unused))), ("bits", .num ((one.plane.format.parts.map (·.storage.bits)).headD 0)), ("width", .num one.plane.width),
        ("height", .num one.plane.height), ("smaller", pair (ratio one.across) (ratio one.down)), ("first", (one.first.map fun (x, y) => pair (ratio x) (ratio y)).getD .null), ("md5", .str (sum one.plane.bytes))] ++
      if one.plane.bytes.size ≤ most then [("samples", .str (digitsOf one.plane.bytes))] else []
    let colors := if 4 * p.width * p.height ≤ most then ((List.range p.height).flatMap fun y => (List.range p.width).map fun x => color? own x y).mapM id else none
    [("width", .num p.width), ("height", .num p.height)] ++
      (match p.space with | .profile icc => [("space", .str "profile"), ("icc", .str (sum icc))] | other => [("space", .str (nameOf other))]) ++
      [("matrix", .num p.matrix), ("full", (p.isFull.map .bool).getD .null), ("alpha", .str (nameOf p.alpha))] ++
      (p.display?.toList.map fun (w, h) => ("display", pair (.num w) (.num h))) ++
      (p.light?.toList.map fun l => ("light", pair ((l.maximum.map ratio).getD .null) ((l.maximumOfAverages.map ratio).getD .null))) ++
      [("planes", .arr (p.planes.map plane))] ++ colors.toList.map fun all => ("rgba", .str (digitsOf ⟨all.flatten.toArray⟩))

/-- The pictures of a sequence that are shown, one after the other, up to the first one that there is none of. -/
def pictures (f : File) (own : Sequence) (most : Nat) : List Nat → Sequence.State → List Json → List Json × Option NoTrack
  | [], _, done => (done.reverse, none)
  | sample :: more, s, done => match own.picture f.around f.limits sample s with
    | .error why => (done.reverse, some why)
    | .ok (item, s) => pictures f own most more s (.obj (("sample", .num sample) :: pictured item most) :: done)

def shown (data : ByteArray) (asked : Option Asked) (limits : Images.Limits) (most : Nat) : Json :=
  match open_ data .text limits with
  | .error why => .obj [("ended", .str (nameOf why))]
  | .ok f => match f.choose (asked.getD f.ofElement) with
    | .error why => .obj [("ended", .str (nameOf why))]
    | .ok (.item id own) => .obj ([("ended", .str "done"), ("item", .num id)] ++ pictured own most)
    | .ok (.sequence id own) =>
      let parts := own.parts
      let samples := (parts.filterMap (·.sample)).foldl (init := []) fun all one => if all.contains one then all else one :: all
      let (all, why) := pictures f own most (samples.mergeSort (· ≤ ·)) (.start limits) []
      .obj [("ended", .str ((why.map nameOf).getD "done")), ("track", .num id), ("plays", ((own.color.track.plays own.scale).map ratio).getD .null),
        ("parts", .arr (parts.map fun one => .arr [(one.sample.map fun n => Json.num n).getD .null, ratio one.seconds])), ("pictures", .arr all)]

def asked? (own : Json) : Option Asked := match own with
  | .str "any" => some .any
  | .str "still" => some .still
  | .str "moving" => some .moving
  | .obj [("item", n)] => (Json.nat? n).map .item
  | .obj [("track", n)] => (Json.nat? n).map .track
  | _ => none

def answer (request : Json) : Except String (IO Json) := do
  let data ← request.get "data" Json.hex?
  let limits : Images.Limits := {
    side := ← request.getD "side" (Option.map some ∘ Json.nat?) none, pixels := ← request.getD "pixels" (Option.map some ∘ Json.nat?) none, frames := ← request.getD "frames" (Option.map some ∘ Json.nat?) none }
  let asked ← request.getD "show" (Option.map some ∘ asked?) none
  let most ← request.getD "samples" Json.nat? 0
  match ← request.get "format" Json.str? with
  | "avif" => return pure (shown data asked limits most)
  | other => throw s!"no format `{other}`"

end Heif.Run

def main : IO UInt32 := Protocol.serve Heif.Run.answer
