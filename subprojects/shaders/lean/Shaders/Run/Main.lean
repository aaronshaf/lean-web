import Shaders.Run.Device
import Shaders.DataFormat.Pvrtc
import Shaders.Wgsl.Blocks

/-!
# The program that answers about shaders

`lean-web-shaders` answers a line of JSON for each line of JSON (spec 067 FR11, FR15). What a request makes is known by the number that it gives it, until `reset`:

- `{"ask": "module", "id", "code", "enable", "language"}`: a module of WGSL. `enable` has the enable-extensions that the device has, and `language` the language extensions of the implementation; without
  them all are there. `profile` can be that of a browser. The answer has the `messages`, each with its severity, and `refused` with the reason and the place if it is none.
- `{"ask": "compute pipeline", "id", "module", "entry", "constants"}`: a constant is a pair of its name and the bits of a binary64 number, in hexadecimal digits.
- `{"ask": "buffer", "id", "size"}`, `{"ask": "write", "buffer", "offset", "data"}`, `{"ask": "read", "buffer", "offset", "size"}` and `{"ask": "copy", "from", "start", "buffer", "offset", "size"}`: buffers, with bytes in
  hexadecimal digits.
- `{"ask": "image", "format", "width", "height", "data"}`: the texels of an image in a compressed format, row after row, each with four numbers of `f32` as their bits.
- `{"ask": "texels", "format", "data", "given"}`: which of the texels that somebody else has read from some blocks are not among those that the text allows.
- `{"ask": "dispatch", "pipeline", "count", "bindings", "immediates"}`: run a compute shader. A binding has its `group`, its `binding`, and a part of a buffer: `buffer`, `offset` and `size`. The answer has the dynamic errors that
  there were.
-/

namespace Shaders.Run

open Protocol (Json)
open Shaders.Wgsl Shaders.Render Raster.Real

def profile? : String → Option Support
  | "standard" => some {}
  | "chromium" => some .chromium
  | "firefox" => some .firefox
  | "webkit" => some { profile := .webkit }
  | _ => none

private def natOf (bytes : ByteArray) : Nat := bytes.foldl (fun n b => 256 * n + b.toNat) 0

private def done : Json := .obj []

/-- The constants of a stage. -/
def readConstants (request : Json) : Except String (List (String × Dyadic)) := do
  (← request.getD "constants" Json.arr? []).mapM fun one => match one.arr? with
    | some [name, value] => match name.str?, value.hex?.bind fun bytes => binary64.ofBits (natOf bytes) with
      | some name, some x => return (name, x)
      | _, _ => .error "a constant is a name and a finite number"
    | _ => .error "a constant is a pair"

/-- What is bound, with the part of the buffer that it is. -/
structure Bound where
  place : Nat × Nat
  buffer : Nat
  offset : Nat
  size : Nat

def readBound (one : Json) : Except String Bound := do
  return { place := (← one.get "group" Json.nat?, ← one.get "binding" Json.nat?), buffer := ← one.get "buffer" Json.nat?, offset := ← one.get "offset" Json.nat?, size := ← one.get "size" Json.nat? }

/-- Of texels that somebody else has read from blocks of a compressed format, as four numbers of `f32` each and block after block, those that the text does not allow: the number of the block, of the texel in it and
of the component, the number that was read, and the bounds of those that are allowed in units of 2⁻²⁴. -/
def disallowed (b : Blocks) (blocks seen : ByteArray) : List Json :=
  let count := b.width * b.height
  (blocksIn b.bytes blocks).toList.zipIdx.flatMap fun (block, i) =>
    let texels := b.decode block
    (List.range count).flatMap fun texel => (texels.getD texel []).zipIdx.filterMap fun (x, component) =>
      let at_ := 16 * (i * count + texel) + 4 * component
      let bits := (List.range 4).foldr (fun k n => n * 256 + seen[at_ + k]!.toNat) 0
      let isSRGB : Bool := b.isSRGB ∧ component < 3
      let bounds : List Json := match ofComponent isSRGB x with
        | .float _ (some r) _ => [.num (floor (r.low * twoTo 24)), .num (ceil (r.high * twoTo 24))]
        | _ => []
      if allows isSRGB x bits then none else some (.arr ([i, texel, component, bits].map (.num ·) ++ bounds))

/-- An image in a compressed format as the texels that a shader reads of it, by the name of its format: those of `Blocks.named?`, and PVRTC1 with 4 or with 2 bits for a texel, with an alpha and without, whose blocks do not
stand alone. None if there is no such format, or if these are not the bytes of an image of this size. -/
def imageIn (format : String) (width height : Nat) (bytes : ByteArray) : Option (List (List Approx)) :=
  let pvrtc : List (String × Bool × Bool) := [("pvrtc1-rgba-4bpp", false, true), ("pvrtc1-rgba-2bpp", true, true), ("pvrtc1-rgb-4bpp", false, false), ("pvrtc1-rgb-2bpp", true, false)]
  match pvrtc.lookup format, Blocks.named? format with
  | some (hasTwoBits, hasAlpha), _ =>
    let words := max 2 ((width + if hasTwoBits then 7 else 3) / if hasTwoBits then 8 else 4) * max 2 ((height + 3) / 4)
    if width.isPowerOfTwo ∧ height.isPowerOfTwo ∧ bytes.size = 8 * words then some ((DataFormat.Pvrtc.decode hasTwoBits hasAlpha width height (blocksIn 8 bytes)).toList.map (·.map (ofComponent false))) else none
  | none, some b =>
    let (columns, rows, _) := b.size width height 1
    if bytes.size = columns * rows * b.bytes then some ((b.image columns width height (blocksIn b.bytes bytes)).toList.map fun | .numbers all => all | _ => []) else none
  | none, none => none

namespace Device

/-- The part of a buffer that is bound. -/
def part (d : Device) (b : Bound) : Buffer := ((d.buffers[b.buffer]?).getD #[]).extract (b.offset / 2) ((b.offset + b.size) / 2)

/-- Put the parts of the buffers back that a shader could write to. -/
def putBack (d : Device) (stage : ShaderStage) (bound : List Bound) (o : Outcome) : Device := bound.foldl (init := d) fun d b =>
  match stage.variables.find? fun v => v.binding = some b.place ∧ v.space = .storage ∧ v.access ≠ .read with
  | none => d
  | some v => match o.buffers.lookup v.name with
    | none => d
    | some part => { d with buffers := d.buffers.modify b.buffer fun whole => (whole.extract 0 (b.offset / 2)) ++ part ++ whole.extract (b.offset / 2 + part.size) whole.size }

/-- The variables whose parts of buffers overlap. -/
def overlaps (stage : ShaderStage) (bound : List Bound) : List (String × String) :=
  let named := stage.variables.filterMap fun v => (bound.find? fun b => some b.place = v.binding).map (v.name, ·)
  named.flatMap fun (a, x) => named.filterMap fun (b, y) =>
    if a < b ∧ x.buffer = y.buffer ∧ x.offset < y.offset + y.size ∧ y.offset < x.offset + x.size then some (a, b) else none

/-- Run a compute shader. -/
def dispatch (d : Device) (stage : ShaderStage) (count : Nat × Nat × Nat) (bound : List Bound) (immediates : ByteArray) : Json × Device :=
  let bindings : Bindings := bound.map fun b => (b.place, .buffer (d.part b))
  let (buffers, handles) := resourcesOf stage bindings (writeBytes (.zero immediates.size) 0 immediates)
  let o := Wgsl.dispatch stage count buffers { overlaps := overlaps stage bound } handles
  match o.stopped with
  | some what => (Protocol.unsupported what, d)
  | none => (.obj [("errors", .arr (o.errors.map fun e => .str (reprStr e))), ("isUnsure", .bool o.isUnsure)], d.putBack stage bound o)

end Device

/-- The answer to a request, and what is kept. -/
def respond (d : Device) (request : Json) : Except String (IO (Json × Device)) := do
  let ask ← request.get "ask" Json.str?
  let of (name : String) := request.get name Json.nat?
  match ask with
  | "reset" => return pure (done, {})
  | "module" =>
    let name ← request.getD "profile" Json.str? "standard"
    let some support := profile? name | .error s!"no profile {name}"
    let names ← request.getD "enable" Json.arr? (support.enable.map fun e => .str e.name)
    let enable := support.enable.filter fun e => names.any fun name => name.str? = some e.name
    let names ← request.getD "language" Json.arr? (support.language.map fun e => .str e.name)
    let language := support.language.filter fun e => names.any fun name => name.str? = some e.name
    let id ← request.getD "id" Json.nat? 0
    let code ← request.get "code" Json.str?
    return do return makeModule { d with support := { support with enable, language } } id code
  | "compute pipeline" =>
    let (id, module) := (← of "id", ← of "module")
    let entry ← request.getD "entry" (fun j => j.str?.map some) none
    let constants ← readConstants request
    return do return match makeStage d .compute module entry constants with
      | .ok stage => (done, { d with stages := d.stages.insert id stage })
      | .error why => (why, d)
  | "buffer" =>
    let (id, size) := (← of "id", ← of "size")
    return do return (done, { d with buffers := d.buffers.insert id (.zero size) })
  | "write" =>
    let (id, offset) := (← of "buffer", ← of "offset")
    let bytes ← request.get "data" Json.hex?
    return do return (done, { d with buffers := d.buffers.modify id fun b => writeBytes b offset bytes })
  | "read" =>
    let (id, offset, size) := (← of "buffer", ← of "offset", ← of "size")
    let some b := d.buffers[id]? | .error s!"no buffer {id}"
    return do return (.obj [("data", .ofHex (bytesOf .taken b offset size))], d)
  | "copy" =>
    let (from_, start, to, offset, size) := (← of "from", ← of "start", ← of "buffer", ← of "offset", ← of "size")
    let some b := d.buffers[from_]? | .error s!"no buffer {from_}"
    let part := b.extract (start / 2) ((start + size) / 2)
    return do return (done, { d with buffers := d.buffers.modify to fun whole => (whole.extract 0 (offset / 2)) ++ part ++ whole.extract ((offset + size) / 2) whole.size })
  | "image" =>
    let (width, height) := (← of "width", ← of "height")
    match imageIn (← request.get "format" Json.str?) width height (← request.get "data" Json.hex?) with
    | none => .error "no such format, or not the bytes of an image of this size"
    | some texels =>
      -- The number that is taken, as the bits of a binary32 number.
      let bits (x : Approx) : Nat := match x with
        | .float (.finite y) _ _ => binary32.bitsOf (binary32.nearest y)
        | .float (.infinity isNegative) _ _ => if isNegative then 0xFF800000 else 0x7F800000
        | _ => 0x7FC00000
      return do return (.obj [("texels", .arr (texels.map fun own => .arr (own.map fun x => .num (bits x))))], d)
  | "texels" =>
    let format ← request.get "format" Json.str?
    let some b := Blocks.named? format | .error s!"no format {format} has its texels in blocks"
    let (blocks, seen) := (← request.get "data" Json.hex?, ← request.get "given" Json.hex?)
    if seen.size * b.bytes ≠ blocks.size * b.width * b.height * 16 then .error "not as many texels as the blocks have"
    return do return (.obj [("wrong", .arr (disallowed b blocks seen))], d)
  | "dispatch" =>
    let count ← match (← request.get "count" Json.arr?).mapM Json.nat? with
      | some [x, y, z] => pure (x, y, z)
      | _ => .error "a count has three numbers"
    let bound ← (← request.getD "bindings" Json.arr? []).mapM readBound
    let immediates ← request.getD "immediates" Json.hex? .empty
    match d.stages[← of "pipeline"]? with
    | none => return pure (refused "the pipeline is invalid", d)
    | some stage => return do return d.dispatch stage count bound immediates
  | other => return pure (Protocol.unsupported other, d)

end Shaders.Run

def main : IO UInt32 := Protocol.serveFrom {} Shaders.Run.respond
