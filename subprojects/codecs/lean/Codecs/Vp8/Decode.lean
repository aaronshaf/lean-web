import Codecs.C.Gen.Vp8.Index
import Codecs.Decoded
import Codecs.Frame

/-!
# VP8, decoded

RFC 6386 defines VP8 by the program of its §20: "The bitstream is defined by the reference source code and not this narrative." (RFC 6386 §1) `codecs-c` makes
functions of Lean of that program (spec 068 FR8, DEC-7). Here they get their memory and one frame after the other, and what they leave in memory is given as a frame.
What is by hand is that, and the limit on the size of a frame.
-/

namespace Codecs.Vp8

open C C.Vp8

/-- Why a frame is not decoded. -/
inductive Error where
  /-- The program says that something is wrong with it, by the number of `vpx_codec_err_t`: 5 for a stream that it does not support, 7 for a damaged frame. -/
  | refused (code : UInt32)
  /-- The program does not go on. -/
  | stopped (why : C.Stop)
  /-- A frame that is made of others, where no key frame was decoded to its end before. -/
  | noKeyFrame
deriving Repr, DecidableEq, Inhabited

structure Limits where
  /-- The most samples that the luma of a frame may have. The format has 16,383 at most in a row and in a column (RFC 6386 §9.1). -/
  samples : Nat := 2 ^ 28
deriving Repr, Inhabited

/-- What a decoder keeps from one frame to the next: the memory of the program, and what is where in it. -/
structure State where
  memory : ByteArray
  /-- The record that the program keeps, a `vp8_decoder_ctx`. -/
  ctx : UInt32
  /-- One for the header of a frame, a `vp8_frame_hdr`. -/
  header : UInt32
  /-- Where the bytes of a frame go, and how many have room there. -/
  input : UInt32 := 0
  room : UInt32 := 0
  /-- Whether the frames are there that the next one may be made of: a key frame was decoded, and none has failed in the middle since. The program itself does not ask, and
  would read where nothing is. -/
  hasKey : Bool := false
  limits : Limits := {}
deriving Inhabited

/-- Where the functions have their own variables: behind those that are there from the beginning. -/
def stack : UInt32 := first + ((statics.size + 15) / 16 * 16).toUInt32

/-- A decoder that has seen nothing. -/
def start (limits : Limits := {}) : State :=
  let memory := statics ++ zeros (place (stack + most) - statics.size)
  let own : M (UInt32 × UInt32) := do
    let ctx ← alloc vp8_decoder_ctx.size
    -- Whoever calls it says that an error may end what the program does.
    put32 (ctx + vp8_decoder_ctx.error + vpx_internal_error_info.setjmp) 1
    vp8_dixie_decode_init ctx
    return (ctx, ← alloc vp8_frame_hdr.size)
  match own memory with
  | .ok (ctx, header) memory => { memory, ctx, header, limits }
  | .error _ memory => { memory, ctx := 0, header := 0, limits }

/-- A plane of a frame that a program has in its memory: `stride` bytes from one row to the next. -/
def plane (own stride : UInt32) (width height : Nat) : M Plane := do
  let mut samples := Array.emptyWithCapacity (width * height)
  let mut row := own
  for _ in [0:height] do
    let mut sample := row
    for _ in [0:width] do
      samples := samples.push (← u8 sample).toUInt32.toUInt16
      sample := sample + 1
    row := row + stride
  return { width, height, samples }

/-- The frame that was decoded last. Its colors are "similar to the YCrCb color space defined in" ITU-R BT.601 (RFC 6386 §9.2). -/
def current (s : State) : M Frame := do
  let image := (← u32 (s.ctx + vp8_decoder_ctx.ref_frames)) + ref_cnt_img.img
  let width := (← u32 (image + vpx_image.d_w)).toNat
  let height := (← u32 (image + vpx_image.d_h)).toNat
  let own (i : UInt32) (width height : Nat) : M Plane := do
    let samples ← u32 (image + vpx_image.planes + 4 * i)
    let stride ← u32 (image + vpx_image.stride + 4 * i)
    plane samples stride width height
  let (chromaWidth, chromaHeight) := ((width + 1) / 2, (height + 1) / 2)
  return {
    bitDepth := 8, subX := 1, subY := 1
    planes := #[← own 0 width height, ← own 1 chromaWidth chromaHeight, ← own 2 chromaWidth chromaHeight]
    signals := { primaries := 2, transfer := 2, «matrix» := 6, isFull := false } }

/-- What came of a frame: the picture, or none for one that is not shown (RFC 6386 §9.1). -/
inductive Result where
  | done (frame : Option Frame)
  | refused (why : Error)
  | tooLarge

/-- Decode the frame in `size` bytes that are in the memory, and whether the frames that the next one may be made of are there then. -/
def frame (s : State) (size : UInt32) : M (Result × Bool) := do
  -- What it says of itself, before anything is made of it.
  let code ← vp8_parse_frame_header s.input size s.header
  if code != 0 then return (.refused (.refused code), s.hasKey)
  let isKey := (← u32 (s.header + vp8_frame_hdr.is_keyframe)) != 0
  let kf := s.header + vp8_frame_hdr.kf
  if isKey && s.limits.samples < (← u32 (kf + vp8_kf_hdr.w)).toNat * (← u32 (kf + vp8_kf_hdr.h)).toNat then return (.tooLarge, s.hasKey)
  if !isKey && !s.hasKey then return (.refused .noKeyFrame, false)
  let code ← vp8_dixie_decode_frame stack s.ctx s.input size
  if code != 0 then return (.refused (.refused code), !isKey)
  if (← u32 (s.header + vp8_frame_hdr.is_shown)) == 0 then return (.done none, true)
  return (.done (some (← current s)), true)

/-- Room for so many bytes of a frame. When it is not there yet, there is twice as much, so that a long stream takes no more memory than its largest frame asks for. -/
def State.with (s : State) (size : Nat) : Option State :=
  if size ≤ s.room.toNat then some s else
    match alloc (2 * size).toUInt32 s.memory with
    | .ok input memory => if 2 * size < 2 ^ 31 && input != 0 then some { s with memory, input, room := (2 * size).toUInt32 } else none
    | .error .. => none

/-- Decode one frame of a stream: the bytes that a container has for it. The state that it gives goes on with the next one, also after an error. -/
def decode (data : ByteArray) (s : State) : Decoded (State × Option Frame) Error :=
  match s.with data.size with
  | none => { output := (s, none), used := 0, ended := .limit "memory" }
  | some s =>
    let memory := s.memory
    let s := { s with memory := .empty }
    let memory := data.copySlice 0 memory (place s.input) data.size
    match frame s data.size.toUInt32 memory with
    | .ok (result, hasKey) memory =>
      let s := { s with memory, hasKey }
      match result with
      | .done own => { output := (s, own), used := data.size, ended := .done }
      | .refused why => { output := (s, none), used := 0, ended := .error why }
      | .tooLarge => { output := (s, none), used := 0, ended := .limit "samples" }
    | .error why memory => { output := ({ s with memory, hasKey := false }, none), used := 0, ended := .error (.stopped why) }

end Codecs.Vp8
