import Codecs.Vp8.Decode

/-!
# Tests of the decoder of VP8

Frames of one macroblock that libvpx wrote, small enough to stand here, with the samples that libvpx and FFmpeg decode them to (spec 068 FR8). The published streams are
the suite `codecs/vp8`.
-/

namespace Codecs.Vp8.DecodeTest

/-- A key frame of 16 by 16 samples in one color. The DC of its chroma has a delta of 8. -/
def key : ByteArray := ⟨#[
  0xf0, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x10, 0x00, 0x10, 0x00, 0x02, 0x47, 0x08, 0x85, 0x85, 0x88, 0x85, 0x84, 0x88, 0x0c, 0x8c, 0x10, 0x13, 0xad, 0x50,
  0x1f, 0xc0, 0x1f, 0xc0, 0x10, 0x6a, 0x68, 0xc0, 0xfe, 0xed, 0x90, 0x3f, 0xfe, 0xc6, 0x63, 0xf6, 0x8c, 0xff, 0x24, 0xaf, 0xfd, 0x95, 0x7c, 0x26, 0x47,
  0xfe, 0xc9, 0x00]⟩

/-- One in another color, as the difference to it, without a delta. -/
def next : ByteArray := ⟨#[
  0xb1, 0x01, 0x00, 0x09, 0x10, 0x64, 0x00, 0x18, 0x00, 0x30, 0x3f, 0xf4, 0x0c, 0x00, 0xc2, 0x00, 0xfe, 0xd4, 0x99, 0x7d, 0x1b, 0xce, 0xfe, 0x03, 0xbf,
  0xcb, 0x67, 0xff, 0x20, 0xaa, 0x50, 0x55, 0x28, 0x31, 0xbb, 0x00]⟩

/-- Decode frames one after the other: how each ended, and of each plane its size with the one value that it has, or none when it has several. -/
def run : List ByteArray → (s : State := start) → List (End Error × List (Nat × Nat × Option Nat))
  | [], _ => []
  | data :: rest, s =>
    let d := decode data s
    let planes := d.output.2.elim [] fun f => f.planes.toList.map fun p =>
      (p.width, p.height, p.samples[0]?.bind fun v => if p.samples.all (· == v) then some v.toNat else none)
    (d.ended, planes) :: run rest d.output.1

def of (y u v : Nat) : List (Nat × Nat × Option Nat) := [(16, 16, some y), (8, 8, some u), (8, 8, some v)]

/-- spec 068 FR8: the second frame has the quantizers without the delta of the first one (docs/spec-issues/rfc6386-unchanged-deltas.md). With them it is the color that
libvpx was given. -/
def deltas_go_back : Bool := run [key, next] == [(.done, of 100 38 222), (.done, of 120 150 90)]
#guard deltas_go_back

/-- spec 068 FR8, FR16: a stream goes on with a key frame, and nothing is left of what was before. An error leaves a state that goes on. -/
def streams_go_on : Bool :=
  run [key, next, key, next] == [(.done, of 100 38 222), (.done, of 120 150 90), (.done, of 100 38 222), (.done, of 120 150 90)] &&
  run [key, key.extract 0 30, next] == [(.done, of 100 38 222), (.error (.refused 7), []), (.done, of 120 150 90)]
#guard streams_go_on

/-- spec 068 FR16: what is no frame has an end with a name, and so has a frame that others are missing for. -/
def errors_have_names : Bool :=
  run [.empty] == [(.error (.refused 7), [])] && run [next] == [(.error .noKeyFrame, [])] &&
  -- Another start code than §9.1 has.
  run [key.set! 3 0x9c] == [(.error (.refused 5), [])]
#guard errors_have_names

/-- spec 068 FR16: a frame of 256 samples is not decoded where 255 are allowed. -/
def frames_have_a_limit : Bool :=
  run [key] (start { samples := 255 }) == [(.limit "samples", [])] && run [key] (start { samples := 256 }) == [(.done, of 100 38 222)]
#guard frames_have_a_limit

/-- spec 068 FR8: behind the end of a partition there are zeros, so a frame that is cut is one all the same. The first partition has to be whole. -/
def cut_frames_are_frames : Bool :=
  (List.range 54).all fun n => (run [key.extract 0 n]).map (·.1) == if n < 34 then [.error (.refused 7)] else [.done]
#guard cut_frames_are_frames

/-- spec 068 FR16: when a bit of the frame is another one, decoding comes to an end as well: the program reads and writes nowhere but where it has memory. -/
def damaged_frames_end : Bool := (List.range (8 * 53)).all fun bit =>
  let byte := key.get! (bit / 8)
  (run [key.set! (bit / 8) (byte ^^^ (1 <<< (bit % 8).toUInt8)), next]).all fun (ended, _) => match ended with
    | .error (.stopped _) => false
    | _ => true
#guard damaged_frames_end

end Codecs.Vp8.DecodeTest
