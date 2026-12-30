import Codecs.Vp9.Check

/-!
# Tests of the decoder of VP9

Frames in one color that libvpx's encoder wrote, small enough to stand here, with the samples that libvpx and FFmpeg decode them to (spec 068 FR7). Streams with more than that are the
suite `codecs/vp9`.
-/

namespace Codecs.Vp9.DecodeTest

/-- A key frame of 16 by 16 samples in one color. -/
def key : ByteArray := ⟨#[
  0x82, 0x49, 0x83, 0x42, 0x00, 0x00, 0xf0, 0x00, 0xf6, 0x00, 0x38, 0x24, 0x1c, 0x18, 0xf0, 0x00, 0x00, 0x30, 0x70, 0x00, 0x00, 0x4a, 0xa5, 0xa8, 0x46,
  0x7f, 0xc1, 0x20, 0xff, 0xac, 0xdc, 0x00]⟩

/-- One of 8 by 8 samples in another color. -/
def small : ByteArray := ⟨#[
  0x82, 0x49, 0x83, 0x42, 0x00, 0x00, 0x70, 0x00, 0x76, 0x00, 0x38, 0x24, 0x1c, 0x18, 0xf0, 0x00, 0x00, 0x20, 0x20, 0x00, 0x11, 0xbf, 0xbd, 0x2f, 0xff,
  0xdf, 0x3f, 0xff, 0xfd, 0x38, 0x00, 0x00]⟩

/-- The frame behind `key` in its stream, which is made from it. -/
def next : ByteArray := ⟨#[0x86, 0x00, 0x40, 0x92, 0x9c, 0x00, 0x51, 0xe0, 0x00, 0x03, 0x20, 0x00, 0x00, 0x42, 0x40]⟩

/-- One that only says that the reference 0 is shown again. -/
def again : ByteArray := ⟨#[0x88]⟩

abbrev Planes := List (Nat × Nat × Option Nat)

/-- Decode chunks one after the other: how each ended, and of each plane of its frames the size with the one value that it has, or none when it has several. -/
def run : List ByteArray → (s : State := start) → List (End Error × List Planes)
  | [], _ => []
  | data :: rest, s =>
    let d := decode data s
    let planes := d.output.2.map fun f => f.planes.toList.map fun p =>
      (p.width, p.height, p.samples[0]?.bind fun v => if p.samples.all (· == v) then some v.toNat else none)
    (d.ended, planes) :: run rest d.output.1

def ofKey : Planes := [(16, 16, some 116), (8, 8, some 166), (8, 8, some 97)]
def ofSmall : Planes := [(8, 8, some 101), (4, 4, some 97), (4, 4, some 186)]

/-- spec 068 FR7: a key frame, one that is made from it, and a reference that is shown again. -/
def small_frames_decode : Bool := run [key, next, again] == [(.done, [ofKey]), (.done, [ofKey]), (.done, [ofKey])]
#guard small_frames_decode

/-- spec 068 FR7: a chunk with an index of its frames has several (§B.4). Their sizes have as many bytes as it says, the lowest first. When its first byte is not its last one, the chunk is
one frame. -/
def chunks_have_several_frames : Bool :=
  let both := [(.done, [ofKey, ofSmall])]
  run [key ++ small ++ ⟨#[0xc1, 0x20, 0x20, 0xc1]⟩] == both && run [key ++ small ++ ⟨#[0xc9, 0x20, 0x00, 0x20, 0x00, 0xc9]⟩] == both &&
  run [key ++ ⟨#[0xc0, 0x20, 0xc0]⟩] == [(.done, [ofKey])] && run [key ++ ⟨#[0x00, 0x20, 0x20, 0xc1]⟩] == [(.done, [ofKey])]
#guard chunks_have_several_frames

/-- spec 068 FR16: nothing is shown where there is no reference, and what is made from one that is missing ends with a name (docs/open-points.md). -/
def missing_references_have_names : Bool :=
  run [again] == [(.error (.undefined "show"), [])] && run [next] == [(.error (.undefined "compute_image_size"), [])] && run [.empty] == [(.needsInput, [])]
#guard missing_references_have_names

/-- spec 068 FR16: behind the end of a frame there are zeros (§9.2.2), so one that is cut is decoded all the same, when its headers are whole. -/
def frames_go_on_with_zeros : Bool :=
  (List.range 33).all fun n => (run [key.extract 0 n]).map (·.1) == if n < 22 then [.needsInput] else [.done]
#guard frames_go_on_with_zeros

/-- spec 068 FR16: a frame of 256 samples is not decoded where 255 are allowed. -/
def samples_have_a_limit : Bool :=
  run [key] (start { samples := 255 }) == [(.limit "Most_Samples", [])] && run [key] (start { samples := 256 }) == [(.done, [ofKey])]
#guard samples_have_a_limit

/-- spec 068 FR7: what the text asks of a stream and one does not keep to is given by its paragraph, and everything of a frame at once: its marker, the bytes that it begins with, a last byte
that is that of an index, zeros behind its bools, bools behind its end, and a first frame that needs a reference. Good ones have nothing. -/
def streams_are_held_to_the_text : Bool :=
  let of (chunks : List ByteArray) := (check chunks).problems
  of [key, next, again] == [] && of [key ++ small ++ ⟨#[0xc1, 0x20, 0x20, 0xc1]⟩] == [] &&
  of [key.set! 0 0x02] == ["7.2/1"] && of [key.set! 1 0x48] == ["7.2.1/1"] && of [(key.set! 0 0x02).set! 1 0x48] == ["7.2/1", "7.2.1/1"] &&
  of [key.set! 31 0xc5] == ["9.2.3/4", "9.2.3/3"] && of [key.set! 31 0x01] == ["9.2.3/3"] && of [next] == ["8.2/5"] && of [key.extract 0 24] == ["9.2.2/18"]
#guard streams_are_held_to_the_text

/-- spec 068 FR14: what a stream says of its colors, by the numbers of ITU-T H.273, and the values that its samples keep to. A decoder changes none. -/
def color_spaces_have_numbers : Bool :=
  let of (space : Int) := let s := signals space 0; (s.primaries, s.transfer, s.matrix)
  (List.range 8).map (fun n : Nat => of n) == [(2, 2, 2), (6, 6, 6), (1, 1, 1), (6, 6, 6), (7, 7, 7), (9, 1, 9), (2, 2, 2), (1, 13, 0)] &&
  !(signals 1 0).isFull && (signals 1 1).isFull && studio 8 == ((16, 235), (16, 240)) && studio 12 == ((256, 3760), (256, 3840))
#guard color_spaces_have_numbers

/-- A frame of so many samples and bytes. -/
def frame (width height bytes : Nat) (isShown : Bool := true) (isKey : Bool := false) (places : List Nat := []) (columns : Nat := 1) : Levels.Decoded :=
  { width, height, bytes, isShown, columns, subX := 1, subY := 1, bitDepth := 8, isKey, places }

/-- spec 068 FR7: the 14 levels are those of the table, and four of them have no number for the buffer. -/
def levels_are_those_of_the_table : Bool :=
  let all := Levels.all
  all.map (·.name) == ["1", "1.1", "2", "2.1", "3", "3.1", "4", "4.1", "5", "5.1", "5.2", "6", "6.1", "6.2"] && all.countP (·.buffer.isNone) == 4 &&
  all.head? == some { name := "1", sampleRate := 829440, picture := 36864, bitrate := 200, buffer := some 400, ratio := 2, tiles := 1, altRefDistance := 4, references := 8 }
#guard levels_are_those_of_the_table

/-- spec 068 FR7: what is counted of a stream for its level (§A.1), on both sides of the first one's limits. -/
def levels_count_what_they_say : Bool :=
  let l := Levels.all.headD default
  let of (frames : List Levels.Decoded) := Levels.problems l frames 30
  -- 144 by 192 samples are 27,648, and with what a transform writes beyond the edge 160 by 192. 30 of them in a second are what the level allows.
  of [frame 144 192 500, frame 144 192 100] == [] && of [frame 193 192 100] == ["sample rate", "picture size"] &&
  -- An alternate reference frame is decoded and not shown: two frames for one that is seen.
  of [frame 144 192 100 false, frame 144 192 100] == ["sample rate"] &&
  of [frame 16 16 834] == ["bitrate", "compression ratio"] && of [frame 64 64 833] == [] &&
  of (.replicate 4 (frame 160 160 12501)) == ["bitrate", "buffer size"] &&
  of [frame 64 64 9 (columns := 2)] == ["tiles"] &&
  of ([false, true, true, false].map (frame 16 16 9 ·)) == ["distance of alternate reference frames"] && of ([false, true, true, true, false].map (frame 16 16 9 ·)) == [] &&
  -- A key frame is in all eight places and counts for none of them.
  Levels.references [frame 1 1 1 (isKey := true) (places := List.range 8), frame 1 1 1 (places := [0, 1, 2]), frame 1 1 1 (places := [1, 3])] == 4 &&
  Levels.references [frame 1 1 1 (isKey := true) (places := List.range 8), frame 1 1 1 (places := [0])] == 1
#guard levels_count_what_they_say

end Codecs.Vp9.DecodeTest
