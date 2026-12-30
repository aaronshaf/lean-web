import Codecs.Av1.DecodeTest
import Codecs.Av1.Tiles

/-!
# Tests of what is asked of streams

What the text says about streams and about whole decoders, on small streams and on its own tables (spec 068 FR6, FR16).
-/

namespace Codecs.Av1.DecodeTest

open Notation

/-- spec 068 FR6: `ns(n)` for five values, as the table of §4.10.7 prints them: the first three have two bits, and the others three. -/
def numbers_without_waste : Bool := match linked with
  | .error _ => false
  | .ok l => (rows "4.10.7/table-1").drop 1 |>.all fun row => match row with
    | [value, _, bits, _] =>
      let byte := (bits.toList.zipIdx.foldl (init := 0) fun all (c, i) => if c == '1' then all + 2 ^ (7 - i) else all).toUInt8
      let (own, s) := l.asked "ns" [5] { l.start with input := ⟨#[byte]⟩ }
      own.map (·.toNat) == value.toNat? && s.position == bits.length
    | _ => false
#guard numbers_without_waste
#guard (rows "4.10.7/table-1").length == 6

/-- The sizes in the name of a scan table: `Default_Scan_4x8`. -/
def sizesOf (name : String) : Nat × Nat := match ((name.splitOn "_").getLast?.getD "").splitOn "x" with
  | [w, h] => (w.toNat?.getD 0, h.toNat?.getD 0)
  | _ => (0, 0)

/-- spec 068 FR6: the pairs of scan tables that §9.2 lists are each other with their rows and columns exchanged. -/
def scans_are_transposes : Bool := match linked with
  | .error _ => false
  | .ok l =>
    let table (name : String) : Option Arr := match l.names.slots[name]? with
      | some (.table own _) => some own
      | _ => none
    ((rows "9.2/table-1").drop 1).all fun row => match row with
      | one :: other :: _ => match table one, table other with
        | some a, some b =>
          let (w, h) := sizesOf one
          w * h > 0 && sizesOf other == (h, w) && (List.range (w * h)).all fun i : Nat =>
            let place := (a.number i).toNat
            (b.number i).toNat == place % w * h + place / w
        | _, _ => false
      | _ => false
#guard scans_are_transposes

/-- spec 068 FR6: where an angle is an odd multiple of 32 the butterfly gives the same by two products less (§7.13.2.1). -/
def butterflies_with_fewer_products : Bool := match linked with
  | .error _ => false
  | .ok l => [32, 96, 160, 224, -32].all fun angle : Int => [(5, 7), (-1000, 321), (32767, -32768), (0, -1)].all fun (a, b) =>
    let value (f : String) (all : List Int) : Int := ((l.asked f all l.start).1).getD 0
    let round (n : Int) : Int := value "Round2" [n, 12]
    let set (x : String) (all : Array Int) (s : Notation.State) : Notation.State := match l.names.slots[x]? with
      | some (.sharedArray x _) => { s with sharedArrays := s.sharedArrays.set! x (.numbers 0 all nothing) }
      | _ => s
    let s := l.call "B" [0, 1, angle, 0, 32] (set "T" #[a, b] l.start)
    let isTurned := (angle.toNat &&& 64 != 0) && angle > 0 || angle == -32
    let v := if isTurned then a + b else a - b
    let w := if isTurned then b - a else a + b
    let c := value "cos128" [angle]
    (l.array "T" s).number 0 == round (v * c) && (l.array "T" s).number 1 == round (w * c)
#guard butterflies_with_fewer_products

/-- What the check of a stream finds, and how it ends. -/
def found (data : ByteArray) : List String × End Error := let r := check data; (r.problems, r.ended)

/-- spec 068 FR6: a stream that keeps to everything, and what one does not that is changed: the bit that is forbidden, two shown frames in one unit, a stream without a header, and an OBU whose
trailing bits are others. -/
def what_does_not_hold_has_its_paragraph : Bool :=
  found slope == ([], .done) && found edges == ([], .done) && (found (slope.set! 9 0xb2)).1 == ["6.2.2/2"] && (found (slope ++ slope.extract 9 28)).1 == ["7.5/8"] &&
  (found (slope.extract 0 2 ++ slope.extract 9 28)).1.contains "6.8.1/1" && (found (slope.set! 8 0x03)).1 == ["6.2.4/3"]
#guard what_does_not_hold_has_its_paragraph

/-- An OBU: its type, whether it says a layer in time and in space, and its bytes. -/
def obu (type : UInt8) (own : List UInt8) (layer : Option (UInt8 × UInt8) := none) : ByteArray :=
  let head := match layer with
    | none => [type <<< 3 ||| 2]
    | some (time, space) => [type <<< 3 ||| 6, time <<< 5 ||| space <<< 3]
  ⟨(head ++ [own.length.toUInt8] ++ own).toArray⟩

/-- A stream of two units: `slope` with other OBUs between its sequence header and its frame, and `slope` again. -/
def withObus (own : ByteArray) (between : ByteArray := .empty) : ByteArray := slope.extract 0 9 ++ own ++ slope.extract 9 28 ++ between ++ slope

/-- spec 068 FR6: the metadata that a stream has (§5.8, §6.7): the brightest pixel; messages of ITU-T T.35 with the bytes behind their codes, the last of which may have the trailing bit; and a time of day without and
with an offset, whose clock the stream does not have. -/
def metadata_say_what_the_bytes_are : Bool :=
  let all := (check (withObus (obu 5 [1, 0x03, 0xe8, 0x01, 0x90, 0x80] ++ obu 5 [4, 0xb5, 1, 2, 3, 0x80] ++ obu 5 [4, 0xff, 7, 9, 0x18] ++ obu 5 [4, 0xb5, 0x80, 0] ++
    obu 5 [5, 0x04, 0x01, 0x28, 0x10, 0x41] ++ obu 5 [5, 0x04, 0x01, 0x28, 0x10, 0x47, 0x60]))).metadata.map (·.own)
  match (all : List Metadata) with
  | [.light 1000 400, .message 0xb5 none one, .message 0xff (some 7) two, .message 0xb5 none three, .time clock, .time later] =>
    one.toList == [1, 2, 3] && two.toList == [9, 0x18] && three.isEmpty &&
    clock == { counting := 0, isApart := false, hasDropped := false, hours := some 1, minutes := some 2, seconds := some 20, frames := 2, offset := 0, time := none } && later == { clock with offset := 5 }
  | _ => false
#guard metadata_say_what_the_bytes_are

/-- spec 068 FR6: metadata about a display are of no layer (§6.7.1); a temporal unit has a frame, and exactly one that is shown (§7.5); and the first unit begins with its delimiter. -/
def units_and_metadata_keep_to_their_places : Bool :=
  let light := [1, 0x03, 0xe8, 0x01, 0x90, 0x80]
  -- A stream without layers has no such header at all (§6.4.1).
  (found (withObus (obu 5 light))).1 == [] && (found (withObus (obu 5 light (some (0, 0))))).1 == ["6.4.1/26", "6.7.1/3,table-1"] && (found (withObus (obu 5 [4, 0xb5, 1, 0x80] (some (0, 0))))).1 == ["6.4.1/26"] &&
  (found (withObus .empty (slope.extract 0 2))).1 == ["7.5/8", "7.5/2"] && found (slope.extract 2 28 ++ slope) == (["7.5/2"], .done)
#guard units_and_metadata_keep_to_their_places

/-- spec 068 FR6: decoding begins at a key frame that is shown, in a unit with a sequence header (§7.6.2). -/
def points_are_found : Bool :=
  let r := check (slope ++ slope)
  r.frames.map (·.point) == [some .shownKey, some .shownKey] && r.frames.map (·.unit) == [1, 2] && r.frames.map (·.begins) == [true, true] &&
  Points.kind 0 false false true false == some .delayed && Points.kind 0 false false false false == none && Points.kind 0 true true false true == some .recovery &&
  Points.kind 1 true false true false == none
#guard points_are_found

/-- The picture `slope` in a key frame that is not shown, in a unit with a sequence header: a delayed random access point. -/
def delayed : ByteArray := ⟨#[
  0x12, 0x00, 0x0a, 0x09, 0x00, 0x00, 0x00, 0x01, 0x17, 0xee, 0x0d, 0x80, 0x40, 0x32, 0x13, 0x0c, 0x7f, 0xbc, 0x80, 0x04, 0x00, 0x00, 0x05, 0x9f, 0xf0,
  0x04, 0xa6, 0x1d, 0x01, 0x61, 0xd4, 0x89, 0x06, 0x80]⟩

/-- The unit that shows it: a key frame dependent recovery point. -/
def recovery : ByteArray := ⟨#[0x12, 0x00, 0x1a, 0x01, 0x88]⟩

/-- spec 068 FR6: decoding begins at a frame that is not shown, with the unit behind it that shows it, and goes on from there (§7.6.3, §7.6.5). It is no stream that conforms by itself, for that
begins with a key frame that is shown. -/
def decoding_begins_at_delayed_points : Bool :=
  let r := check (delayed ++ recovery)
  (run delayed).2.2 == [] && run (delayed ++ recovery) == (.done, delayed.size + 5, [slopeDecoded]) &&
  (run (delayed ++ recovery ++ slope)).2.2 == [slopeDecoded, slopeDecoded] && run recovery (decode delayed start).output.1 == (.done, 5, [slopeDecoded]) &&
  r.frames.map (·.point) == [some .delayed, some .recovery] && r.problems.contains "7.5/7,10,16" && r.ended == .done
#guard decoding_begins_at_delayed_points

/-! ## Tiles at a large scale

Two tiles of 64 by 64 samples, once in a frame of an ordinary stream and once by a list. Their data are random bytes, cut where a tile that begins with them has its end, and so are those of the key
frame that both are made from. -/

/-- The header of a sequence with frames of 128 by 64 samples, and that of a frame with two tiles that is made from the first reference. -/
def wide : ByteArray := ⟨#[0x0a, 0x0a, 0x00, 0x00, 0x00, 0x03, 0x2f, 0xff, 0xc0, 0x00, 0x00, 0x80]⟩
def twoTiles : ByteArray := ⟨#[0x1a, 0x0c, 0x35, 0xc0, 0x00, 0x00, 0x00, 0x06, 0x19, 0x00, 0x00, 0x00, 0x00, 0x20]⟩

/-- A key frame of that size, with its temporal delimiter. -/
def wideKey : ByteArray := ⟨#[0x12, 0]⟩ ++ wide ++ ⟨#[0x32, 19, 0x19, 0x1e, 0x00, 0x00, 0x00, 0x00, 83, 50, 253, 186, 222, 80, 42, 40, 90, 120, 168, 76, 135]⟩

def leftTile : List UInt8 := [12, 120, 71, 188, 84, 105, 242, 102, 7, 205, 174, 187, 77, 197, 198, 195, 194, 147, 174, 6, 215, 12, 205, 227, 246, 207, 251, 166, 105, 56, 200, 88, 248, 64]
def rightTile : List UInt8 := [171, 41, 204, 149, 30, 69, 222, 151, 38, 108, 48, 143, 252, 232, 24]

/-- The frame as an ordinary stream has it: each tile in a group of its own. -/
def inOneFrame : ByteArray :=
  let group (head : UInt8) (tile : List UInt8) : ByteArray := ⟨([0x22, (tile.length + 1).toUInt8, head] ++ tile).toArray⟩
  wideKey ++ ⟨#[0x12, 0]⟩ ++ twoTiles ++ group 0x80 leftTile ++ group 0xe0 rightTile

/-- A list for a picture of some tiles across and one down: for each of its tiles the frame, the column and the data. -/
def tilesOf (across : Nat) (all : List (Nat × Nat × List UInt8)) : ByteArray :=
  let own := [(across - 1).toUInt8, 0, 0, (all.length - 1).toUInt8] ++ all.flatMap fun (anchor, column, data) => [anchor.toUInt8, 0, column.toUInt8, 0, (data.length - 1).toUInt8] ++ data
  ⟨([0x42, own.length.toUInt8] ++ own).toArray⟩

/-- The samples of a part of a frame, 64 luma samples wide. -/
def part (f : Frame) (left : Nat) : List (List UInt16) := f.planes.toList.zipIdx.map fun (p, i) =>
  let shift := if i = 0 then 0 else 1
  (List.range (p.height * (64 >>> shift))).map fun n => p.sample ((left >>> shift) + n % (64 >>> shift)) (n / (64 >>> shift))

/-- spec 068 FR6: a list gives the tiles that an ordinary stream has in its frame, here the right one first; a place that no tile takes has the samples 0. A frame that was not given, and a header
that changes a reference, end it (§7.3.1). -/
def lists_give_the_tiles_of_frames : Bool := match (decode wideKey start).output.2, (decode inOneFrame start).output.2 with
  | [key], [_, frame] =>
    let of (list : ByteArray) (headers : ByteArray := wide ++ twoTiles) := decodeTiles { headers, anchors := #[key], list }
    let both := of (tilesOf 2 [(0, 1, rightTile), (0, 0, leftTile)])
    let one := of (tilesOf 2 [(0, 1, rightTile)])
    both.ended == .done && both.output.map (part · 0) == some (part frame 64) && both.output.map (part · 64) == some (part frame 0) && part frame 0 != part frame 64 && part frame 0 != part key 0 &&
    one.ended == .done && one.output.map (part · 0) == some (part frame 64) && (one.output.map (part · 64)).any (·.all (·.all (· == 0))) &&
    (of (tilesOf 1 [(1, 0, leftTile)])).ended matches .unsupported _ &&
    (of (tilesOf 1 [(0, 0, leftTile)]) (wide ++ twoTiles.set! 3 0xc1)).ended == .error (.refused "7.3.1/50,51,52,53,54,55,56,57,58,59,60,61,62,63")
  | _, _ => false
#guard lists_give_the_tiles_of_frames

/-! ## The model of a decoder and the levels

Streams of a few numbers, for level 2.0: 1.5 million bits a second and as many in the buffer, 5,529,600 samples a second decoded and 4,423,680 shown, 150 headers a second. A frame of 352 by 288
samples takes 101376 / 5529600 s, a bit more than 0.018. -/

/-- A frame that is decoded, and shown or not. -/
def frameOf (isShown isShownAgain : Bool := false) (width height : Nat := 0) : Levels.Decoded :=
  { width, height, codedWidth := width, denominator := 8, usesSuperresolution := false, isShown, isShownAgain, bytes := 200, columns := 1
    tiles := if isShownAgain then [] else [{ width, height, isRightmost := true, widthInside := width, heightInside := height }] }

/-- A group of so many bits: a key frame at which decoding can begin when `isKey`, and otherwise one that takes the place of the first reference. -/
def group (bits : Nat) (isKey isShown : Bool := false) (removal presentation : Option Nat := none) : Model.Group :=
  { bits, frame := frameOf isShown false 352 288, removal, presentation, isAccess := isKey, isShownPoint := isKey && isShown
    header := [("show_existing_frame", 0), ("show_frame", if isShown then 1 else 0), ("frame_type", if isKey then 0 else 1), ("refresh_frame_flags", if isKey then 255 else 1),
      ("UpscaledWidth", 352), ("FrameHeight", 288), ("max_frame_width_minus_1", 351), ("max_frame_height_minus_1", 287), ("spatial_id", 0), ("spatial_layer_dimensions_present_flag", 0)] }

/-- The frame of a reference, shown again. -/
def again (reference : Nat) (isPoint : Bool := false) : Model.Group :=
  { bits := 0, frame := frameOf true true 352 288, isShownPoint := isPoint, header := [("show_existing_frame", 1), ("show_frame", 0), ("frame_to_show_map_idx", reference), ("frame_type", 0), ("refresh_frame_flags", if isPoint then 255 else 0)] }

/-- What the model finds in some groups: `ticks` of a clock of 90000 in a second from one picture to the next, and `later` more frames than one before the first is shown. -/
def modelled (groups : List Model.Group) (ticks : Nat := 3000) (level : Nat := 0) (schedule : Option (Nat × Nat) := none) (later : Nat := 0) (isLow : Bool := false) : Option (List String) :=
  Model.problems {
    own := { level, tier := 0, profile := 0, isStill := false, units := [] }, groups
    parameters := { timeScale := 90000, unitsInDisplayTick := 1, unitsInDecodingTick := if schedule.isSome then 1 else 0, isEqual := true, ticksPerPicture := ticks, displayDelay := some (later + 1)
                    isScheduled := schedule.isSome, decoderDelay := (schedule.map (·.1)).getD 70000, encoderDelay := (schedule.map (·.2)).getD 20000, isLowDelay := isLow } }

/-- A key frame and others behind it, all shown. -/
def plain (count bits : Nat) : List Model.Group := group bits true true :: List.replicate (count - 1) (group bits false true)

/-- spec 068 FR6: what a decoder of the level can do in time has no finding, and nothing is said of a stream without a clock, nor asked of one of level 31 (§E.3.3, §E.6.1). -/
def streams_can_be_in_time : Bool :=
  modelled (plain 5 10000) == some [] && modelled (plain 5 3000000) (level := 31) == some [] && modelled (plain 5 10000) (level := 2) == none &&
  Model.problems { own := { level := 0, tier := 0, profile := 0, isStill := false, units := [] }, parameters := { timeScale := 0, unitsInDisplayTick := 0 }, groups := plain 2 1000 } == none
#guard streams_can_be_in_time

/-- spec 068 FR6: a group of 2 million bits takes 4/3 s to come, and is due after 7/9 s (§E.6.4). -/
def groups_have_to_be_there : Bool := modelled [group 2000000 true true] == some ["E.6.4/1"]
#guard groups_have_to_be_there

/-- spec 068 FR6: three groups of 1.4 million bits, due after 1, 2 and 3 s, come one behind the other where the delays allow 2 s: after 2 s the second is there whole and 200,000 bits of the third,
which is more than the buffer holds (§E.6.3). With delays of 1 s together the third comes later. -/
def buffers_can_overflow : Bool :=
  let groups := [group 1400000 true true, group 1400000 false true (some 90000), group 1400000 false true (some 180000)]
  modelled groups 90000 (schedule := some (90000, 90000)) == some ["E.6.3/1"] && modelled groups 90000 (schedule := some (90000, 0)) == some []
#guard buffers_can_overflow

/-- spec 068 FR6: 100 pictures a second are more samples than are shown at this level, and a decoder is late with them (§E.6.6, §E.6.7). -/
def pictures_have_their_time : Bool :=
  let found := (modelled (plain 5 1000) 900).getD []
  ["E.6.6/1", "E.6.7/1", "E.6.9/1"].all found.contains && modelled (plain 5 1000) 2063 == some [] && modelled (plain 5 1000) 2062 == some ["E.6.6/1"]
#guard pictures_have_their_time

/-- spec 068 FR6: the delay of a decoder is neither 0 nor above a second (§E.6.8). A group is due no sooner than the one before it is decoded, after 1650 of these ticks (§E.6.5), which is no sooner than
a decoder goes that waits for nothing (§E.6.1). -/
def schedules_have_bounds : Bool :=
  let after (ticks : Nat) := [group 1000 true true, group 1000 false true (some ticks)]
  modelled (after 3000) (schedule := some (90000, 0)) == some [] && modelled (after 3000) (schedule := some (90001, 0)) == some ["E.6.8/1"] &&
  modelled (after 1650) (schedule := some (90000, 0)) == some [] && modelled (after 1649) (schedule := some (90000, 0)) == some ["E.6.5/1", "E.6.1/5"]
#guard schedules_have_bounds

/-- spec 068 FR6: a frame that is shown again has to be there (§E.5.2): the first of the references after a key frame is, and before any frame none is. -/
def frames_that_are_shown_again_are_there : Bool :=
  modelled [group 1000 true true, again 0 true] == some [] && modelled [again 0] == some ["E.6.9/1"]
#guard frames_that_are_shown_again_are_there

/-- spec 068 FR6: frames that are due every 1650 ticks and shown every 3000 fill the ten buffers of a decoder (§E.5.2), and those that are due every 3000 do not. -/
def buffers_can_run_out : Bool :=
  let groups (ticks : Nat) := group 1000 true true :: (List.range 29).map fun n => group 1000 false true (some ((n + 1) * ticks))
  modelled (groups 1650) (schedule := some (90000, 0)) == some ["E.6.9/1"] && modelled (groups 3000) (schedule := some (90000, 0)) == some []
#guard buffers_can_run_out

/-- spec 068 FR6: a stream has to be in time from each point at which decoding can begin (§E.6.1). In low delay a group may come after its time, but a second key frame behind a large group is due before it could
have come, by the delay that the header says for a beginning there (§E.6.2). -/
def later_points_are_asked : Bool :=
  let groups := [group 1000 true true, group 1000000 false true (some 45000), group 1000 true true (some 50000)]
  (modelled groups 30000 (schedule := some (90000, 0)) (isLow := true)).any (·.contains "E.6.2/2") &&
  -- A key frame that is not shown, and the one that shows it. The frame behind it is late when the first one is shown at once, and with one more frame decoded before that it is not.
  (let own := [group 1000 true true, group 1000 true false, group 1000 false true, again 7 true, group 1000 false true]
   modelled own == some ["E.6.9/1", "E.6.7/1"] && modelled own (later := 1) == some [])
#guard later_points_are_asked

/-- spec 068 FR6: a time is the remainder of a counter (§6.8.2, §6.8.24): with four bits 14 is followed by 17 where the stream says 1, and by 14 again where it says 14. -/
def counters_go_on : Bool :=
  [Model.counted 4 0 14, Model.counted 4 14 1, Model.counted 4 17 1, Model.counted 4 14 14, Model.counted 4 33 0, Model.counted 32 5 6] == [14, 17, 17, 14, 48, 6] &&
  let shown (bits : Nat) := Model.shownTimes {
    own := { level := 0, tier := 0, profile := 0, isStill := false, units := [] }
    groups := group 1000 true true :: [14, 1, 14].map fun ticks => group 1000 false true (presentation := some ticks)
    parameters := { timeScale := 10, unitsInDisplayTick := 1, presentationBits := bits } }
  shown 4 == [some 0, some (14 / 10), some (17 / 10), some 3] && shown 5 == [some 0, some (14 / 10), some (33 / 10), some (46 / 10)]
#guard counters_go_on

/-- spec 068 FR6: a frame of this size goes beyond what level 2.0 allows, by the numbers of §A.3; one of 352 by 288 samples 30 times a second does not. -/
def levels_have_limits : Bool :=
  let stream (width height : Nat) (time : Nat → Rat) (count : Nat := 3) (change : Levels.Decoded → Levels.Decoded := id) : Levels.Stream := {
    level := 0, tier := 0, profile := 0, isStill := false
    units := (List.range count).map fun n => { frames := [change (frameOf true false width height)], decodeTime := some (time n), displayTime := some (time n) } }
  let at_ (rate : Nat) (n : Nat) : Rat := (n : Rat) / rate
  let found (s : Levels.Stream) := Levels.problems s
  found (stream 352 288 (at_ 30)) == [] && found (stream 2056 64 (at_ 1)) == ["A.3/27"] && found (stream 64 1160 (at_ 1)) == ["A.3/28"] && found (stream 1024 512 (at_ 1)) == ["A.3/26"] &&
  found (stream 352 288 (at_ 50)) == ["A.3/29"] && found (stream 352 288 (at_ 60)) == ["A.3/29", "A.3/30"] && found (stream 64 64 (at_ 151)) == ["A.3/31"] &&
  found (stream 8 64 (at_ 1)) == ["A.3/40"] && found (stream 64 8 (at_ 1)) == ["A.3/41"] && found (stream 352 288 (at_ 1) (change := ({ · with columns := 5 }))) == ["A.3/34"] &&
  found (stream 352 288 (at_ 1) (change := fun f => { f with tiles := List.replicate 9 (f.tiles.headD default) })) == ["A.3/33"] &&
  found (stream 352 288 (at_ 1) (change := ({ · with bytes := 300000 }))) == ["A.3/35"] && Levels.limits 31 == none && (Levels.limits 0).map (·.mainRate) == some 1500000
#guard levels_have_limits

end Codecs.Av1.DecodeTest
