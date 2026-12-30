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
  r.frames.map (·.point) == [some .shownKey, some .shownKey] && r.frames.map (·.unit) == [1, 2] && r.frames.map (·.sequence) == [1, 2] &&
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

/-! ## Streams of small frames, field by field

Frames of 16 by 16 samples: a key frame, and one that is made from references. Each has one tile of five random bytes. -/

/-- The bits of some fields, each with its size, in bytes. `ends` puts the trailing bit behind them. -/
def bitsOf (all : List (Nat × Nat)) (ends : Bool := true) : List UInt8 :=
  let bits := (all ++ if ends then [(1, 1)] else []).flatMap fun (n, value) => (List.range n).map fun i => value >>> (n - 1 - i) % 2
  (List.range ((bits.length + 7) / 8)).map fun i => ((List.range 8).foldl (init := 0) fun all k => 2 * all + bits.getD (8 * i + k) 0).toUInt8

def unitBegins : ByteArray := ⟨#[0x12, 0]⟩

/-- A sequence header: its operating points with their levels, how many bits an order hint has, what it says of a clock, and what stands behind each point of the model of a decoder. -/
def headerOf (points : List (Nat × Nat) := [(0, 0)]) (hints : Nat := 0) (clock : List (Nat × Nat) := [(1, 0)]) (delays : List (Nat × Nat) := []) : ByteArray :=
  let order := if hints = 0 then [(1, 0)] else [(1, 1), (1, 0), (1, 0)]
  obu 1 (bitsOf ([(5, 0)] ++ clock ++ [(1, 0), (5, points.length - 1)] ++ points.flatMap (fun (layers, level) => (12, layers) :: (5, level) :: delays) ++
    [(4, 3), (4, 3), (4, 15), (4, 15), (8, 0)] ++ order ++ [(1, 0), (1, 0)] ++ (if hints = 0 then [] else [(3, hints - 1)]) ++ [(5, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0)]))

/-- What a frame says beside the rest: its layer, the time at which it is shown, its order hint, and when it is taken out of the buffer. -/
structure Fields where
  layer : Option (UInt8 × UInt8) := none
  time : List (Nat × Nat) := []
  order : List (Nat × Nat) := []
  removal : List (Nat × Nat) := []

/-- What both kinds of frames have behind their sizes: one tile, the quantizer 100, and no filter. -/
def quiet : List (Nat × Nat) := [(1, 1), (8, 100), (6, 0), (15, 0), (1, 0), (1, 0)]

def keyFrame (f : Fields := {}) : ByteArray :=
  obu 6 (bitsOf ([(1, 0), (2, 0), (1, 1)] ++ f.time ++ [(1, 1), (1, 0)] ++ f.order ++ f.removal ++ [(1, 0)] ++ quiet ++ [(1, 0)]) false ++ [89, 61, 0, 35, 112]) f.layer

/-- `references` are the seven, each with its number, or where there are order hints one bit and what follows it; `hints` are the hints of the eight frames that there are. `shown` are the bits that say whether it is
shown, with its time. -/
def interFrame (shown : List (Nat × Nat)) (f : Fields) (references hints : List (Nat × Nat)) (refresh : Nat) : ByteArray :=
  obu 6 (bitsOf ([(1, 0), (2, 1)] ++ shown ++ [(1, 1), (1, 1), (1, 0)] ++ f.order ++ f.removal ++ [(8, refresh)] ++ hints ++ references ++ [(3, 0), (2, 0), (1, 0)] ++ quiet ++ [(2, 0), (7, 0)]) false ++
    [117, 151, 85, 48, 96]) f.layer

def madeFrame (f : Fields := {}) (references : List (Nat × Nat) := List.replicate 7 (3, 0)) (hints : List (Nat × Nat) := []) (refresh : Nat := 0) : ByteArray :=
  interFrame ((1, 1) :: f.time) f references hints refresh

/-- One that is not shown, but can be later: it takes the places of these references. -/
def hiddenFrame (f : Fields) (refresh : Nat) : ByteArray := interFrame [(1, 0), (1, 1)] f (List.replicate 7 (3, 0)) [] refresh

/-- The frame of a reference is shown again. -/
def shownAgain (reference : Nat) (f : Fields := {}) : ByteArray := obu 3 (bitsOf ([(1, 1), (3, reference)] ++ f.time)) f.layer

/-- Two operating points: two layers in space, and the lower one alone. -/
def twoLayers : List (Nat × Nat) := [(0x301, 0), (0x101, 0)]
def low : Fields := { layer := some (0, 0) }
def high : Fields := { layer := some (0, 1) }

/-- spec 068 FR6: an operating point has the frames, the metadata and the bits of its own layers, and those of others count for nothing (§6.4.1, §A.3, §E.2): here the unit begins with 28 bytes that both have, and the other layer
has 8 of a message and 19 of its frame. -/
def points_have_their_own_frames : Bool :=
  let all := reports (unitBegins ++ headerOf twoLayers ++ keyFrame low ++ obu 5 [4, 0xb5, 1, 2, 3, 0x80] (some (0, 1)) ++ madeFrame high ++ unitBegins ++ madeFrame low ++ madeFrame high)
  let of (f : Seen → Nat) := all.map fun r => r.frames.map f
  (together all).problems == [] && all.map (·.metadata.length) == [1, 0] && of (·.layer.2) == [[0, 1, 0, 1], [0, 0]] && of (·.frame.bytes) == [[13, 28, 19, 19], [13, 19]] &&
  of (·.bits) == [[224, 224, 168, 152], [224, 168]] && (pointsOf all).map (fun s => (s.point, s.groups.length)) == [(0, 4), (1, 2)]
#guard points_have_their_own_frames

/-- spec 068 FR6: what a sequence header says of its operating points is for the frames behind it (§E.1): behind one with a point of level 2.0 comes one with two, and one of level 3.1. The same header again changes
nothing. -/
def headers_begin_streams : Bool :=
  let all := reports (unitBegins ++ headerOf ++ keyFrame ++ unitBegins ++ headerOf ++ keyFrame ++ unitBegins ++ headerOf twoLayers ++ keyFrame low ++ madeFrame high ++ unitBegins ++ headerOf [(0, 5)] ++ keyFrame)
  (together all).problems == [] && (pointsOf all).map (fun s => (s.point, s.own.level, s.groups.length)) == [(0, 0, 2), (0, 0, 2), (1, 0, 1), (0, 5, 1)] &&
  ((all.headD {}).frames.map (·.sequence)) == [1, 2, 3, 3, 4]
#guard headers_begin_streams

/-- spec 068 FR6: a coded video sequence begins with the first frame header of a unit, also for an operating point that does not have that frame (§7.5). Its own first frame is a key frame that is shown, too. -/
def sequences_begin_for_all_points : Bool :=
  let points (level : Nat) := headerOf [(0x301, level), (0x201, level)]
  let of (first last : ByteArray) := reports (unitBegins ++ points 0 ++ keyFrame low ++ keyFrame high ++ unitBegins ++ points 5 ++ first ++ last)
  let right := of (keyFrame low) (keyFrame high)
  right.map (·.problems) == [[], []] && right.map (·.sequences) == [#[0, 1, 2], #[0, 1, 2]] && right.map (·.frames.map (·.sequence)) == [[1, 1, 2, 2], [1, 2]] &&
  (of (keyFrame low) (madeFrame high)).map (·.problems) == [[], ["7.5/7,10,16"]] &&
  -- No sequence begins with a frame that is made from others, and so its header may not change.
  (of (madeFrame low) (keyFrame high)).map (·.problems) == [["6.2.3/4", "7.5/17"], ["7.5/17"]]
#guard sequences_begin_for_all_points

/-- spec 068 FR6: a clock and the times of frames, as a stream says them (§5.5.3 to §5.5.5, §5.9.31): 90000 ticks a second, a delay of 80000 and 10000 of them, frames that are due after 3000 ticks and shown after
4000; behind another header with other delays, too. -/
def times_are_those_of_the_stream : Bool :=
  let clock := [(1, 1), (32, 1), (32, 90000), (1, 0), (1, 1), (5, 19), (32, 1), (5, 15), (5, 15)]
  let header (decoder encoder low : Nat) := headerOf [(0, 0)] 0 clock [(1, 1), (20, decoder), (20, encoder), (1, low)]
  let at_ (removal shown : Nat) : Fields := { time := [(16, shown)], removal := [(1, 1), (16, removal)] }
  let r := reports (unitBegins ++ header 80000 10000 0 ++ keyFrame (at_ 0 0) ++ unitBegins ++ madeFrame (at_ 3000 4000) ++ unitBegins ++ header 70000 20000 1 ++ keyFrame (at_ 6000 8000))
  match pointsOf r with
  | [s] => (together r).problems == [] && s.parameters == {
      timeScale := 90000, unitsInDisplayTick := 1, unitsInDecodingTick := 1, isScheduled := true, decoderDelay := 80000, encoderDelay := 10000, removalBits := 16, presentationBits := 16 } &&
    s.groups.map (·.removal) == [some 0, some 3000, some 6000] && s.groups.map (·.presentation) == [some 0, some 4000, some 8000] &&
    s.groups.map (·.delays) == [some ⟨80000, 10000, false⟩, some ⟨80000, 10000, false⟩, some ⟨70000, 20000, true⟩] && Model.shownTimes s == [some 0, some (4 / 90), some (8 / 90)] &&
    s.own.units.map (·.decodeTime) == [some (80 / 90), some (83 / 90), some (86 / 90)]
  | _ => false
#guard times_are_those_of_the_stream

/-- spec 068 FR6: a frame that is shown again is taken out of the buffer with the next one that is decoded, and behind the last one with nothing (§E.2, §A.3). Here the second unit has a frame that is not shown and one that is,
the third shows the first of them, and the last one shows it once more. -/
def frames_shown_again_come_with_the_next : Bool :=
  let clock := [(1, 1), (32, 1), (32, 90000), (1, 0), (1, 1), (5, 19), (32, 1), (5, 15), (5, 15)]
  let at_ (removal shown : Nat) : Fields := { time := [(16, shown)], removal := [(1, 1), (16, removal)] }
  let hidden (removal : Nat) : Fields := { removal := [(1, 1), (16, removal)] }
  let r := reports (unitBegins ++ headerOf [(0, 0)] 0 clock [(1, 1), (20, 80000), (20, 10000), (1, 0)] ++ keyFrame (at_ 0 0) ++ unitBegins ++ hiddenFrame (hidden 1000) 2 ++ hiddenFrame (hidden 1500) 4 ++
    madeFrame (at_ 3000 4000) ++ unitBegins ++ shownAgain 1 (at_ 0 5000) ++ unitBegins ++ madeFrame (at_ 6000 8000) ++ unitBegins ++ shownAgain 2 (at_ 0 9000))
  match pointsOf r with
  | [s] => (together r).problems == [] && s.own.units.map (·.decodeTime) == [some (80 / 90), some (81 / 90), some (86 / 90), some (86 / 90), none] &&
    s.own.units.map (·.displayTime) == [some 0, some (4 / 90), some (5 / 90), some (8 / 90), some (9 / 90)] && s.groups.map (·.frame.isShownAgain) == [false, false, false, false, true, false, true] &&
    Levels.spans [some 0, none, some 1, some 3, none] == [some 1, none, some 2, some 2, none]
  | _ => false
#guard frames_shown_again_come_with_the_next

/-- spec 068 FR6: a header says all references or two of them, by which the others are found (§7.8), and all are asked: a frame that the order hints make invalid is none (§6.8.2), and one of a higher layer in space is
none for a lower one (§6.2.3). -/
def references_that_are_found_are_asked : Bool :=
  let named := (1, 0) :: List.replicate 7 (3, 0)
  let found : List (Nat × Nat) := [(1, 1), (3, 0), (3, 0)]
  -- The hints of the eight frames, all 0 but for the sixth.
  let hints (sixth : Nat) := (List.range 8).map fun i => (3, if i = 5 then sixth else 0)
  let order (n : Nat) (f : Fields := {}) : Fields := { f with order := [(3, n)] }
  let two (references : List (Nat × Nat)) (sixth : Nat) := (check (unitBegins ++ headerOf [(0, 0)] 3 ++ keyFrame (order 0) ++ unitBegins ++ madeFrame (order 1) references (hints sixth))).problems
  two named 0 == [] && two found 0 == [] && two named 1 == [] && two found 1 == ["6.8.2/38"] &&
  -- The higher layer takes the sixth place, and the next frame of the lower one finds it there.
  (reports (unitBegins ++ headerOf twoLayers 3 ++ keyFrame (order 0 low) ++ madeFrame (order 1 high) named (hints 0) 32 ++ unitBegins ++ madeFrame (order 2 low) found (hints 1) ++
    madeFrame (order 2 high) named (hints 1))).map (·.problems) == [["6.2.3/4"], ["6.8.2/38"]]
#guard references_that_are_found_are_asked

/-- spec 068 FR6: a structure says which layer each one is made from in its unit, or none, wherever in the sequence it stands (§6.7.6.1). -/
def layers_are_made_from_those_that_are_said : Bool :=
  let says (first second : Nat) := obu 5 (bitsOf [(8, 3), (8, 14), (2, 1), (1, 0), (1, 1), (1, 0), (3, 0), (8, first), (8, second)])
  let found (before after : ByteArray) := (check (unitBegins ++ headerOf [(0x301, 0)] ++ before ++ keyFrame low ++ madeFrame high ++ after)).problems
  found (says 255 0) .empty == [] && found .empty (says 255 0) == [] && found (says 255 255) .empty == ["6.7.6.1/8"] && found .empty (says 255 1) == ["6.7.6.1/8"] && found (says 0 0) .empty == ["6.7.6.1/8"]
#guard layers_are_made_from_those_that_are_said

/-- spec 068 FR6: in units with their lengths an OBU can say its size, too, and then it is the same (§B.3). Here a sequence header of five bytes says four, and has a byte behind it that nobody reads. -/
def lengths_agree : Bool :=
  let own (all : List UInt8) := all.length.toUInt8 :: all
  let stream (size : UInt8) := ByteArray.mk (own (own (own [0x12, 0] ++ own (0x0a :: size :: (slope.toList.drop 4).take 5) ++ own ((slope.toList.drop 9).take 1 ++ (slope.toList.drop 10))))).toArray
  (check (stream 5) .delimited).problems == [] && (check (stream 4) .delimited).problems.contains "B.3/note-1"
#guard lengths_agree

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

/-- A group of so many bits: a key frame at which decoding can begin when `isKey`, and otherwise one that takes the place of the first reference. Its unit is numbered by `numbered`. -/
def group (bits : Nat) (isKey isShown : Bool := false) (removal presentation : Option Nat := none) : Model.Group :=
  { unit := 0, bits, frame := frameOf isShown false 352 288, removal, presentation, isAccess := isKey, isShownPoint := isKey && isShown
    header := [("show_existing_frame", 0), ("show_frame", if isShown then 1 else 0), ("frame_type", if isKey then 0 else 1), ("refresh_frame_flags", if isKey then 255 else 1),
      ("UpscaledWidth", 352), ("FrameHeight", 288), ("max_frame_width_minus_1", 351), ("max_frame_height_minus_1", 287), ("spatial_id", 0), ("spatial_layer_dimensions_present_flag", 0)] }

/-- The frame of a reference, shown again. -/
def again (reference : Nat) (isPoint : Bool := false) : Model.Group :=
  { unit := 0, bits := 0, frame := frameOf true true 352 288, isShownPoint := isPoint, header := [("show_existing_frame", 1), ("show_frame", 0), ("frame_to_show_map_idx", reference), ("frame_type", 0), ("refresh_frame_flags", if isPoint then 255 else 0)] }

/-- Groups in units with one shown frame each, which is their last one. -/
def numbered (all : List Model.Group) : List Model.Group :=
  (all.foldl (init := (1, [])) fun (unit, all) g => (if g.frame.isShown then unit + 1 else unit, { g with unit } :: all)).2.reverse

/-- What the model finds in some groups: `ticks` of a clock of 90000 in a second from one picture to the next, and `later` more frames than one before the first is shown. `isEqual` is false where each frame has a time of
its own. -/
def modelled (groups : List Model.Group) (ticks : Nat := 3000) (level : Nat := 0) (schedule : Option (Nat × Nat) := none) (later : Nat := 0) (isLow : Bool := false) (isEqual : Bool := true) : Option (List String) :=
  Model.problems {
    own := { level, tier := 0, profile := 0, isStill := false, units := [] }, groups := if groups.all (·.unit = 0) then numbered groups else groups
    parameters := { timeScale := 90000, unitsInDisplayTick := 1, unitsInDecodingTick := if schedule.isSome then 1 else 0, isEqual, ticksPerPicture := ticks, displayDelay := some (later + 1)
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

/-- spec 068 FR6: each sequence header can say other delays (§7.5). Here the second key frame is due after 1 s, and all bits before it have come after 1/1500 s: so 89940 ticks are left, and its delay may not be above
that (§E.6.2), nor above a second (§E.6.8), nor 0, with which no bit has come where decoding begins there. Its own 900,000 bits would take 0.6 s from 0.5 s on, which is too late by 0.1 s, unless its header allows that (§E.4.4). -/
def headers_say_delays_anew : Bool :=
  let second (delay : Nat) (isLow : Bool := false) (bits : Nat := 1000) : Model.Group := { group bits true true (some 45000) with delays := some ⟨delay, 0, isLow⟩ }
  let found (one : Model.Group) := modelled [group 1000 true true, one] 60000 (schedule := some (45000, 0))
  found (second 45000) == some [] && found (second 89940) == some [] && found (second 89941) == some ["E.6.2/2"] && found (second 90001) == some ["E.6.8/1", "E.6.2/2"] && found (second 0) == some ["E.6.8/1", "E.6.4/1"] &&
  -- When its header says a longer delay, they begin to come earlier (§E.4.1), and are there in time.
  found (second 45000 false 900000) == some ["E.6.4/1"] && found (second 45000 true 900000) == some [] && found (second 89940 false 900000) == some []
#guard headers_say_delays_anew

/-- spec 068 FR6: where decoding begins at a delayed point, the stream is that from its unit on, with the frame shown at once and in all references, without what stands before it is shown, and with the delays of its own
header (§E.6.1, §7.21). There is none when the frame is never shown. -/
def streams_begin_at_later_points : Bool :=
  let first := { group 5000 true false with
    unitBits := 3000, delays := some ⟨30000, 7, true⟩, header := (group 1000 true false).header.map fun (x, value) => (x, if x = "refresh_frame_flags" then 1 else value) }
  let s : Model.Stream := { own := { level := 0, tier := 0, profile := 0, isStill := false, units := [] }, parameters := { timeScale := 90000, unitsInDisplayTick := 1 }
                            groups := [group 1000 true true, first, group 1000 false true, again 0 true, group 700 false true] }
  (s.from 1).map (·.groups.map fun g => (g.bits, g.frame.isShown, g.header.lookup "refresh_frame_flags")) == some [(3000, true, some 255), (700, true, some 1)] &&
  (s.from 1).map (fun own => (own.parameters.decoderDelay, own.parameters.encoderDelay, own.parameters.isLowDelay)) == some (30000, 7, true) &&
  ({ s with groups := s.groups.take 3 }.from 1).isNone && (s.from 0).map (·.groups.length) == some 5
#guard streams_begin_at_later_points

/-- spec 068 FR6: times grow from one point at which decoding can begin to the next (§E.6.1). These points are key frames that are shown and key frames that are shown later, and a frame that shows such a one is none (§7.6.2): so
the time of a recovery point is asked beside that of the picture before it, and the first picture behind a delayed point is not. Here pictures have their own times, in ticks from the last shown key frame on. -/
def times_grow_until_the_next_point : Bool :=
  let shownAt (ticks : Nat) : Model.Group := group 1000 false true (presentation := some ticks)
  let recoveryAt (ticks : Nat) : Model.Group := { again 0 true with presentation := some ticks }
  let asked (all : List Model.Group) : Option Bool := (modelled (group 1000 true true :: all) (later := 1) (isEqual := false)).map (·.contains "E.6.1/3")
  asked [shownAt 3000, shownAt 6000] == some false && asked [shownAt 6000, shownAt 6000] == some true &&
  -- A shown key frame, whose time is that of the picture before it.
  asked [shownAt 3000, { group 1000 true true with presentation := some 3000 }] == some false &&
  asked [shownAt 3000, group 1000 true false, shownAt 6000, recoveryAt 9000] == some false && asked [shownAt 3000, group 1000 true false, shownAt 3000, recoveryAt 9000] == some false &&
  asked [shownAt 3000, group 1000 true false, shownAt 6000, recoveryAt 6000] == some true && asked [shownAt 3000, group 1000 true false, recoveryAt 3000] == some false
#guard times_grow_until_the_next_point

/-- spec 068 FR6: a unit with several layers in space is one picture, for one instant (§2, §7.5): with equal intervals its frames have one time, and the next picture is that of the next unit (docs/open-points.md). A unit of which an
operating point has nothing counts for the times all the same (§6.4.3). -/
def layers_have_one_time : Bool :=
  let of (unit : Nat) (g : Model.Group) : Model.Group := { g with unit }
  let layered : List Model.Group := [of 1 (group 1000 true true), of 1 (group 1000 false true), of 2 (group 1000 false true), of 2 (group 1000 false true), of 4 (group 1000 false true)]
  let times (all : List Model.Group) := Model.shownTimes {
    own := { level := 0, tier := 0, profile := 0, isStill := false, units := [] }, groups := all, parameters := { timeScale := 90000, unitsInDisplayTick := 1, isEqual := true, ticksPerPicture := 4500 } }
  times layered == [some 0, some 0, some (1 / 20), some (1 / 20), some (3 / 20)] && modelled layered 4500 (later := 1) == some [] &&
  -- Two frames of this size take more than 3000 ticks to decode, and the second picture is late then.
  modelled layered 3000 == some ["E.6.9/1", "E.6.7/1"]
#guard layers_have_one_time

/-- spec 068 FR6: a time is the remainder of a counter (§6.8.2, §6.8.24): with four bits 14 is followed by 17 where the stream says 1, and by 14 again where it says 14. -/
def counters_go_on : Bool :=
  [Model.counted 4 0 14, Model.counted 4 14 1, Model.counted 4 17 1, Model.counted 4 14 14, Model.counted 4 33 0, Model.counted 32 5 6] == [14, 17, 17, 14, 48, 6] &&
  let shown (bits : Nat) := Model.shownTimes {
    own := { level := 0, tier := 0, profile := 0, isStill := false, units := [] }
    groups := group 1000 true true :: [14, 1, 14].map fun ticks => group 1000 false true (presentation := some ticks)
    parameters := { timeScale := 10, unitsInDisplayTick := 1, presentationBits := bits } }
  shown 4 == [some 0, some (14 / 10), some (17 / 10), some 3] && shown 5 == [some 0, some (14 / 10), some (33 / 10), some (46 / 10)]
#guard counters_go_on

/-- spec 068 FR6: a frame of this size goes beyond what level 2.0 allows, by the numbers of §A.3; one of 352 by 288 samples 30 times a second does not. Headers and tiles are counted over a second: 150
and 960 of them are allowed. How small a frame has to be coded is asked without times, too. -/
def levels_have_limits : Bool :=
  let stream (width height : Nat) (time : Nat → Rat) (count : Nat := 3) (change : Levels.Decoded → Levels.Decoded := id) : Levels.Stream := {
    level := 0, tier := 0, profile := 0, isStill := false
    units := (List.range count).map fun n => { frames := [change (frameOf true false width height)], decodeTime := some (time n), displayTime := some (time n) } }
  let at_ (rate : Nat) (n : Nat) : Rat := (n : Rat) / rate
  let found (s : Levels.Stream) := Levels.problems s
  let tiles (count : Nat) (f : Levels.Decoded) : Levels.Decoded := { f with tiles := List.replicate count (f.tiles.headD default) }
  let withoutTimes (s : Levels.Stream) : Levels.Stream := { s with units := s.units.map fun u => { u with decodeTime := none, displayTime := none } }
  found (stream 352 288 (at_ 30)) == [] && found (stream 2056 64 (at_ 1)) == ["A.3/27"] && found (stream 64 1160 (at_ 1)) == ["A.3/28"] && found (stream 1024 512 (at_ 1)) == ["A.3/26"] &&
  found (stream 352 288 (at_ 50)) == ["A.3/29"] && found (stream 352 288 (at_ 60)) == ["A.3/29", "A.3/30"] && found (stream 64 64 (at_ 151) 151) == ["A.3/31"] && found (stream 64 64 (at_ 150) 160) == [] &&
  found (stream 64 64 (at_ 121) 121 (tiles 8)) == ["A.3/32"] && found (stream 64 64 (at_ 120) 121 (tiles 8)) == [] &&
  found (stream 8 64 (at_ 1)) == ["A.3/40"] && found (stream 64 8 (at_ 1)) == ["A.3/41"] && found (stream 352 288 (at_ 1) (change := ({ · with columns := 5 }))) == ["A.3/34"] &&
  found (stream 352 288 (at_ 1) (change := tiles 9)) == ["A.3/33"] && found (stream 352 288 (at_ 1) (change := ({ · with bytes := 300000 }))) == ["A.3/35"] &&
  found (withoutTimes (stream 352 288 (at_ 1) (change := ({ · with bytes := 300000 })))) == ["A.3/35"] && found (withoutTimes (stream 352 288 (at_ 1))) == [] &&
  Levels.limits 31 == none && (Levels.limits 0).map (·.mainRate) == some 1500000
#guard levels_have_limits

/-- spec 068 FR6: the example of §A.3 with two layers in space of 960 by 540 and 1920 by 1080 samples, 60 pictures a second, is of level 4.1: both are decoded, and the higher one is shown. When both were shown, it would not be. -/
def layers_are_decoded_and_the_highest_is_shown : Bool :=
  let layer (n : Nat) (isShown : Bool) : Levels.Decoded := { frameOf isShown false (960 <<< n) (540 <<< n) with spatial := n }
  let found (level : Nat) (frames : List Levels.Decoded) := Levels.problems {
    level, tier := 0, profile := 0, isStill := false
    units := (List.range 3).map fun n : Nat => { frames, decodeTime := some (n / 60 : Rat), displayTime := some (n / 60 : Rat) } }
  found 9 [layer 0 true, layer 1 true] == [] && found 9 [{ layer 0 true with spatial := 1 }, layer 1 true] == ["A.3/29"] && found 8 [layer 0 true, layer 1 true] == ["A.3/29", "A.3/30"] &&
  -- The lower one by itself is of level 3.1, though the example says 3.0 (docs/spec-issues/av1-slips.md).
  found 5 [layer 0 true] == [] && found 4 [layer 0 true] == ["A.3/29", "A.3/30"]
#guard layers_are_decoded_and_the_highest_is_shown

/-- spec 068 FR6: how many layers in time can be decoded beside each other (§A.3): as many as a structure with a name has pictures for one of the lowest, those of a described group that are made from none of their own layer, and
none without a group (§6.7.6.1). Frames of 4096 by 2176 samples in one tile may come 66 times
a second and not 67 times, unless there are such layers. -/
def layers_are_beside_each_other : Bool :=
  let two (backs : List Nat) : Scalability := { spatialLayers := 1, temporalLayers := 2, group := [⟨0, true, true, [2]⟩, ⟨1, true, true, backs⟩] }
  let found (own : Option (Nat × Option Scalability)) := Levels.problems {
    level := 14, tier := 0, profile := 0, isStill := false
    units := (List.range 67).map fun n : Nat => { frames := [frameOf true false 4096 2176], decodeTime := some (n / 67 : Rat), displayTime := some (n / 67 : Rat), scalability := own } }
  Levels.parallel none == (1, 1) && Levels.parallel (some (14, some { two [1] with group := [] })) == (1, 1) && Levels.parallel (some (14, some (two [1]))) == (2, 1) && Levels.parallel (some (14, some (two [2]))) == (2, 2) &&
  Levels.parallel ((Scalability.of 1).map fun own => (1, some own)) == (4, 1) && found none == ["A.3/44"] && found (some (14, some { two [1] with group := [] })) == ["A.3/44"] && found (some (14, some (two [1]))) == []
#guard layers_are_beside_each_other

end Codecs.Av1.DecodeTest
