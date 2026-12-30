import Codecs.Av1.Decode
import Codecs.Av1.Model
import Codecs.Gen.Av1.Checked

/-!
# What a stream has to keep to

The text asks more of a stream than a decoder looks after. Here a stream is decoded by the same program with everything that is asked in its places (`checks.txt`), and what does not hold
is given by its paragraph. Beside that are what its frames, metadata and times are: the points at which decoding can begin (§7.6), and what its level allows (Annexes A and E).
-/

namespace Codecs.Av1

open Notation

/-- The program with what the text asks of streams, its names resolved. -/
def checkedLinked : Except String Linked := checked.link.map (·.lenient)

/-- At what kinds of frames decoding can begin (§7.6.2). -/
inductive Point where
  /-- A key frame that is shown, in a temporal unit with a sequence header: a key frame random access point. -/
  | shownKey
  /-- One that is not shown: a delayed random access point. -/
  | delayed
  /-- The frame that shows such a one again: a key frame dependent recovery point. -/
  | recovery
deriving Repr, DecidableEq, Inhabited

namespace Points

/-- What a frame's header is as such a point: its type and whether it is shown, whether its unit has a sequence header, and for a frame that is shown again whether that one was a
delayed point. -/
def kind (frameType : Nat) (isShown isShownAgain hasSequence wasDelayed : Bool) : Option Point :=
  if isShownAgain then if wasDelayed then some .recovery else none
  else if frameType != 0 || !hasSequence then none
  else if isShown then some .shownKey else some .delayed

/-- Whether a new coded video sequence begins with a temporal unit: a sequence header stands before its first frame header, and that is a key frame that is shown, of the first layer in
time (§7.5). -/
def beginsSequence (hasSequenceBefore : Bool) (frameType : Nat) (isShown isShownAgain : Bool) (temporal : Nat) : Bool :=
  hasSequenceBefore && frameType == 0 && isShown && !isShownAgain && temporal == 0

end Points

/-- What was seen of one frame. -/
structure Seen where
  /-- The number of its temporal unit. -/
  unit : Nat
  point : Option Point
  /-- Whether a coded video sequence begins with it. -/
  begins : Bool
  layer : Nat × Nat
  frame : Levels.Decoded
  header : List (String × Rat)
  /-- The bits from behind the last frame that was decoded to the end of this one. -/
  bits : Nat
  /-- For each operating point when it is taken out of the buffer, and when it is shown, in ticks. -/
  removal : List (Option Nat)
  presentation : Option Nat
deriving Inhabited

/-- What a stream is and does wrong. -/
structure Report where
  /-- What the text asks and what does not hold, by its section and paragraphs, each once. -/
  problems : List String := []
  /-- Where the program of the text does not go on, for another reason than that. -/
  ended : End Error := .done
  frames : List Seen := []
  metadata : List OfLayer := []
  /-- How many operating points its sequence headers have at most. -/
  points : Nat := 1
deriving Inhabited

/-- The names by which the model's functions ask of a header (§E.4.6, §E.5). -/
def headerNames : List String := ["show_existing_frame", "show_frame", "frame_type", "refresh_frame_flags", "frame_to_show_map_idx", "UpscaledWidth", "FrameHeight",
  "max_frame_width_minus_1", "max_frame_height_minus_1", "spatial_id"]

/-- What is seen of a stream while it goes by. -/
structure Watch where
  report : Report := {}
  unit : Nat := 0
  hasSequence : Bool := false
  hasFrame : Bool := false
  /-- The first bit behind the last group, and the bytes of the OBUs of this frame. -/
  groupStart : Nat := 0
  bytes : Nat := 0
  /-- The references that are delayed points. -/
  delayed : List Nat := []
  isOpen : Bool := false
deriving Inhabited

/-- The tiles of the frame whose header was read last (§A.3). -/
def tiles (l : Linked) (s : Notation.State) : List Levels.Tile :=
  let number (x : String) : Nat := ((l.number x s).getD 0).toNat
  let at_ (x : String) (i : Nat) : Nat := ((l.array x s).number i).toNat
  (List.range (number "TileRows")).flatMap fun row => (List.range (number "TileCols")).map fun column =>
    let (left, right) := (at_ "MiColStarts" column, at_ "MiColStarts" (column + 1))
    let (top, bottom) := (at_ "MiRowStarts" row, at_ "MiRowStarts" (row + 1))
    { width := (right - left) * 4, height := (bottom - top) * 4, isRightmost := right == number "MiCols"
      widthInside := number "FrameWidth" - left * 4, heightInside := number "FrameHeight" - top * 4 }

/-- What the header that was read last says of its frame. -/
def seen (l : Linked) (s : Notation.State) (w : Watch) (bits : Nat) : Seen :=
  let number (x : String) : Nat := ((l.number x s).getD 0).toNat
  let has (x : String) : Bool := l.number x s == some 1
  let isShownAgain := has "show_existing_frame"
  let isShown := has "show_frame"
  let isExtended := has "obu_extension_flag"
  let layer := if isExtended then (number "temporal_id", number "spatial_id") else (0, 0)
  { unit := w.unit
    point := Points.kind (number "frame_type") isShown isShownAgain w.hasSequence (w.delayed.contains (number "frame_to_show_map_idx"))
    begins := !w.hasFrame && Points.beginsSequence w.hasSequence (number "frame_type") isShown isShownAgain layer.1
    layer
    frame := {
      width := number "UpscaledWidth", height := number "FrameHeight", codedWidth := number "FrameWidth", denominator := number "SuperresDenom"
      usesSuperresolution := has "use_superres", isShown, isShownAgain, bytes := w.bytes
      tiles := if isShownAgain then [] else tiles l s, columns := if isShownAgain then 0 else number "TileCols" }
    header := headerNames.filterMap fun x => (l.number x s).map fun value => (x, (value : Rat))
    bits
    removal := (List.range (number "operating_points_cnt_minus_1" + 1)).map fun op : Nat =>
      if has "buffer_removal_time_present_flag" then let v := (l.array "buffer_removal_time" s).number op; if v = nothing then none else some v.toNat else none
    presentation := (l.number "frame_presentation_time" s).map (·.toNat) }

/-- Add a place to those that are there. -/
def Report.with (r : Report) (place : String) : Report := if r.problems.contains place then r else { r with problems := r.problems ++ [place] }

/-- Call a function. Where a question of the text fails, note it and go through the same again without that question, so that everything that is wrong is found and not only the first. -/
def again (l : Linked) (f : String) (all : List Int) (before : Notation.State) (r : Report) : (count : Nat) → Notation.State × Report
  | 0 => (l.call f all before, r)
  | count + 1 =>
    let after := l.call f all before
    match after.signal, after.why with
    | .stopped, .refused place _ =>
      let quiet : Linked := { l with bodies := l.bodies.map fun b => { b with run := b.run.without place } }
      again quiet f all before (r.with place) count
    | _, _ => (after, r)

/-- One OBU by the checked program: its bytes begin at `s.position`. -/
def watch (l : Linked) (s : Notation.State) (w : Watch) (left : Nat) : Notation.State × Watch :=
  let start := s.position
  let number (x : String) (s : Notation.State) : Nat := ((l.number x s).getD 0).toNat
  let (after, report) := again l "open_bitstream_unit" [left] s w.report 64
  let w := { w with report }
  if after.signal != .on then
    let ended : End Error := match after.why with
      | .input => .needsInput
      | .nothing f _ => .error (.undefined f)
      | .refused f _ => .error (.refused f)
      | .limit name => .limit name
      | .unsupported what => .unsupported what
      | .none => .done
    (after, { w with report := { w.report with ended } })
  else
    let type := number "obu_type" after
    let size := (after.position - start) / 8
    let w := match type with
      | 1 => { w with hasSequence := true, report := { w.report with points := max w.report.points (number "operating_points_cnt_minus_1" after + 1) } }
      | 2 => { w with unit := w.unit + 1, hasSequence := false, hasFrame := false }
      | 5 => { w with bytes := w.bytes + size, report := { w.report with metadata := w.report.metadata ++ (metadata l after after.position).toList } }
      | 3 | 4 | 6 | 7 => { w with bytes := w.bytes + size }
      | _ => w
    -- A header that is new, and a frame whose tiles are all there.
    let isHeader := type == 3 || type == 6
    let isDone := isHeader && l.number "show_existing_frame" after == some 1 || (type == 4 || type == 6) && l.number "SeenFrameHeader" after == some 0
    if !isDone then (after, w)
    else
      let isShownAgain := l.number "show_existing_frame" after == some 1
      let own := seen l after w (after.position - w.groupStart)
      let flags := number "refresh_frame_flags" after
      let isIn (i : Nat) : Bool := flags >>> i % 2 == 1
      let delayed := if own.point == some .delayed then (w.delayed.filter (!isIn ·)) ++ (List.range 8).filter isIn else w.delayed.filter fun i => !isIn i || isShownAgain
      (after, { w with
        report := { w.report with frames := w.report.frames ++ [own] }
        hasFrame := true, bytes := 0, delayed
        groupStart := if isShownAgain then w.groupStart else after.position })

/-- All OBUs. -/
def watchAll (l : Linked) : (count : Nat) → Notation.State → Watch → Notation.State × Watch
  | 0, s, w => (s, w)
  | count + 1, s, w =>
    let left := s.input.size - s.position / 8
    if left = 0 || s.signal != .on then (s, w) else
      let (s, w) := watch l s w left
      watchAll l count s w

/-- A length of `leb128( )` at a byte (§4.10.5), and the byte behind it. -/
def lengthAt (data : ByteArray) (at_ : Nat) : Option (Nat × Nat) := go 8 at_ 0 1
where
  go : (count n own factor : Nat) → Option (Nat × Nat)
    | 0, _, _, _ => none
    | count + 1, n, own, factor => if h : n < data.size then
        let byte := data[n].toNat
        let own := own + byte % 128 * factor
        if byte < 128 then some (own, n + 1) else go count (n + 1) own (factor * 128)
      else none

/-- What stands one after the other between two bytes, each with its length before it: where each begins, and behind its end. None when a length goes beyond the end. -/
def parts (data : ByteArray) (stop : Nat) : (count : Nat) → (start : Nat) → Option (List (Nat × Nat))
  | 0, _ => some []
  | count + 1, start => if start ≥ stop then some [] else do
    let (length, first) ← lengthAt data start
    if first + length > stop then none
    return (first, first + length) :: (← parts data stop count (first + length))

/-- The OBUs of a stream in temporal units and frame units with their lengths (Annex B), by the text's own functions for what is asked of these units. -/
def watchUnits (l : Linked) (data : ByteArray) (s : Notation.State) (w : Watch) : Notation.State × Watch := match parts data data.size data.size 0 with
  | none => (s, { w with report := { w.report with ended := .needsInput } })
  | some units => units.foldl (init := (s, w)) fun (s, w) (first, stop) => match parts data stop (stop - first) first with
    | none => (s, { w with report := { w.report with ended := .needsInput } })
    | some frames => (frames.zipIdx).foldl (init := (s, w)) fun (s, w) ((first, stop), n) => match parts data stop (stop - first) first with
      | none => (s, { w with report := { w.report with ended := .needsInput } })
      | some obus =>
        let set (x : String) (n : Nat) (s : Notation.State) := (l.set x (n : Nat) s).getD s
        let s := set "Frame_Units" (n + 1) (set "Unit_Frames" 0 (set "Unit_Obus" 0 s))
        let (s, w) := obus.foldl (init := (s, w)) fun (s, w) (first, stop) =>
          if s.signal != .on then (s, w) else watch l { s with position := 8 * first } w (stop - first)
        -- A frame is whole where its unit ends (§B.3).
        if s.signal = .on && l.number "SeenFrameHeader" s == some 1 then (s, { w with report := w.report.with "B.3/6" }) else (s, w)

/-- Decode one operating point of a stream, and say what it does not keep to. -/
def checkPoint (l : Linked) (data : ByteArray) (framing : Framing) (point : Nat) : Report :=
  let set (x : String) (n : Nat) (s : Notation.State) := (l.set x (n : Nat) s).getD s
  let s := set "Operating_Point" point { l.start with input := data }
  let (s, w) := match framing with
    | .plain => watchAll l data.size s {}
    | .delimited => watchUnits l data (set "Is_Delimited" 1 s) {}
  -- What is asked of a whole temporal unit is asked where the next one begins, and here.
  if s.signal != .on then w.report else (again l "temporal_delimiter_obu" [] s w.report 64).2

/-- Decode a stream and say what it does not keep to: each of its operating points has to (§7.5). The frames and the metadata are those of the first one. A decoder does not need this: it shows
what it can (`decode`). -/
def check (data : ByteArray) (framing : Framing := .plain) : Report := match checkedLinked with
  | .error why => { ended := .unsupported why }
  | .ok l =>
    let first := checkPoint l data framing 0
    (List.range (first.points - 1)).foldl (init := first) fun all n =>
      let own := checkPoint l data framing (n + 1)
      { own.problems.foldl Report.with all with ended := if all.ended == .done then own.ended else all.ended }

/-- What each operating point of a stream is for its level and for the model of a decoder. The times are those that the stream says; `clock` gives them where it says none. -/
def operatingPoints (data : ByteArray) (framing : Framing := .plain) (clock : Option Model.Parameters := none) : List Model.Stream := match checkedLinked with
  | .error _ => []
  | .ok l => Id.run do
    let reports := (List.range (checkPoint l data framing 0).points).map (checkPoint l data framing)
    -- The sequence header that the stream begins with.
    let mut s := { l.start with input := data }
    for _ in [0:data.size] do
      if s.signal != .on || l.number "obu_type" s == some 1 || s.position / 8 ≥ data.size then break
      -- The lengths of units stand before the first OBU, and one of its own before each other.
      let lengths := if framing = .plain then 0 else if s.position = 0 then 3 else 1
      let (left, first) := (List.range lengths).foldl (init := (data.size - s.position / 8, s.position / 8)) fun (left, at_) _ => (lengthAt data at_).getD (left, at_)
      s := l.call "open_bitstream_unit" [left] { s with position := 8 * first }
    let number (x : String) : Nat := ((l.number x s).getD 0).toNat
    let has (x : String) : Bool := l.number x s == some 1
    let at_ (x : String) (i : Nat) : Nat := ((l.array x s).number i).toNat
    let scalability := (reports.flatMap (·.metadata)).findSome? fun one => match one.own with
      | .scalability mode own => some (mode, own)
      | _ => none
    let sizes : List (Nat × Nat) := match scalability with
      | some (_, some own) => own.sizes.getD []
      | _ => []
    return (reports.take (number "operating_points_cnt_minus_1" + 1)).zipIdx.map fun (r, op) =>
      let frames := r.frames
      let isScheduled := has "decoder_model_info_present_flag" && at_ "decoder_model_present_for_this_op" op == 1
      let parameters : Model.Parameters := if !has "timing_info_present_flag" then clock.getD { timeScale := 0, unitsInDisplayTick := 0 } else {
        timeScale := number "time_scale", unitsInDisplayTick := number "num_units_in_display_tick", unitsInDecodingTick := number "num_units_in_decoding_tick"
        isEqual := has "equal_picture_interval", ticksPerPicture := number "num_ticks_per_picture_minus_1" + 1
        decoderDelay := if isScheduled then at_ "decoder_buffer_delay" op else 70000
        encoderDelay := if isScheduled then at_ "encoder_buffer_delay" op else 20000
        isLowDelay := isScheduled && at_ "low_delay_mode_flag" op == 1, isScheduled
        displayDelay := if at_ "initial_display_delay_present_for_this_op" op == 1 then some (at_ "initial_display_delay_minus_1" op + 1) else none
        removalBits := number "buffer_removal_time_length_minus_1" + 1, presentationBits := number "frame_presentation_time_length_minus_1" + 1 }
      let groups := frames.map fun f : Seen => {
        bits := f.bits, frame := f.frame
        header := ("spatial_layer_dimensions_present_flag", if sizes.isEmpty then 0 else 1) :: f.header
        removal := (f.removal[op]?).join, presentation := f.presentation
        isAccess := f.point == some .shownKey || f.point == some .delayed, isShownPoint := f.point == some .shownKey || f.point == some .recovery : Model.Group }
      let stream (units : List Levels.Unit) : Model.Stream :=
        let level := at_ "seq_level_idx" op
        { own := { level, tier := at_ "seq_tier" op, profile := number "seq_profile", isStill := has "still_picture", scalability, units }, parameters, groups }
      -- When the first frame of a unit is decoded, by the schedule. Without one it is taken to be decoded as it is shown.
      let removals := ((frames.filter (!·.frame.isShownAgain)).map (·.unit)).zip (Model.removalTimes (stream []))
      -- When the first one of its frames that are shown is shown.
      let times := ((frames.filter fun f => f.frame.isShown || f.frame.isShownAgain).map (·.unit)).zip (if parameters.isEqual then [] else Model.shownTimes (stream []))
      let tick := Model.displayTick parameters
      let units := (List.range ((frames.getLast?.map (·.unit)).getD 0 + 1)).map fun n =>
        let own := frames.filter (·.unit == n)
        -- One picture after the other when all are shown for the same time.
        let shown : Option Rat := if parameters.timeScale = 0 then none else if parameters.isEqual then some (n * parameters.ticksPerPicture * tick)
          else (times.lookup n).join
        { frames := own.map (·.frame), decodeTime := (removals.lookup n).or shown, displayTime := shown : Levels.Unit }
      stream (units.filter (!·.frames.isEmpty))

end Codecs.Av1
