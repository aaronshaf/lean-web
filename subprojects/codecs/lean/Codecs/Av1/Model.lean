import Codecs.Av1.Levels

/-!
# The model of a decoder

Whether a stream can be decoded in time by a decoder of its level (Annex E): its bits come into a buffer at the rate of the level, a frame takes them out of it, is decoded into one of
ten buffers for frames, and is shown at its time. The functions and the formulas are the text's own, run with exact fractions.
-/

namespace Codecs.Av1.Model

open Notation Notation.Real

/-- What a sequence header, or somebody else, says of the times (§6.4.3 to §6.4.5, §E.3). The defaults are those for a stream that does not give the times of each frame (§E.3.1). -/
structure Parameters where
  /-- Ticks of a clock with `timeScale` of them in a second: how many are from one picture to the next at least, and how many a decoder counts in. -/
  timeScale : Nat
  unitsInDisplayTick : Nat
  unitsInDecodingTick : Nat := 0
  /-- Whether all pictures are shown for the same time, and for how many ticks. -/
  isEqual : Bool := false
  ticksPerPicture : Nat := 1
  /-- In 90000ths of a second. -/
  decoderDelay : Nat := 70000
  encoderDelay : Nat := 20000
  isLowDelay : Bool := false
  /-- Whether each frame says when it is taken out of the buffer: the decoding schedule mode of §E.3.2. Without that a frame is decoded as soon as it can be (§E.3.1). -/
  isScheduled : Bool := false
  /-- How many frames are decoded before the first one is shown. -/
  displayDelay : Option Nat := none
  /-- How many bits the times of a frame have. What it says is the remainder of a counter (§6.8.2, §6.8.24). -/
  removalBits : Nat := 32
  presentationBits : Nat := 32
deriving Repr, DecidableEq, Inhabited

/-- What a sequence header says of the times of one operating point beside that. It can say others each time (§7.5). -/
structure Delays where
  decoder : Nat
  encoder : Nat
  isLow : Bool
deriving Repr, DecidableEq, Inhabited

/-- How many frames are decoded before the first one is shown: ten when nobody says it (§6.4.1). -/
def delay (p : Parameters) : Nat := p.displayDelay.getD 10

/-- The same in resource availability mode, whose delays are those that §E.3.1 gives. -/
def Parameters.byResources (p : Parameters) : Parameters := { p with isScheduled := false, decoderDelay := 70000, encoderDelay := 20000, isLowDelay := false }

/-- Everything that belongs to one frame that is decoded, a decodable frame group, or a frame that is shown again (§E.2). -/
structure Group where
  /-- The number of its temporal unit. The shown frames of one unit are layers in space of one picture, for one instant (§2, §7.5); and with equal intervals each unit stands one interval behind the one before,
  also where the operating point has nothing of that one, for the interval is that without dropped frames (§6.4.3). -/
  unit : Nat
  /-- The bits of its OBUs, from behind the group before to the end of this one, and those from the beginning of its temporal unit on, which is where a stream is cut that begins with it. OBUs
  that the operating point does not have are none of it. -/
  bits : Nat
  unitBits : Nat := bits
  frame : Levels.Decoded
  /-- What its header says: the numbers of the model's functions. -/
  header : List (String × Rat)
  /-- The sizes of the layers in space, where the stream says them (§E.4.6). -/
  sizes : List (Nat × Nat) := []
  /-- What the sequence header before it says; without that it is what the parameters say. -/
  delays : Option Delays := none
  /-- Its time of removal and of presentation, in ticks, when it says so. -/
  removal : Option Nat := none
  presentation : Option Nat := none
  /-- Whether decoding can begin at it (§7.6.2): at a key frame in a unit with a sequence header, shown or not. Times of removal count from there (§E.4.4). -/
  isAccess : Bool := false
  /-- Whether times of presentation count from it (§E.4.7): from such a frame that is shown, or from the showing of one that was not. -/
  isShownPoint : Bool := false
deriving Inhabited

/-- Sequences with one header, for one operating point. The parameters are those that it says first. -/
structure Stream where
  /-- The number of the operating point. -/
  point : Nat := 0
  own : Levels.Stream
  parameters : Parameters
  groups : List Group
deriving Inhabited

/-- The frames that are decoded, and those that are shown, a frame that is shown again among them. -/
def Stream.decoded (s : Stream) : List Group := s.groups.filter (!·.frame.isShownAgain)
def Stream.shown (s : Stream) : List Group := s.groups.filter fun g => g.frame.isShown || g.frame.isShownAgain

/-- Whether a group may come after its time: only where a schedule says when it is due. -/
def Stream.isLow (s : Stream) (g : Group) : Bool := s.parameters.isScheduled && (g.delays.elim s.parameters.isLowDelay (·.isLow))

/-- The mode in which a stream is asked: by its schedule when each frame that is decoded says its time, but for the first, which has the delay of the decoder; and by the resources of a decoder otherwise
(§E.3.2, §E.6.1). -/
def Stream.inItsMode (s : Stream) : Stream :=
  if s.parameters.isScheduled && (s.decoded.drop 1).all (·.removal.isSome) then s else { s with parameters := s.parameters.byResources }

/-- Whether the stream, or somebody else, says enough to be asked: a clock, and when each frame is shown, by one interval for all or by a time of its own (§E.3.1, §E.3.2). Without it nothing can be said
(§E.3.3). -/
def Stream.isEnough (s : Stream) : Bool :=
  let p := s.parameters
  p.timeScale > 0 && p.unitsInDisplayTick > 0 && (p.isEqual || (s.shown.drop 1).all (·.presentation.isSome)) && (!p.isScheduled || p.unitsInDecodingTick > 0)

/-- What the model says a stream does wrong while it is run (§E.5.2). -/
inductive Fault where
  /-- A buffer for a frame was free only when the frame should have been shown. -/
  | bufferLate
  /-- No buffer was free. -/
  | noBuffer
  /-- A frame is shown again that is not there. -/
  | nothingThere
  /-- A frame was decoded too late to be shown at its time. -/
  | shownLate
deriving Repr, DecidableEq, Inhabited

def Fault.of? (name : String) : Option Fault := match name with
  | "DECODE_BUFFER_AVAILABLE_LATE" => some .bufferLate
  | "DECODE_FRAME_BUF_UNAVAILABLE" => some .noBuffer
  | "DECODE_EXISTING_FRAME_BUF_EMPTY" => some .nothingThere
  | "DISPLAY_FRAME_LATE" => some .shownLate
  | _ => none

/-- The state of the model: ten buffers for frames with who still needs each, the eight references, and the times of all groups, by the names of the text (§E.2). -/
abbrev Buffers := Store

/-- The constants of the text that the model's functions have. The first two names stand in no table: one is a slip for the other name of an intra frame, and the array of references
is written in capitals (docs/spec-issues/av1-slips.md). -/
def constants : List (String × Rat) := [("INTRA_ONLY", 2), ("KEY_FRAME", 0), ("BUFFER_POOL_MAX_SIZE", 10)]

/-- A formula of the text by its place, with these numbers in the places of its variables. What it gives, or stores last. -/
def formula (unit : String) (s : Store) : Option Store := do
  match (Real.Program.does { constants, functions := [] } (← formulas.lookup unit) s) with
  | .ok (.given (some value), s) => some (s.set "given" [] value)
  | .ok (_, s) => some s
  | .error _ => none

/-- The time between two pictures at least, and the time that a decoder counts in, in seconds. -/
def displayTick (p : Parameters) : Rat := (do (← formula "6.4.3/steps-1" (Store.put {} [("num_units_in_display_tick", p.unitsInDisplayTick), ("time_scale", p.timeScale)])).get? "DispCT").getD 0
def decodeTick (p : Parameters) : Rat := (do (← formula "6.4.4/steps-1" (Store.put {} [("num_units_in_decoding_tick", p.unitsInDecodingTick), ("time_scale", p.timeScale)])).get? "DecCT").getD 0

/-- When group `i` is to be taken out of the buffer by the schedule: `point` is the last one before it at which decoding can begin (§E.4.4). The first group stands at the delay of
the decoder. -/
def removalTiming (i point : Nat) (ticks : Nat) (s : Store) : Option Store :=
  let s := (s.set "i" [] i).set "PrevRap" [] point |>.set "buffer_removal_time" [i] ticks
  -- The place says both: what the first one is, and what each other one is by it.
  match formulas.lookup "E.4.4/steps-1" with
  | some [first, other] => match Real.Program.does { constants, functions := [] } [if i = 0 then first else other] s with
    | .ok (_, s) => some s
    | .error _ => none
  | _ => none

/-- When it is taken out: at that time, or, where the stream allows it to be late, as soon as all of it is there, at the next tick (§E.4.4). -/
def removal (i : Nat) (isLowDelay : Bool) (s : Store) : Option Store := do
  let timing ← s.get? "ScheduledRemovalTiming" [i]
  let arrived ← s.get? "LastBitArrival" [i]
  formula (if !isLowDelay then "E.4.4/steps-2" else if timing < arrived then "E.4.4/steps-3" else "E.4.4/steps-4") (s.set "i" [] i)

/-- When the first bit of group `i` comes: behind the group before it, and not earlier than it is needed (§E.4.1). Time begins with the first bit of the first group (§E.2). -/
def firstArrival (i : Nat) (s : Store) : Option Store := do
  let s ← formula "E.4.1/steps-2" (s.set "i" [] i)
  if i = 0 then return s.set "FirstBitArrival" [0] 0 else formula "E.4.1/steps-1" s

/-- When its last bit comes (§E.4.2). -/
def lastArrival (i : Nat) (s : Store) : Option Store := formula "E.4.2/steps-1" (s.set "i" [] i)

/-- When a shown frame is shown: `j` counts the shown ones, and `point` is the last one before it from which times count (§E.4.7): a key frame at which decoding can begin, or the showing of a delayed one.
A frame between a delayed one and its showing so counts from the point before both. -/
def presentationTime (p : Parameters) (j point ticks : Nat) (s : Store) : Option Store :=
  let s := (s.set "j" [] j).set "PrevPresent" [] point |>.set "frame_presentation_time" [j] ticks |>.set "num_ticks_per_picture_minus_1" [] ((p.ticksPerPicture : Rat) - 1)
  match formulas.lookup (if p.isEqual then "E.4.7/steps-3" else "E.4.7/steps-2") with
  | some [first, other] => match Real.Program.does { constants, functions := [] } [if j = 0 then first else other] s with
    | .ok (_, s) => some s
    | .error _ => none
  | _ => none

/-- The numbers of a frame's header, and the sizes of the layers, in the places where the functions look for them. -/
def Group.head (g : Group) (all : Store) : Store :=
  let sized := g.sizes.zipIdx.foldl (init := all) fun s ((width, height), i) => (s.set "spatial_layer_max_width" [i] width).set "spatial_layer_max_height" [i] height
  g.header.foldl (init := sized) fun s (name, value) => s.set name [] value

/-- The model's program: the text's functions. A header is read by what stands in the store for it: `Header i` are its numbers. -/
def program (groups : List Group) : Real.Program where
  constants
  functions := modelFunctions
  others f _ := match f with
    | "read_frame_header" => some do
      let s ← get
      let at_ := (s.get? "next header").getD 0
      -- What the frame before this one has put in the places of references (§7.20).
      if let some before := if at_ = 0 then none else groups[at_.num.toNat - 1]? then
        let number (x : String) : Nat := ((before.header.lookup x).getD 0).num.toNat
        modify fun s => (List.range 8).foldl (init := s) fun s (i : Nat) => if number "refresh_frame_flags" >>> i % 2 = 1 then s.set "RefFrameType" [i] (number "frame_type") else s
      match groups[at_.num.toNat]? with
      | none => return 0
      | some own =>
        modify fun s => own.head (s.set "next header" [] (at_ + 1))
        return 1
    | _ => none

/-- How long the decoder of this level takes for a frame, in seconds (§E.4.6). -/
def decodeTime (s : Store) : Option Rat := match (program []).run "time_to_decode_frame" s with
  | .ok (value, _) => some value
  | .error _ => none

/-- When the next buffer for a frame is free, for group `i` (§E.4.5). -/
def nextFree (i : Nat) (time : Rat) (s : Store) : Option (Rat × Store) := ((program []).run "time_next_buffer_is_free" s [(i : Rat), time]).toOption

/-- What the model found: its faults, and the times of all groups and of all shown frames. -/
structure Result where
  faults : List Fault
  store : Store
  /-- Whether it is known when frames are shown. -/
  hasTimes : Bool
  /-- Whether it came to its end. Where a frame or a buffer is not there nothing goes on. -/
  isWhole : Bool
deriving Inhabited

/-- The state before anything has come: the numbers of the level and of the sequence. -/
def beginning (s : Stream) (own : Levels.Limits) (rate : Nat) : Store := Store.put {} [
  ("BitRate", rate), ("BufferSize", rate), ("MaxDecodeRate", own.decodeRate), ("DispCT", displayTick s.parameters), ("DecCT", decodeTick s.parameters),
  ("decoder_buffer_delay", s.parameters.decoderDelay), ("encoder_buffer_delay", s.parameters.encoderDelay),
  ("UsingResourceAvailabilityMode", if s.parameters.isScheduled then 0 else 1), ("operatingPoint", 0),
  ("MaxNumFrameHeadersPerSec", own.headerRate), ("MaxNumFrameHeadersSec", own.headerRate), ("MaxTotalDecodedSampleRate", own.decodeRate),
  ("MaxTotalDisplaySampleRate", own.displayRate)] |>.set "initial_display_delay_minus_1" [0] ((delay s.parameters : Rat) - 1)

/-- The value of a counter of which only the lowest bits are given, and which does not go back: the least one that is not below the one before (§6.8.2, §6.8.24). -/
def counted (bits last rest : Nat) : Nat := let turn := 2 ^ bits; rest + (last + turn - 1 - rest) / turn * turn

/-- When each frame is to be taken out by the schedule, and from which one its time counts (§E.4.4): from the last one at which decoding can begin, and for such a frame from the one before it. -/
def timings (s : Stream) (start : Store) : Option Store := do
  let mut all := start
  let mut point := 0
  let mut last := 0
  for (g, i) in s.decoded.zipIdx do
    last := counted s.parameters.removalBits last (← if i = 0 then some 0 else g.removal)
    all ← removalTiming i point last all
    if g.isAccess then
      point := i
      last := 0
  return all

/-- The same times alone, in seconds; none without a schedule. -/
def removalTimes (s : Stream) : List Rat := if !s.inItsMode.parameters.isScheduled || s.parameters.timeScale = 0 then [] else
  match timings s (Store.put {} [("DecCT", decodeTick s.parameters), ("decoder_buffer_delay", s.parameters.decoderDelay)]) with
  | some all => (List.range s.decoded.length).filterMap fun (i : Nat) => all.get? "ScheduledRemovalTiming" [i]
  | none => []

/-- The times of all groups by the schedule, before a frame is decoded: they do not depend on that (§E.4.1 to §E.4.4). The delays are those of the sequence header before each. -/
def scheduled (s : Stream) (start : Store) : Option Store := do
  let mut all ← timings s start
  for (g, i) in s.decoded.zipIdx do
    let delays := g.delays.getD ⟨s.parameters.decoderDelay, s.parameters.encoderDelay, s.parameters.isLowDelay⟩
    all := all.put [("decoder_buffer_delay", delays.decoder), ("encoder_buffer_delay", delays.encoder)]
    all ← formula "E.4.3/steps-1" ((all.set "i" [] i).set "CodedBits" [i] g.bits)
    all ← firstArrival i all
    all ← lastArrival i all
    all ← removal i (s.isLow g) all
  return all.put [("decoder_buffer_delay", s.parameters.decoderDelay), ("encoder_buffer_delay", s.parameters.encoderDelay)]

/-- When each shown frame is shown, once it is known when the first one is (§E.4.7). With equal intervals the time goes on by one for each unit. -/
def presented (s : Stream) (all : Store) : Option Store := do
  let mut all := all
  let mut point := 0
  let mut last := 0
  let mut unit := (s.shown.head?.map (·.unit)).getD 0
  for (g, j) in s.shown.zipIdx do
    last := counted s.parameters.presentationBits last (← if j = 0 || s.parameters.isEqual then some 0 else g.presentation)
    all ← presentationTime { s.parameters with ticksPerPicture := s.parameters.ticksPerPicture * (g.unit - unit) } j point last all
    unit := g.unit
    if g.isShownPoint then
      point := j
      last := 0
  return all

/-- How long after the first shown frame each one is shown, in seconds; none when the stream does not say it. -/
def shownTimes (s : Stream) : List (Option Rat) := match presented s (Store.put {} [("DispCT", displayTick s.parameters), ("InitialPresentationDelay", 0)]) with
  | some all => (List.range s.shown.length).map fun (j : Nat) => all.get? "PresentationTime" [j]
  | none => s.shown.map fun _ => none

/-- When the first frame is shown. The model's program says it when as many frames are in the pool as have to be (§E.5.2). But before that only the eight references hold frames there, so for more it never does,
and ten is what holds where a stream says nothing. Then it is the end of the decoding of the last one of so many frames (§E.4.7). For a stream with fewer frames nobody says it. -/
def initialDelay (s : Stream) (first : Store) : Option Rat := match first.get? "InitialPresentationDelay" with
  | some value => if value ≠ 0 then some value else byFormula
  | none => byFormula
where
  byFormula : Option Rat := do
    let last := delay s.parameters - 1
    let time ← decodeTime ((← s.decoded[last]?).head first)
    (← formula "E.4.7/steps-1" ((first.set "TimeToDecode" [last] time).set "initial_display_delay_minus_1" [] last)).get? "InitialPresentationDelay"

/-- Run the model (§E.5.2): first to know when the first frame is shown, for which so many have to be decoded, and then with the times of all frames. -/
def run (s : Stream) (own : Levels.Limits) (rate : Nat) : Option Result := do
  let start := beginning s own rate
  let start ← if s.parameters.isScheduled then scheduled s start else some start
  let model := program s.groups
  -- A time that no frame reaches, as long as nobody knows the first one.
  let far := (List.range (s.groups.length + 1)).foldl (init := start) fun all (j : Nat) => all.set "PresentationTime" [j] (2 ^ 64 : Nat)
  let go (s : Store) : Option (Store × Bool) := match model.reached "decode_process" (s.put [("next header", 0)]) with
    | (s, none) => some (s, true)
    | (s, some _) => if s.said.isEmpty then none else some (s, false)
  let (first, _) ← go far
  let known := (initialDelay s first).bind fun delay => presented s (start.set "InitialPresentationDelay" [] delay)
  let (last, isWhole) ← go (known.getD far)
  let faults := last.said.reverse.filterMap Fault.of?
  if !isWhole then return { faults, store := last, hasTimes := false, isWhole }
  -- What the resources gave is the schedule of the other mode (§E.4.3), and the bits come by it.
  let last ← if s.parameters.isScheduled then some last else s.decoded.zipIdx.foldlM (init := last) fun all (g, i) => do
    let all ← formula "E.4.3/steps-2" ((all.set "i" [] i).set "CodedBits" [i] g.bits)
    let all ← firstArrival i all
    lastArrival i all
  return { faults, store := last, hasTimes := known.isSome, isWhole }

/-- The most bits that are in the buffer at once: those that have come when a group is taken out, less those of the groups before it (§E.6.3). -/
def fullness (count : Nat) (s : Store) : Rat := (List.range count).foldl (init := (0 : Rat)) fun most (i : Nat) =>
  let time := (s.get? "Removal" [i]).getD 0
  let sum := (List.range count).foldl (init := (0 : Rat)) fun sum (k : Nat) =>
    let bits := (s.get? "CodedBits" [k]).getD 0
    let first := (s.get? "FirstBitArrival" [k]).getD 0
    let last := (s.get? "LastBitArrival" [k]).getD 0
    let come := if time ≤ first then 0 else if time ≥ last then bits else (time - first) * ((s.get? "BitRate").getD 0)
    if k < i then sum else sum + come
  max most sum

/-- A picture that is output, and when. -/
structure Picture where
  group : Group
  time : Rat
  /-- Whether decoding can begin at it, or at something between the picture before and it: a random access point is a key frame that is shown, or one that is shown later, and not the frame that shows it (§7.6.2). -/
  isBehindAccess : Bool
deriving Inhabited

/-- The pictures that are output, one of each temporal unit: that of its highest layer in space, whose shown frame stands last (§7.5, §7.18.1). `all` has the times of all shown frames. -/
def pictures (s : Stream) (all : Store) : List Picture := go s.groups 0 false
where
  go : List Group → (j : Nat) → (isBehindAccess : Bool) → List Picture
    | [], _, _ => []
    | g :: rest, j, isBehindAccess =>
      let isBehindAccess := isBehindAccess || g.isAccess
      let isShown (g : Group) : Bool := g.frame.isShown || g.frame.isShownAgain
      if !isShown g then go rest j isBehindAccess
      else if (rest.find? isShown).any (·.unit == g.unit) then go rest (j + 1) isBehindAccess
      else { group := g, time := (all.get? "PresentationTime" [j]).getD 0, isBehindAccess } :: go rest (j + 1) false

/-- Whether a formula that compares holds. One that asks for something that is not there does not. -/
def holds (unit : String) (s : Store) : Bool := ((formula unit s).bind (·.get? "given")).any (· != 0)

/-- Everything in which a stream, decoded from its first frame on, goes beyond what a decoder of its level can do in time, by the places in §E.6; none when nobody says its times. -/
def problemsOf (s : Stream) : Option (List String) := do
  let s := s.inItsMode
  let own ← Levels.limits s.own.level
  let rate ← Levels.bitRate own s.own.tier s.own.profile
  if !s.isEnough then none
  let result ← run s own rate
  if !result.isWhole then return ["E.6.9/1"]
  let all := result.store
  let at_ (s : Store) (name : String) (i : Nat) : Rat := (s.get? name [i]).getD 0
  let ask (isRight : Bool) (place : String) (found : List String) : List String := if isRight || found.contains place then found else found ++ [place]
  let mut found : List String := []
  found := ask result.faults.isEmpty "E.6.9/1" found
  found := ask (fullness s.decoded.length all ≤ rate) "E.6.3/1" found
  if s.parameters.isScheduled then
    -- A second of bits is what the buffer holds (§A.3), so the bound is 90000.
    for delay in s.parameters.decoderDelay :: s.decoded.filterMap fun g => g.delays.map (·.decoder) do found := ask (delay != 0 && delay ≤ 90000) "E.6.8/1" found
  -- What the times of removal would be without a schedule (§E.6.1).
  let resources := if s.parameters.isScheduled then ((run { s with parameters := s.parameters.byResources } own rate).filter (·.isWhole)).map (·.store) else none
  let mut point := 0
  for (g, i) in s.decoded.zipIdx do
    let here := all.set "i" [] i
    if !s.isLow g then found := ask (!holds "E.6.4/steps-1" here) "E.6.4/1" found
    if s.parameters.isScheduled then
      -- The next one may not be due before this one is decoded, nor before a decoder reads the next header (§E.6.5).
      if i + 1 < s.decoded.length then
        found := ask (holds "E.6.5/steps-1" (here.set "TimeToDecode" [i] ((decodeTime (g.head all)).getD 0))) "E.6.5/1" found
      -- The delay of the decoder, which each header can say anew, is not above the time that is left where decoding can begin again (§E.6.2).
      if g.isAccess && i > 0 then
        let here := here.set "decoder_buffer_delay" [] ((g.delays.map (·.decoder)).getD s.parameters.decoderDelay)
        let here := (formula "E.6.2/steps-1" here).getD here
        found := ask (holds "E.6.2/steps-2" here) "E.6.2/2" found
      -- Its time, from the point from which it counts, is no earlier than that of a decoder that goes as fast as it can.
      if let some other := resources then
        let since (s : Store) (name : String) : Rat := at_ s name i - at_ s name point
        found := ask (since all "ScheduledRemovalTiming" ≥ since other "ScheduledRemovalResource") "E.6.1/5" found
      if g.isAccess then point := i
  if result.hasTimes then
    let mut i : Nat := 0
    let mut j : Nat := 0
    for g in s.groups do
      if g.frame.isShown || g.frame.isShownAgain then
        -- It is decoded before it is shown (§E.6.7).
        if !g.frame.isShownAgain then
          let here := ((all.set "i" [] i).set "TimeToDecode" [i] ((decodeTime (g.head all)).getD 0)).set "PresentationTime" [i] (at_ all "PresentationTime" j)
          found := ask (holds "E.6.7/steps-1" here) "E.6.7/1" found
        j := j + 1
      if !g.frame.isShownAgain then i := i + 1
    -- From one picture to the next.
    let pictures := pictures s all
    let times := pictures.zipIdx.foldl (init := all) fun all (one, n) => all.set "PresentationTime" [n] one.time
    for ((one, next), n) in (pictures.zip (pictures.drop 1)).zipIdx do
      -- Times grow until the next point at which decoding can begin (§E.6.1).
      if !next.isBehindAccess then found := ask (next.time > one.time) "E.6.1/3" found
      let here := (formula "E.4.7/steps-4" (times.set "j" [] n)).getD times
      let here := here.set "LumaPels" [] (one.group.frame.width * one.group.frame.height : Nat)
      found := ask (holds "E.6.6/steps-1" here) "E.6.6/1" found
  return found

/-- The stream from a point on at which decoding can begin (§E.6.1): at a key frame that is shown, or at one that is shown later, as if it were shown itself and without what is between the two. Then it has all references, as
its showing gives them to it (§7.21), and the times of the frames behind count from it as they do from its showing. The delays are those of its own header. None where it is never shown. -/
def Stream.from (s : Stream) (at_ : Nat) : Option Stream := match s.groups.drop at_ with
  | [] => none
  | first :: rest =>
    let s := match first.delays with
      | some own => { s with parameters := { s.parameters with decoderDelay := own.decoder, encoderDelay := own.encoder, isLowDelay := own.isLow } }
      | none => s
    let first := { first with bits := min first.bits first.unitBits }
    if first.frame.isShown then some { s with groups := first :: rest }
    else match rest.dropWhile (!·.isShownPoint) with
      | shows :: rest =>
        if !shows.frame.isShownAgain then none else
          let first := { first with
            unit := shows.unit, frame := { first.frame with isShown := true }, isShownPoint := true
            header := ("show_frame", 1) :: ("refresh_frame_flags", 255) :: first.header.filter fun (name, _) => name != "show_frame" && name != "refresh_frame_flags" }
          some { s with groups := first :: rest }
      | [] => none

/-- Everything in which a stream goes beyond what a decoder of its level can do in time, from its beginning and from each other point at which decoding can begin (§E.6.1); none when it does not say its times
(§E.3.3), and nothing for level 31. -/
def problems (s : Stream) : Option (List String) := do
  if s.own.level = 31 then return []
  let mut found ← problemsOf s
  for (g, i) in s.groups.zipIdx do
    if g.isAccess && i > 0 then
      for one in ((s.from i).bind problemsOf).getD [] do
        if !found.contains one then found := found ++ [one]
  return found

end Codecs.Av1.Model
