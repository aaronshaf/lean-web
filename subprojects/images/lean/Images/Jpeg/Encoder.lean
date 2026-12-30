import Images.Jpeg.Decoder

/-!
# What the control procedures of an encoder do (T.81, annexes B, E, F, G, H and J)

`Images.Gen.Jpeg.EncoderControl` has the charts that control an encoder, and this file what their boxes say in words. An encoder is asked by a `Plan` which process, tables and scans it takes.
-/

namespace Images.Jpeg.Encoder

open Images.Gen.Jpeg Raster

@[inline] def encoding (change : Encoding → Encoding) : M Unit := modify fun m => { m with e := change m.e }

@[inline] def yes (b : Bool) : M Int := pure (if b then 1 else 0)

/-! ## Markers and segments (§B.1.1) -/

def appendBytes (bytes : ByteArray) : M Unit := modify fun m => { m with data := m.data ++ bytes }

/-- A marker: X'FF' with its second byte. -/
def appendMarker (marker : Marker) : M Unit := appendBytes ⟨#[0xFF, marker.byte]⟩

/-- A segment: a marker, the length with itself, and the parameters (§B.1.1.4). -/
def appendSegment (marker : Marker) (bytes : ByteArray) : M Unit := do
  appendMarker marker
  appendBytes (bigEndianBytes 2 (bytes.size + 2))
  appendBytes bytes

def Append_SOI : M Unit := appendMarker .soi
def Append_EOI : M Unit := appendMarker .eoi

/-- Restart markers count from 0 to 7 again and again (§B.2.1). -/
def Append_RST (m : Int) : M Unit := appendMarker (.rst m.toNat)

/-! ## Tables (§B.2.4) -/

/-- The tables that the scans need stand in front of the frame, or of the first one in the hierarchical mode, and so do the segments that whoever encodes gives (§B.2.4). `Append tables/miscellaneous` in front
of a scan has nothing more. -/
def Append_tables : M Unit := do
  let e := (← get).e
  if (← get).data.size ≠ 2 && e.pass ≠ 0 then return
  for (marker, bytes) in e.segments do appendSegment marker bytes
  encoding fun e => { e with segments := #[] }

/-- What a plan has, in front of its frame header: each table is installed for the encoder too. -/
def appendTablesOf (plan : Plan) : M Unit := do
  if !plan.quantization.isEmpty then appendSegment .dqt (QuantizationTables.layout.write ⟨plan.quantization⟩)
  if !plan.huffman.isEmpty then appendSegment .dht (HuffmanTables.layout.write ⟨plan.huffman⟩)
  if !plan.conditionings.isEmpty then appendSegment .dac (Conditionings.layout.write ⟨plan.conditionings⟩)
  -- Restart intervals of a frame before this one end here (§B.2.4.4).
  if (← get).d.Ri ≠ plan.Ri then appendSegment .dri (RestartInterval.layout.write ⟨plan.Ri⟩)
  Decoder.installQuantization ⟨plan.quantization⟩
  Decoder.installHuffman ⟨plan.huffman⟩
  Decoder.installConditionings ⟨plan.conditionings⟩
  Decoder.decoding fun d => { d with Ri := plan.Ri }

/-! ## What a frame codes (§A.2.4, §A.3, §A.4) -/

/-- The marker of a frame with a coding. -/
def markerOf (c : Coding) : Marker := match c.process, c.isDifferential, c.isArithmetic with
  | .baseline, _, _ => .sof0
  | .sequential, false, false => .sof1
  | .progressive, false, false => .sof2
  | .lossless, false, false => .sof3
  | .sequential, true, false => .sof5
  | .progressive, true, false => .sof6
  | .lossless, true, false => .sof7
  | .sequential, false, true => .sof9
  | .progressive, false, true => .sof10
  | .lossless, false, true => .sof11
  | .sequential, true, true => .sof13
  | .progressive, true, true => .sof14
  | .lossless, true, true => .sof15

/-- The quantized coefficients of a component in the order of the zig-zag sequence, block after block (§F.1.1.2 to §F.1.1.5). Behind the last column and the last line the samples go on as they are there
(§A.2.4). Differences are not shifted (§J.1.3.1). -/
def coefficientsOf (f : Frame) (c : Component) (plane : Plane) : Array Int :=
  let steps : Array Nat := (c.table.map (·.Q)).getD (.replicate 64 1)
  let blocks : Array (Array Int) := .ofFn fun b : Fin (c.across * c.down) =>
    let s : Array Int := .ofFn fun i : Fin 64 =>
      let sample := plane.nearest (b.val % c.across * 8 + i.val % 8) (b.val / c.across * 8 + i.val / 8)
      if f.coding.isDifferential then sample else shiftDown f.header.P sample
    let S := fdct s
    .ofFn fun k : Fin 64 => quantize (2 * digits) (S.getD (placeOf k.val) 0) (steps.getD k.val 1)
  blocks.flatten

/-- The samples of a component of a lossless frame, or its differences, over `2^Pt` (§A.4). -/
def samplesOf (c : Component) (Pt : Nat) (plane : Plane) : Array Int := .ofFn fun i : Fin (c.across * c.down) => divided Pt (plane.nearest (i.val % c.across) (i.val / c.across))

/-- The tables of the plan, the frame header (§B.2.2), and what the frame codes. A frame whose number of lines comes later says 0 (§B.2.5). -/
def Append_frame_header : M Unit := do
  let e := (← get).e
  let plan := e.plan
  appendTablesOf plan
  let header : FrameHeader := { P := plan.P, Y := if plan.linesLater then 0 else e.Y, X := e.X, components := plan.components }
  appendSegment (markerOf plan.coding) (FrameHeader.layout.write header)
  let m ← get
  let frame := Decoder.withRoom { coding := plan.coding, header, lines := e.Y } e.Y
  -- A lossless frame has the point transform of the scan of each component, by which a decoder multiplies again.
  let Pt (i : Nat) := ((plan.passes.find? fun pass => pass.members.any (·.1 = i)).map (·.Al)).getD 0
  let frame := { frame with components := frame.components.mapIdx fun i c =>
    { c with table := m.d.installed.quantization.getD c.header.Tq none, known := if plan.coding.process = .lossless then c.known.setIfInBounds 0 (some (Pt i)) else c.known } }
  let values := frame.components.mapIdx fun i c =>
    let plane := e.source.getD i default
    if plan.coding.process = .lossless then samplesOf c (Pt i) plane else coefficientsOf frame c plane
  modify fun m => { m with values, d := { m.d with frame := some frame }, e := { m.e with pass := 0 } }

/-! ## A scan (§B.2.3) -/

/-- The scan header, and the order of its units. -/
def Append_scan_header : M Unit := do
  let m ← get
  let some pass := m.e.plan.passes[m.e.pass]? | nowhere
  let some frame := m.d.frame | nowhere
  let members := pass.members.map (·.1)
  let components := pass.members.map fun (i, Td, Ta) => { Cs := (frame.headers.getD i default).C, Td, Ta : ScanComponent }
  let header : ScanHeader := { components, Ss := pass.Ss, Se := pass.Se, Ah := pass.Ah, Al := pass.Al }
  appendSegment .sos (ScanHeader.layout.write header)
  let order := frame.orderOf members frame.lines
  let places := allPlaces frame.coding.process
  modify fun m => { m with
    r := { m.r with Nb := order.size, Index := .replicate places none, MPS := .replicate places none, Qe := .replicate places none }
    differences := if frame.coding.process = .lossless && frame.coding.isArithmetic then Decoder.zeros frame else #[]
    d := { m.d with scan := { header, members, order } } }

/-- `Reset_encoder`: as a decoder does (§E.1.4, §F.1.1.5.1, §G.1.2.2, §G.1.2.3, §H.1.1). -/
def Reset_encoder : M Unit := do
  let m ← get
  let size := m.d.scan.members.size
  modify fun m => { m with
    r := { m.r with EOBRUN := 0, BE := 0, BR := 0, BPST := m.data.size }
    buffered := #[], open_ := 0, openCount := 0
    d := { m.d with scan := { m.d.scan with first := m.d.scan.done, before := .replicate size 0, differences := .replicate size 0 } } }
  if (m.d.frame.map (·.coding.isArithmetic)).getD false then Initenc

/-- Is there another minimum coded unit in this restart interval, and another interval in the scan (§E.1.3, §E.1.4)? -/
def More_MCU : M Int := do
  Decoder.decoding fun d => { d with scan := { d.scan with done := d.scan.done + 1 } }
  let m ← get
  yes (m.d.scan.done < m.d.scan.order.count && !(m.d.Ri ≠ 0 && m.d.scan.done % m.d.Ri = 0))

def More_intervals : M Int := do let s := (← get).d.scan; yes (s.done < s.order.count)

/-- The DNL segment stands behind the first scan, and only there (§B.2.1, §B.2.5). -/
def First_scan : M Int := do yes ((← get).e.pass = 0)

def Append_DNL : M Unit := do
  let e := (← get).e
  if e.plan.linesLater then appendSegment .dnl (NumberOfLines.layout.write ⟨e.Y⟩)

def More_scans : M Int := do
  encoding fun e => { e with pass := e.pass + 1 }
  let e := (← get).e
  yes (e.pass < e.plan.passes.size)

/-! ## Units (annexes F, G and H) -/

/-- Take a table for the next codes that are written. -/
def useCodes (kind place : Nat) : M Unit := do
  let c ← codesAt kind place
  registers fun r => { r with EHUFCO := c.EHUFCO, EHUFSI := c.EHUFSI }

/-- The code of a difference's category, and the bits behind it: the lowest ones of the difference, or of one less when it is below 0 (§F.1.2.1.1). That is what the tables XHUFCO and XHUFSI have
(§F.1.2.1.3). None stand behind the category 16 (§H.1.2.2). -/
def appendDifference (place : Nat) (difference : Int) : M Unit := do
  useCodes 0 place
  let SSSS ← CSIZE difference
  Append (← look "EHUFCO" (·.EHUFCO) SSSS) (← look "EHUFSI" (·.EHUFSI) SSSS)
  if SSSS ≠ 16 then Append (if difference < 0 then difference - 1 else difference) SSSS

/-- A DC difference: `DIFF = ZZ(0) - PRED`, or the coefficient itself in a differential frame (§F.1.1.5.1, §J.1.3.1). -/
def dc (n : Now) (value : Int) : M Unit := do
  let difference := if n.frame.coding.isDifferential then value else value - n.scan.before.getD n.unit.component 0
  if n.frame.coding.isArithmetic then
    useContexts n.frame.coding.process 0 n.part.Td (dcModel (← conditionsAt n.part.Td) (n.scan.differences.getD n.unit.component 0))
    registers fun r => { r with DIFF := difference }
    Encode_DC_DIFF
  else appendDifference n.part.Td difference
  Sequential.remember n.unit.component value difference

/-- The place behind the last coefficient of a band that is not 0 (§F.1.4.2, §G.1.3.2). -/
def endOf (ZZ : Numbers) (Ss Se : Nat) : Nat := Progressive.endOf ZZ Ss Se

/-- The AC coefficients of a block of a sequential frame. -/
def ac (n : Now) (first last : Nat) : M Unit := do
  registers fun r => { r with Kmin := first, Ss := first, Se := last, EOB := endOf r.ZZ first last }
  if n.frame.coding.isArithmetic then
    useContexts n.frame.coding.process 1 n.part.Ta (acModel (← conditionsAt n.part.Ta).Kx)
    Arithmetic.Encode_AC_Coefficients
  else
    useCodes 1 n.part.Ta
    Huffman.Encode_AC_coefficients

/-- The decision or the bit with which the lowest bit of a coefficient is written (§G.1.2.1, §G.1.3.1). -/
def bit (n : Now) (value : Int) : M Unit := do
  if !n.frame.coding.isArithmetic then Append value 1
  else if value = 1 then Code_1 (← stays) else Code_0 (← stays)

/-- The last coefficient of a band whose magnitude is 1, or 0 (§G.1.2.3): beyond it no coefficient becomes one that is not 0. -/
def lastOne (ZZ : Numbers) (Ss Se : Nat) : Nat := Nat.fold (Se + 1 - Ss) (fun i _ last => if ((ZZ.getD (Ss + i) none).getD 0).natAbs = 1 then Ss + i else last) 0

/-- What a scan of a progressive frame has of a block (§G.1.1.2): its coefficients after the point transform, `ZZ'(K) = ZZ(K) / 2^Al`, a shift for the DC coefficient (§A.4). -/
def progressive (n : Now) : M Unit := do
  let h := n.scan.header
  let whole ← ask (·.ZZ)
  let band (Al : Nat) : Numbers := whole.mapIdx fun k value => value.map fun value => if k = 0 then shifted Al value else divided Al value
  if h.Ss = 0 then
    let value := ((band h.Al).getD 0 none).getD 0
    if h.Ah = 0 then dc n value else bit n (value % 2)
  else
    registers fun r => { r with ZZ := band h.Al, Kmin := h.Ss, Ss := h.Ss, Se := h.Se }
    if h.Ah = 0 then
      if n.frame.coding.isArithmetic then ac n h.Ss h.Se
      else
        useCodes 1 n.part.Ta
        Encode_AC_coefficients_SS
    else if n.frame.coding.isArithmetic then
      registers fun r => { r with EOB := endOf r.ZZ h.Ss h.Se, EOBx := endOf (band h.Ah) h.Ss h.Se }
      useContexts n.frame.coding.process 1 n.part.Ta refinedModel
      Arithmetic.Encode_AC_coefficients_SA
    else
      useCodes 1 n.part.Ta
      registers fun r => { r with EOB := lastOne r.ZZ h.Ss h.Se }
      Huffman.Encode_AC_coefficients_SA

/-- The difference of a sample to its prediction, modulo 2¹⁶ (§H.1.2.1). -/
def lossless (n : Now) (member : Nat) : M Unit := do
  let m ← get
  let all := m.values.getD member #[]
  let at_ (x y : Nat) : Int := all.getD (y * n.component.across + x) 0
  let h := n.scan.header
  let first := Lossless.firstLine n.scan n.unit.component
  let Px := Lossless.predicted n.frame.header.P h.Al h.Ss n.frame.coding.isDifferential at_ first n.unit.x n.unit.y
  let difference := signed (at_ n.unit.x n.unit.y - Px)
  if n.frame.coding.isArithmetic then
    let before (x y : Nat) : Int := (m.differences.getD member #[]).getD (y * n.component.across + x) 0
    let Da := if n.unit.x = 0 then 0 else before (n.unit.x - 1) n.unit.y
    let Db := if n.unit.y ≤ first then 0 else before n.unit.x (n.unit.y - 1)
    useContexts .lossless 0 n.part.Td (losslessModel (← conditionsAt n.part.Td) Da Db)
    registers fun r => { r with DIFF := difference }
    Encode_DC_DIFF
    modify fun m => { m with differences := m.differences.modify member (·.setIfInBounds n.index difference) }
  else appendDifference n.part.Td difference

/-- `Encode data unit` of figure E.5: the N-th of the minimum coded unit. -/
def Encode_data_unit : M Unit := do
  let n ← now (← ask (·.N))
  let member := n.scan.members.getD n.unit.component 0
  match n.frame.coding.process with
  | .lossless => lossless n member
  | process =>
    let m ← get
    registers fun r => { r with ZZ := numbersOf m member 64 n.index }
    if process = .progressive then progressive n
    else
      dc n (← look "ZZ" (·.ZZ) 0)
      ac n 1 63

/-- `Prepare_for_marker`: a run of blocks and the bits that wait are written, and the last byte is filled with ones, or the arithmetic coder is emptied (§E.1.4, §F.1.2.3, §G.1.2.2, §G.1.2.3). -/
def Prepare_for_marker : M Unit := do
  let some frame := (← get).d.frame | nowhere
  if frame.coding.isArithmetic then
    Flush
    -- What the pointer has left behind is no part of the segment.
    modify fun m => { m with data := m.data.extract 0 (max m.r.BPST (m.r.BP + 1)).toNat }
  else
    if frame.coding.process = .progressive && 0 < (← get).d.scan.header.Ss then
      Encode_EOBRUN
      Append_BE_bits
    let count := (← get).openCount
    if count ≠ 0 then Append 0xFF (8 - count)

/-! ## The hierarchical mode (§J.1) -/

/-- A smaller picture: samples with the weights 1, 2, 1, whose middle one is the one that stays, and with the last column or line twice where their number is odd (§K.5). -/
def narrower (p : Plane) : Plane := .of (overUp p.width 2) p.height fun x y =>
  (p.nearest (2 * x - 1) y + 2 * p.nearest (2 * x) y + p.nearest (2 * x + 1) y + (if x = 0 then p.nearest 0 y - p.nearest (2 * x - 1) y else 0)) / 4

def lower (p : Plane) : Plane := .of p.width (overUp p.height 2) fun x y =>
  (p.nearest x (2 * y - 1) + 2 * p.nearest x (2 * y) + p.nearest x (2 * y + 1) + (if y = 0 then p.nearest x 0 - p.nearest x (2 * y - 1) else 0)) / 4

/-- The picture at a level. -/
def pictureAt (picture : Array Plane) (level : Level) : Array Plane :=
  let twice (f : Plane → Plane) (n : Nat) (p : Plane) := Nat.fold n (fun _ _ p => f p) p
  picture.map fun p => twice lower level.smallerV (twice narrower level.smallerH p)

/-- The level that is written. -/
def levelNow : M Level := do let e := (← get).e; return e.levels.getD e.level default

/-- Make ready what the next frame codes: its plan, its size and its samples (§J.1.1). -/
def goToLevel : M Unit := do
  let e := (← get).e
  let some level := e.levels[e.level]? | return
  let source := pictureAt e.picture level
  let plane := source.foldl (fun (X, Y) p => (max X p.width, max Y p.height)) (0, 0)
  encoding fun e => { e with plan := level.plan, X := plane.1, Y := plane.2, source, pass := 0 }

def Generate_down_sampled_images : M Unit := goToLevel

/-- The DHP segment has the size of the whole picture, and 0 for each quantization table (§B.3.2). -/
def Append_DHP : M Unit := do
  let e := (← get).e
  let (X, Y) := e.picture.foldl (fun (X, Y) p => (max X p.width, max Y p.height)) (0, 0)
  let header : FrameHeader := { P := e.plan.P, Y, X, components := e.plan.components.map fun c => { c with Tq := 0 } }
  appendSegment .dhp (FrameHeader.layout.write header)

def Differential_frame : M Int := do yes (← get).e.plan.coding.isDifferential

/-- In which directions the picture grows from the level before to this one, 1 or 0 for each. One column stays one when it is made smaller, and then nothing has to grow. -/
def growth : M (Nat × Nat) := do
  let e := (← get).e
  let before := e.levels.getD (e.level - 1) default
  let own := e.levels.getD e.level default
  let (X, Y) := e.picture.foldl (fun (X, Y) p => (max X p.width, max Y p.height)) (0, 0)
  let at_ (smaller size : Nat) : Nat := Nat.fold smaller (fun _ _ size => overUp size 2) size
  return ((at_ before.smallerH X < at_ own.smallerH X : Bool).toNat, (at_ before.smallerV Y < at_ own.smallerV Y : Bool).toNat)

/-- The components as a decoder has them grow with the picture, by a factor of two at most (§J.1.1.2). -/
def Upsample_reference_components : M Unit := do
  let (Eh, Ev) ← growth
  encoding fun e => { e with references := e.references.map fun p => Decoder.expanded p Eh Ev }

/-- An EXP segment stands in front of a frame whose components grow, and of no other (§B.3.3). -/
def Append_EXP : M Unit := do
  let (Eh, Ev) ← growth
  if Eh ≠ 0 || Ev ≠ 0 then appendSegment .exp (Expansion.layout.write ⟨Eh, Ev⟩)

/-- What the frame codes: the picture without the components that a decoder has, modulo 2¹⁶ (§J.1.1). -/
def Generate_differential_components : M Unit := encoding fun e =>
  { e with source := e.source.mapIdx fun i p => .of p.width p.height fun x y => signed (p.at_ x y - (e.references.getD i default).at_ x y) }

/-- What a decoder has of the frame. The coefficients lose what quantization takes from them. -/
def Reconstruct_differential_components : M Unit := pure ()

def Reconstruct_components : M Unit := modify fun m => match m.d.frame with
  | some frame => { m with e := { m.e with references := (Decoder.samplesOf frame m.values).mapIdx fun i (_, plane) => Decoder.plus (m.e.references.getD i default) plane } }
  | none => m

def Reconstruct_first_components : M Unit := modify fun m => match m.d.frame with
  | some frame => { m with e := { m.e with references := (Decoder.samplesOf frame m.values).map (·.2) } }
  | none => m

def More_frames : M Int := do
  encoding fun e => { e with level := e.level + 1 }
  goToLevel
  let e := (← get).e
  yes (e.level < e.levels.size)

end Images.Jpeg.Encoder
