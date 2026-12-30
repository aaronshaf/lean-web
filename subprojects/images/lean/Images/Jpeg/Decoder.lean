import Images.Jpeg.Units

/-!
# What the control procedures of a decoder do (T.81, annexes B, E and J)

`Images.Gen.Jpeg.DecoderControl` has the charts that control a decoder, and this file what their boxes say in words. Decoding goes on behind errors, as far as it is known where the next
data begin (§F.2.4.4), and `Problem` says what is wrong. What a browser does with a damaged file is a profile's.
-/

namespace Images.Jpeg.Decoder

open Images.Gen.Jpeg Raster

/-! ## Markers -/

def problem (p : Problem) : M Unit := modify fun m => if m.d.problems.contains p then m else { m with d := { m.d with problems := m.d.problems.push p } }

/-- Change what the decoder remembers. -/
@[inline] def decoding (change : Decoding → Decoding) : M Unit := modify fun m => { m with d := change m.d }

/-- Change the frame that it is in. -/
@[inline] def framing (change : Frame → Frame) : M Unit := decoding fun d => { d with frame := d.frame.map change }

/-- The place of the next marker from one on: that of its second byte, behind as many X'FF' as there are (§B.1.1.2, §E.2.1), and how many bytes are passed over that belong to none. -/
def nextMarker (data : ByteArray) (i : Nat) : Option (Nat × Nat) := go (data.size - i) i 0
where
  go : (left i skipped : Nat) → Option (Nat × Nat)
    | 0, _, _ => none
    | left + 1, i, skipped =>
      if data[i]! ≠ 0xFF then go left (i + 1) (skipped + 1)
      else match data[i + 1]? with
        | none => none
        | some 0xFF => go left (i + 1) skipped
        | some 0 => go left (i + 1) (skipped + 1)
        | some _ => some (i + 1, skipped)

/-- Go to the next marker. In front of the first one nothing is passed over (§E.2.1). -/
def goToMarker (isFirst : Bool := false) : M Unit := do
  let m ← get
  match nextMarker m.data m.next with
  | none => throw (if isFirst then .noImage else .input)
  | some (place, skipped) =>
    if 0 < skipped then if isFirst then throw .noImage else problem (.skipped skipped)
    modify fun m => { m with next := place + 1, d := { m.d with marker := Marker.of? m.data[place]! } }

/-- The marker at which the decoder is, by its second byte. -/
def Next_marker : M Int := do return ((← get).d.marker.map (·.byte.toNat)).getD 0

def SOI : M Int := pure Marker.soi.byte.toNat
def EOI : M Int := pure Marker.eoi.byte.toNat
def SOS : M Int := pure Marker.sos.byte.toNat

/-- 1 for yes, as the questions of the charts have it. -/
@[inline] def yes (b : Bool) : M Int := pure (if b then 1 else 0)

/-- The bytes of a segment behind its length, which counts itself (§B.1.1.4), and the place behind it. -/
def segment : M ByteArray := do
  let m ← get
  let byte := (m.d.marker.map (·.byte)).getD 0
  if m.data.size < m.next + 2 then throw .input
  let size := m.data[m.next]!.toNat * 256 + m.data[m.next + 1]!.toNat
  if size < 2 then throw (.segment byte)
  if m.data.size < m.next + size then throw .input
  set { m with next := m.next + size }
  return m.data.extract (m.next + 2) (m.next + size)

/-- What the bytes of a segment say. -/
def readAs {α : Type} (layout : Layout .own α) : M α := do
  match layout.toEnd.of (← segment) with
  | some value => return value
  | none => throw (.segment (((← get).d.marker.map (·.byte)).getD 0))

/-- The same for one whose last part repeats to its end. -/
def readAll {α : Type} (layout : Layout .rest α) : M α := do
  match layout.of (← segment) with
  | some value => return value
  | none => throw (.segment (((← get).d.marker.map (·.byte)).getD 0))

/-- The process of the frame, or the one with the most freedom where no frame has begun. -/
def process : M Process := do return ((← get).d.frame.map (·.coding.process)).getD .sequential

/-- Say which parameters have values that their table does not allow. -/
def parameters (all : List Parameter) : M Unit := all.eraseDups.forM fun p => problem (.parameter p)

/-! ## Tables and other segments in front of a header (§B.2.4) -/

/-- The lists that annex C and figure F.15 make of a table, whatever the registers are. -/
def codesOf (table : HuffmanTable) : Except Stop Codes :=
  let list (all : Array Nat) (size : Nat) : Numbers := .ofFn fun i : Fin size => all[i.val]?.map (Int.ofNat ·)
  let start : Machine := { r := { BITS := #[some 0] ++ (list table.L 32), HUFFVAL := list table.V 257 } }
  match (do Generate_size_table; Generate_code_table; Order_codes; Decoder_tables : M Unit).run start with
  | .ok _ m => .ok { table, HUFFVAL := m.r.HUFFVAL, MINCODE := m.r.MINCODE, MAXCODE := m.r.MAXCODE, VALPTR := m.r.VALPTR, EHUFCO := m.r.EHUFCO, EHUFSI := m.r.EHUFSI }
  | .error why _ => .error why

/-- Whether a table has more codes than there can be, when the one of ones alone is kept as the beginning of longer codes (annex C, §F.1.2.1.1): a code of `i` bits takes `2^(16 - i)` of
the 2¹⁶ places that there are for 16 bits, and the last place stays free. -/
def hasTooManyCodes (table : HuffmanTable) : Bool := 2 ^ 16 ≤ Nat.fold 16 (fun i _ sum => sum + table.L.getD i 0 * 2 ^ (15 - i)) 0

/-- `Decoder_setup`: no restart intervals, and the conditioning that is there before a file sets another one (§B.2.4.3, §B.2.4.4, §E.2.1). The Huffman and quantization tables of an image
before this one stay (§B.4). The rest is that of a new image. -/
def Decoder_setup : M Unit := do
  decoding fun d => { installed := { d.installed with conditions := .replicate 4 {} }, limits := d.limits }
  goToMarker

/-- Put the tables of a segment in their places (§B.2.4.1 to §B.2.4.3). -/
def installQuantization (tables : QuantizationTables) : M Unit := do
  let p ← process
  parameters (tables.tables.toList.flatMap (·.outside p false))
  -- A lossless frame needs none.
  let components := ((← get).d.frame.filter (·.coding.process ≠ .lossless)).elim #[] (·.components)
  for table in tables.tables do
    -- Between the scans of a component its table stays the same.
    let isNeeded (c : Component) := c.header.Tq = table.Tq && c.known.any (·.isSome) && c.known.any (fun known => known ≠ some 0)
    if components.any isNeeded then problem .tableChanged
  decoding fun d => { d with installed := { d.installed with
    quantization := tables.tables.foldl (fun all table => all.setIfInBounds table.Tq (some table)) d.installed.quantization } }

def installHuffman (tables : HuffmanTables) : M Unit := do
  parameters (tables.tables.toList.flatMap (·.outside (← process) false))
  for table in tables.tables do
    if hasTooManyCodes table then problem (.parameter .L)
    match codesOf table with
    | .ok codes => decoding fun d => { d with installed := if table.Tc = 0 then { d.installed with dc := d.installed.dc.setIfInBounds table.Th (some codes) }
        else { d.installed with ac := d.installed.ac.setIfInBounds table.Th (some codes) } }
    | .error why => throw why

/-- For differences the value is `L + 16 · U` with `L ≤ U`, and for AC coefficients Kx (§B.2.4.3). -/
def installConditionings (tables : Conditionings) : M Unit := do
  parameters (tables.tables.toList.flatMap (·.outside (← process) false))
  for table in tables.tables do
    let (U, L) := (table.Cs / 16, table.Cs % 16)
    if table.Tc = 0 && U < L then problem (.parameter .Cs)
    decoding fun d => { d with installed := { d.installed with conditions := d.installed.conditions.modify table.Tb fun c =>
      if table.Tc = 0 then { c with L, U } else { c with Kx := table.Cs } } }

/-- The segment of the marker at which it is, then the next marker (§E.2.1). A marker that has none here is passed over, with its segment if it has one. `Interpret markers` knows those of
table E.1; DHP and EXP are for the hierarchical mode (§J.2.1). -/
def Interpret_markers : M Unit := do
  match (← get).d.marker with
  | some .dqt => installQuantization (← readAll QuantizationTables.layout)
  | some .dht => installHuffman (← readAll HuffmanTables.layout)
  | some .dac => installConditionings (← readAll Conditionings.layout)
  | some .dri =>
    let interval ← readAs RestartInterval.layout
    decoding fun d => { d with Ri := interval.Ri }
  | some (.app n) =>
    let own ← readAll ApplicationData.layout
    decoding fun d => { d with segments := d.segments.push (.app n, own.Ap) }
  | some .com =>
    let own ← readAll Comment.layout
    decoding fun d => { d with segments := d.segments.push (.com, own.Cm) }
  | some .dhp =>
    let own ← readAs FrameHeader.layout
    if (← get).d.whole.isSome || (← get).d.frame.isSome then problem (.misplaced Marker.dhp.byte)
    -- Its quantization tables are said to be 0 (§B.3.2).
    if own.components.any (·.Tq ≠ 0) then problem (.parameter .Tq)
    decoding fun d => { d with whole := some own }
  | some .exp =>
    let own ← readAs Expansion.layout
    parameters (own.outside .sequential true)
    -- It stands behind the DHP segment, and one alone in front of a frame (§B.3.3, §B.6, §J.1.1).
    let d := (← get).d
    if d.whole.isNone || d.expansion.isSome then problem (.misplaced Marker.exp.byte)
    if d.whole.isSome then decoding fun d => { d with expansion := some own }
  | some .eoi => throw (if (← get).d.frame.isNone then .onlyTables else .misplaced Marker.eoi.byte)
  | some marker =>
    problem (.misplaced marker.byte)
    if !marker.isAlone then let _ ← segment
  | none => throw .input
  goToMarker

/-! ## A frame (§B.2.2) -/

def Is_SOF : M Int := do yes (((← get).d.marker.bind Marker.coding?).isSome)

/-- What the data begin with is no image. -/
def No_image : M Unit := throw .noImage

/-- The components of a frame with room for all of their units in so many lines. -/
def withRoom (f : Frame) (lines : Nat) : Frame :=
  let components := f.headers.map fun header =>
    let (across, down) := room f.headers f.coding.process f.header.X lines header
    { header, across, down : Component }
  { f with room := lines, components }

/-- Numbers for every component: 0 as long as no scan has them. -/
def zeros (f : Frame) : Array (Array Int) := f.components.map fun c => .replicate (c.across * c.down * f.unitSize) 0

/-- Whether a frame of these components can follow others in one image (annex J, §J.1.1). The frames without differences all have a transform, or all are lossless. When they are lossless, so is
every other frame, and when they have a transform, only the last one of a component can be. All have the same coder, but frames of the baseline process without differences can stand among
those with the arithmetic one. -/
def follows (coding : Coding) (ids : List Nat) (past : List Past) : Bool :=
  let isLossless (c : Coding) : Bool := c.process = .lossless
  let isBaseline (c : Coding) : Bool := c.process = .baseline && !c.isDifferential
  let hasLosslessStart := (past.find? (!·.coding.isDifferential)).map (isLossless ·.coding)
  let isOfOneKind := match hasLosslessStart with
    | none => true
    | some own => if coding.isDifferential then !own || isLossless coding else isLossless coding = own
  let isBehindTheLast := hasLosslessStart = some false && past.any fun p => p.coding.isDifferential && isLossless p.coding && ids.any p.ids.contains
  isOfOneKind && !isBehindTheLast && past.all fun p => p.coding.isArithmetic = coding.isArithmetic || isBaseline p.coding || isBaseline coding

/-- Whether a frame can be in an image of the hierarchical mode: its size is not above that of the whole one, its components and precision are those of the whole, the first frame of a
component has no differences, each later one has, and it goes together with the frames before it (§B.3.1, §J.1.1, annex J). -/
def isInHierarchy (f : Frame) (d : Decoding) : Bool := match d.whole with
  | none => !f.coding.isDifferential
  | some whole =>
    f.header.P = whole.P && f.header.X ≤ whole.X && (whole.Y = 0 || f.header.Y ≤ whole.Y) && follows f.coding (f.headers.toList.map (·.C)) d.past.toList &&
      f.headers.all fun c => (whole.components.any fun own => own.C = c.C && own.H = c.H && own.V = c.V) && (d.references.any (·.1 = c.C)) = f.coding.isDifferential

/-- An EXP segment is for the next frame, which has to have differences and takes it before its header is read. In front of any other frame, or of a scan, it is misplaced, and it says nothing
to a later frame (§B.3.3, §B.6). -/
def refuseExpansion : M Unit := do
  if (← get).d.expansion.isSome then
    problem (.misplaced Marker.exp.byte)
    decoding fun d => { d with expansion := none }

/-- `Interpret frame header`. Without a number of lines the frame waits for its DNL segment, and has as many as the scan needs (§B.2.2, §B.2.5). -/
def Interpret_frame_header : M Unit := do
  let m ← get
  let some coding := m.d.marker.bind Marker.coding? | nowhere
  let header ← readAs FrameHeader.layout
  parameters (header.outside coding.process coding.isDifferential)
  if header.components.isEmpty || header.X = 0 then throw (.segment ((m.d.marker.map (·.byte)).getD 0))
  if header.components.any fun c => c.H = 0 || c.V = 0 then throw (.segment ((m.d.marker.map (·.byte)).getD 0))
  let ids := header.components.toList.map (·.C)
  if ids.eraseDups ≠ ids then problem .components
  if let some which := m.d.limits.beyond? header.X header.Y then throw (.limit which)
  let frame : Frame := { coding, header, lines := header.Y }
  if !isInHierarchy frame m.d then problem .hierarchy
  refuseExpansion
  let frame := withRoom frame header.Y
  modify fun m => { m with values := zeros frame, d := { m.d with frame := some frame, past := m.d.past.push { coding, precision := header.P, ids } } }
  goToMarker

/-- Room for more lines, when nobody has said how many there are. -/
def growTo (lines : Nat) : M Unit := do
  let m ← get
  let some frame := m.d.frame | return
  if let some which := m.d.limits.beyond? frame.header.X lines then throw (.limit which)
  let larger := withRoom frame lines
  let components := larger.components.zipWith (fun (own old : Component) => { own with table := old.table, known := old.known }) frame.components
  let more (all : Array (Array Int)) := all.zipWith (fun values (c : Component) => values ++ .replicate (c.across * c.down * frame.unitSize - values.size) 0) larger.components
  set { m with values := more m.values, differences := more m.differences, d := { m.d with frame := some { larger with components } } }

/-! ## A scan (§B.2.3) -/

/-- Whether a scan of a progressive frame follows those before it: a band begins from a point transform and gets one bit after the other, and AC coefficients come behind the DC coefficient. -/
def isNextOf (h : ScanHeader) (component : Component) : Bool :=
  let band := (List.range 64).filter fun k => h.Ss ≤ k && k ≤ h.Se
  (h.Ss = 0 || (component.known.getD 0 none).isSome) &&
    band.all fun k => match component.known.getD k none with
      | none => h.Ah = 0
      | some known => h.Ah = known && h.Al + 1 = known

/-- `Interpret scan header`: which components the scan has, with which tables, and in which order their units come. -/
def Interpret_scan_header : M Unit := do
  let header ← readAs ScanHeader.layout
  let m ← get
  let some frame := m.d.frame | nowhere
  parameters (header.outside frame.coding.process frame.coding.isDifferential)
  let members ← header.components.mapM fun own => match frame.headers.findIdx? (·.C = own.Cs) with
    | some i => pure i
    | none => throw (.noComponent own.Cs)
  if members.isEmpty then throw (.segment Marker.sos.byte)
  -- Each component stands there once, in the order of the frame header.
  if !(members.toList.zip (members.toList.drop 1)).all fun (a, b) => a < b then problem .components
  if !isSmallEnough (frame.headersOf members) then problem .tooManyUnits
  if frame.coding.process = .progressive then
    if 1 < members.size && 0 < header.Ss then problem .progression
    if !members.all fun i => isNextOf header (frame.components.getD i default) then problem .progression
  -- Without a number of lines every row of units makes room for itself.
  let order := frame.orderOf members (if frame.lines = 0 then 65535 else frame.lines)
  if frame.coding.process = .lossless && m.d.Ri % order.across ≠ 0 then problem .restartInterval
  let band (k : Nat) := (frame.coding.process ≠ .progressive || header.Ss ≤ k && k ≤ header.Se)
  let table (c : Component) := if c.table.isSome then c.table else m.d.installed.quantization.getD c.header.Tq none
  let components := members.foldl (init := frame.components) fun all i => all.modify i fun c =>
    { c with table := table c, known := c.known.mapIdx fun k known => if band k then some header.Al else known }
  if frame.coding.process ≠ .lossless then
    for i in members do
      let own := frame.components.getD i default
      match table own with
      | none => problem (.noQuantization own.header.Tq)
      | some q => if q.Pq ≠ 0 && frame.header.P = 8 then problem .precision
  refuseExpansion
  let isApproximated := frame.coding.process = .progressive && (header.Ah ≠ 0 || header.Al ≠ 0)
  let places := allPlaces frame.coding.process
  modify fun m => { m with
    r := { m.r with Nb := order.size, BPST := m.next, Index := .replicate places none, MPS := .replicate places none, Qe := .replicate places none }
    differences := if frame.coding.process = .lossless && frame.coding.isArithmetic then zeros frame else #[]
    d := { m.d with
      isLost := false, frame := some { frame with components, scans := frame.scans + 1 }, scan := { header, members, order }, ahead := m.d.ahead <|> some m.d.segments.size
      past := m.d.past.modify (m.d.past.size - 1) fun p => { p with isApproximated := p.isApproximated || isApproximated } } }

/-! ## Restart intervals (§E.2.4, §F.2.4.4) -/

/-- `Reset_decoder`: the coder begins anew, every prediction and every difference before is 0, and no run of blocks goes on (§E.2.4, §G.1.2.2, §H.2.1). -/
def Reset_decoder : M Unit := do
  let m ← get
  let size := m.d.scan.members.size
  modify fun m => { m with
    r := { m.r with CNT := 0, EOBRUN := 0, BPST := m.next }
    d := { m.d with isLost := m.d.isLost, scan := { m.d.scan with first := m.d.scan.done, before := .replicate size 0, differences := .replicate size 0 } } }
  let some frame := m.d.frame | nowhere
  if frame.coding.isArithmetic && !m.d.isLost then
    -- An empty segment is one whose bits are all 0 (§D.1.8).
    fun m => match Initdec.run m with
      | .ok _ m => .ok () m
      | .error why m => .ok () { m with d := { m.d with isLost := true, problems := m.d.problems.push (.damaged 0 why) } }

/-- How many restart intervals are behind the scan. -/
def intervalOf (s : Scan) (Ri : Nat) : Nat := if Ri = 0 then 0 else s.done / Ri

/-- Figure E.10 asks for the next unit. An error ends its restart interval: what an encoder does not write is damaged, and the units behind it stay as they were (§F.2.4.4). The marker of a DNL
segment ends the scan (§F.2.2.5). -/
def Decode_data_unit : M Unit := do
  let m ← get
  if m.d.isLost then return
  let s := m.d.scan
  if (← ask (·.N)) = 1 && s.done % s.order.across = 0 then
    let some frame := m.d.frame | nowhere
    let lines := frame.linesOf s.members (s.done / s.order.across + 1)
    if frame.room < lines && (frame.lines = 0 || frame.room < frame.lines) then growTo (if frame.lines = 0 then lines else frame.lines)
  fun m => match decodeUnit.run m with
    | .ok _ m => .ok () m
    | .error why m =>
      let own := if why = .lines then m.d.problems else m.d.problems.push (.damaged (intervalOf s m.d.Ri) why)
      -- A decoder of Huffman codes is behind the marker that it has met.
      let next := if why matches .marker _ | .lines then m.next - 2 else m.next
      .ok () { m with next, d := { m.d with isLost := true, problems := own } }

/-- One more minimum coded unit is behind the scan, but for the one at which a DNL marker said that there are fewer. Is there another one in this restart interval (§E.2.4)? -/
def More_MCU : M Int := do
  decoding fun d => { d with scan := { d.scan with done := min (d.scan.done + 1) d.scan.order.count } }
  let m ← get
  let s := m.d.scan
  yes (s.done < s.order.count && !(m.d.Ri ≠ 0 && s.done % m.d.Ri = 0) && !(isOpen m && m.d.isLost))

/-- `Find marker`: the place behind the data of the interval, and the marker there. Data that the decoder did not need are passed over (§E.2.4). -/
def Find_marker : M Unit := do
  let m ← get
  -- A decoder of Huffman codes is behind the last byte that it has read, and one of arithmetic codes at it.
  let some frame := m.d.frame | nowhere
  let next := if frame.coding.isArithmetic then min (max m.r.BPST m.r.BP).toNat m.data.size else m.next
  match nextMarker m.data next with
  | some (place, _) => set { m with next := place + 1, d := { m.d with marker := Marker.of? m.data[place]! } }
  | none =>
    -- The file ends here. What is decoded stays.
    set { m with next := m.data.size, d := { m.d with marker := none, isLost := true } }

/-- Is there another restart interval? Where the marker of the next one stands it begins. Another number than the expected one says that some are missing, and with the number modulo 8 it is known how many
(§F.2.4.4). -/
def More_intervals : M Int := do
  let m ← get
  let s := m.d.scan
  let isEnd := s.order.count ≤ s.done || (isOpen m && !(m.d.marker matches some (.rst _)))
  if isEnd then return 0
  match m.d.marker with
  | some (.rst found) =>
    let expected := (intervalOf s m.d.Ri - 1) % 8
    registers fun r => { r with m := both (r.m + 1) 7 }
    let missing := (found + 8 - expected) % 8
    if missing ≠ 0 then problem (.restart expected found)
    -- Up to three may be lost. One that is far ahead is one that came too late.
    let done := if missing ≤ 4 then s.done + missing * m.d.Ri else s.done
    if s.order.count ≤ done then return 0
    decoding fun d => { d with isLost := false, scan := { d.scan with done } }
    return 1
  | _ =>
    if !m.d.isLost then problem .incomplete
    return 0

/-! ## The end of a scan and of a frame -/

/-- The number of lines, from the DNL segment behind the first scan (§B.2.5), or from the rows that the scan has where there is none. -/
def endOfFirstScan : M Unit := do
  let m ← get
  let some frame := m.d.frame | return
  let rows := overUp m.d.scan.done m.d.scan.order.across
  match m.d.marker with
  | some .dnl =>
    let own ← readAs NumberOfLines.layout
    parameters (own.outside frame.coding.process false)
    if frame.scans ≠ 1 then problem (.misplaced Marker.dnl.byte)
    -- The number has to be one of the last row that the scan has.
    if (frame.orderOf m.d.scan.members own.NL).down ≠ rows then problem .lines
    if frame.room < own.NL then growTo own.NL
    framing fun f => { f with lines := own.NL }
    goToMarker
  | _ => if frame.lines = 0 then
      problem .lines
      framing fun f => { f with lines := frame.linesOf m.d.scan.members rows }

/-- Interpret segments up to the header of a scan or of a frame, or the end of the image. -/
def goToHeader : M Unit := do go (← get).data.size
where
  go : Nat → M Unit
    | 0 => return
    | more + 1 => do
      let marker := (← get).d.marker
      if marker matches some .sos | some .eoi | none || (marker.bind Marker.coding?).isSome then return
      Interpret_markers
      go more

/-- Does the frame end here? At EOI it does (§E.2.2), and in the hierarchical mode at the header of the next one, in front of which tables and other segments can stand (§J.2.1). -/
def Frame_ends : M Int := do
  endOfFirstScan
  if (← get).d.whole.isSome then goToHeader
  yes ((← get).d.marker matches some .eoi | none || (← get).d.whole.isSome && !((← get).d.marker matches some .sos))

/-! ## The samples of a frame (§A.3, §A.4, §F.2.1.2) -/

/-- The samples of a component of a frame with blocks: dequantized, transformed, shifted, and without the ones that its encoder added (§A.2.4, §A.3.2, §F.2.1.4, §F.2.1.5). Differences are not shifted
(§J.2.3.1). -/
def samplesOfBlocks (f : Frame) (c : Component) (values : Array Int) : Plane :=
  let steps : Array Nat := (c.table.map (·.Q)).getD (.replicate 64 1)
  let blocks : Array (Array Int) := .ofFn fun b : Fin (c.across * c.down) =>
    let S : Array Int := Nat.fold 64 (fun k _ S => S.setIfInBounds (placeOf k) (dequantize (values.getD (b.val * 64 + k) 0) (steps.getD k 1))) (.replicate 64 0)
    (idct S).map fun value =>
      let value := nearestOf (2 * digits) value
      if f.coding.isDifferential then value else shiftUp f.header.P value
  .of (columns f.headers f.header.X c.header) (lines f.headers f.lines c.header) fun x y =>
    (blocks.getD (y / 8 * c.across + x / 8) #[]).getD (y % 8 * 8 + x % 8) 0

/-- Those of a lossless frame: what was decoded times `2^Pt` (§A.4, §H.2.2). -/
def samplesOfLossless (f : Frame) (c : Component) (values : Array Int) : Plane :=
  let Pt := (c.known.getD 0 none).getD 0
  .of (columns f.headers f.header.X c.header) (lines f.headers f.lines c.header) fun x y =>
    let value := values.getD (y * c.across + x) 0
    scaled Pt (if f.coding.isDifferential then signed value else value)

/-- The components of a frame. -/
def samplesOf (f : Frame) (values : Array (Array Int)) : Array (FrameComponent × Plane) := f.components.mapIdx fun i c =>
  let own := values.getD i #[]
  (c.header, if f.coding.process = .lossless then samplesOfLossless f c own else samplesOfBlocks f c own)

/-! ## The hierarchical mode (annex J) -/

/-- Twice as many columns: each second one is a column of the smaller image, the first one too, and between two of them stands half of their sum, without its fraction. Behind the last one it
goes on (§J.1.1.2). -/
def wider (p : Plane) : Plane := .of (2 * p.width) p.height fun x y =>
  if x % 2 = 0 then p.at_ (x / 2) y else (p.at_ (x / 2) y + p.nearest (x / 2 + 1) y).tdiv 2

/-- Twice as many lines. -/
def higher (p : Plane) : Plane := .of p.width (2 * p.height) fun x y =>
  if y % 2 = 0 then p.at_ x (y / 2) else (p.at_ x (y / 2) + p.nearest x (y / 2 + 1)).tdiv 2

/-- Both, first the columns (§J.1.1.2). -/
def expanded (p : Plane) (Eh Ev : Nat) : Plane :=
  let p := if Eh = 1 then wider p else p
  if Ev = 1 then higher p else p

/-- Differences are added to a component, modulo 2¹⁶ (§J.2.1). -/
def plus (reference differences : Plane) : Plane :=
  .of differences.width differences.height fun x y => modulo (reference.at_ x y + differences.at_ x y)

/-- `Interpret markers` of figure J.3: up to a frame header or the end of the image. In front of the first frame stands what `Decoder_setup` does. -/
def Interpret_markers_of_several : M Unit := do
  if (← get).d.marker = some .soi then Decoder_setup
  goToHeader
  -- A scan without a frame of its own is none.
  if (← get).d.marker matches some .sos then throw (.misplaced Marker.sos.byte)
  if (← get).d.marker.isNone then throw .input

/-- A DHP segment came before the first frame. -/
def Hierarchical : M Int := do yes (← get).d.whole.isSome

def Not_hierarchical : M Unit := throw .plain

def Differential_frame : M Int := do yes (((← get).d.marker.bind Marker.coding?).any (·.isDifferential))

/-- What the frame has are the components themselves, for the frames that follow (§J.2.1). -/
def Reconstruct_first_components : M Unit := modify fun m => match m.d.frame with
  | some frame =>
    let own := (samplesOf frame m.values).toList.map fun (c, plane) => (c.C, plane)
    let others := m.d.references.toList.filter fun (id, _) => !own.any (·.1 = id)
    { m with d := { m.d with references := (others ++ own).toArray } }
  | none => m

/-- The components that the next frame has grow as the EXP segment before it says, which is for this frame alone (§B.3.3, §J.2.1). Which ones these are its header says, at whose marker the decoder
is. Whether they had to grow is known behind the first scan, for a DNL segment can say the number of lines (`isRightGrowth`). -/
def Upsample_reference_components : M Unit := do
  let before ← get
  let header ← readAs FrameHeader.layout
  let (Eh, Ev) := (before.d.expansion.map fun e => (e.Eh, e.Ev)).getD (0, 0)
  modify fun m =>
    let references := m.d.references.map fun (id, plane) => (id, if header.components.any (·.C = id) then expanded plane Eh Ev else plane)
    let sizes := m.d.references.toList.map fun (id, plane) => (id, plane.width, plane.height)
    { m with next := before.next, d := { m.d with references, growth := some (Eh, Ev, sizes), expansion := none } }

/-- Whether some components are those of a picture with half as many columns, or lines, as the one that has them now. Each has its factor, and its size then and now, which follow from the size of the whole
picture and the largest factor in it (§A.1.1); with factors that are not the largest one, half of a size is not always the size in half the picture. -/
def isOfHalf (most : Nat) (sizes : List (Nat × Nat × Nat)) : Bool := match sizes with
  | [] => false
  | (factor, _, now) :: _ => (List.range (most + 1)).any fun less =>
    let all := now * most / factor - less
    sizes.all fun (factor, old, now) => now = overUp (all * factor) most && old = overUp (overUp all 2 * factor) most

/-- Whether the components of a frame had to grow just as the EXP segment before it says (§B.3.3, §J.1.1): in a direction that it names one of them was smaller than in the frame, and all are those of a picture of
half the size; in any other direction all had their size before. The factors are those of the DHP segment, for a frame can have a part of the components (§B.3.2). -/
def isRightGrowth (whole : Array FrameComponent) (f : Frame) (Eh Ev : Nat) (before : List (Nat × Nat × Nat)) : Bool :=
  let sizes := f.headers.toList.filterMap fun c => (before.find? (·.1 = c.C)).map fun (_, width, height) =>
    ((c.H, width, columns f.headers f.header.X c), (c.V, height, lines f.headers f.lines c))
  let isRight (isDoubled : Bool) (most : Nat) (sizes : List (Nat × Nat × Nat)) : Bool :=
    if isDoubled then sizes.any (fun (_, old, now) => old < now) && isOfHalf most sizes else sizes.all fun (_, old, now) => old = now
  isRight (Eh = 1) (mostH whole) (sizes.map (·.1)) && isRight (Ev = 1) (mostV whole) (sizes.map (·.2))

/-- What the frame has are differences to these components. -/
def Reconstruct_components : M Unit := do
  let m ← get
  let some frame := m.d.frame | return
  if let some (Eh, Ev, before) := m.d.growth then
    if !isRightGrowth ((m.d.whole.map (·.components)).getD frame.headers) frame Eh Ev before then problem .hierarchy
  let references := (samplesOf frame m.values).foldl (init := m.d.references) fun all (c, differences) =>
    all.map fun (id, plane) => if id = c.C then (id, plus plane differences) else (id, plane)
  decoding fun d => { d with growth := none, references }

end Images.Jpeg.Decoder
