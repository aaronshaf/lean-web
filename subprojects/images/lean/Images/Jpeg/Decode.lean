import Images.Gen.Jpeg.DecoderControl

/-!
# Decoding a JPEG file (T.81, clause 7, annexes B, E and J)

`decode` runs the control procedure for an image: that of figure E.6, or that of figure J.3 where a DHP segment stands before the first frame. It gives what there is of a damaged file with
what is wrong with it.
-/

namespace Images.Jpeg

open Images.Gen.Jpeg

/-- The number of the process in table J.1, for the frames of an image in the hierarchical mode (annex J): the highest one that a frame with a transform has, or, when all are lossless, that of
the frames without differences. A baseline frame is a sequential one of 8 bits with the Huffman coder, the first row. -/
def hierarchicalProcess? (past : List Past) : Option Nat :=
  let number (p : Past) : Option Nat :=
    let process := if p.coding.process = .baseline then .sequential else p.coding.process
    (hierarchicalProcesses.toList.findIdx? fun (own, isApproximated, isArithmetic, least, most, _) =>
      own = process && isApproximated.all (· = p.isApproximated) && isArithmetic = p.coding.isArithmetic && least ≤ p.precision && p.precision ≤ most).map (· + 1)
  let all := if past.all (·.coding.process = .lossless) then past.filter (!·.coding.isDifferential) else past.filter (·.coding.process ≠ .lossless)
  (all.filterMap number).max?

/-- What a file has. -/
structure Decoded where
  /-- The columns and lines of the image, X and Y. -/
  width : Nat
  height : Nat
  /-- How many bits a sample has, P. -/
  precision : Nat
  /-- The process of the frame, or that of the last one in the hierarchical mode. -/
  coding : Coding
  /-- In the hierarchical mode the number of the process of the whole, by table J.1. -/
  hierarchical : Option Nat := none
  /-- The components in their order, each with its header and its samples from 0 to `2^P - 1`, in its own size (§A.1.1). -/
  components : Array (FrameComponent × Plane)
  /-- The comments and the segments of applications, in their order. -/
  segments : Array (Marker × ByteArray)
  /-- How many of them stand in front of the first scan. -/
  ahead : Nat
  problems : Array Problem
  /-- Whether the end of the image was there. -/
  isWhole : Bool
  /-- Where the next image begins, behind the EOI marker. -/
  next : Nat
  /-- The tables as they are now, for an image in the abbreviated format behind this one (§B.4). -/
  installed : Installed
deriving Inhabited

/-- The machine at the marker with which an image begins. -/
def Decoder.start (data : ByteArray) (installed : Installed) (limits : Limits) (next : Nat) : M Unit := do
  set ({ data, next, d := { installed, limits } } : Machine)
  Decoder.goToMarker true
  if (← get).d.marker ≠ some .soi then throw .noImage

/-- What a machine has at the end of an image. In the hierarchical mode every component has the size there that the DHP segment says of it (§B.3.2). -/
def decodedOf (m : Machine) : Option Decoded := m.d.frame.map fun frame =>
  let of (header : FrameHeader) (height : Nat) (components : Array (FrameComponent × Plane)) : Decoded :=
    { width := header.X, height, precision := header.P, coding := frame.coding, hierarchical := m.d.whole.bind fun _ => hierarchicalProcess? m.d.past.toList, components
      segments := m.d.segments, ahead := m.d.ahead.getD m.d.segments.size, problems := m.d.problems
      isWhole := m.d.marker == some Marker.eoi, next := m.next, installed := m.d.installed }
  match m.d.whole with
  | none => of frame.header frame.lines (Decoder.samplesOf frame m.values)
  | some whole =>
    let known (c : FrameComponent) : Option (FrameComponent × Plane) := (m.d.references.find? fun (own : Nat × Plane) => own.1 = c.C).map fun own => (c, own.2)
    let height := if whole.Y = 0 then frame.lines else whole.Y
    let hasItsSize (c : FrameComponent) : Bool := (known c).any fun (_, plane) => plane.width = columns whole.components whole.X c && plane.height = lines whole.components height c
    let own := of whole height (whole.components.filterMap known)
    if whole.components.all hasItsSize || own.problems.contains .hierarchy then own else { own with problems := own.problems.push .hierarchy }

/-- An image that begins at a place of some bytes, with the tables that were installed before it (§B.4). When something ends the decoding there is what the frame has up to there, if one has begun, and why it
ended. -/
def decode (data : ByteArray) (limits : Limits := {}) (installed : Installed := {}) (next : Nat := 0) : Except Stop Decoded :=
  let run (chart : M Unit) := (do Decoder.start data installed limits next; chart : M Unit).run {}
  let ended := match run Hierarchical.Decode_image with
    | .error .plain _ => run Plain.Decode_image
    | other => other
  match ended with
  | .ok _ m => match decodedOf m with
    | some own => .ok own
    | none => .error .onlyTables
  | .error why m => match decodedOf m with
    -- Without the header of a scan there is nothing to show.
    | some own => if (m.d.frame.map (·.scans)).getD 0 = 0 || why matches .limit _ then .error why else .ok { own with problems := own.problems.push (.damaged 0 why) }
    | none => .error why

/-- What an image in the abbreviated format for tables installs (§B.5), and where the next one begins. -/
def tables (data : ByteArray) (installed : Installed := {}) (next : Nat := 0) : Except Stop (Installed × Nat) :=
  match (do Decoder.start data installed {} next; Plain.Decode_image : M Unit).run {} with
  | .error .onlyTables m => .ok (m.d.installed, m.next)
  | .error why _ => .error why
  | .ok _ m => .ok (m.d.installed, m.next)

/-- The markers of an image up to its EOI marker or the end of the bytes, each with the bytes of its segment behind their length. Nothing is decoded: the data of a scan are passed over. -/
def segmentsOf (data : ByteArray) : List (Marker × ByteArray) := go data.size 0
where
  go : Nat → Nat → List (Marker × ByteArray)
    | 0, _ => []
    | more + 1, i => match Decoder.nextMarker data i with
      | none => []
      | some (place, _) => match Marker.of? data[place]! with
        | none => go more (place + 1)
        | some marker =>
          let size := if marker.isAlone then 0 else (data[place + 1]?.getD 0).toNat * 256 + (data[place + 2]?.getD 0).toNat
          (marker, data.extract (place + 3) (place + 1 + size)) :: if marker = .eoi then [] else go more (place + 1 + size)

/-- The headers of the frames that a file has, each with the process, without decoding a scan. -/
def frames (data : ByteArray) : List (Coding × FrameHeader) :=
  (segmentsOf data).filterMap fun (marker, own) => do return (← marker.coding?, ← FrameHeader.layout.toEnd.of own)

end Images.Jpeg
