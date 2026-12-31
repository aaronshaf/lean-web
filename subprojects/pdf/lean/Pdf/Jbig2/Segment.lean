import Pdf.Jbig2.Halftone

/-!
# Segments (ITU-T T.88, 7.2, 7.3 and annex D)

A stream is a row of segments, each with a header that says what it is, which others it needs and how long it is.
-/

namespace Pdf.Jbig2

/-! ## Types (7.3) -/

/-- What becomes of the picture of a region (7.3, 8.2). -/
inductive Use where
  /-- It waits for one that refines it. -/
  | intermediate
  /-- It is drawn on the page, and `isLossless` says that this part of the page is as it was before it was coded. -/
  | immediate (isLossless : Bool)
deriving Repr, DecidableEq, Inhabited

inductive Content where
  | text
  | halftone
  | generic
  | refinement
deriving Repr, DecidableEq, Inhabited

inductive Kind where
  | symbols
  | patterns
  | region (content : Content) (use : Use)
  | page
  | endOfPage
  | endOfStripe
  | endOfFile
  | profiles
  | tables
  | palette
  | extension
deriving Repr, DecidableEq, Inhabited

/-- A type by its number (7.3). Two of its bits are the primary type; in a region the lowest one says that it is without loss, the next one
that it is drawn at once, and the two above them which sort of region it is. -/
def Kind.of? (number : Nat) : Option Kind :=
  let use : Use := if number.testBit 1 then .immediate (number.testBit 0) else .intermediate
  match number with
  | 0 => some .symbols
  | 4 | 6 | 7 => some (.region .text use)
  | 16 => some .patterns
  | 20 | 22 | 23 => some (.region .halftone use)
  | 36 | 38 | 39 => some (.region .generic use)
  | 40 | 42 | 43 => some (.region .refinement use)
  | 48 => some .page
  | 49 => some .endOfPage
  | 50 => some .endOfStripe
  | 51 => some .endOfFile
  | 52 => some .profiles
  | 53 => some .tables
  | 54 => some .palette
  | 62 => some .extension
  | _ => none

def Kind.isRegion : Kind → Bool
  | region .. => true
  | _ => false

/-! ## Headers (7.2) -/

structure Header where
  number : Nat
  kind : Kind
  /-- The number of its page, or 0 for none (7.2.6). -/
  page : Nat
  /-- Whether only the extension segments right behind it still need it (7.2.3). -/
  isDeferred : Bool := false
  /-- Which segments it needs, each with whether another one can still need it behind this one (7.2.4, 7.2.5). -/
  others : List (Nat × Bool) := []
  /-- Whether a later segment can need this one. -/
  isRetained : Bool := false
  /-- How many bytes its data have, or `none` where the data show it (7.2.7). -/
  length : Option Nat
deriving Repr, DecidableEq, Inhabited

/-- How many bytes the number of another segment has in a segment with this number (7.2.5). -/
def numberSize (own : Nat) : Nat := if own ≤ 256 then 1 else if own ≤ 65536 then 2 else 4

/-- A header (7.2.1). -/
def readHeader : Reader Header := do
  let number ← bits 32
  let flags ← bits 8
  let some kind := Kind.of? (flags % 64) | refuse "7.3"
  -- The short form has the count and up to five bits in one byte, and the long one the count in 29 bits and the others behind it.
  let short ← bits 3
  let (count, retained) ← match short with
    | 7 => do
      let count ← bits 29
      -- Each needs a byte at least, so no more of them are read than there are.
      if (← get).stop < count then ended
      -- The long form is for more of them than the short one can have.
      note "7.2.4" (count ≤ 4)
      let flags ← (List.range (count / 8 + 1)).mapM fun _ => bits 8
      pure (count, flags.flatMap fun byte => (List.range 8).map byte.testBit)
    | _ => do
      let flags ← bits 5
      if 4 < short then refuse "7.2.4"
      pure (short, (List.range 5).map flags.testBit)
  -- What no segment is behind has to be 0.
  note "7.2.4" ((retained.drop (count + 1)).any id)
  let numbers ← (List.range count).mapM fun _ => bits (8 * numberSize number)
  -- It needs only segments with lower numbers.
  if numbers.any (number ≤ ·) then refuse "7.2.5"
  let page ← bits (if flags.testBit 6 then 32 else 8)
  let length ← bits 32
  return { number, kind, page, isDeferred := flags.testBit 7, others := numbers.zip (retained.drop 1), isRetained := retained.headD false,
           length := if length = 2 ^ 32 - 1 then none else some length }

/-- The place behind the first of some bytes from a place on, or none. -/
def behind? (data : ByteArray) (sought : List UInt8) (stop : Nat) : (fuel i : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    if stop < i + sought.length then none
    else if (data.extract i (i + sought.length)).toList = sought then some (i + sought.length)
    else behind? data sought stop fuel (i + 1)

/-- How many bytes the data have of a generic region that doesn't say it (7.2.7): up to the end of what is coded, which looks as it does
nowhere else in that, and four bytes behind it, which say how many rows there are. The byte with the number 18 says which way it is coded.
Behind that one stand the places of adaptive pixels, which can look like such an end and are none. -/
def lengthOf? (data : ByteArray) (first stop : Nat) : Option Nat := do
  if stop < first + 18 then none
  let flags := (data[first + 17]?.getD 0).toNat
  let places := if flags.testBit 0 then 0 else 2 * adaptiveCount (flags / 2 % 4) (flags.testBit 4)
  let last ← behind? data (if flags.testBit 0 then [0, 0] else [0xFF, 0xAC]) stop stop (first + 18 + places)
  if stop < last + 4 then none
  return last + 4 - first

/-- A segment with the place of its data in the stream that it came from. -/
structure Segment where
  header : Header
  first : Nat
  stop : Nat
  data : ByteArray
  /-- What is wrong with its header. -/
  faults : List Fault := []
deriving Inhabited

/-- Whether it is a generic region with twelve adaptive pixels (7.4.6.2). -/
def Segment.isExtended (segment : Segment) : Bool :=
  let flags := (segment.data[segment.first + 17]?.getD 0).toNat
  segment.header.kind matches .region .generic _ && flags % 8 = 0 && flags.testBit 4

/-- The data of a segment whose header is read, which begin at a place. Only an immediate generic region can leave its length open. -/
def Header.segment (header : Header) (data : ByteArray) (first : Nat) (faults : List Fault := []) : Except Stop Segment := do
  let length ← match header.length, header.kind with
    | some length, _ => pure length
    | none, .region .generic (.immediate false) =>
      match lengthOf? data first data.size with
      | some length => pure length
      | none => throw (.wrong ⟨first, .dataEnd⟩)
    | none, _ => throw (.wrong ⟨first, .jbig2 "7.2.7"⟩)
  if data.size < first + length then throw (.wrong ⟨first, .dataEnd⟩)
  return { header, first, stop := first + length, data, faults }

/-- The segments from a place on, each header with its data behind it (D.1, D.3), up to the end of the data or the segment that says so. -/
def segmentsAt (data : ByteArray) : (fuel pos : Nat) → Except Stop (List Segment)
  | 0, _ => .ok []
  | fuel + 1, pos => do
    if data.size ≤ pos then return []
    let (header, s) ← readHeader { data, stop := data.size, pos := 8 * pos }
    let own ← header.segment data (s.pos / 8) s.faults
    if header.kind = .endOfFile then return [own]
    return own :: (← segmentsAt data fuel own.stop)

/-! ## Files (annex D) -/

/-- What a file begins with (D.4.1). -/
def signature : List Nat := [0x97, 0x4A, 0x42, 0x32, 0x0D, 0x0A, 0x1A, 0x0A]

/-- What the header of a file says (D.4). -/
structure FileHeader where
  /-- Whether the data of each segment are behind its header, and not all of them behind all headers. -/
  isSequential : Bool
  /-- How many pages there are, if it was known. -/
  pages : Option Nat
  /-- Whether some region has twelve adaptive pixels. -/
  isExtended : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- The header of a file (D.4). One more bit says whether a region has colors, which each such region says itself. -/
def readFileHeader : Reader FileHeader := do
  for byte in signature do
    if (← bits 8) ≠ byte then refuse "D.4.1"
  let flags ← bits 8
  note "D.4.2" (16 ≤ flags)
  let pages ← if flags.testBit 1 then pure none else some <$> bits 32
  return { isSequential := flags.testBit 0, pages, isExtended := flags.testBit 2 }

/-- The headers of a file that has all of them in front, each with what is wrong with it, up to the one that ends the file (D.2), and the
place behind them. -/
def headersAt (data : ByteArray) : (fuel pos : Nat) → Except Stop (List (Header × List Fault) × Nat)
  | 0, pos => .error (.wrong ⟨pos, .dataEnd⟩)
  | fuel + 1, pos => do
    let (header, s) ← readHeader { data, stop := data.size, pos := 8 * pos }
    if header.kind = .endOfFile then return ([(header, s.faults)], s.pos / 8)
    let (rest, last) ← headersAt data fuel (s.pos / 8)
    return ((header, s.faults) :: rest, last)

/-- The segments of a file (D.1, D.2), and what is wrong with it. Their numbers go up in both organizations, and nothing is behind the one
that ends the file (7.4.11). -/
def readFile (data : ByteArray) : Except Stop (FileHeader × List Segment × List Fault) := do
  let (header, s) ← readFileHeader { data, stop := data.size }
  let first := s.pos / 8
  let segments ←
    if header.isSequential then segmentsAt data (data.size + 1) first
    else do
      let (headers, first) ← headersAt data (data.size + 1) first
      let (_, all) ← headers.foldlM (init := (first, [])) fun (first, all) (header, faults) => do
        let own ← header.segment data first faults
        return (own.stop, own :: all)
      pure all.reverse
  let faults := (segments.zip (segments.drop 1)).filterMap fun (a, b) =>
    if b.header.number < a.header.number then some ⟨b.first, .jbig2 (if header.isSequential then "D.1" else "D.2")⟩ else none
  let last := (segments.getLast?.map (·.stop)).getD data.size
  let behind := if last < data.size then [⟨last, .jbig2 "7.4.11"⟩] else []
  return (header, segments, s.faults ++ faults ++ behind)

end Pdf.Jbig2
