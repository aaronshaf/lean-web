import Pdf.Fault
import Pdf.Itu.Gen.Jbig2

/-!
# The bits of JBIG2 (ITU-T T.88, annexes A and E, and 5.4)

A segment has its values in one of two ways: as words of a table (`Pdf.Jbig2.Huffman`), or as decisions of the arithmetic coder that is
here, which learns from each decision how probable the next one is where the same stands around it.
-/

namespace Pdf.Jbig2

/-! ## Contexts (E.1, A.1) -/

/-- What a context is for, which T.88 has as letters in front of its bits. -/
inductive Label where
  | generic
  | refinement
  | aggregate
  | classHeight
  | nextS
  | stripT
  | width
  | export
  | firstS
  | instanceT
  | refinedHeight
  | refinedWidth
  | refinedX
  | refinedY
  | isRefined
  | symbol
deriving Repr, DecidableEq, Inhabited

namespace Label

/-- Those for whole numbers, each with 512 contexts (A.2). -/
def integers : List Label :=
  [aggregate, classHeight, nextS, stripT, width, «export», firstS, instanceT, refinedHeight, refinedWidth, refinedX, refinedY, isRefined]

/-- How many contexts of pictures there are, which a symbol dictionary can hand on (E.3.8): of 16 pixels at most, and of 13. -/
def ofPictures : Nat := 2 ^ 16 + 2 ^ 13

/-- Where the contexts of a label begin among all of them. Those of symbols are the last ones, since how many there are depends on the
segment (A.3). -/
def base : Label → Nat
  | generic => 0
  | refinement => 2 ^ 16
  | symbol => ofPictures + 13 * 2 ^ 9
  | label => ofPictures + integers.idxOf label * 2 ^ 9

def size : Label → Nat
  | generic => 2 ^ 16
  | refinement => 2 ^ 13
  | symbol => 0
  | _ => 2 ^ 9

/-- spec 070 FR6: no two labels share a context (A.2), and those of symbols are behind all others. -/
theorem labels_are_apart : ∀ a ∈ generic :: refinement :: symbol :: integers, ∀ b ∈ generic :: refinement :: symbol :: integers,
    a = b ∨ a.base + a.size ≤ b.base ∨ b.base + b.size ≤ a.base := by decide +kernel

end Label

/-- New contexts, with room for the numbers of symbols of a length: 0 is the first estimate, for which 0 is more probable (E.3.7). -/
def newContexts (symbolBits : Nat) : ByteArray := ⟨Array.replicate (Label.symbol.base + 2 ^ symbolBits) 0⟩

/-! ## Estimates (table E.1) -/

/-- A context holds as a byte twice the index of its estimate, with the more probable decision behind it. This is what follows from it. -/
structure Estimate where
  /-- How much of the interval belongs to the less probable decision. -/
  qe : UInt32
  /-- The byte after a renormalization by the more probable one, and by the other one. -/
  more : UInt8
  less : UInt8
deriving Repr, DecidableEq, Inhabited

def estimates : Array Estimate :=
  (Gen.estimates.flatMap fun (qe, more, less, isSwitched) => [0, 1].map fun mps =>
    { qe := UInt32.ofNat qe, more := UInt8.ofNat (2 * more + mps)
      less := UInt8.ofNat (2 * less + if isSwitched then 1 - mps else mps) }).toArray

/-- spec 070 FR6: an estimate leads only to others of the table (E.2.5). -/
theorem estimates_lead_to_others :
    estimates.all (fun e => e.more.toNat < estimates.size && e.less.toNat < estimates.size) = true := by decide +kernel

def estimateOf (own : UInt8) : Estimate := estimates[own.toNat]?.getD default

/-! ## Reading -/

/-- Where the reader of a segment is. -/
structure State where
  data : ByteArray
  /-- The place behind the last byte that belongs to the segment. -/
  stop : Nat
  /-- The next bit, for what isn't coded by the arithmetic coder. -/
  pos : Nat := 0
  /-- The place behind the last byte that belongs to the arithmetic coder. -/
  last : Nat := 0
  /-- The registers of the arithmetic coder (E.3.1): the byte that it is at, the code, the interval, and how many bits it has left. -/
  bp : Nat := 0
  c : UInt32 := 0
  a : UInt32 := 0x8000
  ct : Nat := 0
  contexts : ByteArray := .empty
  /-- How many pixels, symbols and other things may still come. Behind its data the coder gives 1s for ever, so nothing else would end what
  says that it has very many of them. -/
  left : Nat := 2 ^ 30
  /-- What is wrong and leaves nothing open, the last one in front. -/
  faults : List Fault := []

abbrev Reader := StateT State (Except Stop)

/-- The data are over before they are done. -/
def ended {α : Type} : Reader α := fun s => .error (.wrong ⟨s.pos / 8, .dataEnd⟩)

/-- What stands where the reader is can't be, by a section of T.88, and what is meant is open. What a decoder does then is its own (6.1):
this one stops. -/
def refuse {α : Type} (part : String) : Reader α := fun s => .error (.wrong ⟨s.pos / 8, .jbig2 part⟩)

/-- What stands there can't be, but what is meant is clear: the reader says so and goes on. -/
def note (part : String) (isWrong : Bool := true) : Reader Unit :=
  if isWrong then modify fun s => { s with faults := ⟨s.pos / 8, .jbig2 part⟩ :: s.faults } else pure ()

/-- Some pixels, symbols or other things that are about to be decoded. -/
def spend (count : Nat) : Reader Unit := fun s =>
  if count ≤ s.left then .ok ((), { s with left := s.left - count }) else .error (.limit "decoded data")

/-- Some bits as a number, the first one the highest (5.4.1, 5.4.2). -/
def bits (count : Nat) : Reader Nat := fun s =>
  if s.pos + count ≤ 8 * s.stop then
    .ok (count.fold (init := 0) fun i _ value =>
      2 * value + (if (s.data[(s.pos + i) / 8]?.getD 0).toNat.testBit (7 - (s.pos + i) % 8) then 1 else 0), { s with pos := s.pos + count })
  else .error (.wrong ⟨s.pos / 8, .dataEnd⟩)

/-- A number of some bytes, which has a sign (5.4.4). -/
def signed (bytes : Nat) : Reader Int := do
  let value ← bits (8 * bytes)
  return if 2 * value < 2 ^ (8 * bytes) then value else (value : Int) - 2 ^ (8 * bytes)

/-- Leave what is left of the last byte that was read. -/
def align : Reader Unit := modify fun s => { s with pos := (s.pos + 7) / 8 * 8 }

/-! ## The decoder (E.3) -/

/-- A byte of the data. Behind them it is as if the marker stood there that ends them, so that there are 1s as long as anybody asks. -/
def byteAt (data : ByteArray) (stop i : Nat) : UInt32 := if i < stop then (data[i]?.getD 0xFF).toUInt32 else 0xFF

/-- BYTEIN (E.3.4, Figure E.19): the place, the code, and how many bits there are. -/
def byteIn (data : ByteArray) (stop bp : Nat) (c : UInt32) : Nat × UInt32 × Nat :=
  if byteAt data stop bp = 0xFF then
    let next := byteAt data stop (bp + 1)
    if 0x8F < next then (bp, c + 0xFF00, 8) else (bp + 1, c + (next <<< 9), 7)
  else (bp + 1, c + (byteAt data stop (bp + 1) <<< 8), 8)

/-- INITDEC (E.3.5, Figure E.20), at the byte where the reader is, for the bytes up to `last`. The contexts stay as they are. -/
def startCoder (last : Nat) : Reader Unit := modify fun s =>
  let first := (s.pos + 7) / 8
  let (bp, c, ct) := byteIn s.data last first (byteAt s.data last first <<< 16)
  { s with last, bp, c := c <<< 7, ct := ct - 7, a := 0x8000, pos := 8 * first }

/-- RENORMD (E.3.3, Figure E.18). An estimate is 1 at least, so fifteen times are enough. -/
def renormalize (data : ByteArray) (stop : Nat) : (fuel bp : Nat) → (c a : UInt32) → (ct : Nat) → Nat × UInt32 × UInt32 × Nat
  | 0, bp, c, a, ct => (bp, c, a, ct)
  | fuel + 1, bp, c, a, ct =>
    let (bp, c, ct) := if ct = 0 then byteIn data stop bp c else (bp, c, ct)
    let (c, a, ct) := (c <<< 1, a <<< 1, ct - 1)
    if a &&& 0x8000 = 0 then renormalize data stop fuel bp c a ct else (bp, c, a, ct)

/-- DECODE (E.3.2, Figures E.15 to E.17): one decision, in a context by its number. -/
def decision (context : Nat) : Reader Bool := fun ⟨data, stop, pos, last, bp, c, a, ct, contexts, left, faults⟩ =>
  if inside : context < contexts.size then
    let own := contexts[context]
    let estimate := estimateOf own
    let isMore := own &&& 1 = 1
    let qe := estimate.qe
    let a := a - qe
    -- The interval of the less probable decision is the lower one, and where it is the larger one both change their places.
    let exchange (isLower : Bool) (c a : UInt32) (contexts : ByteArray) (inside : context < contexts.size) : Except Stop (Bool × State) :=
      let isLess := isLower != decide (a < qe)
      let (bp, c, a, ct) := renormalize data last 16 bp c (if isLower then qe else a) ct
      let contexts := contexts.set context (if isLess then estimate.less else estimate.more) inside
      .ok (isLess != isMore, ⟨data, stop, pos, last, bp, c, a, ct, contexts, left, faults⟩)
    if c >>> 16 < qe then exchange true c a contexts inside
    else
      let c := c - (qe <<< 16)
      if a &&& 0x8000 = 0 then exchange false c a contexts inside
      else .ok (isMore, ⟨data, stop, pos, last, bp, c, a, ct, contexts, left, faults⟩)
  else .error (.wrong ⟨bp, .jbig2 "E.1"⟩)

/-! ## Whole numbers (annex A) -/

/-- A decision of a number, by those before it: the last eight of them behind a 1 (A.2). -/
def digit (label : Label) (before : Nat) : Reader (Bool × Nat) := do
  let own ← decision (label.base + before)
  let next := 2 * before + (if own then 1 else 0)
  return (own, if before < 256 then next else next % 512 ||| 256)

def digits (label : Label) : (count before value : Nat) → Reader Nat
  | 0, _, value => return value
  | count + 1, before, value => do
    let (own, before) ← digit label before
    digits label count before (2 * value + if own then 1 else 0)

/-- Which range a number is in, one decision for each that it isn't, and the number in it (Figure A.1, table A.1). -/
def rangeOf (label : Label) : (ranges : List (Nat × Nat)) → (before : Nat) → Reader Nat
  | [], _ => refuse "A.2"
  | [(least, count)], before => return least + (← digits label count before 0)
  | (least, count) :: rest, before => do
    let (isFurther, before) ← digit label before
    if isFurther then rangeOf label rest before else return least + (← digits label count before 0)

/-- A number, or `none` for the value that is none, whose sign says that it is below 0 where it is 0 (A.2). -/
def integer (label : Label) : Reader (Option Int) := do
  let (isNegative, before) ← digit label 1
  let value ← rangeOf label Gen.integers before
  return if !isNegative then some value else if value = 0 then none else some (-value)

/-- The number of a symbol, which has so many bits (A.3). -/
def symbolNumber (length : Nat) : Reader Nat := do
  let all ← length.foldM (init := 1) fun _ _ before => return 2 * before + (if ← decision (Label.symbol.base + before) then 1 else 0)
  return all - 2 ^ length

end Pdf.Jbig2
