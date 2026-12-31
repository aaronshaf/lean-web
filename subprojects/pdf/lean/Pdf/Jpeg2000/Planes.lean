import Pdf.Jbig2.Coder
import Pdf.Jpeg2000.Packet

/-!
# The bit-planes of a code-block (ITU-T T.800, annexes C and D)

A code-block has its coefficients bit by bit, from the highest one that isn't 0 in all of them down. Each bit-plane is gone through three times: first
for coefficients that are likely to be more than 0 now, then for those that were already, and last for all others. The arithmetic coder is that of
T.88 (annex C is annex E there), with nineteen contexts, which come from what the neighbors of a coefficient are.
-/

namespace Pdf.Jpeg2000

open Gen (Kind)

/-! ## What is known of a coefficient

A coefficient that becomes more than 0 says so to its eight neighbors, so that each has at hand what its contexts come from: how many of those beside
it are more than 0, of those above and below it, and of those at its corners, and how many of the first four are negative. -/

namespace Cell

def beside : UInt32 := 1
def above : UInt32 := 4
def corner : UInt32 := 0x10
def negativeBeside : UInt32 := 0x80
def negativeAbove : UInt32 := 0x200
/-- It is more than 0 (its significance state, D.3), and below 0. -/
def isMore : UInt32 := 0x800
def isNegative : UInt32 := 0x1000
/-- It had a bit in the first pass of this bit-plane. -/
def isDone : UInt32 := 0x2000
/-- It had a bit behind the first one that is 1. -/
def isRefined : UInt32 := 0x4000
/-- All three counts. -/
def counts : UInt32 := 127

end Cell

/-- The three counts of a cell. -/
def countsOf (cell : Nat) : Nat × Nat × Nat := (cell % 4, cell / 4 % 4, cell / 16 % 8)

/-- The context for a bit that can be the first 1 of a coefficient, by the kind of its sub-band (table D.1), for all counts. -/
def significance (kind : Kind) : ByteArray :=
  let isIn (count : Nat) (range : Nat × Nat) : Bool := range.1 ≤ count && count ≤ range.2
  ⟨(Array.range 128).map fun cell =>
    let (h, v, d) := countsOf cell
    let fits : Nat × ((Nat × Nat) × (Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat) × (Nat × Nat)) × ((Nat × Nat) × (Nat × Nat)) → Bool :=
      fun (_, (h1, v1, d1), (h2, v2, d2), (both, d3)) => match kind with
        | .LL | .LH => isIn h h1 && isIn v v1 && isIn d d1
        | .HL => isIn h h2 && isIn v v2 && isIn d d2
        | .HH => isIn (h + v) both && isIn d d3
    ((Gen.significance.find? fits).map (·.1.toUInt8)).getD 0⟩

/-- What two neighbors on both sides give together (table D.2), by how many there are, and how many of them are negative. -/
def contribution (count negative : Nat) : Int :=
  let own : Int × Int := match count, negative with
    | 0, _ => (0, 0)
    | 1, 0 => (1, 0)
    | 1, _ => (-1, 0)
    | _, 0 => (1, 1)
    | _, 1 => (1, -1)
    | _, _ => (-1, -1)
  ((Gen.contributions.find? fun (a, b, _) => (a, b) = own).map (·.2.2)).getD 0

/-- The context for a sign, and whether the decision is turned round (table D.3), as twice the one and the other. The counts of those beside and
above come first, and then how many of each are negative. -/
def signs : ByteArray := ⟨(Array.range 256).map fun own =>
  let (h, v) := (contribution (own % 4) (own / 16 % 4), contribution (own / 4 % 4) (own / 64))
  ((Gen.signs.find? fun (a, b, _) => a = h && b = v).map fun (_, _, label, turn) => (2 * label + turn).toUInt8).getD 0⟩

/-- The context for a further bit (table D.4): by the counts, and by whether there was one before. -/
def refinement : ByteArray := ⟨(Array.range 256).map fun own =>
  let (h, v, d) := countsOf own
  let sum := h + v + d
  ((Gen.refinement.find? fun (range, isFirst, _) => range.1 ≤ sum && sum ≤ range.2 && isFirst = (own < 128)).map (·.2.2.toUInt8)).getD 0⟩

/-- The contexts for four zeros at once, and for equal chances (D.3.4). -/
def runContext : Nat := 17
def uniformContext : Nat := 18

/-- The first state of all contexts (table D.7), each twice the number of its estimate. -/
def newContexts : ByteArray :=
  let own := Array.replicate 19 (2 * Gen.firstOther).toUInt8
  ⟨((own.setIfInBounds 0 (2 * Gen.firstZero).toUInt8).setIfInBounds runContext (2 * Gen.firstRun).toUInt8).setIfInBounds uniformContext
    (2 * Gen.firstUniform).toUInt8⟩

/-! ## The decoder of a block -/

/-- What is known of the coefficients, each row with a cell in front of it and one behind, and a row above and one below; and the registers of the
arithmetic coder (C.3.1). In a pass whose bits stand there as they are `c` has the last byte, and `ct` how many of its bits are left. -/
structure Scan where
  cells : Array UInt32
  /-- What each coefficient is so far, without its sign. -/
  values : Array Nat
  data : ByteArray := .empty
  stop : Nat := 0
  bp : Nat := 0
  c : UInt32 := 0
  a : UInt32 := 0x8000
  ct : Nat := 0
  contexts : ByteArray
  /-- Whether bits that are known were others (D.5). -/
  isWrong : Bool := false
deriving Inhabited

/-- INITDEC (C.3.5, Figure C.20) at the first byte of some data. The contexts stay as they are. -/
def Scan.start (s : Scan) (data : ByteArray) (first stop : Nat) : Scan :=
  let (bp, c, ct) := Jbig2.byteIn data stop first (Jbig2.byteAt data stop first <<< 16)
  { s with data, stop, bp, c := c <<< 7, ct := ct - 7, a := 0x8000 }

/-- The same for bits as they are. -/
def Scan.startRaw (s : Scan) (data : ByteArray) (first stop : Nat) : Scan := { s with data, stop, bp := first, c := 0, ct := 0 }

/-- What a decision leaves (C.3.2, Figures C.16 and C.17): the interval of the less probable one is the lower one, and where it is the larger one both
change their places. -/
@[inline] def Scan.exchange (s : Scan) (context : Nat) (own : UInt8) (isLower : Bool) (code interval : UInt32) : Bool × Scan :=
  let { cells, values, data, stop, bp, ct, contexts, isWrong, .. } := s
  let estimate := Jbig2.estimateOf own
  let isLess := isLower != decide (interval < estimate.qe)
  let (bp, c, a, ct) := Jbig2.renormalize data stop 16 bp code (if isLower then estimate.qe else interval) ct
  let next := if isLess then estimate.less else estimate.more
  let contexts := if inside : context < contexts.size then contexts.set context next inside else contexts
  (isLess != (own &&& 1 = 1), { cells, values, data, stop, bp, c, a, ct, contexts, isWrong })

/-- DECODE (C.3.2, Figures C.15 to C.17): one decision, in a context by its number. -/
def Scan.decision (s : Scan) (context : Nat) : Bool × Scan :=
  let own := s.contexts[context]?.getD 0
  let qe := (Jbig2.estimateOf own).qe
  let a := s.a - qe
  if s.c >>> 16 < qe then s.exchange context own true s.c a
  else
    let c := s.c - (qe <<< 16)
    if a &&& 0x8000 = 0 then s.exchange context own false c a else (own &&& 1 = 1, { s with c, a })

/-- A bit as it stands there (D.6). Behind a byte 0xFF one bit is there for nothing, and behind the data all are 1. -/
def Scan.rawBit (s : Scan) : Bool × Scan :=
  if s.ct = 0 then
    let byte := Jbig2.byteAt s.data s.stop s.bp
    let left := if s.c = 0xFF then 6 else 7
    (byte.toNat.testBit left, { s with c := byte, ct := left, bp := s.bp + 1 })
  else (s.c.toNat.testBit (s.ct - 1), { s with ct := s.ct - 1 })

/-- What does not change during a pass. -/
structure Pass where
  /-- How many cells a row has, with the two at its ends. -/
  stride : Nat
  labels : ByteArray
  isRaw : Bool := false
  /-- Whether nothing of the next four rows is looked at (D.7). -/
  isCausal : Bool
  /-- What a bit is worth in this bit-plane. -/
  one : Nat

@[inline] def Scan.cell (s : Scan) (i : Nat) : UInt32 := s.cells[i]?.getD 0

/-- Change a cell, with nobody else holding the array while it changes. -/
@[inline] def Scan.change (s : Scan) (i : Nat) (of : UInt32 → UInt32) : Scan :=
  let { cells, values, data, stop, bp, c, a, ct, contexts, isWrong } := s
  { cells := cells.modify i of, values, data, stop, bp, c, a, ct, contexts, isWrong }

/-- A coefficient that isn't 0 has a further bit. -/
@[inline] def Scan.refined (s : Scan) (i more : Nat) : Scan :=
  let { cells, values, data, stop, bp, c, a, ct, contexts, isWrong } := s
  { cells := cells.modify i (· ||| Cell.isRefined), values := if more = 0 then values else values.modify i (· + more)
    data, stop, bp, c, a, ct, contexts, isWrong }

/-- The coefficient at a place has its first 1: its sign follows (D.3.2, D-1, D-2), and its neighbors get to know of it. `row` is its row among the
four that are gone through together. -/
def becomeMore (pass : Pass) (s : Scan) (i row : Nat) : Scan :=
  let (isNegative, s) := if pass.isRaw then s.rawBit
    else
      let own := s.cell i
      let entry : UInt8 := signs[((own &&& (0xF : UInt32)) ||| ((own &&& (0x780 : UInt32)) >>> (3 : UInt32))).toNat]?.getD 0
      let (isOne, s) := s.decision (entry.toNat / 2)
      (isOne != (entry &&& 1 = 1), s)
  let { cells, values, data, stop, bp, c, a, ct, contexts, isWrong } := s
  let add (cells : Array UInt32) (i : Nat) (own : UInt32) : Array UInt32 := cells.modify i (· + own)
  let cells := cells.modify i (· ||| Cell.isMore ||| if isNegative then Cell.isNegative else 0)
  let beside := Cell.beside + if isNegative then Cell.negativeBeside else 0
  let above := Cell.above + if isNegative then Cell.negativeAbove else 0
  let cells := add (add cells (i - 1) beside) (i + 1) beside
  let below := i + pass.stride
  let cells := add (add (add cells (below - 1) Cell.corner) below above) (below + 1) Cell.corner
  let cells := if pass.isCausal && row = 0 then cells
    else
      let over := i - pass.stride
      add (add (add cells (over - 1) Cell.corner) over above) (over + 1) Cell.corner
  { cells, values := values.setIfInBounds i pass.one, data, stop, bp, c, a, ct, contexts, isWrong }

/-- The decision whether a coefficient has its first 1. -/
@[inline] def isFirst (pass : Pass) (s : Scan) (own : UInt32) : Bool × Scan :=
  if pass.isRaw then s.rawBit else s.decision (pass.labels[(own &&& Cell.counts).toNat]?.getD 0).toNat

/-- The first pass of a bit-plane (D.3.1): coefficients that are 0 so far and have a neighbor that isn't. -/
def propagate (pass : Pass) (s : Scan) (i row : Nat) : Scan :=
  let own := s.cell i
  if own &&& Cell.isMore = 0 && own &&& Cell.counts ≠ 0 then
    let (isOne, s) := isFirst pass s own
    let s := s.change i (· ||| Cell.isDone)
    if isOne then becomeMore pass s i row else s
  else s

/-- The second pass (D.3.3): a further bit of those that aren't 0, but for those that have become so in the first pass. -/
def refine (pass : Pass) (s : Scan) (i _row : Nat) : Scan :=
  let own := s.cell i
  if own &&& (Cell.isMore ||| Cell.isDone) = Cell.isMore then
    let (isOne, s) := if pass.isRaw then s.rawBit
      else s.decision (refinement[((own &&& Cell.counts) ||| ((own &&& Cell.isRefined) >>> (7 : UInt32))).toNat]?.getD 0).toNat
    s.refined i (if isOne then pass.one else 0)
  else s

/-- The third pass (D.3.4): everything that had no bit yet. -/
def clean (pass : Pass) (s : Scan) (i row : Nat) : Scan :=
  let own := s.cell i
  if own &&& (Cell.isMore ||| Cell.isDone) = 0 then
    let (isOne, s) := isFirst pass s own
    if isOne then becomeMore pass s i row else s
  else s.change i (· &&& (Cell.isDone ^^^ 0xFFFFFFFF))

/-- Four coefficients below each other in the third pass (table D.5). Where all of them have this pass and no neighbor that isn't 0, one decision can
say that they stay 0, and else two say which one is the first that doesn't. -/
def cleanColumn (pass : Pass) (s : Scan) (i rows : Nat) : Scan :=
  let idle : UInt32 := Cell.isMore ||| Cell.isDone ||| Cell.counts
  let isRun := rows = 4 && (s.cell i ||| s.cell (i + pass.stride) ||| s.cell (i + 2 * pass.stride) ||| s.cell (i + 3 * pass.stride)) &&& idle = 0
  if isRun then
    let (isAny, s) := s.decision runContext
    if isAny then
      let (high, s) := s.decision uniformContext
      let (low, s) := s.decision uniformContext
      let first := (if high then 2 else 0) + if low then 1 else 0
      let s := becomeMore pass s (i + first * pass.stride) first
      (3 - first).fold (init := s) fun k _ s => clean pass s (i + (first + 1 + k) * pass.stride) (first + 1 + k)
    else s
  else rows.fold (init := s) fun k _ s => clean pass s (i + k * pass.stride) k

/-- The order of a pass (D.1, Figure D.1): four rows at a time, and in these column by column from the left, each from the top. -/
@[inline] def scanned (pass : Pass) (high : Nat) (s : Scan) (column : Scan → (i rows : Nat) → Scan) : Scan :=
  (overUp high 4).fold (init := s) fun n _ s =>
    let rows := min 4 (high - 4 * n)
    (pass.stride - 2).fold (init := s) fun x _ s => column s ((4 * n + 1) * pass.stride + x + 1) rows

/-- One pass by its number: the first one is the third of its kind, and then all three follow each other (D.3). -/
def runPass (style : BlockStyle) (labels : ByteArray) (wide high planes : Nat) (s : Scan) (number : Nat) : Scan :=
  let one := 2 ^ (planes - 1 - (number + 2) / 3)
  let pass : Pass := { stride := wide + 2, labels, isRaw := isRaw style number, isCausal := style.isCausal, one }
  let s := if style.resets then { s with contexts := newContexts } else s
  match number % 3 with
  | 1 => scanned pass high s fun s i rows => rows.fold (init := s) fun k _ s => propagate pass s (i + k * pass.stride) k
  | 2 => scanned pass high s fun s i rows => rows.fold (init := s) fun k _ s => refine pass s (i + k * pass.stride) k
  | _ =>
    let s := scanned pass high s (cleanColumn pass)
    if style.hasSymbols then
      -- 1010 behind each bit-plane (D.5).
      [true, false, true, false].foldl (init := s) fun s expected =>
        let (own, s) := s.decision uniformContext
        { s with isWrong := s.isWrong || own != expected }
    else s

/-- The bytes of a piece of data, and from which to which place they go. -/
def Codeword.bytes (word : Codeword) (data : ByteArray) : ByteArray × Nat × Nat :=
  if word.places.size = 1 then (data, word.places[0]?.getD (0, 0))
  else
    let all := word.places.foldl (init := ByteArray.empty) fun all (first, stop) => all ++ data.extract first stop
    (all, 0, all.size)

/-- What the passes of a block give: the coefficients row by row, without their signs, but with how many of the lowest bits of each aren't known. -/
structure Decoded where
  scan : Scan
  wide : Nat
  /-- How many bit-planes the last pass left below itself, and whether that was a first pass, in which only some coefficients had a bit. -/
  below : Nat
  isPartial : Bool

/-- All passes of a block, whose highest bit-plane is one of `planes` (D.3, D.4, D.6). There is an end of the data where one is said, and there both
coders begin anew. -/
def decodeBlock (style : BlockStyle) (kind : Kind) (data : ByteArray) (planes : Nat) (block : Block) : Decoded :=
  let (wide, high) := (block.area.width, block.area.height)
  let size := (wide + 2) * (high + 2)
  let labels := significance kind
  let new : Scan := { cells := .replicate size 0, values := .replicate size 0, contexts := newContexts }
  let (scan, count) := block.words.foldl (init := (new, 0)) fun (s, first) word =>
    let (own, start, stop) := word.bytes data
    let s := if isRaw style first then s.startRaw own start stop else s.start own start stop
    -- No pass goes below the lowest bit.
    let count := min word.passes ((3 * planes - 2) - first)
    (count.fold (init := s) fun k _ s => runPass style labels wide high planes s (first + k), first + word.passes)
  let last := min count (3 * planes - 2) - 1
  { scan, wide, below := planes - 1 - (last + 2) / 3, isPartial := last % 3 = 1 }

namespace Decoded

/-- The coefficient in a column and a row: what is known of it, how many bits below aren't, and whether it is negative. -/
@[inline] def at_ (own : Decoded) (x y : Nat) : Nat × Nat × Bool :=
  let i := (y + 1) * (own.wide + 2) + x + 1
  let cell := own.scan.cell i
  let isKnown := !own.isPartial || cell &&& Cell.isDone ≠ 0
  (own.scan.values[i]?.getD 0, if isKnown then own.below else own.below + 1, cell &&& Cell.isNegative ≠ 0)

end Decoded

end Pdf.Jpeg2000
