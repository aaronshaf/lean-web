import Pdf.Jbig2.Encode
import Pdf.Jpeg2000.Decode

/-!
# Writing JPEG 2000 (ITU-T T.800, the other way of annexes B to H)

An encoder for the tests: it writes every way of coding that the decoder reads, with nothing that chooses the best one. What the text leaves to whoever
encodes is given to it.
-/

namespace Pdf.Jpeg2000.Encode

open Gen (Kind Marker)

/-! ## The passes of a block (D.1 to D.7) -/

/-- Data of some passes in one piece, and for each pass how many bytes a decoder needs at most to read up to its end (D.4.3): what the coder has given, and
what its registers hold. -/
structure Word where
  data : ByteArray
  needs : Array Nat
deriving Inhabited

/-- What an encoder of a block knows: the coefficients without their signs, what the decoder knows of them so far, and the coder that writes. -/
structure Scan where
  cells : Array UInt32
  values : Array Nat
  isNegative : Array Bool
  coder : Jbig2.Encode.Coder
  /-- The bits of a pass that has them as they are, the first one first. -/
  raw : Array Bool := #[]
  /-- The data of each piece that has ended, how many passes are in it, and how many bytes each of these needs at most. -/
  words : Array Word := #[]
  /-- What the passes of the piece that is open need, one after the other. -/
  needs : Array Nat := #[]
deriving Inhabited

def put (pass : Pass) (s : Scan) (context : Nat) (own : Bool) : Scan :=
  if pass.isRaw then { s with raw := s.raw.push own } else { s with coder := Jbig2.Encode.decision s.coder context own }

@[inline] def Scan.cell (s : Scan) (i : Nat) : UInt32 := s.cells[i]?.getD 0
@[inline] def Scan.hasBit (s : Scan) (pass : Pass) (i : Nat) : Bool := (s.values[i]?.getD 0 / pass.one) % 2 = 1

/-- The sign of a coefficient that isn't 0 any more, and what its neighbors know of it then (D.3.2). -/
def becomeMore (pass : Pass) (s : Scan) (i row : Nat) : Scan :=
  let isNegative := s.isNegative[i]?.getD false
  let s := if pass.isRaw then put pass s 0 isNegative
    else
      let own := s.cell i
      let entry : UInt8 := signs[((own &&& (0xF : UInt32)) ||| ((own &&& (0x780 : UInt32)) >>> (3 : UInt32))).toNat]?.getD 0
      put pass s (entry.toNat / 2) (isNegative != (entry &&& 1 = 1))
  let add (cells : Array UInt32) (at_ : Nat × UInt32) : Array UInt32 := cells.modify at_.1 (· + at_.2)
  let beside := Cell.beside + if isNegative then Cell.negativeBeside else 0
  let above := Cell.above + if isNegative then Cell.negativeAbove else 0
  let (over, below) := (i - pass.stride, i + pass.stride)
  let upper := if pass.isCausal && row = 0 then [] else [(over - 1, Cell.corner), (over, above), (over + 1, Cell.corner)]
  let cells := s.cells.modify i (· ||| Cell.isMore ||| if isNegative then Cell.isNegative else 0)
  { s with cells := ([(i - 1, beside), (i + 1, beside), (below - 1, Cell.corner), (below, above), (below + 1, Cell.corner)] ++ upper).foldl add cells }

def first (pass : Pass) (s : Scan) (i row : Nat) : Scan :=
  let isOne := s.hasBit pass i
  let s := put pass s (pass.labels[(s.cell i &&& Cell.counts).toNat]?.getD 0).toNat isOne
  if isOne then becomeMore pass s i row else s

def propagate (pass : Pass) (s : Scan) (i row : Nat) : Scan :=
  let own := s.cell i
  if own &&& Cell.isMore = 0 && own &&& Cell.counts ≠ 0 then
    let s := first pass s i row
    { s with cells := s.cells.modify i (· ||| Cell.isDone) }
  else s

def refine (pass : Pass) (s : Scan) (i _row : Nat) : Scan :=
  let own := s.cell i
  if own &&& (Cell.isMore ||| Cell.isDone) = Cell.isMore then
    let context := (refinement[((own &&& Cell.counts) ||| ((own &&& Cell.isRefined) >>> (7 : UInt32))).toNat]?.getD 0).toNat
    let s := put pass s context (s.hasBit pass i)
    { s with cells := s.cells.modify i (· ||| Cell.isRefined) }
  else s

def clean (pass : Pass) (s : Scan) (i row : Nat) : Scan :=
  if s.cell i &&& (Cell.isMore ||| Cell.isDone) = 0 then first pass s i row
  else { s with cells := s.cells.modify i (· &&& (Cell.isDone ^^^ 0xFFFFFFFF)) }

def cleanColumn (pass : Pass) (s : Scan) (i rows : Nat) : Scan :=
  let idle : UInt32 := Cell.isMore ||| Cell.isDone ||| Cell.counts
  let isRun := rows = 4 && (List.range 4).all fun k => s.cell (i + k * pass.stride) &&& idle = 0
  if isRun then
    match (List.range 4).find? fun k => s.hasBit pass (i + k * pass.stride) with
    | none => put pass s runContext false
    | some k =>
      let s := put pass (put pass (put pass s runContext true) uniformContext (2 ≤ k)) uniformContext (k % 2 = 1)
      let s := becomeMore pass s (i + k * pass.stride) k
      ((List.range 4).drop (k + 1)).foldl (init := s) fun s k => clean pass s (i + k * pass.stride) k
  else (List.range rows).foldl (init := s) fun s k => clean pass s (i + k * pass.stride) k

/-- The bits of a pass as bytes (D.6): behind a byte 0xFF the first bit is 0, and what is left of the last byte is 0 and 1 in turn, as it has to be where
an end can be foreseen. No data end with 0xFF. -/
def packed (bits : Array Bool) : ByteArray :=
  let rec go : (fuel i : Nat) → (last : UInt8) → ByteArray → ByteArray
    | 0, _, _, out => out
    | fuel + 1, i, last, out =>
      if bits.size ≤ i then (if last = 0xFF then out.push 0x2A else out)
      else
        let count := if last = 0xFF then 7 else 8
        let byte := count.fold (init := 0) fun k _ value => 2 * value + (if bits[i + k]?.getD ((i + k - bits.size) % 2 = 1) then 1 else 0)
        go fuel (i + count) byte.toUInt8 (out.push byte.toUInt8)
  go (bits.size + 2) 0 0 .empty

/-- The bytes of the arithmetic coder without the marker that T.88 has behind them (C.2.9), which a decoder makes itself (D.4.1). -/
def flushed (coder : Jbig2.Encode.Coder) : ByteArray :=
  let own := Jbig2.Encode.finish coder
  own.extract 0 (own.size - 2)

/-- The end that can be foreseen (D.4.2). -/
def predictable (coder : Jbig2.Encode.Coder) : ByteArray :=
  let rec push : (fuel : Nat) → (left : Int) → Jbig2.Encode.Coder → Jbig2.Encode.Coder
    | 0, _, coder => coder
    | fuel + 1, left, coder =>
      if left ≤ 0 then coder
      else
        let coder := Jbig2.Encode.byteOut { coder with c := coder.c <<< UInt32.ofNat coder.ct, ct := 0 }
        push fuel (left - coder.ct) coder
  let coder := push 8 (12 - coder.ct) coder
  if coder.b = 0xFF || !coder.hasBegun then coder.output else coder.output.push coder.b

/-- One pass by its number, and the end of the data where one is. -/
def runPass (style : BlockStyle) (labels : ByteArray) (wide high planes count : Nat) (s : Scan) (number : Nat) : Scan :=
  let pass : Pass :=
    { stride := wide + 2, labels, isRaw := isRaw style number, isCausal := style.isCausal, one := 2 ^ (planes - 1 - (number + 2) / 3) }
  let s := if style.resets then { s with coder := { s.coder with contexts := newContexts } } else s
  let all (step : Pass → Scan → (i row : Nat) → Scan) (s : Scan) (i rows : Nat) : Scan :=
    (List.range rows).foldl (init := s) fun s k => step pass s (i + k * pass.stride) k
  let column := match number % 3 with
    | 1 => all propagate
    | 2 => all refine
    | _ => cleanColumn pass
  let s := (List.range (overUp high 4)).foldl (init := s) fun s n =>
    (List.range wide).foldl (init := s) fun s x => column s ((4 * n + 1) * pass.stride + x + 1) (min 4 (high - 4 * n))
  let s := if number % 3 = 0 && style.hasSymbols then [true, false, true, false].foldl (init := s) fun s own => put pass s uniformContext own else s
  let s := { s with needs := s.needs.push (if pass.isRaw then s.raw.size / 7 + 2 else s.coder.output.size + 5) }
  if isLast style number || number + 1 = count then
    let data := if pass.isRaw then packed s.raw else if style.isPredictable then predictable s.coder else flushed s.coder
    { s with words := s.words.push { data, needs := s.needs }, needs := #[], raw := #[], coder := Jbig2.Encode.start s.coder.contexts }
  else s

/-- A block: how many of its bit-planes aren't only 0s, and its data in their pieces. Fewer passes than there are can be asked for. -/
def block (style : BlockStyle) (kind : Kind) (wide high : Nat) (values : Array Int) (most : Nat) : Nat × Array Word :=
  let planes := (values.foldl (init := 0) fun all (own : Int) => max all own.natAbs).log2 + 1
  if values.all (· = 0) then (0, #[])
  else
    let size := (wide + 2) * (high + 2)
    let of {α : Type} (own : Int → α) (none : α) : Array α := (Array.range size).map fun i =>
      let (x, y) := (i % (wide + 2), i / (wide + 2))
      if x = 0 || y = 0 || wide < x || high < y then none else own (values[(y - 1) * wide + x - 1]?.getD 0)
    let count := min most (3 * planes - 2)
    let new : Scan :=
      { cells := .replicate size 0, values := of Int.natAbs 0, isNegative := of (· < 0) false, coder := Jbig2.Encode.start newContexts }
    (planes, ((List.range count).foldl (runPass style (significance kind) wide high planes count) new).words)

/-! ## Headers of packets (B.10) -/

/-- Bits that become bytes (B.10.1). -/
structure Bits where
  output : ByteArray := .empty
  byte : Nat := 0
  count : Nat := 0
deriving Inhabited

def Bits.room (b : Bits) : Nat := if b.output.size ≠ 0 && b.output[b.output.size - 1]? = some 0xFF then 7 else 8

def Bits.push (b : Bits) (own : Bool) : Bits :=
  let byte := 2 * b.byte + if own then 1 else 0
  if b.count + 1 = b.room then { output := b.output.push byte.toUInt8 } else { b with byte, count := b.count + 1 }

/-- A number with so many bits. -/
def Bits.number (b : Bits) (value count : Nat) : Bits := count.fold (init := b) fun i _ b => b.push (value.testBit (count - 1 - i))

/-- The header as bytes, whose last one isn't 0xFF. -/
def Bits.finish (b : Bits) : ByteArray :=
  let b := if b.count = 0 && b.room = 8 then b else (List.range (b.room - b.count)).foldl (init := b) fun b _ => if b.count = 0 && b.room = 8 then b else b.push false
  b.output

/-- A tag tree with all its numbers, and what a decoder knows of them (B.10.2). -/
structure Tree where
  known : Jpeg2000.Tree
  values : Array Nat
deriving Inhabited

def Tree.new (wide high : Nat) (values : Array Nat) : Tree :=
  let known := Jpeg2000.Tree.new wide high
  let all := known.levels.size.fold (init := values) fun k _ all =>
    if k = 0 then all
    else
      let (first, own) := known.levels[k - 1]?.getD (0, 0)
      let (next, _) := known.levels[k]?.getD (0, 0)
      let last := known.levels[k + 1]?.elim known.nodes.size (·.1)
      let across := overUp own 2
      all ++ ((List.range (last - next)).map fun i =>
        let (x, y) := (i % across, i / across)
        let below := [(2 * x, 2 * y), (2 * x + 1, 2 * y), (2 * x, 2 * y + 1), (2 * x + 1, 2 * y + 1)].filterMap fun (x, y) =>
          let at_ := first + y * own + x
          if x < own && at_ < next then all[at_]? else none
        below.foldl min (below.headD 0)).toArray
  { known, values := all }

/-- What a decoder needs to know of a block, up to `most`. -/
def Tree.write (tree : Tree) (b : Bits) (x y most : Nat) : Tree × Bits :=
  let count := tree.known.levels.size
  let (nodes, _, b) := count.fold (init := (tree.known.nodes, 0, b)) fun i _ (nodes, low, b) =>
    let level := count - 1 - i
    let (first, wide) := tree.known.levels[level]?.getD (0, 0)
    let at_ := first + (y / 2 ^ level) * wide + x / 2 ^ level
    let own := nodes[at_]?.getD 0
    let value := tree.values[at_]?.getD 0
    let start := max low (own / 2)
    if own % 2 = 1 then (nodes, own / 2, b)
    else
      let ends := min most value
      let b := (List.range (ends - start)).foldl (init := b) fun b _ => b.push false
      let isKnown := value < most
      let b := if isKnown then b.push true else b
      (nodes.setIfInBounds at_ (2 * max start ends + if isKnown then 1 else 0), max start ends, b)
  ({ tree with known := { tree.known with nodes } }, b)

/-- The word for a number of passes (table B.4). -/
def Bits.passes (b : Bits) (count : Nat) : Bits :=
  match Gen.passes.find? fun (first, last, _) => first ≤ count && count ≤ last with
  | some (first, _, length, own, rest) => (b.number own length).number (count - first) rest
  | none => b

end Pdf.Jpeg2000.Encode
