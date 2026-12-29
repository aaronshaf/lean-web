import Compression.Gen.Zstd.Tables
import Compression.Zstd.Backward
import Compression.Zstd.Error

/-!
# Finite State Entropy (RFC 8878 §4.1)

"Two types of entropy encoding are used by the Zstandard format: FSE and Huffman coding. Huffman is used to compress literals, while FSE
is used for all other symbols (Literals_Length_Code, Match_Length_Code, and offset codes) and to compress Huffman headers" (§4).

"FSE decoding involves a decoding table that has a power-of-2 size and contains three elements: Symbol, Num_Bits, and Baseline.
The base 2 logarithm of the table size is its Accuracy_Log. An FSE state value represents an index in this table."
-/

namespace Compression.Zstd

/-! ## The description of a table (§4.1.1) -/

/-- A value from 0 to `most`: "presuming an Accuracy_Log of 8, and presuming 100 probabilities points have already been distributed, the
decoder may read any value from 0 to (256 - 100 + 1) == 157, inclusive. Therefore, it must read log_(2)sup(157) == 8 bits" (§4.1.1). "Small values use 1 fewer bit. For example, presuming values from 0 to 157, inclusive, are
possible, 255 - 157 = 98 values are remaining in an 8-bit field. The first 98 values (hence, from 0 to 97) use only 7 bits, and
values from 98 to 157 use 8 bits." -/
def readValue (most : Nat) : Reader Error Nat := fun data pos =>
  let bits := most.log2 + 1
  let small := 1 <<< bits - 1 - most
  match (Reader.number (bits - 1) data pos : Read Error Nat) with
  | .ok low mid =>
    if low < small then .ok low mid
    else match (Reader.number 1 data mid : Read Error Nat) with
      | .ok high pos => .ok (if high = 0 then low else low + 1 <<< (bits - 1) - small) pos
      | .needsInput => .needsInput
      | .error e => .error e
  | .needsInput => .needsInput
  | .error e => .error e

/-- The probabilities of the symbols, after those in `found`, when `left` points are still to be given out: "The probability is
obtained from Value Decoded using the formula P = Value - 1. This means the value 0 becomes the negative probability -1. This is
a special probability that means "less than 1". […] For the purpose of calculating total allocated probability points, it counts
as 1." There may be `room` more symbols. "When a symbol has a probability of zero, it is followed by a 2-bit repeat flag. This
repeat flag tells how many probabilities of zeroes follow the current one. It provides a number ranging from 0 to 3. If it is a 3,
another 2-bit repeat flag follows, and so on": the next `zeros` symbols have none, and with `again` a flag follows them. -/
def readPoints : (room left zeros : Nat) → (again : Bool) → (found : Array Int) → Reader Error (Array Int)
  | 0, left, _, _, found => if left = 0 then pure found else .fail .distribution
  | room + 1, left, zeros + 1, again, found => readPoints room left zeros again (found.push 0)
  | room + 1, left, 0, again, found => do
    match ← (if again then .number 2 else pure 0 : Reader Error Nat) with
    | zeros + 1 => readPoints room left zeros (zeros + 1 = 3) (found.push 0)
    | 0 =>
      if left = 0 then pure found
      else match ← readValue (left + 1) with
        | 0 => readPoints room (left - 1) 0 false (found.push (-1))
        | 1 => readPoints room left 0 true (found.push 0)
        | value + 2 => readPoints room (left - (value + 1)) 0 false (found.push (value + 1))

/-- What describes a table. -/
structure Distribution where
  /-- Accuracy_Log. -/
  log : Nat
  /-- The probability of each symbol from 0 on. -/
  points : Array Int
deriving Repr, DecidableEq

/-- What describes a table, for at most `symbols` symbols, of which `fewest` have a probability at least. "If low4bits designates the lowest 4 bits of the first byte, then Accuracy_Log = low4bits + 5." "The bitstream consumes a
round number of bytes." -/
def readDistribution (mostLog symbols fewest : Nat) : Reader Error Distribution := do
  let log := (← .number Gen.Zstd.low4bits.count) + Gen.Zstd.leastLog
  if mostLog < log then .fail .accuracy
  else
    let points ← readPoints symbols (1 <<< log) 0 false #[]
    .align
    if (points.filter (· ≠ 0)).size < fewest then .fail .distribution else pure { log, points }

/-! ## The decoding table (§4.1.1) -/

/-- What a state decodes to, and how the next one is found: "the decoder should consume Num_Bits bits from the stream as a
little-endian value and add it to Baseline". -/
structure Cell where
  symbol : Nat
  bits : Nat
  base : Nat
deriving Repr, DecidableEq, Inhabited

structure Table where
  log : Nat
  cells : Array Cell
deriving Repr, DecidableEq, Inhabited

/-- The position after this one: "Each successor position follows this rule: position += (tableSize >> 1) + (tableSize >> 3) + 3;
position &= tableSize - 1; A position is skipped if it is already occupied by a "less than 1" probability symbol", which
are the ones from `free` on. `fuel` is more than there are positions. -/
def nextFree (size free : Nat) : (fuel position : Nat) → Nat
  | 0, position => position
  | fuel + 1, position =>
    let position := Gen.Zstd.nextPosition size position
    if position < free then position else nextFree size free fuel position

/-- "[E]ach symbol gets allocated as many cells as its probability": `count` cells for a symbol, from a position on. -/
def spreadSymbol (size free symbol : Nat) : (count position : Nat) → (cells : Array Nat) → Nat × Array Nat
  | 0, position, cells => (position, cells)
  | count + 1, position, cells =>
    spreadSymbol size free symbol count (nextFree size free size position) (cells.set! position symbol)

/-- "All remaining symbols are allocated in their natural order. Starting from symbol 0 and table position 0 […] Position does
not reset between symbols". -/
def spread (size free : Nat) : (points : List Int) → (symbol position : Nat) → (cells : Array Nat) → Array Nat
  | [], _, _, cells => cells
  | p :: points, symbol, position, cells =>
    let (position, cells) := spreadSymbol size free symbol p.toNat position cells
    spread size free points (symbol + 1) position cells

/-- "Symbols are scanned in their natural order for "less than 1" probabilities as described above. Symbols with this
probability are being attributed a single cell, starting from the end of the table and retreating." Gives the first cell that is
taken, too. -/
def placeLow : (points : List Int) → (symbol free : Nat) → (cells : Array Nat) → Nat × Array Nat
  | [], _, free, cells => (free, cells)
  | p :: points, symbol, free, cells =>
    if p = -1 then placeLow points (symbol + 1) (free - 1) (cells.set! (free - 1) symbol)
    else placeLow points (symbol + 1) free cells

/-- The numbers of bits and the baselines, for the states in their order. A symbol with the probability `p` has the states `p`,
`p + 1` and so on to `2p - 1`, when they are counted like this: "The next power of 2 is 8. The space of probabilities is divided
into 8 equal parts. […] In order to reach 8, 8 - 5 = 3 lowest states will count "double" […] requiring 1 more bit in the
process. Baseline is assigned starting from the higher states using fewer bits, and proceeding naturally, then resuming at the
first state, each taking its allocated width from Baseline." -/
def assign (log : Nat) : (symbols : List Nat) → (next : Array Nat) → (cells : Array Cell) → Array Cell
  | [], _, cells => cells
  | symbol :: symbols, next, cells =>
    let state := next[symbol]!
    let bits := log - state.log2
    assign log symbols (next.set! symbol (state + 1)) (cells.push { symbol, bits, base := state <<< bits - 1 <<< log })

/-- The decoding table of a distribution. -/
def Table.of (d : Distribution) : Table :=
  let size := 1 <<< d.log
  let points := d.points.toList
  let (free, cells) := placeLow points 0 size (Array.replicate size 0)
  { log := d.log, cells := assign d.log (spread size free points 0 0 cells).toList (d.points.map Int.natAbs) #[] }

/-- The table of RLE_Mode: "This symbol will be used for all sequences" (§3.1.1.3.2.1). -/
def Table.always (symbol : Nat) : Table := { log := 0, cells := #[{ symbol, bits := 0, base := 0 }] }

end Compression.Zstd
