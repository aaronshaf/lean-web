import Compression.Brotli.Error
import Compression.Gen.Brotli.Tables
import Compression.PrefixCode

/-!
# Prefix codes (RFC 7932 §3)
-/

namespace Compression.Brotli

/-- A prefix code. When it has a single symbol, "no actual bits are emitted" for it (§3.4). -/
abbrev Code := Full

/-- The code with these lengths, which add up. -/
def codeOf (most : Nat) (lengths : List Nat) (e : Error) : Reader Error Code :=
  match Full.ofLengths? most lengths with
  | some c => pure c
  | none => .fail e

/-- An alphabet (§3.3). -/
structure Alphabet where
  /-- How many symbols it has. -/
  size : Nat
  /-- The alphabet of the distances in a large window has a size, which says how symbols are written, and fewer symbols (RFC 9841
  §6). Everywhere else both are the same. -/
  written : Nat := size
deriving Repr, DecidableEq

/-! ## Simple prefix codes (§3.4) -/

/-- ALPHABET_BITS: "the smallest number of bits that can represent all symbols in the alphabet". -/
def Alphabet.bits (a : Alphabet) : Nat := if a.written ≤ 1 then 0 else Nat.log2 (a.written - 1) + 1

/-- "NSYM symbols, each encoded using ALPHABET_BITS bits", after the ones in `read`. -/
def readSymbols (a : Alphabet) : (count : Nat) → (read : List Nat) → Reader Error (List Nat)
  | 0, read => pure read
  | count + 1, read => do
    let s ← .number a.bits
    if a.size ≤ s then .fail .symbolRange else readSymbols a count (read ++ [s])

/-- "The (non-zero) code lengths of the symbols", in the order of the symbols: "the code lengths (in order of symbols decoded) depend
on the tree-select bit" when there are four. -/
def simpleLengths (symbols : List Nat) (select : Bool) : List Nat :=
  Gen.Brotli.simpleLengths[symbols.length - 1 + select.toNat]!

/-- The lengths of the codes of a whole alphabet, from those of some symbols. "Note that the NSYM symbols may not be presented in sorted
order. Prefix codes of the same bit length must be assigned to the symbols in sorted order" (§3.4), which is the order that these have. -/
def lengthsOf (a : Alphabet) (symbols lengths : List Nat) : List Nat :=
  (symbols.zip lengths).foldl (fun all (s, length) => all.set s length) (List.replicate a.size 0)

/-- A simple prefix code, after the value 1 of its first two bits. -/
def readSimple (a : Alphabet) : Reader Error Code := do
  let count := Gen.Brotli.NSYM.of (← .number Gen.Brotli.NSYM.field.count)
  let symbols ← readSymbols a count []
  if !decide symbols.Nodup then .fail .symbolTwice
  else match symbols with
    | [s] => pure (.symbol s)
    | _ =>
      let select ← if count = Gen.Brotli.NSYM.most then Reader.flag else pure false
      codeOf Gen.Brotli.mostCodeLength (lengthsOf a symbols (simpleLengths symbols select)) .codeSpace

/-! ## Complex prefix codes (§3.5) -/

/-- The tree of a code that a text prints by the bits of each value, the first one first. -/
def printed (codes : List (Nat × List Nat)) : Tree :=
  (Tree.insertAll (codes.map fun (value, bits) => (value, bits.map (· = 1))) .unused).getD .unused

/-- The code of the lengths in the code of code lengths (§3.5). -/
def codeLengthLengths : Tree := printed Gen.Brotli.codeLengthLengths

/-- A length in the code of code lengths, by the "variable-length code (as it appears in the compressed data, where the bits are
parsed from right to left)" (§3.5), which has a value for every sequence of bits. -/
def readCodeLengthLength : Reader Error Nat := do
  let some length ← codeLengthLengths.read | .fail .codeLengthSpace
  pure length

/-- The lengths of the codes for the symbols of `order`, "in the order: 1, 2, 3, 4, 0, 5, 17, 6, 16, 7, 8, 9, 10, 11, 12, 13, 14, 15",
set in `lengths`. `used` is the sum of 32 >> length so far: "If there are at least two non-zero code lengths, any trailing zero code
lengths are omitted, i.e., the last code length in the sequence must be non-zero", so there are no more when it is 32. -/
def readCodeLengthLengths : (order : List Nat) → (used : Nat) → (lengths : List Nat) → Reader Error (List Nat)
  | [], _, lengths => pure lengths
  | s :: order, used, lengths => do
    let length ← readCodeLengthLength
    let used := used + if length = 0 then 0 else Gen.Brotli.codeLengthSpace >>> length
    let lengths := lengths.set s length
    if Gen.Brotli.codeLengthSpace ≤ used then pure lengths else readCodeLengthLengths order used lengths

/-- The code of code lengths. "If the lengths have been read for the entire code length alphabet and there was only one non-zero
code length, then the prefix code has one symbol whose code has zero length." -/
def readCodeLengthCode (skip : Nat) : Reader Error Code := do
  let order := Gen.Brotli.order
  let lengths ← readCodeLengthLengths (order.drop skip) 0 (List.replicate order.length 0)
  let used := (lengths.filter (· ≠ 0)).map (Gen.Brotli.codeLengthSpace >>> ·)
  if used.length = 1 then pure (.symbol (lengths.findIdx (· ≠ 0)))
  else if used.sum = Gen.Brotli.codeLengthSpace then codeOf 5 lengths .codeLengthSpace
  else .fail .codeLengthSpace

/-- A code length that is being repeated: the symbol that says so, if the last one did, and "the repeat count". -/
structure Repeat where
  symbol : Option Nat := none
  count : Nat := 0

/-- "A repeated code length code of 16 modifies the repeat count of the previous one as follows: repeat count = (4 * (repeat count -
2)) + (3..6 on the next 2 bits)", and one of 17 "(8 * (repeat count - 2)) + (3..10 on the next 3 bits)". `symbol` is the number of the
symbol after those that "[r]epresent code lengths": "The modification only applies if the same code follows." -/
def Repeat.again (r : Repeat) (symbol more : Nat) : Repeat :=
  let (times, less) := Gen.Brotli.repeatsAgain[symbol]!
  let before := if r.symbol = some symbol then times * (r.count - less) else 0
  ⟨some symbol, before + Gen.Brotli.repeats[symbol]!.1 + more⟩

/-- The code lengths of the symbols: `left` symbols after the ones in `read`, the last one first. The next `again` of them are
the one before once more. `used` is the sum of 32768 >> length so far, that of these among it, and there are no more symbols
when it is 32768: "Any trailing 0 or 17 must be omitted, i.e., the last encoded code length symbol must be between 1 and 16."
`previous` is "the previous non-zero code length", and 8 if there is none: at "the first code length, or all previous code lengths
are zero". "A code length of 0 indicates that the corresponding symbol in the alphabet will not occur in the compressed data, and it
should not participate in the prefix code construction algorithm given earlier" (§3.5). -/
def readLengths (code : Code) :
    (left again used previous : Nat) → (r : Repeat) → (read : List Nat) → Reader Error (List Nat)
  | 0, _, used, _, _, read => if used = Gen.Brotli.codeSpace then pure read.reverse else .fail .codeSpace
  | left + 1, again + 1, used, previous, r, read => readLengths code left again used previous r (read.headD 0 :: read)
  | left + 1, 0, used, previous, r, read =>
    if used = Gen.Brotli.codeSpace then pure read.reverse
    else do
      let s ← code.read
      if s = 0 then readLengths code left 0 used previous {} (0 :: read)
      else if s ≤ Gen.Brotli.mostCodeLength then
        readLengths code left 0 (used + Gen.Brotli.codeSpace >>> s) s {} (s :: read)
      else
        let symbol := s - (Gen.Brotli.mostCodeLength + 1)
        let again := r.again symbol (← .number Gen.Brotli.repeats[symbol]!.2)
        let count := again.count - if r.symbol = some symbol then r.count else 0
        if left + 1 < count then .fail .codeSpace
        else if symbol = 0 then
          readLengths code left (count - 1) (used + count * Gen.Brotli.codeSpace >>> previous) previous again (previous :: read)
        else readLengths code left (count - 1) used previous again (0 :: read)

/-- A complex prefix code, after HSKIP. -/
def readComplex (a : Alphabet) (skip : Nat) : Reader Error Code := do
  let code ← readCodeLengthCode skip
  codeOf Gen.Brotli.mostCodeLength (← readLengths code a.size 0 0 Gen.Brotli.firstCodeLength {} []) .codeSpace

/-- "The first two bits of the compressed representation of each prefix code distinguish between simple and complex prefix codes"
(§3.4). -/
def readCode (a : Alphabet) : Reader Error Code := do
  let skip ← .number Gen.Brotli.kindBits
  if skip = Gen.Brotli.simpleKind then readSimple a else readComplex a skip

/-- `count` prefix codes, after the ones in `read`. -/
def readCodes (a : Alphabet) : (count : Nat) → (read : Array Code) → Reader Error (Array Code)
  | 0, read => pure read
  | count + 1, read => do readCodes a count (read.push (← readCode a))

end Compression.Brotli
