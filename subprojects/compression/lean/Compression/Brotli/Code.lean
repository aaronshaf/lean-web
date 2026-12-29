import Compression.Brotli.Error
import Compression.Gen.Brotli.Tables
import Compression.PrefixCode

/-!
# Prefix codes (RFC 7932 §3)

"Prefix codes are used for different purposes in the brotli format, and each purpose has a different alphabet size" (§3.3). "The
prefix codes used for each alphabet in the brotli format are canonical prefix codes, which have two additional rules" (§3.2): the
two that `codesOf` has.
-/

namespace Compression.Brotli

/-- A prefix code. One with a single symbol takes no bits: "if NSYM = 1, the code length for the one symbol is zero -- when
encoding this symbol in the compressed data stream using this prefix code, no actual bits are emitted. Similarly, when decoding a
symbol using this prefix code, no bits are read and the one symbol is returned" (§3.4). -/
abbrev Code := Full

/-- The code with these lengths, which add up. -/
def codeOf (most : Nat) (lengths : List Nat) (e : Error) : Reader Error Code :=
  match Full.ofLengths? most lengths with
  | some c => pure c
  | none => .fail e

/-- An alphabet. "For distance codes, block type codes, and the prefix codes used in compressing the context map, the alphabet
size is dynamic and is based on parameters defined in later sections" (§3.3) -/
structure Alphabet where
  /-- How many symbols it has. -/
  size : Nat
  /-- The alphabet of the distances in a large window has a size, which says how symbols are written, and fewer symbols (RFC 9841
  §6). Everywhere else both are the same. -/
  written : Nat := size
deriving Repr, DecidableEq

/-! ## Simple prefix codes (§3.4) -/

/-- ALPHABET_BITS. "The value of ALPHABET_BITS depends on the alphabet of the prefix code: it is the smallest number of bits that
can represent all symbols in the alphabet" (§3.4) -/
def Alphabet.bits (a : Alphabet) : Nat := if a.written ≤ 1 then 0 else Nat.log2 (a.written - 1) + 1

/-- "NSYM symbols, each encoded using ALPHABET_BITS bits", after the ones in `read`. "The value of each of the NSYM symbols above
is the value of the ALPHABET_BITS width integer value. If the integer value is greater than or equal to the alphabet size, or the
value is identical to a previous value, then the stream should be rejected as invalid" (§3.4) -/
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

/-- A simple prefix code, after the value 1 of its first two bits. "A simple prefix code can have up to four symbols with non-zero
code length" (§3.4) -/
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

/-- A length in the code of code lengths. "The bit lengths of the prefix code over the code length alphabet are compressed with
the following variable-length code (as it appears in the compressed data, where the bits are parsed from right to left)" (§3.5):
it has a value for every sequence of bits. -/
def readCodeLengthLength : Reader Error Nat := do
  let some length ← codeLengthLengths.read | .fail .codeLengthSpace
  pure length

/-- The lengths of the codes for the symbols of `order`, "in the order: 1, 2, 3, 4, 0, 5, 17, 6, 16, 7, 8, 9, 10, 11, 12, 13, 14,
15", set in `lengths`. "A code length of 0 means the corresponding code length symbol is not used" (§3.5) `used` is the sum of 32
>> length so far: "If there are at least two non-zero code lengths, any trailing zero code lengths are omitted, i.e., the last
code length in the sequence must be non-zero" (§3.5), so there are no more when it is 32. -/
def readCodeLengthLengths : (order : List Nat) → (used : Nat) → (lengths : List Nat) → Reader Error (List Nat)
  | [], _, lengths => pure lengths
  | s :: order, used, lengths => do
    let length ← readCodeLengthLength
    let used := used + if length = 0 then 0 else Gen.Brotli.codeLengthSpace >>> length
    let lengths := lengths.set s length
    if Gen.Brotli.codeLengthSpace ≤ used then pure lengths else readCodeLengthLengths order used lengths

/-- The code of code lengths, by the value of HSKIP. "The skipped lengths are taken to be zero. (An HSKIP of 1 indicates a Simple
prefix code.)" "If HSKIP is 2 or 3, a respective number of leading code lengths are implicit zeros and are not present in the code
length sequence above" (§3.5)

"If the lengths have been read for the entire code length alphabet and there was only one non-zero code length, then the prefix
code has one symbol whose code has zero length. In this case, that symbol results in no bits being emitted by the compressor and
no bits consumed by the decompressor. That single symbol is immediately returned when this code is decoded. An example of where
this occurs is if the entire code to be represented has symbols of length 8. For example, a literal code that represents all
literal values with equal probability. In this case the single symbol is 16, which repeats the previous length" (§3.5) -/
def readCodeLengthCode (skip : Nat) : Reader Error Code := do
  let order := Gen.Brotli.order
  let lengths ← readCodeLengthLengths (order.drop skip) 0 (List.replicate order.length 0)
  let used := (lengths.filter (· ≠ 0)).map (Gen.Brotli.codeLengthSpace >>> ·)
  if used.length = 1 then pure (.symbol (lengths.findIdx (· ≠ 0)))
  else if used.sum = Gen.Brotli.codeLengthSpace then codeOf Gen.Brotli.longestLengthCode lengths .codeLengthSpace
  else .fail .codeLengthSpace

/-- A code length that is being repeated: the symbol that says so, if the last one did, and "the repeat count". -/
structure Repeat where
  symbol : Option Nat := none
  count : Nat := 0

/-- "A repeated code length code of 16 modifies the repeat count of the previous one as follows: repeat count = (4 * (repeat count
- 2)) + (3..6 on the next 2 bits)", and one of 17 "(8 * (repeat count - 2)) + (3..10 on the next 3 bits)". `symbol` is the number
of the symbol after those that "[r]epresent code lengths". "Note that a code of 16 that follows an immediately preceding 16
modifies the previous repeat count, which becomes the new repeat count. The same is true for a 17 following a 17. A sequence of
three or more 16 codes in a row or three of more 17 codes in a row is possible, modifying the count each time. Only the final
repeat count is used. The modification only applies if the same code follows. A 16 repeat does not modify an immediately preceding
17 count nor vice versa" (§3.5): erratum 5948, verified, has "three or more" for "three of more". -/
def Repeat.again (r : Repeat) (symbol more : Nat) : Repeat :=
  let (times, less) := Gen.Brotli.repeatsAgain[symbol]!
  let before := if r.symbol = some symbol then times * (r.count - less) else 0
  ⟨some symbol, before + Gen.Brotli.repeats[symbol]!.1 + more⟩

/-- The code lengths of the symbols: "Sequence of code length symbols, which is at most the size of the alphabet, encoded using
the code length prefix code" (§3.5). It gives `left` symbols after the ones in `read`, the last one first. The next `again` of
them are the one before once more. `used` is the sum of 32768 >> length so far, that of these among it, and there are no more
symbols when it is 32768: "Any trailing 0 or 17 must be omitted, i.e., the last encoded code length symbol must be between 1 and
16." `previous` is "the previous non-zero code length". "The previous length is taken to be 8 before any code length code lengths
are read." "If the number of times to repeat the previous length or repeat a zero length would result in more lengths in total
than the number of symbols in the alphabet, then the stream should be rejected as invalid" (§3.5) "A code length of 0 indicates
that the corresponding symbol in the alphabet will not occur in the compressed data, and it should not participate in the prefix
code construction algorithm given earlier" (§3.5). -/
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

/-- A complex prefix code, after HSKIP. "A complex prefix code is a canonical prefix code, defined by the sequence of code
lengths, as discussed in Section 3.2. For even greater compactness, the code length sequences themselves are compressed using a
prefix code" (§3.5) -/
def readComplex (a : Alphabet) (skip : Nat) : Reader Error Code := do
  let code ← readCodeLengthCode skip
  codeOf Gen.Brotli.mostCodeLength (← readLengths code a.size 0 0 Gen.Brotli.firstCodeLength {} []) .codeSpace

/-- A prefix code. "The first two bits of the compressed representation of each prefix code distinguish between simple and complex
prefix codes. If this value is 1, then a simple prefix code follows as described in this section. Otherwise, a complex prefix code
follows as described in Section 3.5" (§3.4) -/
def readCode (a : Alphabet) : Reader Error Code := do
  let skip ← .number Gen.Brotli.kindBits
  if skip = Gen.Brotli.simpleKind then readSimple a else readComplex a skip

/-- `count` prefix codes, after the ones in `read`. -/
def readCodes (a : Alphabet) : (count : Nat) → (read : Array Code) → Reader Error (Array Code)
  | 0, read => pure read
  | count + 1, read => do readCodes a count (read.push (← readCode a))

end Compression.Brotli
