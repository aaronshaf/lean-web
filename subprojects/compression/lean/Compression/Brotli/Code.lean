import Compression.Brotli.Error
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

/-- "The (non-zero) code lengths of the symbols", in the order of the symbols. -/
def simpleLengths (symbols : List Nat) (select : Bool) : List Nat :=
  match symbols.length, select with
  | 2, _ => [1, 1]
  | 3, _ => [1, 2, 2]
  | _, false => [2, 2, 2, 2]
  | _, true => [1, 2, 3, 3]

/-- The lengths of the codes of a whole alphabet, from those of some symbols. -/
def lengthsOf (a : Alphabet) (symbols lengths : List Nat) : List Nat :=
  (symbols.zip lengths).foldl (fun all (s, length) => all.set s length) (List.replicate a.size 0)

/-- A simple prefix code, after the value 1 of its first two bits. -/
def readSimple (a : Alphabet) : Reader Error Code := do
  let count := (← .number 2) + 1
  let symbols ← readSymbols a count []
  if !decide symbols.Nodup then .fail .symbolTwice
  else match symbols with
    | [s] => pure (.symbol s)
    | _ =>
      let select ← if count = 4 then Reader.flag else pure false
      codeOf 15 (lengthsOf a symbols (simpleLengths symbols select)) .codeSpace

/-! ## Complex prefix codes (§3.5) -/

/-- "the order: 1, 2, 3, 4, 0, 5, 17, 6, 16, 7, 8, 9, 10, 11, 12, 13, 14, 15" -/
def order : List Nat := [1, 2, 3, 4, 0, 5, 17, 6, 16, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- A length in the code of code lengths, by the "variable-length code (as it appears in the compressed data, where the bits are
parsed from right to left)": 0 is 00, 1 is 0111, 2 is 011, 3 is 10, 4 is 01 and 5 is 1111. -/
def readCodeLengthLength : Reader Error Nat := do
  match ← .number 2 with
  | 0 => pure 0
  | 1 => pure 4
  | 2 => pure 3
  | _ => if ← .flag then (if ← .flag then pure 5 else pure 1) else pure 2

/-- The lengths of the codes for the symbols of `order`, set in `lengths`. `used` is the sum of 32 >> length so far: "If there
are at least two non-zero code lengths, any trailing zero code lengths are omitted", so there are no more when it is 32. -/
def readCodeLengthLengths : (order : List Nat) → (used : Nat) → (lengths : List Nat) → Reader Error (List Nat)
  | [], _, lengths => pure lengths
  | s :: order, used, lengths => do
    let length ← readCodeLengthLength
    let used := used + if length = 0 then 0 else 32 >>> length
    let lengths := lengths.set s length
    if 32 ≤ used then pure lengths else readCodeLengthLengths order used lengths

/-- The code of code lengths. "If the lengths have been read for the entire code length alphabet and there was only one non-zero
code length, then the prefix code has one symbol whose code has zero length." -/
def readCodeLengthCode (skip : Nat) : Reader Error Code := do
  let lengths ← readCodeLengthLengths (order.drop skip) 0 (List.replicate 18 0)
  let used := (lengths.filter (· ≠ 0)).map (32 >>> ·)
  if used.length = 1 then pure (.symbol (lengths.findIdx (· ≠ 0)))
  else if used.sum = 32 then codeOf 5 lengths .codeLengthSpace
  else .fail .codeLengthSpace

/-- A code length that is being repeated: the symbol, 16 or 17, and "the repeat count". -/
structure Repeat where
  symbol : Nat := 0
  count : Nat := 0

/-- "A repeated code length code of 16 modifies the repeat count of the previous one as follows: repeat count = (4 * (repeat count -
2)) + (3..6 on the next 2 bits)", and one of 17 "(8 * (repeat count - 2)) + (3..10 on the next 3 bits)". -/
def Repeat.again (r : Repeat) (symbol more : Nat) : Repeat :=
  let before := if r.symbol = symbol then (r.count - 2) * 2 ^ (symbol - 14) else 0
  ⟨symbol, before + 3 + more⟩

/-- The code lengths of the symbols: `left` symbols after the ones in `read`, the last one first. The next `again` of them are
the one before once more. `used` is the sum of 32768 >> length so far, that of these among it, and there are no more symbols
when it is 32768: "Any trailing 0 or 17 must be omitted". `previous` is "the previous non-zero code length", and 8 if there is
none: at "the first code length, or all previous code lengths are zero". -/
def readLengths (code : Code) :
    (left again used previous : Nat) → (r : Repeat) → (read : List Nat) → Reader Error (List Nat)
  | 0, _, used, _, _, read => if used = 32768 then pure read.reverse else .fail .codeSpace
  | left + 1, again + 1, used, previous, r, read => readLengths code left again used previous r (read.headD 0 :: read)
  | left + 1, 0, used, previous, r, read =>
    if used = 32768 then pure read.reverse
    else do
      let s ← code.read
      if s = 0 then readLengths code left 0 used previous {} (0 :: read)
      else if s < 16 then readLengths code left 0 (used + 32768 >>> s) s {} (s :: read)
      else
        let again := r.again s (← .number (s - 14))
        let count := again.count - if r.symbol = s then r.count else 0
        if left + 1 < count then .fail .codeSpace
        else if s = 16 then
          readLengths code left (count - 1) (used + count * 32768 >>> previous) previous again (previous :: read)
        else readLengths code left (count - 1) used previous again (0 :: read)

/-- A complex prefix code, after HSKIP. -/
def readComplex (a : Alphabet) (skip : Nat) : Reader Error Code := do
  let code ← readCodeLengthCode skip
  codeOf 15 (← readLengths code a.size 0 0 8 {} []) .codeSpace

/-- "The first two bits of the compressed representation of each prefix code distinguish between simple and complex prefix codes"
(§3.4). -/
def readCode (a : Alphabet) : Reader Error Code := do
  let skip ← .number 2
  if skip = 1 then readSimple a else readComplex a skip

/-- `count` prefix codes, after the ones in `read`. -/
def readCodes (a : Alphabet) : (count : Nat) → (read : Array Code) → Reader Error (Array Code)
  | 0, read => pure read
  | count + 1, read => do readCodes a count (read.push (← readCode a))

end Compression.Brotli
