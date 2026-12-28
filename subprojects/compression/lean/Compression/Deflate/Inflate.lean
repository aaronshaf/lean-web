import Compression.Format
import Compression.PrefixCode

/-!
# DEFLATE (RFC 1951)
-/

namespace Compression.Deflate

/-- What makes a stream malformed. The text says that such a stream is none; which of these a stream is that has several, and
how much of it that takes to see, is as zlib has it. -/
inductive Error where
  /-- "11 - reserved (error)" (§3.2.3). -/
  | reservedBlockType
  /-- NLEN is not "the one's complement of LEN" (§3.2.4). -/
  | storedLengths
  /-- More codes than HLIT and HDIST may say: "# of Literal/Length codes - 257 (257 - 286)" and "# of Distance codes - 1 (1 -
  32)" (§3.2.7), of which there are 30 with a meaning. -/
  | tooManySymbols
  /-- The lengths of the code length code are those of no code. In a Huffman code "[a]ll codes of a given bit length have
  lexicographically consecutive values", and "[s]horter codes lexicographically precede longer codes" (§3.2.2): that has no room
  for these, or leaves some without a symbol. -/
  | codeLengthCode
  /-- "Copy the previous code length 3 - 6 times" when there is none before, or a repeat of more lengths than the "HLIT + HDIST
  + 258 values" that there are (§3.2.7). -/
  | lengthRepeat
  /-- No code for "[t]he literal/length symbol 256 (end of data)" (§3.2.7), without which the block has no end. -/
  | noEndOfBlock
  /-- The lengths of the literal/length code are those of no code by "the bit lengths of the codes for each symbol of the
  alphabet in order", which are "sufficient to determine the actual codes" (§3.2.2), as in `codeLengthCode`. -/
  | literalLengths
  /-- The lengths of the distance code are those of no code, as in `codeLengthCode` (§3.2.2), and not of the one that §3.2.7
  allows: "in this case there is a single code length of one, with one unused code". -/
  | distanceLengths
  /-- The bits are no literal/length code, or are 286 or 287, which "will never actually occur" (§3.2.6). -/
  | literalCode
  /-- The bits are no distance code, or are 30 or 31, which "will never actually occur" (§3.2.6). -/
  | distanceCode
  /-- "a distance cannot refer past the beginning of the output stream" (§3.2.3). -/
  | distanceTooFar
deriving Repr, DecidableEq

/-- Where the text and the decoders of browsers differ (spec 060 FR6). -/
structure Rules where
  /-- How many distance codes a block may have. The text allows 32: "HDIST, # of Distance codes - 1 (1 - 32)" (§3.2.7), and "a
  compliant decompressor must accept the full range of possible values" (§3.3). There are only 30 that can occur, and zlib
  refuses a block with more. -/
  distanceCodes : Nat
deriving Repr, DecidableEq

/-- What the text says. -/
def Rules.standard : Rules := { distanceCodes := 32 }
/-- What zlib does. -/
def Rules.zlib : Rules := { distanceCodes := 30 }

/-- The codes of a compressed block. -/
structure Codes where
  literals : Code
  distances : Code
deriving Repr, DecidableEq

/-- Where in a stream a decoder is. -/
inductive State where
  /-- At the header of a block. -/
  | header
  /-- In a stored block, with one byte left and `more` after it. -/
  | stored (more : Nat) (last : Bool)
  /-- In a compressed block. -/
  | coded (codes : Codes) (last : Bool)
deriving Repr, DecidableEq

/-- What ends a block, and with the last one the stream. -/
def endOfBlock (last : Bool) (p : Piece) : Next State := if last then .last p else .more p .header

/-! ## Lengths and distances (§3.2.5) -/

/-- The first length of the codes from 257 to 285, and their numbers of extra bits. With five bits of 1, code 284 is 258 as
code 285 is. The table of the text ends that row at 257; zlib takes it. -/
def lengthTable : Array (Nat × Nat) := #[
  (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 1), (13, 1), (15, 1), (17, 1), (19, 2), (23, 2),
  (27, 2), (31, 2), (35, 3), (43, 3), (51, 3), (59, 3), (67, 4), (83, 4), (99, 4), (115, 4), (131, 5), (163, 5), (195, 5),
  (227, 5), (258, 0)]

/-- The first distance of the codes from 0 to 29, and their numbers of extra bits. -/
def distanceTable : Array (Nat × Nat) := #[
  (1, 0), (2, 0), (3, 0), (4, 0), (5, 1), (7, 1), (9, 2), (13, 2), (17, 3), (25, 3), (33, 4), (49, 4), (65, 5), (97, 5),
  (129, 6), (193, 6), (257, 7), (385, 7), (513, 8), (769, 8), (1025, 9), (1537, 9), (2049, 10), (3073, 10), (4097, 11),
  (6145, 11), (8193, 12), (12289, 12), (16385, 13), (24577, 13)]

/-- The first length and the number of extra bits of a code above 256; "literal/length values 286-287 will never actually
occur" (§3.2.6). -/
def lengthOf (value : Nat) : Option (Nat × Nat) := lengthTable[value - 257]?

/-- The first distance and the number of extra bits of a code; "distance codes 30-31 will never actually occur" (§3.2.6). -/
def distanceOf (code : Nat) : Option (Nat × Nat) := distanceTable[code]?

/-! ## Codes (§3.2.6, §3.2.7) -/

/-- The lengths of the fixed code for literals and lengths (§3.2.6). -/
def fixedLiterals : List Nat :=
  List.replicate 144 8 ++ List.replicate 112 9 ++ List.replicate 24 7 ++ List.replicate 8 8

/-- "Distance codes 0-31 are represented by (fixed-length) 5-bit codes" (§3.2.6). -/
def fixedDistances : List Nat := List.replicate 32 5

/-- The fixed codes (§3.2.6). -/
def fixedCodes : Codes :=
  ⟨(Code.ofLengths 15 fixedLiterals).getD ⟨.unused, .unused⟩, (Code.ofLengths 15 fixedDistances).getD ⟨.unused, .unused⟩⟩

/-- "code lengths for the code length alphabet given just above, in the order: 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3,
13, 2, 14, 1, 15" (§3.2.7) -/
def order : List Nat := [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- The lengths of the code length code: `count` of them, three bits each, and 0 for the others. -/
def readCodeLengthLengths : (count : Nat) → (order : List Nat) → (lengths : Array Nat) → Reader Error (Array Nat)
  | 0, _, lengths => pure lengths
  | _, [], lengths => pure lengths
  | count + 1, s :: order, lengths => do
    let length ← .number 3
    readCodeLengthLengths count order (lengths.set! s length)

/-- The code length code. The text does not say what it is when all of its lengths are 0. For zlib, and here, every bit is then a
length of 0, and so the block has no code for its end. -/
def codeLengthCode (lengths : List Nat) : Reader Error Code :=
  if lengths.all (· == 0) then pure ⟨.symbol 0, .symbol 0⟩
  else match Code.ofLengths 7 lengths with
    | some t => if t.isComplete then pure t else .fail .codeLengthCode
    | none => .fail .codeLengthCode

/-- The lengths of the two codes, which "form a single sequence of HLIT + HDIST + 258 values" (§3.2.7): `left` of them after the
ones in `read`, the last one first. The next `again` of them are the one before once more. -/
def readLengths (code : Code) : (left again : Nat) → (read : List Nat) → Reader Error (List Nat)
  | 0, _, read => pure read.reverse
  | left + 1, again + 1, read => readLengths code left again (read.headD 0 :: read)
  | left + 1, 0, read => do
    let some s ← code.read | .fail .codeLengthCode
    if s < 16 then readLengths code left 0 (s :: read)
    else
      let more ← .number (if s = 16 then 2 else if s = 17 then 3 else 7)
      if s = 16 && read.isEmpty then .fail .lengthRepeat
      else
        let count := (if s = 18 then 11 else 3) + more
        if left + 1 < count then .fail .lengthRepeat
        else readLengths code left (count - 1) ((if s = 16 then read.headD 0 else 0) :: read)

/-- The code with these lengths, if there is one. In a prefix code every node of the tree that is no symbol has "two edges
descending" from it (§3.2.1), so a code that leaves a sequence of bits unused is none, with two exceptions: "If only one distance
code is used, it is encoded using one bit, not zero bits; in this case there is a single code length of one, with one unused
code. One distance code of zero bits means that there are no distance codes used at all" (§3.2.7). The text does not say whether
a literal/length code may have a single code of one bit too. zlib takes it, and so does this. -/
def codeOf (lengths : List Nat) : Option Code :=
  match Code.ofLengths 15 lengths with
  | some t => if t.isComplete || lengths.all (· == 0) || (lengths.all (· ≤ 1) && lengths.count 1 == 1) then some t else none
  | none => none

/-- The codes of a block with dynamic codes, from what follows its type. -/
def dynamicCodes (rules : Rules) : Reader Error Codes := do
  let header ← .number 14
  let literals := header % 32 + 257
  let distances := header / 32 % 32 + 1
  if literals > 286 || distances > rules.distanceCodes then .fail .tooManySymbols
  else
    let lengths ← readCodeLengthLengths (header / 1024 + 4) order (Array.replicate 19 0)
    let code ← codeLengthCode lengths.toList
    let lengths ← readLengths code (literals + distances) 0 []
    if lengths.getD 256 0 = 0 then .fail .noEndOfBlock
    else
      let some literalCode := codeOf (lengths.take literals) | .fail .literalLengths
      let some distanceCode := codeOf (lengths.drop literals) | .fail .distanceLengths
      pure ⟨literalCode, distanceCode⟩

/-! ## Blocks (§3.2.3) -/

/-- The header of a block. -/
def header (rules : Rules) : Reader Error (Next State) := do
  let bits ← .number 3
  let last := bits % 2 == 1
  match bits / 2 with
  | 0 =>
    .align
    let lengths ← .number 32
    let length := lengths % 65536
    if length + lengths / 65536 ≠ 65535 then .fail .storedLengths
    else match length with
      | 0 => pure (endOfBlock last .nothing)
      | more + 1 => pure (.more .nothing (.stored more last))
  | 1 => pure (.more .nothing (.coded fixedCodes last))
  | 2 => return .more .nothing (.coded (← dynamicCodes rules) last)
  | _ => .fail .reservedBlockType

/-- An element of a compressed block. The extra bits are numbers like all others here, the least-significant bit first
(§3.1.1). §3.2.5 says "most-significant bit first, e.g., bits 1110 represent the value 14", which zlib does not do either (erratum
7764, reported and not verified). "A distance cannot refer past the beginning of the output stream. (An application using a
preset dictionary might discard part of the output stream; a distance can refer to that part of the output stream anyway)"
(§3.2.3): that part is `history`. The stream's own output is what `out` has from `start` on. -/
def element (codes : Codes) (last : Bool) (history : ByteArray) (start : Nat) (out : ByteArray) : Reader Error (Next State) := do
  let some value ← codes.literals.read | .fail .literalCode
  if value < 256 then pure (.more (.byte value.toUInt8) (.coded codes last))
  else if value = 256 then pure (endOfBlock last .nothing)
  else
    let some (base, extra) := lengthOf value | .fail .literalCode
    let length ← .number extra
    let some code ← codes.distances.read | .fail .distanceCode
    let some (first, more) := distanceOf code | .fail .distanceCode
    let distance ← .number more
    let decoded := out.size - start
    if first + distance ≤ decoded then pure (.more (.copy (base + length) (first + distance)) (.coded codes last))
    else if first + distance ≤ history.size + decoded then
      pure (.more (.bytes (copyFrom history out start (first + distance) (base + length) .empty)) (.coded codes last))
    else .fail .distanceTooFar

/-- The next element of a stream, whose output is what `out` has from `start` on. -/
def next (rules : Rules) (history : ByteArray) (start : Nat) : State → (out : ByteArray) → Reader Error (Next State)
  | .header, _ => header rules
  | .stored more last, _ => do
    let b ← .number 8
    match more with
    | 0 => pure (endOfBlock last (.byte b.toUInt8))
    | more + 1 => pure (.more (.byte b.toUInt8) (.stored more last))
  | .coded codes last, out => element codes last history start out

/-- DEFLATE streams, after a text that both sides know. -/
@[inline] def format (rules : Rules) (history : ByteArray) : Format State Error where
  start := .header
  next := next rules history 0
  budget left _ := left

/-- What a DEFLATE stream decodes to. -/
def decode (data : ByteArray) (limits : Limits := {}) (rules : Rules := .standard) (history : ByteArray := .empty) :
    Decoded Error :=
  (format rules history).decode data limits

end Compression.Deflate
