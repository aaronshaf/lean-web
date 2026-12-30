import Compression.Format
import Compression.Gen.Deflate.Tables
import Compression.PrefixCode

/-!
# DEFLATE (RFC 1951)

"The purpose of this specification is to define a lossless compressed data format that: Is independent of CPU type, operating
system, file system, and character set, and hence can be used for interchange; Can be produced or consumed, even for an
arbitrarily long sequentially presented input data stream, using only an a priori bounded amount of intermediate storage, and
hence can be used in data communications or similar structures such as Unix filters;" "Is compatible with the file format produced
by the current widely used gzip utility, in that conforming decompressors will be able to read data produced by the existing gzip
compressor" (§1.1). "The specification specifies a method for representing a sequence of bytes as a (usually shorter) sequence of
bits, and a method for packing the latter bit sequence into bytes" (§1.3). "Unless otherwise indicated below, a compliant
decompressor must be able to accept and decompress any data set that conforms to all the specifications presented here" (§1.4).

"A compressed data set consists of a series of blocks, corresponding to successive blocks of input data. The block sizes are
arbitrary, except that non-compressible blocks are limited to 65,535 bytes. Each block is compressed using a combination of the
LZ77 algorithm and Huffman coding. The Huffman trees for each block are independent of those for previous or subsequent blocks;
the LZ77 algorithm may use a reference to a duplicated string occurring in a previous block, up to 32K input bytes before. Each
block consists of two parts: a pair of Huffman code trees that describe the representation of the compressed data part, and a
compressed data part. (The Huffman trees themselves are compressed using Huffman encoding.) The compressed data consists of a
series of elements of two types: literal bytes (of strings that have not been detected as duplicated within the previous 32K input
bytes), and pointers to duplicated strings, where a pointer is represented as a pair <length, backward distance>. The
representation used in the "deflate" format limits distances to 32K bytes and lengths to 258 bytes, but does not limit the size of
a block, except for uncompressible blocks, which are limited as noted above. Each type of value (literals, distances, and lengths)
in the compressed data is represented using a Huffman code, using one code tree for literals and lengths and a separate code tree
for distances. The code trees for each block appear in a compact form just before the compressed data for that block" (§2)

What the text says to compressors is in `Compression.Deflate.Compress` (§1.4, §3.3), and the algorithm of §4 in
`Compression.Deflate.Search`.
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
  /-- How many distance codes a block may have. The text allows 32: "HDIST, # of Distance codes - 1 (1 - 32)" (§3.2.7), and "A
  compliant decompressor must accept the full range of possible values defined in the previous section" (§3.3). There are only 30
  that can occur, and zlib refuses a block with more. -/
  distanceCodes : Nat
deriving Repr, DecidableEq

/-- What the text says: "A compliant decompressor must accept the full range of possible values defined in the previous section,
and must accept blocks of arbitrary size" (§3.3). -/
def Rules.standard : Rules := { distanceCodes := Gen.Deflate.HDIST.most }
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

/-- The first length and the number of extra bits of a value above 256. "Literal/length values 286-287 will never actually occur
in the compressed data" (§3.2.6). With five bits of 1, code 284 is 258 as code 285 is. The table of the text ends that row at 257;
zlib takes it. -/
def lengthOf (value : Nat) : Option (Nat × Nat) := Gen.Deflate.lengths[value - Gen.Deflate.firstLength]?

/-- The first distance and the number of extra bits of a code. "Note that distance codes 30-31 will never actually occur in the
compressed data" (§3.2.6). -/
def distanceOf (code : Nat) : Option (Nat × Nat) := Gen.Deflate.distances[code]?

/-! ## Codes (§3.2.6, §3.2.7) -/

/-- The length of the code of each value, from rows that say how many values have which. -/
def lengthsOfRows (rows : List (Nat × Nat)) : List Nat := rows.flatMap fun (count, bits) => List.replicate count bits

/-- The lengths of the fixed code for literals and lengths (§3.2.6). -/
def fixedLiterals : List Nat := lengthsOfRows Gen.Deflate.fixedLiterals

/-- "Distance codes 0-31 are represented by (fixed-length) 5-bit codes" (§3.2.6). -/
def fixedDistances : List Nat := lengthsOfRows Gen.Deflate.fixedDistances

/-- The fixed codes. "The Huffman codes for the two alphabets are fixed, and are not represented explicitly in the data." "The
code lengths are sufficient to generate the actual codes, as described above; we show the codes in the table for added clarity"
(§3.2.6) -/
def fixedCodes : Codes :=
  ⟨(Code.ofLengths 15 fixedLiterals).getD ⟨.unused, .unused⟩, (Code.ofLengths 15 fixedDistances).getD ⟨.unused, .unused⟩⟩

/-- The lengths of the code length code: `count` of them, "code lengths for the code length alphabet given just above, in the
order: 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15" (§3.2.7), and 0 for the others. "These code lengths are
interpreted as 3-bit integers (0-7); as above, a code length of 0 means the corresponding symbol (literal/length or distance code
length) is not used" (§3.2.7) -/
def readCodeLengthLengths : (count : Nat) → (order : List Nat) → (lengths : Array Nat) → Reader Error (Array Nat)
  | 0, _, lengths => pure lengths
  | _, [], lengths => pure lengths
  | count + 1, s :: order, lengths => do
    let length ← .number Gen.Deflate.codeLengthBits
    readCodeLengthLengths count order (lengths.set! s length)

/-- The code length code. The text does not say what it is when all of its lengths are 0. For zlib, and here, every bit is then a
length of 0, and so the block has no code for its end. -/
def codeLengthCode (lengths : List Nat) : Reader Error Code :=
  if lengths.all (· == 0) then pure ⟨.symbol 0, .symbol 0⟩
  else match Code.ofLengths 7 lengths with
    | some t => if t.isComplete then pure t else .fail .codeLengthCode
    | none => .fail .codeLengthCode

/-- The lengths of the two codes: "HLIT + 257 code lengths for the literal/length alphabet, encoded using the code length Huffman
code" and "HDIST + 1 code lengths for the distance alphabet, encoded using the code length Huffman code" (§3.2.7). "The code
length repeat codes can cross from HLIT + 257 to the HDIST + 1 code lengths. In other words, all code lengths form a single
sequence of HLIT + HDIST + 258 values" (§3.2.7). It gives `left` of them after the ones in `read`, the last one first. The next
`again` of them are the one before once more. The first symbol after those that "[r]epresent code lengths" says to "[c]opy the
previous code length", and the others to "[r]epeat a code length of 0". -/
def readLengths (code : Code) : (left again : Nat) → (read : List Nat) → Reader Error (List Nat)
  | 0, _, read => pure read.reverse
  | left + 1, again + 1, read => readLengths code left again (read.headD 0 :: read)
  | left + 1, 0, read => do
    let some s ← code.read | .fail .codeLengthCode
    if s ≤ Gen.Deflate.mostCodeLength then readLengths code left 0 (s :: read)
    else
      let symbol := s - (Gen.Deflate.mostCodeLength + 1)
      let (least, bits) := Gen.Deflate.repeats[symbol]!
      let more ← .number bits
      if symbol = 0 && read.isEmpty then .fail .lengthRepeat
      else
        let count := least + more
        if left + 1 < count then .fail .lengthRepeat
        else readLengths code left (count - 1) ((if symbol = 0 then read.headD 0 else 0) :: read)

/-- The code with these lengths, if there is one. "A code length of 0 indicates that the corresponding symbol in the
literal/length or distance alphabet will not occur in the block, and should not participate in the Huffman code construction
algorithm given earlier" (§3.2.7). In a prefix code every node of the tree that is no symbol has "two edges descending" from it
(§3.2.1), so a code that leaves a sequence of bits unused is none, with two exceptions: "If only one distance code is used, it is
encoded using one bit, not zero bits; in this case there is a single code length of one, with one unused code. One distance code
of zero bits means that there are no distance codes used at all (the data is all literals)" (§3.2.7). No code has zero bits: the
last sentence is about a code length of zero, by erratum 8429 (`docs/spec-issues/deflate-no-distance-codes.md`). The text does not
say whether a literal/length code may have a single code of one bit too. zlib takes it, and so does this (docs/open-points.md). -/
def codeOf (lengths : List Nat) : Option Code :=
  match Code.ofLengths 15 lengths with
  | some t => if t.isComplete || lengths.all (· == 0) || (lengths.all (· ≤ 1) && lengths.count 1 == 1) then some t else none
  | none => none

/-- The codes of a block with dynamic codes, from what follows its type. "The Huffman codes for the two alphabets appear in the
block immediately after the header bits and before the actual compressed data, first the literal/length code and then the distance
code. Each code is defined by a sequence of code lengths, as discussed in Paragraph 3.2.2, above. For even greater compactness,
the code length sequences themselves are compressed using a Huffman code" (§3.2.7) After them comes "The actual compressed data of
the block, encoded using the literal/length and distance Huffman codes", and at its end "The literal/length symbol 256 (end of
data), encoded using the literal/length Huffman code" (§3.2.7). -/
def dynamicCodes (rules : Rules) : Reader Error Codes := do
  let header ← .number Gen.Deflate.countBits
  let literals := Gen.Deflate.HLIT.of header
  let distances := Gen.Deflate.HDIST.of header
  if literals > Gen.Deflate.HLIT.most || distances > rules.distanceCodes then .fail .tooManySymbols
  else
    let order := Gen.Deflate.order
    let lengths ← readCodeLengthLengths (Gen.Deflate.HCLEN.of header) order (Array.replicate order.length 0)
    let code ← codeLengthCode lengths.toList
    let lengths ← readLengths code (literals + distances) 0 []
    if lengths.getD Gen.Deflate.endOfBlock 0 = 0 then .fail .noEndOfBlock
    else
      let some literalCode := codeOf (lengths.take literals) | .fail .literalLengths
      let some distanceCode := codeOf (lengths.drop literals) | .fail .distanceLengths
      pure ⟨literalCode, distanceCode⟩

/-! ## Blocks (§3.2.3) -/

/-- "Each block of compressed data begins with 3 header bits": BFINAL and BTYPE. "Note that the header bits do not necessarily
begin on a byte boundary, since a block does not necessarily occupy an integral number of bytes" (§3.2.3). In a stored one, "Any
bits of input up to the next byte boundary are ignored" (§3.2.4). "The only difference between the two compressed cases is how the
Huffman codes for the literal/length and distance alphabets are defined" (§3.2.3) -/
def header (rules : Rules) : Reader Error (Next State) := do
  let bits ← .number Gen.Deflate.headerBits
  let last := Gen.Deflate.BFINAL.of bits == 1
  match Gen.Deflate.BlockType.of (Gen.Deflate.BTYPE.of bits) with
  | .stored =>
    .align
    let lengths ← .number (8 * Gen.Deflate.lengthBytes)
    let length := Gen.Deflate.LEN.of lengths
    if length + Gen.Deflate.NLEN.of lengths ≠ 65535 then .fail .storedLengths
    else match length with
      | 0 => pure (endOfBlock last .nothing)
      | more + 1 => pure (.more .nothing (.stored more last))
  | .fixed => pure (.more .nothing (.coded fixedCodes last))
  | .dynamic => return .more .nothing (.coded (← dynamicCodes rules) last)
  | .reserved => .fail .reservedBlockType

/-- An element of a compressed block. "The extra bits should be interpreted as a machine integer stored with the most-significant
bit first, e.g., bits 1110 represent the value 14" (§3.2.5). They are stored as every number here is (§3.1.1), the other way
round: erratum 7764 corrects it (`docs/spec-issues/deflate-extra-bits.md`).

"Note that a duplicated string reference may refer to a string in a previous block; i.e., the backward distance may cross one or
more block boundaries. However a distance cannot refer past the beginning of the output stream. (An application using a preset
dictionary might discard part of the output stream; a distance can refer to that part of the output stream anyway) Note also that
the referenced string may overlap the current position; for example, if the last 2 bytes decoded have values X and Y, a string
reference with <length = 5, distance = 2> adds X,Y,X,Y,X to the output stream" (§3.2.3): that part is `history`. The stream's own
output is what `out` has from `start` on. `reaches` says of a length and a distance whether whoever decodes goes back that far. -/
def element (reaches : (length distance : Nat) → Bool) (codes : Codes) (last : Bool) (history : ByteArray) (start : Nat)
    (out : ByteArray) : Reader Error (Next State) := do
  let some value ← codes.literals.read | .fail .literalCode
  if value < Gen.Deflate.endOfBlock then pure (.more (.byte value.toUInt8) (.coded codes last))
  else if value = Gen.Deflate.endOfBlock then pure (endOfBlock last .nothing)
  else
    let some (base, extra) := lengthOf value | .fail .literalCode
    let length ← .number extra
    let some code ← codes.distances.read | .fail .distanceCode
    let some (first, more) := distanceOf code | .fail .distanceCode
    let distance ← .number more
    let decoded := out.size - start
    if !reaches (base + length) (first + distance) then .fail .distanceTooFar
    else if first + distance ≤ decoded then pure (.more (.copy (base + length) (first + distance)) (.coded codes last))
    else if first + distance ≤ history.size + decoded then
      pure (.more (.bytes (copyFrom history out start (first + distance) (base + length) .empty)) (.coded codes last))
    else .fail .distanceTooFar

/-- The next element of a stream, whose output is what `out` has from `start` on: the header of a block with the representation of
its codes (`header`), a byte of a stored block, or an element of a compressed one (`element`). `Format.run` takes one after the
other until the last block ends. "In all cases, the decoding algorithm for the actual data is as follows:

    do
       read block header from input stream.
       if stored with no compression
          skip any remaining bits in current partially
             processed byte
          read LEN and NLEN (see next section)
          copy LEN bytes of data to output
       otherwise
          if compressed with dynamic Huffman codes
             read representation of code trees (see
                subsection below)
          loop (until end of block code recognized)
             decode literal/length value from input stream
             if value < 256
                copy value (literal byte) to output stream
             otherwise
                if value = end of block (256)
                   break from loop
                otherwise (value = 257..285)
                   decode distance from input stream

                   move backwards distance bytes in the output
                   stream, and copy length bytes from this
                   position to the output stream.
          end loop
    while not last block" (§3.2.3) -/
def nextWithin (reaches : (length distance : Nat) → Bool) (rules : Rules) (history : ByteArray) (start : Nat) :
    State → (out : ByteArray) → Reader Error (Next State)
  | .header, _ => header rules
  | .stored more last, _ => do
    let b ← .number 8
    match more with
    | 0 => pure (endOfBlock last (.byte b.toUInt8))
    | more + 1 => pure (.more (.byte b.toUInt8) (.stored more last))
  | .coded codes last, out => element reaches codes last history start out

/-- The next element of a stream whose copies reach as far as a distance can say. -/
def next (rules : Rules) (history : ByteArray) (start : Nat) : State → (out : ByteArray) → Reader Error (Next State) :=
  nextWithin (fun _ _ => true) rules history start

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
