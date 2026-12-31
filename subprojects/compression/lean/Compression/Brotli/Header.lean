import Compression.Brotli.Code
import Compression.Format
import Compression.Gen.Brotli.Code
import Compression.Gen.Brotli.Shared
import Compression.Gen.Brotli.Tables

/-!
# The headers of a stream and of its meta-blocks (RFC 7932 §9.1, §9.2)
-/

namespace Compression.Brotli

/-! ## Rules -/

/-- What a large window may be (RFC 9841 §6). -/
structure LargeWindow where
  /-- The largest WBITS. -/
  bits : Nat
  /-- The largest distance that a symbol of the distance alphabet may stand for. -/
  distance : Nat
  /-- Whether the symbols of the distance alphabet that differ only in lcode (§4) are all in it or none of them. The text says it
  of each symbol. The reference decoder leaves out all of them when the last one stands for too much. -/
  wholeGroups : Bool
deriving Repr, DecidableEq

/-- What the stream of a shared dictionary may be (RFC 9841 §5). -/
structure DictionaryStream where
  /-- The most bytes of the varint in it (RFC 9841 §4). -/
  varintBytes : Nat := Gen.Brotli.Shared.varintBytes
  /-- The most bytes for an LZ77 dictionary: "The maximum allowed value is the maximum possible sliding window size of brotli or large window
  brotli" (RFC 9841 §5). -/
  bytes : Nat := Gen.Brotli.windowSize Gen.Brotli.Shared.mostWindowBits
  /-- Whether nothing may follow the stream. The text doesn't say what bytes behind it are. -/
  isAll : Bool := true
deriving Repr, DecidableEq

/-- Where the texts and the decoders of browsers differ (spec 060 FR6). -/
structure Rules where
  /-- Whether a stream may have a large window. RFC 7932 has none. -/
  largeWindow : Option LargeWindow := none
  /-- Whether a copy may go over the end of the LZ77 dictionary: "the reference continues to copy […] bytes from the regular LZ77
  window starting at the beginning" (RFC 9841 §3.2). The reference decoder refuses such a copy. -/
  copiesCross : Bool := true
  /-- Whether what the header has more than the stream uses makes the stream invalid: block types and trees that nothing has (§6,
  §7.3), and a block of the type of the one before (§2). The reference decoder doesn't look at it. -/
  isHeldToUse : Bool := true
  /-- The least distance at which a word may be empty after its transformation. The text has no such rule. The reference decoder refuses a nearer
  one, since a stream could have any number of them without a bit for each; only a dictionary of one's own has words that are so near. -/
  emptyFrom : Nat := 0
  dictionary : DictionaryStream := {}
deriving Repr, DecidableEq

/-- What RFC 7932 says, with the LZ77 dictionary of RFC 9841. -/
def Rules.standard : Rules := {}
/-- What RFC 9841 says, whose large windows and distances `Gen.Brotli.Shared.mostWindowBits` and `Gen.Brotli.Shared.mostDistance`
limit (RFC 9841 §6). "Large window brotli allows a sliding window beyond the 24-bit maximum of regular brotli [RFC7932]. The
compressed data stream is backwards compatible to brotli [RFC7932] and may optionally have the following differences:" (RFC 9841 §6),
which `ofWindowBits` and `distanceAlphabet` have. -/
def Rules.shared : Rules := { largeWindow := some ⟨Gen.Brotli.Shared.mostWindowBits, Gen.Brotli.Shared.mostDistance, false⟩ }
/-- What the reference decoder does. It has 32 bits for a varint, takes fewer than 2³⁰ bytes for an LZ77 dictionary, and doesn't look at what
follows the stream of one. -/
def Rules.reference : Rules :=
  { copiesCross := false, isHeldToUse := false, emptyFrom := 121, dictionary := { varintBytes := 5, bytes := 2 ^ 30 - 1, isAll := false } }
/-- What the reference decoder does when it is told to take large windows: "A decoder that does not support 64-bit integers may
reject a stream if WBITS is higher than 30 or a distance symbol from the distance alphabet is able to encode a distance larger
than 2147483644" (RFC 9841 §6). -/
def Rules.referenceLarge : Rules :=
  { Rules.reference with largeWindow := some ⟨Gen.Brotli.Shared.narrow.1, Gen.Brotli.Shared.narrow.2, true⟩ }

/-! ## The header of a stream (§9.1) -/

/-- The sliding window. -/
structure Window where
  /-- "The size of the sliding window, which is the maximum value of any non-dictionary reference backward distance, is given by
  the following formula" (§9.1) "The header contains the size of the sliding window that was used during compression." "The
  sliding window size is a power of two, minus 16, where the power is in the range of 10 to 24. The possible sliding window sizes
  range from 1 KiB - 16 B to 16 MiB - 16 B" (§2) -/
  size : Nat
  /-- What limits the distance alphabet of a stream with a large window. -/
  large : Option LargeWindow := none
deriving Repr, DecidableEq

/-- "window size = (1 << WBITS) - 16" -/
def Window.ofBits (bits : Nat) (large : Option LargeWindow := none) : Window := ⟨Gen.Brotli.windowSize bits, large⟩

/-- The code of WBITS (§9.1). The "bit pattern 0010001 is invalid and must not be used". -/
def windowBits : Tree := printed Gen.Brotli.windowBits

/-- The window by the code of WBITS. The pattern that is invalid is, with a 0 after it, the beginning of a large window's: "8
bits: Value 00010001 to indicate a large window brotli stream" and "6 bits: WBITS" (RFC 9841 §6). -/
def ofWindowBits (rules : Rules) : Option Nat → Reader Error Window
  | some bits => pure (.ofBits bits)
  | none => match rules.largeWindow with
    | none => .fail .windowBits
    | some large => do
      if ← .flag then .fail .windowBits
      else
        let bits ← .number Gen.Brotli.Shared.windowField
        if bits < Gen.Brotli.Shared.leastWindowBits || large.bits < bits then .fail .windowBits else pure (.ofBits bits large)

/-- "1..7 bits: WBITS, a value in the range 10..24, encoded with the following variable-length code" (§9.1). -/
def readWindow (rules : Rules) : Reader Error Window := do ofWindowBits rules (← windowBits.read)

/-! ## The lengths of a meta-block (§9.2) -/

/-- What a meta-block is, by its first fields. "A compressed meta-block may be marked in the header as the last meta-block, which
terminates the compressed stream. A meta-block may, instead, simply store the uncompressed data directly as bytes on byte
boundaries with no coding or matching strings. In this case, the meta-block header information only contains the number of
uncompressed bytes and the indication that the meta-block is uncompressed. An uncompressed meta-block cannot be the last
meta-block. A meta-block may also be empty, which generates no uncompressed data at all. An empty meta-block may contain metadata
information as bytes starting on byte boundaries, which are not part of either the sliding window or the uncompressed data. Thus,
these metadata bytes cannot be used to create matching strings in subsequent meta-blocks and are not used as context bytes for
literals" (§2) -/
inductive Kind where
  /-- ISLASTEMPTY is 1. -/
  | none
  /-- MNIBBLES is 0: `length` is MSKIPLEN. -/
  | metadata (last : Bool) (length : Nat)
  /-- ISUNCOMPRESSED is 1: `length` is MLEN. -/
  | uncompressed (length : Nat)
  /-- `length` is MLEN. -/
  | compressed (last : Bool) (length : Nat)
deriving Repr, DecidableEq

/-- A length less 1 in `count` parts of `bits` bits, of which the last one must not be 0 if there are more than `least`: MLEN and
MSKIPLEN. -/
def readLength (count bits least : Nat) (e : Error) : Reader Error Nat := do
  let n ← .number (count * bits)
  if least < count && n < 2 ^ ((count - 1) * bits) then .fail e else pure (n + 1)

/-- The first fields of a meta-block, up to ISUNCOMPRESSED, and the bits before the next byte where bytes follow. "A compliant
compressed data set has at least one meta-block. Each meta-block contains a header with information about the uncompressed length
of the meta-block, and a bit signaling if the meta-block is the last one" (§9.2). They are:

* "1 bit: ISLAST, set to 1 if this is the last meta-block"
* "1 bit: ISLASTEMPTY, if set to 1, the meta-block is empty; this field is only present if ISLAST bit is set -- if it is 1, then
  the meta-block and the brotli stream ends at that bit, with any remaining bits in the last byte of the compressed stream filled
  with zeros (if the fill bits are not zero, then the stream should be rejected as invalid)"
* "2 bits: MNIBBLES, number of nibbles to represent the uncompressed length, encoded with the following fixed-length code:" "If
  MNIBBLES is 0, the meta-block is empty, i.e., it does not generate any uncompressed data. In this case, the rest of the
  meta-block has the following format:" "1 bit: reserved, must be zero", "2 bits: MSKIPBYTES, number of bytes to represent
  metadata length", "MSKIPBYTES * 8 bits: MSKIPLEN - 1, where MSKIPLEN is the number of metadata bytes; this field is only present
  if MSKIPBYTES is positive; otherwise, MSKIPLEN is 0 (if MSKIPBYTES is greater than 1, and the last byte is all zeros, then the
  stream should be rejected as invalid)", "0..7 bits: fill bits until the next byte boundary, must be all zeros", and "MSKIPLEN
  bytes of metadata, not part of the uncompressed data or the sliding window".
* "MNIBBLES * 4 bits: MLEN - 1, where MLEN is the length of the meta-block uncompressed data in bytes (if MNIBBLES is greater than
  4, and the last nibble is all zeros, then the stream should be rejected as invalid)"
* "1 bit: ISUNCOMPRESSED, if set to 1, any bits of compressed data up to the next byte boundary are ignored, and the rest of the
  meta-block contains MLEN bytes of literal data; this field is only present if the ISLAST bit is not set (if the ignored bits are
  not all zeros, the stream should be rejected as invalid)" -/
def readKind : Reader Error Kind := do
  let last ← .flag
  let empty ← (if last then .flag else pure false)
  if empty then
    .zeros .lastPadding
    pure .none
  else
    let pattern ← .number Gen.Brotli.MNIBBLES
    let nibbles := Gen.Brotli.nibbles[pattern]!
    if nibbles = 0 then
      if ← .flag then .fail .reserved
      else
        let bytes ← .number Gen.Brotli.MSKIPBYTES
        let length ← (if bytes = 0 then pure 0 else readLength bytes Gen.Brotli.MSKIPLEN.1 Gen.Brotli.MSKIPLEN.2 .metadataLength)
        .zeros .padding
        pure (.metadata last length)
    else
      let length ← readLength nibbles Gen.Brotli.MLEN.1 Gen.Brotli.MLEN.2 .metaBlockLength
      let uncompressed ← (if last then pure false else .flag)
      if uncompressed then
        .zeros .padding
        pure (.uncompressed length)
      else pure (.compressed last length)

/-- The rows of the code of NBLTYPESL, NBLTYPESI, NBLTYPESD, NTREESL and NTREESD. "1..11 bits: NBLTYPESL, number of literal block
types, encoded with the following variable-length code (as it appears in the compressed data, where the bits are parsed from right
to left, so 0110111 has the value 12)" (§9.2) -/
def countRows : Tree := printed (Gen.Brotli.counts.zipIdx.map fun ((_, _, bits), i) => (i, bits))

/-- A number from 1 to 256 by that code, which has a row for every sequence of bits. -/
def readCount : Reader Error Nat := do
  let some row ← countRows.read | .fail .codeSpace
  let (first, more, _) := Gen.Brotli.counts[row]!
  return first + (← .number more)

/-! ## Blocks (§6) -/

/-- "Each block count in the compressed data is represented with a pair <block count code, extra bits>. The block count code and
the extra bits are encoded back-to-back, the block count code is encoded using a prefix code over the block count code alphabet,
while the extra bits value is encoded as a fixed-width integer value. The number of extra bits can be 0..24, and it is dependent
on the block count code" (§6). The alphabet has no other symbols than the table. -/
def readBlockCount (code : Code) : Reader Error Nat := do
  match Gen.Brotli.blockCounts[← code.read]? with
  | none => .fail .codeSpace
  | some (first, extra) => return first + (← .number extra)

/-- The block types of a category of symbols, which are literals, insert-and-copy lengths, or distances. -/
structure Types where
  /-- NBLTYPES. -/
  count : Nat
  /-- The codes of block types and of block counts, which are there when there are several types. -/
  codes : Option (Code × Code)
deriving Repr, DecidableEq

/-- The current block of a category. "Part of that context is three current block types, one for each category. A block type is in
the range of 0..255. For each category there is a count of how many elements of that category remain to be decoded using the
current block type" (§2) "The previous and current block types are initialized to 1 and 0, respectively, at the end of the
meta-block header" (§6). §10 has these numbers the other way round, and by its correction
(`docs/spec-issues/brotli-first-block-types.md`) it is "initialize second-to-last and last block types to 1 and 0". -/
structure Block where
  /-- Its type. "The block types are numbered from 0 to the maximum block type number of 255, and the first block of each block
  category is type 0" (§2) -/
  type : Nat := 0
  /-- "the block type that preceded the current type" -/
  before : Nat := 1
  /-- How many symbols it has left; "set block count, BLEN_i to 16777216" when there is one type (§10). "Since the end of the
  meta-block is detected by the number of uncompressed bytes produced, the block counts for any of the three categories need not
  count down to exactly zero at the end of the meta-block" (§6) -/
  left : Nat := 16777216
  /-- The block types that the category had so far in this meta-block, each as a bit. -/
  seen : Nat := 1
deriving Repr, DecidableEq

/-- NBLTYPES for a category, and what follows it when there are several types. "The block-switch commands for the first blocks of
each category are not part of the meta-block compressed data. Instead, the first block type is defined to be 0, and the first
block count for each category is encoded in the meta-block header. The prefix codes for the block types and counts, a total of six
prefix codes over the three categories, are defined in a compact form in the meta-block header" (§2) "Since the first block type
of each block category is 0, the block type of the first block-switch command is not encoded in the compressed data. If a block
category has only one block type, the block count of the first block-switch command is also omitted from the compressed data;
otherwise, it is encoded in the meta-block header." "The first block-switch command of each block category is special in the sense
that it is encoded in the meta-block header, and as described earlier, the block type code is omitted since it is an implicit
zero" (§6)

* "1..11 bits: NBLTYPESL, number of literal block types, encoded with the following variable-length code (as it appears in the
  compressed data, where the bits are parsed from right to left, so 0110111 has the value 12)", and then "Prefix code over the
  block type code alphabet for literal block types, appears only if NBLTYPESL >= 2", "Prefix code over the block count code
  alphabet for literal block counts, appears only if NBLTYPESL >= 2" and "Block count code + extra bits for first literal block
  count, appears only if NBLTYPESL >= 2";
* "1..11 bits: NBLTYPESI, number of insert-and-copy block types, encoded with the same variable-length code as above", and then
  "Prefix code over the block type code alphabet for insert-and-copy block types, appears only if NBLTYPESI >= 2", "Prefix code
  over the block count code alphabet for insert-and-copy block counts, appears only if NBLTYPESI >= 2" and "Block count code +
  extra bits for first insert-and-copy block count, appears only if NBLTYPESI >= 2";
* "1..11 bits: NBLTYPESD, number of distance block types, encoded with the same variable-length code as above", and then "Prefix
  code over the block type code alphabet for distance block types, appears only if NBLTYPESD >= 2", "Prefix code over the block
  count code alphabet for distance block counts, appears only if NBLTYPESD >= 2" and "Block count code + extra bits for first
  distance block count, appears only if NBLTYPESD >= 2". -/
def readTypes : Reader Error (Types × Block) := do
  let count ← readCount
  if count = 1 then pure (⟨count, none⟩, {})
  else
    let types ← readCode { size := count + Gen.Brotli.blockTypeSymbols }
    let counts ← readCode { size := Gen.Brotli.blockCountAlphabet }
    let left ← readBlockCount counts
    pure (⟨count, some (types, counts)⟩, { left })

/-- What a block type symbol means after a block. "A block type symbol 0 means that the new block type is the same as the type of the
previous block from the same block category, i.e., the block type that preceded the current type, while a block type symbol 1 means
that the new block type equals the current block type plus one. If the current block type is the maximal possible, then a block type
symbol of 1 results in wrapping to a new block type of 0. Block type symbols 2..257 represent block types 0..255, respectively"
(§6). -/
def Types.typeOf (t : Types) (b : Block) : (symbol : Nat) → Nat
  | 0 => b.before
  | 1 => if b.type + 1 < t.count then b.type + 1 else 0
  | s => s - Gen.Brotli.blockTypeSymbols

/-- The next block of a category, from a block-switch command. "The block structure of a meta-block is represented by the sequence
of block-switch commands for each block category, where a block-switch command is a pair <block type, block count>. The
block-switch commands are represented in the compressed data before the start of each new block using a prefix code for block
types and a separate prefix code for block counts for each block category" (§2) "As described in Section 2, a block-switch command
is a pair <block type, block count>. These are encoded in the compressed data part of the meta-block, right before the start of
each new block of a particular block category. Each block type in the compressed data is represented with a block type code,
encoded using a prefix code over the block type code alphabet" (§6), and `Types.typeOf` says which one it is. -/
def Types.switch (rules : Rules) (t : Types) (b : Block) : Reader Error Block :=
  match t.codes with
  | none => .fail .blockSwitch
  | some (types, counts) => do
    let type := t.typeOf b (← types.read)
    if rules.isHeldToUse && type = b.type then .fail .sameBlockType
    else pure { type, before := b.type, left := ← readBlockCount counts, seen := b.seen ||| 1 <<< type }

/-- The block that the next symbol of the category is in. "Once that count is expended, a new block type and block count is read
from the stream immediately preceding the next element of that category, which will use the new block type. The insert-and-copy
block type directly determines which prefix code to use for the next insert-and-copy length." "Whenever an element of a category
is needed, and the block count for that category has reached zero, then a new block type and count are read from the stream just
before reading that next element" (§2). -/
@[inline] def Types.next (rules : Rules) (t : Types) (b : Block) : Reader Error Block :=
  if b.left = 0 then t.switch rules b else pure b

/-- Whether the blocks of a category had all of its types. -/
def Types.areUsed (t : Types) (b : Block) : Bool := b.seen + 1 = 1 <<< t.count

/-! ## Context maps (§7.3) -/

/-- The values of a context map: `left` after the ones in `read`, the last one first. "The values of the context map are encoded
with the combination of run length encoding for zero values and prefix coding. Let RLEMAX denote the number of run length codes
and NTREES denote the maximum value in the context map plus one." "The alphabet of the prefix code has the following RLEMAX +
NTREES symbols:" "0: value zero", and up to `runs`, which is RLEMAX, "repeat a zero (1 << RLEMAX) to (1 << (RLEMAX+1))-1 times,
read RLEMAX bits for repeat length". The next `zeros` of them are such zeros. "If RLEMAX = 0, the run length coding is not used
and the symbols of the alphabet are directly the values in the context map." "Context map size values encoded with the above
prefix code and run length coding for zero values. If a run length would result in more lengths in total than the size of the
context map, then the stream should be rejected as invalid" (§7.3) -/
def readMapValues (code : Code) (runs : Nat) : (left zeros : Nat) → (read : List Nat) → Reader Error (List Nat)
  | 0, _, read => pure read.reverse
  | left + 1, zeros + 1, read => readMapValues code runs left zeros (0 :: read)
  | left + 1, 0, read => do
    let s ← code.read
    if s = 0 || runs < s then readMapValues code runs left 0 ((s - runs) :: read)
    else
      let count := 2 ^ s + (← .number s)
      if left + 1 < count then .fail .contextMapRepeat else readMapValues code runs left (count - 1) (0 :: read)

/-- RLEMAX: "1..5 bits: RLEMAX, 0 is encoded with one 0 bit, and values 1..16 are encoded with bit pattern xxxx1" (§7.3). "Note
that RLEMAX may be larger than the value necessary to represent the longest sequence of zero values" (§7.3) -/
def readRuns : Reader Error Nat := do if ← .flag then return (← .number Gen.Brotli.runBits) + 1 else pure 0

/-- NTREES, and a context map of `size` values. "The matrix of the prefix code indexes for each block type and context ID, called
the context map, is encoded in a compact form in the meta-block header" (§2) "There are two context maps, one for literals and one
for distances." "Each value in the context map is an integer between 0 and 255, indicating the index of the prefix code to be used
when encoding the next literal or distance." "Prefix code with alphabet size NTREES + RLEMAX" "1 bit: IMTF bit, if set, we do an
inverse move-to-front transform on the values in the context map to get the prefix code indexes." "Also, the NTREES value is
encoded right before the context map as described in Section 9.2." "Note that the inverse move-to-front transform will not produce
values outside the [0..NTREES-1] interval" (§7.3): the transform is the text's C function. -/
def readContextMap (rules : Rules) (size : Nat) : Reader Error (Nat × Array Nat) := do
  let trees ← readCount
  if trees = 1 then pure (trees, Array.replicate size 0)
  else
    let runs ← readRuns
    let code ← readCode { size := trees + runs }
    let values ← readMapValues code runs size 0 []
    let isTransformed ← .flag
    let bytes := (values.map Nat.toUInt8).toByteArray
    let map := if isTransformed then (Gen.Brotli.InverseMoveToFrontTransform bytes bytes.size).data.map UInt8.toNat
      else values.toArray
    if rules.isHeldToUse && !(List.range trees).all map.contains then .fail .unusedTree else pure (trees, map)

/-! ## Distances (§4) -/

/-- "The maximum number of extra bits is 24; therefore, the size of the distance symbol alphabet is (16 + NDIRECT + (48 <<
NPOSTFIX))" (§4). In a large window "the theoretical maximum size of the distance alphabet is (16 + NDIRECT + (124 << NPOSTFIX))",
and "This overrides the value for the distance alphabet size given in Section 3.3 of [RFC7932] and affects the number of bits in the
encoding of the Simple Prefix Code for distances as described in Section 3.4 of [RFC7932]" (RFC 9841 §6): `written`. "An additional
limitation to distances, despite the large allowed alphabet size, is that the alphabet is not allowed to contain a distance symbol
able to represent a distance larger than ((1 << 63) - 4) when its extra bits have their maximum value. It depends on NPOSTFIX and
NDIRECT when this can occur" (RFC 9841 §6). That distance grows with the symbol. -/
def distanceAlphabet (w : Window) (npostfix ndirect : Nat) : Alphabet :=
  match w.large with
  | none => { size := Gen.Brotli.distanceAlphabet npostfix ndirect }
  | some large =>
    let largest (s : Nat) : Nat :=
      let dcode := 16 + ndirect + s
      Gen.Brotli.distance npostfix ndirect dcode (2 ^ Gen.Brotli.ndistbits npostfix ndirect dcode - 1)
    let symbols := ((List.range (Gen.Brotli.Shared.distanceSymbols <<< npostfix)).takeWhile fun s => largest s ≤ large.distance).length
    let symbols := if large.wholeGroups then symbols >>> npostfix <<< npostfix else symbols
    { size := 16 + ndirect + symbols, written := 16 + ndirect + Gen.Brotli.Shared.distanceSymbols <<< npostfix }

/-! ## The rest of a meta-block's header (§9.2) -/

/-- What the header of a compressed meta-block says, except for its length. "In addition to the parts listed above (prefix code
for insert-and-copy lengths, literals, distances, block types, block counts, and the context map), the meta-block header contains
the number of uncompressed bytes coded in the meta-block and two additional parameters used in the representation of match
distances: the number of postfix bits and the number of direct distance codes" (§2) -/
structure Codes where
  literalTypes : Types
  commandTypes : Types
  distanceTypes : Types
  /-- NPOSTFIX and NDIRECT. "Both of these parameters are encoded in the meta-block header" (§4) -/
  npostfix : Nat
  ndirect : Nat
  /-- CMODE. "A context mode is defined for each literal block type and they are stored in a consecutive array of bits in the
  meta-block header, always two bits per block type" (§7.1) -/
  modes : Array Nat
  /-- CMAPL and CMAPD. "The context maps are two-dimensional matrices, encoded as one-dimensional arrays" (§7.3) -/
  literalMap : Array Nat
  distanceMap : Array Nat
  /-- HTREEL, HTREEI and HTREED, the prefix codes. -/
  literals : Array Code
  commands : Array Code
  distances : Array Code
deriving Repr, DecidableEq

/-- "NBLTYPESL * 2 bits: context mode for each literal block type": `count` of them, after the ones in `read`. -/
def readModes : (count : Nat) → (read : Array Nat) → Reader Error (Array Nat)
  | 0, read => pure read
  | count + 1, read => do readModes count (read.push (← .number Gen.Brotli.CMODE))

/-- What follows the block types. "There can be more than one prefix code for each category, where the prefix code to use for the
next element of that category is determined by the context of the compressed stream that precedes that element." "Each category of
value (insert-and-copy lengths, literals, and distances) can be encoded with any prefix code from a collection of prefix codes
belonging to the same category appearing in the meta-block header. The particular prefix code used can depend on two factors: the
block type of the block the value appears in and the context of the value. In the case of the literals, the context is the
previous two bytes in the uncompressed data; and in the case of distances, the context is the copy length from the same command.
For insert-and-copy lengths, no context is used and the prefix code depends only on the block type. In the case of literals and
distances, the context is mapped to a context ID in the range 0..63 for literals and 0..3 for distances" (§2)

The fields are (§9.2):

* "2 bits: NPOSTFIX, parameter used in the distance coding"
* "4 bits: four most significant bits of NDIRECT, to get the actual value of the parameter NDIRECT, left-shift this four-bit
  number by NPOSTFIX bits"
* "NBLTYPESL * 2 bits: context mode for each literal block type"
* "1..11 bits: NTREESL, number of literal prefix trees, encoded with the same variable-length code as NBLTYPESL", and "Literal
  context map, encoded as described in Section 7.3, appears only if NTREESL >= 2; otherwise, the context map has only zero values"
* "1..11 bits: NTREESD, number of distance prefix trees, encoded with the same variable-length code as NBLTYPESD", and "Distance
  context map, encoded as described in Section 7.3, appears only if NTREESD >= 2; otherwise, the context map has only zero values"
* "NTREESL prefix codes for literals", "NBLTYPESI prefix codes for insert-and-copy lengths" and "NTREESD prefix codes for
  distances" -/
def readCodesOf (rules : Rules) (w : Window) (literalTypes commandTypes distanceTypes : Types) : Reader Error Codes := do
  let npostfix ← .number Gen.Brotli.NPOSTFIX
  let ndirect := (← .number Gen.Brotli.NDIRECT) <<< npostfix
  let modes ← readModes literalTypes.count #[]
  let (literalTrees, literalMap) ← readContextMap rules (Gen.Brotli.literalContexts * literalTypes.count)
  let (distanceTrees, distanceMap) ← readContextMap rules (Gen.Brotli.distanceContexts * distanceTypes.count)
  let literals ← readCodes { size := Gen.Brotli.literalAlphabet } literalTrees #[]
  let commands ← readCodes { size := Gen.Brotli.commandAlphabet } commandTypes.count #[]
  let distances ← readCodes (distanceAlphabet w npostfix ndirect) distanceTrees #[]
  pure {
    literalTypes, commandTypes, distanceTypes, npostfix, ndirect, modes, literalMap, distanceMap, literals, commands, distances }

end Compression.Brotli
