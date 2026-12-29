import Compression.Brotli.Code
import Compression.Format
import Compression.Gen.Brotli.Code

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
  /-- Whether the symbols of the distance alphabet that differ only in lcode (§4) are all in it or none of them. The text says it of
  each symbol. The reference decoder leaves out all of them when the last one stands for too much. -/
  wholeGroups : Bool
deriving Repr, DecidableEq

/-- Where the texts and the decoders of browsers differ (spec 060 FR6). -/
structure Rules where
  /-- Whether a stream may have a large window. RFC 7932 has none. -/
  largeWindow : Option LargeWindow := none
  /-- Whether a copy may go over the end of the LZ77 dictionary: "the reference continues to copy […] bytes from the regular LZ77
  window starting at the beginning" (RFC 9841 §3.2). The reference decoder refuses such a copy. -/
  copiesCross : Bool := true
  /-- Whether what the header has more than the stream uses makes the stream invalid: block types and trees that nothing has (§6, §7.3),
  and a block of the type of the one before (§2). The reference decoder doesn't look at it. -/
  isHeldToUse : Bool := true
deriving Repr, DecidableEq

/-- What RFC 7932 says, with the LZ77 dictionary of RFC 9841. -/
def Rules.standard : Rules := {}
/-- What RFC 9841 says: "WBITS. Must have value in range 10 to 62", and no symbol for "a distance larger than ((1 << 63) - 4)". -/
def Rules.shared : Rules := { largeWindow := some ⟨62, 2 ^ 63 - 4, false⟩ }
/-- What the reference decoder does. -/
def Rules.reference : Rules := { copiesCross := false, isHeldToUse := false }
/-- What the reference decoder does when it is told to take large windows: "A decoder that does not support 64-bit integers may
reject a stream if WBITS is higher than 30 or a distance symbol from the distance alphabet is able to encode a distance larger
than 2147483644" (RFC 9841 §6). -/
def Rules.referenceLarge : Rules := { Rules.reference with largeWindow := some ⟨30, 2147483644, true⟩ }

/-! ## The header of a stream (§9.1) -/

/-- The sliding window. -/
structure Window where
  /-- "the maximum value of any non-dictionary reference backward distance": (1 << WBITS) - 16. -/
  size : Nat
  /-- What limits the distance alphabet of a stream with a large window. -/
  large : Option LargeWindow := none
deriving Repr, DecidableEq

/-- "window size = (1 << WBITS) - 16" -/
def Window.ofBits (bits : Nat) (large : Option LargeWindow := none) : Window := ⟨Gen.Brotli.windowSize bits, large⟩

/-- The code of WBITS (§9.1). The "bit pattern 0010001 is invalid and must not be used". -/
def windowBits : Tree := printed Gen.Brotli.windowBits

/-- The window by the code of WBITS. The pattern that is invalid is, with a 0 after it, the beginning of a large window's: "8 bits:
Value 00010001 to indicate a large window brotli stream" and "6 bits: WBITS" (RFC 9841 §6). -/
def ofWindowBits (rules : Rules) : Option Nat → Reader Error Window
  | some bits => pure (.ofBits bits)
  | none => match rules.largeWindow with
    | none => .fail .windowBits
    | some large => do
      if ← .flag then .fail .windowBits
      else
        let bits ← .number 6
        if bits < 10 || large.bits < bits then .fail .windowBits else pure (.ofBits bits large)

/-- "1..7 bits: WBITS, a value in the range 10..24, encoded with the following variable-length code" (§9.1). -/
def readWindow (rules : Rules) : Reader Error Window := do ofWindowBits rules (← windowBits.read)

/-! ## The lengths of a meta-block (§9.2) -/

/-- What a meta-block is, by its first fields. -/
inductive Kind where
  /-- ISLASTEMPTY: "the meta-block and the brotli stream ends at that bit". -/
  | none
  /-- MNIBBLES is 0: `length` is MSKIPLEN, "the number of metadata bytes". -/
  | metadata (last : Bool) (length : Nat)
  /-- ISUNCOMPRESSED: "the rest of the meta-block contains MLEN bytes of literal data". -/
  | uncompressed (length : Nat)
  /-- `length` is MLEN, "the length of the meta-block uncompressed data in bytes". -/
  | compressed (last : Bool) (length : Nat)
deriving Repr, DecidableEq

/-- A length less 1 in `count` parts of `bits` bits, of which the last one must not be 0 if there are more than `least`. -/
def readLength (count bits least : Nat) (e : Error) : Reader Error Nat := do
  let n ← .number (count * bits)
  if least < count && n < 2 ^ ((count - 1) * bits) then .fail e else pure (n + 1)

/-- The first fields of a meta-block, up to ISUNCOMPRESSED, and the bits before the next byte where bytes follow. -/
def readKind : Reader Error Kind := do
  let last ← .flag
  let empty ← (if last then .flag else pure false)
  if empty then
    .zeros .lastPadding
    pure .none
  else
    let pattern ← .number 2
    let nibbles := Gen.Brotli.nibbles[pattern]!
    if nibbles = 0 then
      if ← .flag then .fail .reserved
      else
        let bytes ← .number 2
        let length ← (if bytes = 0 then pure 0 else readLength bytes 8 1 .metadataLength)
        .zeros .padding
        pure (.metadata last length)
    else
      let length ← readLength nibbles 4 4 .metaBlockLength
      let uncompressed ← (if last then pure false else .flag)
      if uncompressed then
        .zeros .padding
        pure (.uncompressed length)
      else pure (.compressed last length)

/-- The rows of the "variable-length code" of NBLTYPESL, NBLTYPESI, NBLTYPESD, NTREESL and NTREESD (§9.2). -/
def countRows : Tree := printed (Gen.Brotli.counts.zipIdx.map fun ((_, _, bits), i) => (i, bits))

/-- A number from 1 to 256 by that code, which has a row for every sequence of bits. -/
def readCount : Reader Error Nat := do
  let some row ← countRows.read | .fail .codeSpace
  let (first, more, _) := Gen.Brotli.counts[row]!
  return first + (← .number more)

/-! ## Blocks (§6) -/

/-- "Each block count in the compressed data is represented with a pair <block count code, extra bits>" (§6). -/
def readBlockCount (code : Code) : Reader Error Nat := do
  let (first, extra) := Gen.Brotli.blockCounts[← code.read]!
  return first + (← .number extra)

/-- The block types of a category of symbols, which are literals, insert-and-copy lengths, or distances. -/
structure Types where
  /-- NBLTYPES. -/
  count : Nat
  /-- The codes of block types and of block counts, which are there when there are several types. -/
  codes : Option (Code × Code)
deriving Repr, DecidableEq

/-- The current block of a category. -/
structure Block where
  /-- Its type: "the first block of each block category is type 0" (§2). -/
  type : Nat := 0
  /-- "the block type that preceded the current type" -/
  before : Nat := 1
  /-- How many symbols it has left; "set block count, BLEN_i to 16777216" when there is one type (§10). -/
  left : Nat := 16777216
  /-- The block types that the category had so far in this meta-block, each as a bit. -/
  seen : Nat := 1
deriving Repr, DecidableEq

/-- NBLTYPES for a category, and what follows it when there are several types. -/
def readTypes : Reader Error (Types × Block) := do
  let count ← readCount
  if count = 1 then pure (⟨count, none⟩, {})
  else
    let types ← readCode { size := count + Gen.Brotli.blockTypeSymbols }
    let counts ← readCode { size := Gen.Brotli.blockCountAlphabet }
    let left ← readBlockCount counts
    pure (⟨count, some (types, counts)⟩, { left })

/-- The next block of a category, from a block-switch command. "A block type symbol 0 means that the new block type is the same as
the type of the previous block from the same block category, i.e., the block type that preceded the current type, while a block
type symbol 1 means that the new block type equals the current block type plus one. If the current block type is the maximal
possible, then a block type symbol of 1 results in wrapping to a new block type of 0. Block type symbols 2..257 represent block
types 0..255" (§6). -/
def Types.switch (rules : Rules) (t : Types) (b : Block) : Reader Error Block :=
  match t.codes with
  | none => .fail .blockSwitch
  | some (types, counts) => do
    let type := match ← types.read with
      | 0 => b.before
      | 1 => if b.type + 1 < t.count then b.type + 1 else 0
      | s => s - 2
    if rules.isHeldToUse && type = b.type then .fail .sameBlockType
    else pure { type, before := b.type, left := ← readBlockCount counts, seen := b.seen ||| 1 <<< type }

/-- The block that the next symbol of the category is in. "Whenever an element of a category is needed, and the block count for that
category has reached zero, then a new block type and count are read from the stream just before reading that next element" (§2). -/
@[inline] def Types.next (rules : Rules) (t : Types) (b : Block) : Reader Error Block :=
  if b.left = 0 then t.switch rules b else pure b

/-- Whether the blocks of a category had all of its types. -/
def Types.areUsed (t : Types) (b : Block) : Bool := b.seen + 1 = 1 <<< t.count

/-! ## Context maps (§7.3) -/

/-- The values of a context map: `left` after the ones in `read`, the last one first. "0: value zero", and up to `runs`, which
is RLEMAX, "repeat a zero (1 << RLEMAX) to (1 << (RLEMAX+1))-1 times, read RLEMAX bits for repeat length". The next `zeros` of
them are such zeros. -/
def readMapValues (code : Code) (runs : Nat) : (left zeros : Nat) → (read : List Nat) → Reader Error (List Nat)
  | 0, _, read => pure read.reverse
  | left + 1, zeros + 1, read => readMapValues code runs left zeros (0 :: read)
  | left + 1, 0, read => do
    let s ← code.read
    if s = 0 || runs < s then readMapValues code runs left 0 ((s - runs) :: read)
    else
      let count := 2 ^ s + (← .number s)
      if left + 1 < count then .fail .contextMapRepeat else readMapValues code runs left (count - 1) (0 :: read)

/-- RLEMAX: "1..5 bits: RLEMAX, 0 is encoded with one 0 bit, and values 1..16 are encoded with bit pattern xxxx1" (§7.3). -/
def readRuns : Reader Error Nat := do if ← .flag then return (← .number 4) + 1 else pure 0

/-- NTREES, and a context map of `size` values: "the context map has only zero values" when NTREES is 1 (§9.2). "IMTF bit, if set, we
do an inverse move-to-front transform on the values in the context map to get the prefix code indexes", by the text's C function:
"Each value in the context map is an integer between 0 and 255". -/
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

/-- "the size of the distance symbol alphabet is (16 + NDIRECT + (48 << NPOSTFIX))". In a large window "the theoretical maximum size
of the distance alphabet is (16 + NDIRECT + (124 << NPOSTFIX))", and "the alphabet is not allowed to contain a distance symbol
able to represent a distance larger than" a limit "when its extra bits have their maximum value" (RFC 9841 §6). That distance grows
with the symbol. -/
def distanceAlphabet (w : Window) (npostfix ndirect : Nat) : Alphabet :=
  match w.large with
  | none => { size := Gen.Brotli.distanceAlphabet npostfix ndirect }
  | some large =>
    let largest (s : Nat) : Nat :=
      let dcode := 16 + ndirect + s
      Gen.Brotli.distance npostfix ndirect dcode (2 ^ Gen.Brotli.ndistbits npostfix ndirect dcode - 1)
    let symbols := ((List.range (124 <<< npostfix)).takeWhile fun s => largest s ≤ large.distance).length
    let symbols := if large.wholeGroups then symbols >>> npostfix <<< npostfix else symbols
    { size := 16 + ndirect + symbols, written := 16 + ndirect + 124 <<< npostfix }

/-! ## The rest of a meta-block's header (§9.2) -/

/-- What the header of a compressed meta-block says, except for its length. -/
structure Codes where
  literalTypes : Types
  commandTypes : Types
  distanceTypes : Types
  /-- NPOSTFIX and NDIRECT. -/
  npostfix : Nat
  ndirect : Nat
  /-- CMODE, the "context mode for each literal block type". -/
  modes : Array Nat
  /-- CMAPL and CMAPD, the context maps of literals and distances. -/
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
  | count + 1, read => do readModes count (read.push (← .number 2))

/-- What follows the block types. -/
def readCodesOf (rules : Rules) (w : Window) (literalTypes commandTypes distanceTypes : Types) : Reader Error Codes := do
  let npostfix ← .number 2
  let ndirect := (← .number 4) <<< npostfix
  let modes ← readModes literalTypes.count #[]
  let (literalTrees, literalMap) ← readContextMap rules (Gen.Brotli.literalContexts * literalTypes.count)
  let (distanceTrees, distanceMap) ← readContextMap rules (Gen.Brotli.distanceContexts * distanceTypes.count)
  let literals ← readCodes { size := Gen.Brotli.literalAlphabet } literalTrees #[]
  let commands ← readCodes { size := Gen.Brotli.commandAlphabet } commandTypes.count #[]
  let distances ← readCodes (distanceAlphabet w npostfix ndirect) distanceTrees #[]
  pure { literalTypes, commandTypes, distanceTypes, npostfix, ndirect, modes, literalMap, distanceMap, literals, commands, distances }

end Compression.Brotli
