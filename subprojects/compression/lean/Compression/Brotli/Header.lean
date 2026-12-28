import Compression.Brotli.Code
import Compression.Format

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
deriving Repr, DecidableEq

/-- What RFC 7932 says, with the LZ77 dictionary of RFC 9841. -/
def Rules.standard : Rules := {}
/-- What RFC 9841 says: "WBITS. Must have value in range 10 to 62", and no symbol for "a distance larger than ((1 << 63) - 4)". -/
def Rules.shared : Rules := { largeWindow := some ⟨62, 2 ^ 63 - 4, false⟩ }
/-- What the reference decoder does. -/
def Rules.reference : Rules := { copiesCross := false }
/-- What the reference decoder does when it is told to take large windows: "A decoder that does not support 64-bit integers may
reject a stream if WBITS is higher than 30 or a distance symbol from the distance alphabet is able to encode a distance larger
than 2147483644" (RFC 9841 §6). -/
def Rules.referenceLarge : Rules := { largeWindow := some ⟨30, 2147483644, true⟩, copiesCross := false }

/-! ## The header of a stream (§9.1) -/

/-- The sliding window. -/
structure Window where
  /-- "the maximum value of any non-dictionary reference backward distance": (1 << WBITS) - 16. -/
  size : Nat
  /-- What limits the distance alphabet of a stream with a large window. -/
  large : Option LargeWindow := none
deriving Repr, DecidableEq

/-- "window size = (1 << WBITS) - 16" -/
def Window.ofBits (bits : Nat) (large : Option LargeWindow := none) : Window := ⟨2 ^ bits - 16, large⟩

/-- "1..7 bits: WBITS, a value in the range 10..24, encoded with the following variable-length code". A 1, three 0s, and 1 in
three bits are "invalid and must not be used"; with a 0 after them they are the beginning of a large window's: "8 bits: Value
00010001 to indicate a large window brotli stream" and "6 bits: WBITS" (RFC 9841 §6). -/
def readWindow (rules : Rules) : Reader Error Window := do
  if ← .flag then
    match ← .number 3 with
    | 0 => match ← .number 3 with
      | 0 => pure (.ofBits 17)
      | 1 => match rules.largeWindow with
        | none => .fail .windowBits
        | some large => do
          if ← .flag then .fail .windowBits
          else
            let bits ← .number 6
            if bits < 10 || large.bits < bits then .fail .windowBits else pure (.ofBits bits large)
      | n => pure (.ofBits (8 + n))
    | n => pure (.ofBits (17 + n))
  else pure (.ofBits 16)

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
    let nibbles ← .number 2
    if nibbles = 3 then
      if ← .flag then .fail .reserved
      else
        let bytes ← .number 2
        let length ← (if bytes = 0 then pure 0 else readLength bytes 8 1 .metadataLength)
        .zeros .padding
        pure (.metadata last length)
    else
      let length ← readLength (nibbles + 4) 4 4 .metaBlockLength
      let uncompressed ← (if last then pure false else .flag)
      if uncompressed then
        .zeros .padding
        pure (.uncompressed length)
      else pure (.compressed last length)

/-- A number from 1 to 256, by the "variable-length code" of NBLTYPESL, NBLTYPESI, NBLTYPESD, NTREESL and NTREESD. -/
def readCount : Reader Error Nat := do
  if ← .flag then
    let bits ← .number 3
    pure (2 ^ bits + 1 + (← .number bits))
  else pure 1

/-! ## Blocks (§6) -/

/-- The first block count of each block count code, and its number of extra bits. -/
def blockCounts : Array (Nat × Nat) := #[
  (1, 2), (5, 2), (9, 2), (13, 2), (17, 3), (25, 3), (33, 3), (41, 3), (49, 4), (65, 4), (81, 4), (97, 4), (113, 5), (145, 5),
  (177, 5), (209, 5), (241, 6), (305, 6), (369, 7), (497, 8), (753, 9), (1265, 10), (2289, 11), (4337, 12), (8433, 13),
  (16625, 24)]

/-- "a pair <block count code, extra bits>" -/
def readBlockCount (code : Code) : Reader Error Nat := do
  let (first, extra) := blockCounts[← code.read]!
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
deriving Repr, DecidableEq

/-- NBLTYPES for a category, and what follows it when there are several types. -/
def readTypes : Reader Error (Types × Block) := do
  let count ← readCount
  if count = 1 then pure (⟨count, none⟩, {})
  else
    let types ← readCode { size := count + 2 }
    let counts ← readCode { size := 26 }
    let left ← readBlockCount counts
    pure (⟨count, some (types, counts)⟩, { left })

/-- The next block of a category, from a block-switch command. "A block type symbol 0 means that the new block type is the same as
the type of the previous block from the same block category, i.e., the block type that preceded the current type, while a block
type symbol 1 means that the new block type equals the current block type plus one. If the current block type is the maximal
possible, then a block type symbol of 1 results in wrapping to a new block type of 0. Block type symbols 2..257 represent block
types 0..255". -/
def Types.switch (t : Types) (b : Block) : Reader Error Block :=
  match t.codes with
  | none => .fail .blockSwitch
  | some (types, counts) => do
    let type := match ← types.read with
      | 0 => b.before
      | 1 => if b.type + 1 < t.count then b.type + 1 else 0
      | s => s - 2
    pure { type, before := b.type, left := ← readBlockCount counts }

/-- The block that the next symbol of the category is in. -/
@[inline] def Types.next (t : Types) (b : Block) : Reader Error Block := if b.left = 0 then t.switch b else pure b

/-! ## Context maps (§7.3) -/

/-- The values of a context map: `left` after the ones in `read`, the last one first. "0: value zero", and up to `runs`, which is
RLEMAX, "repeat a zero (1 << RLEMAX) to (1 << (RLEMAX+1))-1 times, read RLEMAX bits for repeat length". `fuel` is not less than
`left`. -/
def readMapValues (code : Code) (runs : Nat) : (fuel left : Nat) → (read : List Nat) → Reader Error (List Nat)
  | 0, _, read => pure read.reverse
  | fuel + 1, left, read =>
    if left = 0 then pure read.reverse
    else do
      let s ← code.read
      if s = 0 || runs < s then readMapValues code runs fuel (left - 1) ((s - runs) :: read)
      else
        let count := 2 ^ s + (← .number s)
        if left < count then .fail .contextMapRepeat
        else readMapValues code runs fuel (left - count) (List.replicate count 0 ++ read)

/-- The "inverse move-to-front transform" of the text's C function: `mtf` is its array of 256 bytes. -/
def moveToFront : (mtf : List Nat) → (values : List Nat) → List Nat
  | _, [] => []
  | mtf, index :: values =>
    let value := mtf.getD index 0
    value :: moveToFront (value :: mtf.eraseIdx index) values

/-- NTREES, and a context map of `size` values: "the context map has only zero values" when NTREES is 1 (§9.2). -/
def readContextMap (size : Nat) : Reader Error (Nat × Array Nat) := do
  let trees ← readCount
  if trees = 1 then pure (trees, Array.replicate size 0)
  else
    let hasRuns ← .flag
    let runs ← (if hasRuns then return (← .number 4) + 1 else pure 0)
    let code ← readCode { size := trees + runs }
    let values ← readMapValues code runs size size []
    if ← .flag then pure (trees, (moveToFront (List.range 256) values).toArray) else pure (trees, values.toArray)

/-! ## Distances (§4) -/

/-- "ndistbits = 1 + ((dcode - NDIRECT - 16) >> (NPOSTFIX + 1))", where `s` is dcode - NDIRECT - 16. -/
def distanceBits (npostfix s : Nat) : Nat := 1 + s >>> (npostfix + 1)

/-- "hcode = (dcode - NDIRECT - 16) >> NPOSTFIX", "lcode = (dcode - NDIRECT - 16) & POSTFIX_MASK", "offset = ((2 + (hcode & 1)) <<
ndistbits) - 4", and "distance = ((offset + dextra) << NPOSTFIX) + lcode + NDIRECT + 1". -/
def distanceOf (npostfix ndirect s dextra : Nat) : Nat :=
  let hcode := s >>> npostfix
  let lcode := s % 2 ^ npostfix
  let offset := ((2 + hcode % 2) <<< distanceBits npostfix s) - 4
  ((offset + dextra) <<< npostfix) + lcode + ndirect + 1

/-- "the size of the distance symbol alphabet is (16 + NDIRECT + (48 << NPOSTFIX))". In a large window "the theoretical maximum size
of the distance alphabet is (16 + NDIRECT + (124 << NPOSTFIX))", and "the alphabet is not allowed to contain a distance symbol
able to represent a distance larger than" a limit "when its extra bits have their maximum value" (RFC 9841 §6). That distance grows
with the symbol. -/
def distanceAlphabet (w : Window) (npostfix ndirect : Nat) : Alphabet :=
  match w.large with
  | none => { size := 16 + ndirect + 48 <<< npostfix }
  | some large =>
    let largest (s : Nat) : Nat := distanceOf npostfix ndirect s (2 ^ distanceBits npostfix s - 1)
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
def readCodesOf (w : Window) (literalTypes commandTypes distanceTypes : Types) : Reader Error Codes := do
  let npostfix ← .number 2
  let ndirect := (← .number 4) <<< npostfix
  let modes ← readModes literalTypes.count #[]
  let (literalTrees, literalMap) ← readContextMap (64 * literalTypes.count)
  let (distanceTrees, distanceMap) ← readContextMap (4 * distanceTypes.count)
  let literals ← readCodes { size := 256 } literalTrees #[]
  let commands ← readCodes { size := 704 } commandTypes.count #[]
  let distances ← readCodes (distanceAlphabet w npostfix ndirect) distanceTrees #[]
  pure { literalTypes, commandTypes, distanceTypes, npostfix, ndirect, modes, literalMap, distanceMap, literals, commands, distances }

end Compression.Brotli
