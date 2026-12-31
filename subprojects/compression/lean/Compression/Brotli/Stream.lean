import Compression.Brotli.Header
import Compression.Brotli.Shared

/-!
# Brotli (RFC 7932)

"This document specifies a method for representing a sequence of bytes as a (usually shorter) sequence of bits and a method for
packing the latter bit sequence into bytes" (§1.3). "The purpose of this specification is to define a lossless compressed data
format that: is independent of CPU type, operating system, file system, and character set; hence, it can be used for interchange.
can be produced or consumed, even for an arbitrarily long, sequentially presented input data stream, using only an a priori
bounded amount of intermediate storage; hence, it can be used in data communications or similar structures, such as Unix filters."
"This document is the authoritative specification of the brotli compressed data format. It defines the set of valid brotli
compressed data streams and a decoder algorithm that produces the uncompressed data stream from a valid brotli compressed data
stream" (§1.1). "Unless otherwise indicated below, a compliant decompressor must be able to accept and decompress any data set
that conforms to all the specifications presented here" (§1.4), and "As with any compressed file formats, decompressor
implementations should handle all compressed data byte sequences, not only those that conform to this specification, where
non-conformant compressed data sequences should be rejected as invalid" (§12): each such way is an `Error`.

"A compressed data set consists of a header and a series of meta-blocks. Each meta-block decompresses to a sequence of 0 to
16,777,216 (16 MiB) uncompressed bytes. The final uncompressed data is the concatenation of the uncompressed sequences from each
meta-block." "Each meta-block is compressed using a combination of the LZ77 algorithm (Lempel-Ziv 1977, [LZ77]) and Huffman
coding. The result of Huffman coding is referred to here as a "prefix code". The prefix codes for each meta-block are independent
of those for previous or subsequent meta-blocks; the LZ77 algorithm may use a reference to a duplicated string occurring in a
previous meta-block, up to the sliding window size of uncompressed bytes before. In addition, in the brotli format, a string
reference may instead refer to a static dictionary entry" (§2)

A stream is a series of meta-blocks, and a compressed one a series of commands: how many literals come, the literals, and a copy
of what was before or of a word of the static dictionary. Here the elements are the header of a meta-block, what says how many
literals and bytes to copy there are, a literal, a distance, and what the distance stands for.

`Compression.Brotli.Compress` has what the text says to compressors (§1.4, §11, §12). §11 is "not part of the definition of the
format, and a compressor need not follow it in order to be compliant".
-/

namespace Compression.Brotli

/-! ## Where a decoder is -/

/-- "The ring buffer of the four last distances is initialized by the values 16, 15, 11, and 4 (i.e., the fourth-to-last is set to
16, the third-to-last to 15, the second-to-last to 11, and the last distance to 4) at the beginning of the *stream* (as opposed to
the beginning of the meta-block), and it is not reset at meta-block boundaries" (§4). -/
structure Past where
  last : Nat
  second : Nat
  third : Nat
  fourth : Nat
deriving Repr, DecidableEq

/-- Those at the beginning of a stream. -/
def Past.start : Past := match Gen.Brotli.firstDistances with
  | [last, second, third, fourth] => { last, second, third, fourth }
  | _ => ⟨0, 0, 0, 0⟩

/-- What stays the same in a compressed meta-block. -/
structure Header where
  window : Window
  /-- ISLAST. -/
  isLast : Bool
  codes : Codes
deriving Repr, DecidableEq

/-- A compressed meta-block. "Each meta-block consists of two parts: a meta-block header that describes the representation of the
compressed data part and a compressed data part." "The prefix code descriptions for each meta-block appear in a compact form just
before the compressed data in the meta-block header" (§2) -/
structure MetaBlock where
  header : Header
  past : Past
  /-- How many bytes of MLEN are left. -/
  left : Nat
  /-- The current block of each category. -/
  literals : Block
  commands : Block
  distances : Block
deriving Repr, DecidableEq

/-- Where in a stream a decoder is. -/
inductive State where
  /-- At the beginning. -/
  | start
  /-- At the header of a meta-block. -/
  | header (window : Window) (past : Past)
  /-- At `length` bytes of metadata. -/
  | metadata (window : Window) (past : Past) (isLast : Bool) (length : Nat)
  /-- In an uncompressed meta-block, with one byte left and `more` after it. -/
  | uncompressed (window : Window) (past : Past) (more : Nat)
  /-- At a command. -/
  | command (m : MetaBlock)
  /-- At a literal, with `more` after it, and then a copy of `length` bytes from `distance`, if that is known already. -/
  | literal (m : MetaBlock) (more length : Nat) (distance : Option Nat)
  /-- At the distance of a copy of `length` bytes. -/
  | distance (m : MetaBlock) (length : Nat)
  /-- At a copy of `length` bytes. `isLast` says that the distance is the last one again. -/
  | copy (m : MetaBlock) (length distance : Nat) (isLast : Bool)
  /-- After the last byte of a compressed meta-block. -/
  | whole (m : MetaBlock)
  /-- After the last meta-block. -/
  | finish
deriving Repr, DecidableEq

/-- What follows a meta-block. -/
def State.after (isLast : Bool) (window : Window) (past : Past) : State := if isLast then .finish else .header window past

/-- What follows something that has given some of a meta-block's bytes: the meta-block ends with the last of them, and otherwise
goes on with `s`. "The number of commands in the meta-block is such that the sum of the uncompressed bytes produced (i.e., the
number of literals inserted plus the number of bytes copied from past data or generated from the static dictionary) over all the
commands gives the uncompressed length, MLEN encoded in the meta-block header. If the total number of uncompressed bytes produced
after the insert part of the last command equals MLEN, then the copy length of the last command is ignored and will not produce
any uncompressed output. In this case, the copy length of the last command can have any value" (§9.3) "The last command in the
meta-block may end with the last literal if the total uncompressed length of the meta-block has been satisfied. In that case,
there is no distance in the last command, and the copy length is ignored" (§2) -/
def MetaBlock.goOn (m : MetaBlock) (s : State) : State := if m.left = 0 then .whole m else s

/-- The end of a compressed meta-block, "detected by the number of uncompressed bytes produced" (§6). Only here is it known which
block types it had. -/
def MetaBlock.finish (rules : Rules) (m : MetaBlock) : Reader Error (Next State) :=
  let { codes, .. } := m.header
  let areUsed := codes.literalTypes.areUsed m.literals && codes.commandTypes.areUsed m.commands &&
    codes.distanceTypes.areUsed m.distances
  if rules.isHeldToUse && !areUsed then .fail .unusedBlockType
  else pure (.more .nothing (.after m.header.isLast m.header.window m.past))

/-- Where a decoder is when `literals` are to come, and then a copy of `length` bytes from `distance`, if that is known. -/
def MetaBlock.inCommand (m : MetaBlock) (literals length : Nat) (distance : Option Nat) : State :=
  match literals, distance with
  | more + 1, _ => .literal m more length distance
  | 0, none => .distance m length
  | 0, some distance => .copy m length distance true

/-! ## Commands (§5) -/

/-- The insert length code and the copy length code of an insert-and-copy length code. "We describe the insert-and-copy length
code alphabet in terms of the (not directly used) insert length code and copy length code alphabets." "First, look up the cell
with the 64 value range containing the insert-and-copy length code; this gives the insert length code and the copy length code
ranges, both 8 values long. The copy length code within its range is determined by bits 0..2 (counted from the lsb) of the
insert-and-copy length code. The insert length code within its range is determined by bits 3..5 (counted from the lsb) of the
insert-and-copy length code" (§5) -/
def lengthCodes (s : Nat) : Nat × Nat :=
  let (insert, copy) := Gen.Brotli.cells[s / 64]!
  (insert + Gen.Brotli.insertCode.of s, copy + Gen.Brotli.copyCode.of s)

/-- What follows the lengths of a command. The number of literals is held to MLEN here (§9.3), before they are read, as the
reference decoder does when it gives out what it has. -/
def MetaBlock.insert (m : MetaBlock) (literals length : Nat) (distance : Option Nat) : Reader Error (Next State) :=
  if m.left < literals then .fail .tooLong else pure (.more .nothing (m.inCommand literals length distance))

/-- What begins a command: how many literals it has, and how many bytes it copies. "The compressed data consists of a series of
commands. Each command consists of two parts: a sequence of literal bytes (of strings that have not been detected as duplicated
within the sliding window) and a pointer to a duplicated string, which is represented as a pair <length, backward distance>. There
can be zero literal bytes in the command. The minimum length of the string to be duplicated is two, but the last command in the
meta-block is permitted to have only literals and no pointer to a string to duplicate. Each command in the compressed data is
represented using three categories of prefix codes: 1) One set of prefix codes are for the literal sequence lengths (also referred
to as literal insertion lengths) and backward copy lengths. That is, a single code word represents two lengths: one of the literal
sequence and one of the backward copy. 2) One set of prefix codes are for literals. 3) One set of prefix codes are for distances."
"The insert-and-copy length and distance prefix codes may be followed by extra bits that are added to the base values determined
by the codes. The number of extra bits is determined by the code. One meta-block command then appears as a sequence of prefix
codes: Insert-and-copy length, literal, literal, ..., literal, distance where the insert-and-copy length defines an insertion
length and a copy length. The insertion length determines the number of literals that immediately follow. The distance defines how
far back to go for the copy and the copy length determines the number of bytes to copy. The resulting uncompressed data is the
sequence of bytes: literal, literal, ..., literal, copy, copy, ..., copy where the number of literal bytes and copy bytes are
determined by the insert-and-copy length code. (The number of bytes copied for a static dictionary entry can vary from the copy
length.)" (§2)

"Each <insertion length, copy length> pair in the compressed data part of a meta-block is represented with the following triplet:
<insert-and-copy length code, insert extra bits, copy extra bits> The insert-and-copy length code, the insert extra bits, and the
copy extra bits are encoded back-to-back, the insert-and-copy length code is encoded using a prefix code over the insert-and-copy
length code alphabet, while the extra bits values are encoded as fixed-width integer values. The number of insert and copy extra
bits can be 0..24, and they are dependent on the insert-and-copy length code." "Given the insert length and copy length codes, the
actual insert and copy lengths can be obtained by reading the number of extra bits given by the tables above." "Some of the
insert-and-copy length codes also express the fact that the distance symbol of the distance in the same command is 0, i.e., the
distance component of the command is the same as that of the previous command. In this case, the distance code and extra bits for
the distance are omitted from the compressed data stream." "If the insert-and-copy length code is between 0 and 127, the distance
code of the command is set to zero (the last distance reused)" (§5)

"The compressed data part of a meta-block consists of a series of commands. Each command has the following format" (§9.3) Here
come

* "Block type code for next insert-and-copy block type, appears only if NBLTYPESI >= 2 and the previous insert-and-copy block
  count is zero"
* "Block count code + extra bits for next insert-and-copy block count, appears only if NBLTYPESI >= 2 and the previous
  insert-and-copy block count is zero"
* "Insert-and-copy length, encoded as in Section 5, using the insert-and-copy length prefix code with the current insert-and-copy
  block type index"
* "Insert length number of literals, with the following format": `literal` has it. -/
def command (rules : Rules) (m : MetaBlock) : Reader Error (Next State) := do
  let { codes, .. } := m.header
  let commands ← codes.commandTypes.next rules m.commands
  let s ← codes.commands[commands.type]!.read
  let (insertCode, copyCode) := lengthCodes s
  let (insert, extra) := Gen.Brotli.insertLengths[insertCode]!
  let insert := insert + (← .number extra)
  let (copy, extra) := Gen.Brotli.copyLengths[copyCode]!
  let copy := copy + (← .number extra)
  { m with commands := { commands with left := commands.left - 1 } }.insert insert copy
    (if s < Gen.Brotli.implicitDistances then some m.past.last else none)

/-! ## Literals (§7.1) -/

/-- The Context ID of a literal by its context mode. "The context for encoding the next literal is defined by the last two bytes
in the stream (p1, p2, where p1 is the most recent byte), regardless of whether these bytes are produced by uncompressed
meta-blocks, backward references, static dictionary references, or by literal insertions. At the start of the stream, p1 and p2
are initialized to zero." "LSB6, where the Context ID is the value of six least significant bits of p1, MSB6, where the Context ID
is the value of six most significant bits of p1, UTF8, where the Context ID is a complex function of p1, p2, optimized for text
compression, and Signed, where Context ID is a complex function of p1, p2, optimized for compressing sequences of signed integers.
The Context ID for the UTF8 and Signed context modes is computed using the following lookup tables Lut0, Lut1, and Lut2." "From
the lookup tables defined above and the operations to compute the context IDs, we can see that context IDs for literals are in the
range of 0..63. The context modes LSB6, MSB6, UTF8, and Signed are denoted by integers 0, 1, 2, 3" (§7.1) -/
def contextOf (mode : Nat) (out : ByteArray) : Nat :=
  let p1 := if 1 ≤ out.size then out[out.size - 1]! else 0
  let p2 := if 2 ≤ out.size then out[out.size - 2]! else 0
  match mode with
  | 0 => Gen.Brotli.LSB6 p1 p2
  | 1 => Gen.Brotli.MSB6 p1 p2
  | 2 => Gen.Brotli.UTF8 p1 p2
  | _ => Gen.Brotli.Signed p1 p2

/-- A literal: "For the literal and distance elements, the respective block type is used in combination with other context
information to determine which prefix code to use for the next element" (§2)

* "Block type code for next literal block type, appears only if NBLTYPESL >= 2 and the previous literal block count is zero"
* "Block count code + extra bits for next literal block count, appears only if NBLTYPESL >= 2 and the previous literal block count
  is zero"
* "Next byte of the uncompressed data, encoded with the literal prefix code with the index determined by the previous two bytes of
  the uncompressed data, the current literal block type, and the context map, as described in Section 7.3" (§9.3): "index of
  literal prefix code = CMAPL[64 * BTYPE_L + CIDL]" (§7.3). -/
def literal (rules : Rules) (m : MetaBlock) (more length : Nat) (distance : Option Nat) (out : ByteArray) :
    Reader Error (Next State) := do
  let { codes, .. } := m.header
  let literals ← codes.literalTypes.next rules m.literals
  let context := contextOf codes.modes[literals.type]! out
  let b ← codes.literals[codes.literalMap[Gen.Brotli.literalContexts * literals.type + context]!]!.read
  let m := { m with literals := { literals with left := literals.left - 1 }, left := m.left - 1 }
  pure (.more (.byte b.toUInt8) (m.goOn (m.inCommand more length distance)))

/-! ## Distances (§4) -/

/-- The distance of a symbol below 16, which is 0 when it "resolves to a zero or negative value": the last ones, and "last
distance - 1", "last distance + 1" and so on up to 3, and the same for the "second-to-last distance". -/
def Past.special (p : Past) (s : Nat) : Nat :=
  let (which, more) := Gen.Brotli.specialDistances[s]!
  let distance := match which with
    | 0 => p.last
    | 1 => p.second
    | 2 => p.third
    | _ => p.fourth
  (distance + more).toNat

/-- The distance of a command. "Each distance in the compressed data part of a meta-block is represented with a pair <distance
code, extra bits>. The distance code and the extra bits are encoded back-to-back, the distance code is encoded using a prefix code
over the distance alphabet, while the extra bits value is encoded as a fixed-width integer value. The number of extra bits can be
0..24, and it is dependent on the distance code" (§4)

* "Block type code for next distance block type, appears only if NBLTYPESD >= 2 and the previous distance block count is zero"
* "Block count code + extra bits for next distance block count, appears only if NBLTYPESD >= 2 and the previous distance block
  count is zero"
* "Distance code, encoded as in Section 4, using the distance prefix code with the index determined by the copy length, the
  current distance block type, and the distance context map, as described in Section 7.3, appears only if the distance code is not
  an implicit 0, as indicated by the insert-and-copy length code" (§9.3): "index of distance prefix code = CMAPD[4 * BTYPE_D +
  CIDD]" (§7.3). "The context for encoding a distance code is defined by the copy length corresponding to the distance. The
  context IDs are 0, 1, 2, and 3 for copy lengths 2, 3, 4, and more than 4, respectively" (§7.2)

An implicit distance reads none of the three, which §9.3 says only of the last one and §10 of all. Erratum 6977 corrects §9.3
(`docs/spec-issues/brotli-implicit-distances.md`).

"If NDIRECT is greater than zero, then the next NDIRECT distance symbols, from 16 to 15 + NDIRECT, represent distances from 1 to
NDIRECT. Neither the special distance symbols nor the NDIRECT direct distance symbols are followed by any extra bits" (§4) -/
def distance (rules : Rules) (m : MetaBlock) (length : Nat) : Reader Error (Next State) := do
  let { codes, .. } := m.header
  let distances ← codes.distanceTypes.next rules m.distances
  let s ← codes.distances[codes.distanceMap[Gen.Brotli.distanceContexts * distances.type + min (length - 2) 3]!]!.read
  let m := { m with distances := { distances with left := distances.left - 1 } }
  let { npostfix, ndirect, .. } := codes
  if s < 16 then
    let distance := m.past.special s
    if distance = 0 then .fail .distance else pure (.more .nothing (.copy m length distance (s = 0)))
  else if s < 16 + ndirect then pure (.more .nothing (.copy m length (s - 15) false))
  else
    let dextra ← .number (Gen.Brotli.ndistbits npostfix ndirect s)
    pure (.more .nothing (.copy m length (Gen.Brotli.distance npostfix ndirect s dextra) false))

/-! ## Copies and words (§8) -/

/-- The meta-block when a distance is pushed to the ring buffer. "When a distance symbol 0 appears, the distance it represents
(i.e., the last distance in the sequence of distances) is not pushed to the ring buffer of last distances; in other words, the
expression "second-to-last distance" means the second-to-last distance that was not represented by a 0 distance symbol (and
similar for "third-to-last distance" and "fourth-to-last distance")" (§4). -/
def MetaBlock.push (m : MetaBlock) (distance : Nat) (isLast : Bool) : MetaBlock :=
  if isLast then m else { m with past := ⟨distance, m.past.last, m.past.second, m.past.third⟩ }

/-- What a copy adds, or a word. "In any other case, if the number of literals to insert, the copy length, or the resulting
dictionary word length would cause MLEN to be exceeded, then the stream should be rejected as invalid" (§9.3). A word can be empty
after its transformation, and then a command may take no bits and give no bytes. There are only as many of them as their block has
commands, and the next block takes bits (`State.weight`), so a stream comes to its end all the same. -/
def MetaBlock.give (m : MetaBlock) (p : Piece) : Reader Error (Next State) :=
  if m.left < p.size then .fail .tooLong
  else
    let m := { m with left := m.left - p.size }
    pure (.more p (m.goOn (.command m)))

/-- A copy of `length` bytes from a distance. "At any given point during decoding the compressed data, a reference to a duplicated
string in the uncompressed data produced so far has a maximum backward distance value, which is the minimum of the window size and
the number of uncompressed bytes produced. However, decoding a distance from the compressed stream, as described in Section 4, can
produce distances that are greater than this maximum allowed value. In this case, the distance is treated as a reference to a word
in the static dictionary given in Appendix A. The copy length for a static dictionary reference must be between 4 and 24" (§8).
"Note that a duplicated string reference may refer to a string in a previous meta-block, i.e., the backward distance may cross one
or more meta-block boundaries. However, a backward copy distance will not refer past the beginning of the uncompressed stream or
the window size; any such distance is interpreted as a reference to a static dictionary word. Also, note that the referenced
string may overlap the current position, for example, if the last 2 bytes decoded have values X and Y, a string reference with
<length = 5, distance = 2> adds X,Y,X,Y,X to the uncompressed stream" (§10). Between the output and those words are the bytes of
the LZ77 dictionary: "If an LZ77 dictionary is set, the decoder treats it as a regular LZ77 copy but behaves as if the bytes of this
dictionary are accessible as the uncompressed bytes outside of the regular LZ77 window for backwards references. Let
LZ77_DICTIONARY_LENGTH be the length of the LZ77 dictionary. Then word_id, described in Section 8 of [RFC7932], is redefined as:"
the distance less the largest one of these; "For the case when LZ77_DICTIONARY_LENGTH is 0, word_id matches the [RFC7932]
definition" (RFC 9841 §3.2). "Then distance values of <length, distance> pairs [RFC7932] in range (max allowed distance +
1)..(LZ77_DICTIONARY_LENGTH + max allowed distance) are interpreted as references starting in the LZ77 dictionary at the byte at
dictionary_address", where "Let dictionary_address be:" the place in it that is so far from its end, and "If length is longer than
(LZ77_DICTIONARY_LENGTH - dictionary_address), then the reference continues to copy (length - LZ77_DICTIONARY_LENGTH +
dictionary_address) bytes from the regular LZ77 window starting at the beginning" (RFC 9841 §3.2).

What is farther away is a word, by the static dictionaries that both sides have (`Shared.order`). "When resolving a static
dictionary word, the decoder computes the literal Context ID as described in Section 7.1 of [RFC7932]" (RFC 9841 §3.1): that of the
next literal, by the context mode of the current block of literals. "Similarly, distances that represent static dictionary words
(see Section 8) are not pushed to the ring buffer of last distances" (RFC 7932 §4). -/
def copy (rules : Rules) (shared : Shared) (m : MetaBlock) (length distance : Nat) (isLast : Bool) (out : ByteArray) :
    Reader Error (Next State) :=
  let most := min m.header.window.size out.size
  if distance ≤ most then (m.push distance isLast).give (.copy length distance)
  else
    let before := distance - most
    if before ≤ shared.bytes.size then
      if !rules.copiesCross && before < length then .fail .dictionaryEnd
      else if m.left < length then .fail .tooLong
      else (m.push distance isLast).give (.bytes (copyFrom shared.bytes out (out.size - most) distance length .empty))
    else
      let word_id := before - shared.bytes.size - 1
      let dictionaries := shared.order (contextOf m.header.codes.modes[m.literals.type]! out)
      match findWord length dictionaries word_id with
      | none => .fail (if dictionaries.head?.any (·.words.bits length ≠ 0) then .transform else .wordLength)
      | some bs =>
        if bs = [] ∧ distance < rules.emptyFrom then .fail .transform
        else m.give (.bytes bs.toByteArray)

/-! ## Streams (§9, §10) -/

/-- The next element of a stream: the size of the window (`readWindow`), the header of a meta-block (`readKind`, `readTypes`,
`readCodesOf`), its metadata, a byte of an uncompressed one, or a part of a command: its lengths (`command`), a literal
(`literal`), its distance (`distance`) and what that stands for (`copy`). `Format.run` takes one after the other. "The decoding
algorithm that produces the uncompressed data is as follows:

    read window size
    do
       read ISLAST bit
       if ISLAST
          read ISLASTEMPTY bit
          if ISLASTEMPTY
             break from loop
       read MNIBBLES
       if MNIBBLES is zero
          verify reserved bit is zero
          read MSKIPLEN
          skip any bits up to the next byte boundary
          skip MSKIPLEN bytes
          continue to the next meta-block
       else
          read MLEN
       if not ISLAST
          read ISUNCOMPRESSED bit
          if ISUNCOMPRESSED
             skip any bits up to the next byte boundary
             copy MLEN bytes of compressed data as literals
             continue to the next meta-block
       loop for each three block categories (i = L, I, D)
          read NBLTYPESi
          if NBLTYPESi >= 2
             read prefix code for block types, HTREE_BTYPE_i
             read prefix code for block counts, HTREE_BLEN_i
             read block count, BLEN_i
             set block type, BTYPE_i to 0
             initialize second-to-last and last block types to 0 and 1
          else
             set block type, BTYPE_i to 0
             set block count, BLEN_i to 16777216
       read NPOSTFIX and NDIRECT
       read array of literal context modes, CMODE[]
       read NTREESL
       if NTREESL >= 2
          read literal context map, CMAPL[]
       else
          fill CMAPL[] with zeros
       read NTREESD
       if NTREESD >= 2
          read distance context map, CMAPD[]
       else
          fill CMAPD[] with zeros
       read array of literal prefix codes, HTREEL[]
       read array of insert-and-copy length prefix codes, HTREEI[]
       read array of distance prefix codes, HTREED[]
       do
          if BLEN_I is zero
             read block type using HTREE_BTYPE_I and set BTYPE_I
                save previous block type
             read block count using HTREE_BLEN_I and set BLEN_I
          decrement BLEN_I
          read insert-and-copy length symbol using HTREEI[BTYPE_I]
          compute insert length, ILEN, and copy length, CLEN
          loop for ILEN
             if BLEN_L is zero
                read block type using HTREE_BTYPE_L and set BTYPE_L
                   save previous block type
                read block count using HTREE_BLEN_L and set BLEN_L
             decrement BLEN_L
             look up context mode CMODE[BTYPE_L]
             compute context ID, CIDL from last two uncompressed bytes
             read literal using HTREEL[CMAPL[64*BTYPE_L + CIDL]]
             write literal to uncompressed stream
          if number of uncompressed bytes produced in the loop for
             this meta-block is MLEN, then break from loop (in this
             case the copy length is ignored and can have any value)
          if distance code is implicit zero from insert-and-copy code
             set backward distance to the last distance
          else
             if BLEN_D is zero
                read block type using HTREE_BTYPE_D and set BTYPE_D
                   save previous block type
                read block count using HTREE_BLEN_D and set BLEN_D
             decrement BLEN_D
             compute context ID, CIDD from CLEN
             read distance code using HTREED[CMAPD[4*BTYPE_D + CIDD]]
             compute distance by distance short code substitution
             if distance code is not zero,
                and distance is not a static dictionary reference,
                push distance to the ring buffer of last distances
          if distance is less than the max allowed distance plus one
             move backwards distance bytes in the uncompressed data,
             and copy CLEN bytes from this position to
             the uncompressed stream
          else
             look up the static dictionary word, transform the word as
             directed, and copy the result to the uncompressed stream
       while number of uncompressed bytes for this meta-block < MLEN
    while not ISLAST" (§10) -/
def next (rules : Rules) (shared : Shared) : State → (out : ByteArray) → Reader Error (Next State)
  | .start, _ => do pure (.more .nothing (.header (← readWindow rules) .start))
  | .header window past, _ => do
    match ← readKind with
    | .none => pure (.last .nothing)
    | .metadata isLast length => pure (.more .nothing (.metadata window past isLast length))
    | .uncompressed length => pure (.more .nothing (.uncompressed window past (length - 1)))
    | .compressed isLast length =>
      let (literalTypes, literals) ← readTypes
      let (commandTypes, commands) ← readTypes
      let (distanceTypes, distances) ← readTypes
      let codes ← readCodesOf rules window literalTypes commandTypes distanceTypes
      let header := { window, isLast, codes }
      pure (.more .nothing (.command { header, past, left := length, literals, commands, distances }))
  | .metadata window past isLast length, _ => do
    .skip (8 * length)
    pure (.more .nothing (.after isLast window past))
  | .uncompressed window past more, _ => do
    let b ← .number 8
    pure (.more (.byte b.toUInt8) (match more with
      | 0 => .header window past
      | more + 1 => .uncompressed window past more))
  | .command m, _ => command rules m
  | .literal m more length distance, out => literal rules m more length distance out
  | .distance m length, _ => distance rules m length
  | .copy m length distance isLast, out => copy rules shared m length distance isLast out
  | .whole m, _ => m.finish rules
  | .finish, _ => do
    .zeros .lastPadding
    pure (.last .nothing)

/-- What bounds how many elements can follow that take no bits: a command makes one less of its block, a literal gives a byte, and a
distance and a copy come once in a command. A new block of commands takes bits (`State.next_block_takes_bits`). -/
def State.weight : State → Nat
  | .command m => 8 * m.commands.left + 4 * m.left
  | .copy m .. => 8 * m.commands.left + 4 * m.left + 5
  | .distance m .. => 8 * m.commands.left + 4 * m.left + 6
  | .literal m .. => 8 * m.commands.left + 4 * m.left + 7
  | .metadata .. | .whole _ => 1
  | _ => 0

/-- The window that a stream has, once its header is read. "The decompressor must retain at least that amount of uncompressed data
prior to the current position in the stream, in order to be able to decompress what follows" (§2). All of the output is retained
here, so no window is allocated, as in "If the size of the sliding window that was decoded from the start of the compressed stream
is greater than a certain soft limit, then the decompressor implementation should, at first, allocate a smaller sliding window
that fits the first uncompressed meta-block, and afterwards, before decompressing each additional meta-block, it should increase
the size of the sliding window until the sliding window size specified in the compressed data is reached" (§12).

"A possible attack against a system containing a decompressor implementation (e.g., a web browser) is to exploit a buffer overflow
triggered by invalid compressed data. Therefore, decompressor implementations should perform bounds-checking for each memory
access that result from values decoded from the compressed stream and derivatives thereof" (§12): a distance is held to what there
is before anything is read. -/
def State.window : State → Nat
  | .header window _ | .metadata window .. | .uncompressed window .. => window.size
  | .command m | .literal m .. | .distance m .. | .copy m .. | .whole m => m.header.window.size
  | .start | .finish => 0

/-- Brotli streams, with what both sides share. "The format of a shared brotli compressed data stream without a framing format is
backwards compatible with brotli [RFC7932] with the following optional differences:" (RFC 9841 §7)

* "LZ77 dictionaries as described above are supported." and "Custom static dictionaries replacing or extending the static dictionary
  of brotli [RFC7932] with different words or transforms are supported" (RFC 9841 §7): `shared`.
* "The stream may have the format of regular brotli [RFC7932] or the format of large window brotli as described in Section 6" (RFC
  9841 §7): `Rules.largeWindow`.

A bit counts for more than a meta-block has bytes and a block has commands, so that a header makes less of the input than it says
there is of these. -/
@[inline] def format (rules : Rules) (shared : Shared) : Format State Error where
  start := .start
  next := next rules shared
  window := State.window
  budget left s := 2 ^ 28 * left + s.weight

/-- What a Brotli stream decodes to, with a dictionary that both sides know: bytes, or any other one (`Shared`). "If the stream ends before the completion of
the last meta-block, then the stream should be rejected as invalid" (§10): the end is `needsInput` then, which is no stream when
there is no more input. -/
def decode (data : ByteArray) (limits : Limits := {}) (rules : Rules := .standard) (shared : Shared := .empty) :
    Decoded Error :=
  (format rules shared).decode data limits

end Compression.Brotli
