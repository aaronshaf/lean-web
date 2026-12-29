import Compression.Brotli.Dictionary
import Compression.Brotli.Header
import Compression.Gen.Brotli.Contexts

/-!
# Brotli (RFC 7932)

"This document specifies a method for representing a sequence of bytes as a (usually shorter) sequence of bits and a method for packing
the latter bit sequence into bytes" (§1.3). "It defines the set of valid brotli compressed data streams and a decoder algorithm that
produces the uncompressed data stream from a valid brotli compressed data stream" (§1.1), and "a compliant decompressor must be able to
accept and decompress any data set that conforms to all the specifications presented here" (§1.4). "As with any compressed file formats,
decompressor implementations should handle all compressed data byte sequences, not only those that conform to this specification, where
non-conformant compressed data sequences should be rejected as invalid" (§12): each such way is an `Error`.

A stream is a series of meta-blocks, and a compressed one a series of commands: how many literals come, the literals, and a copy
of what was before or of a word of the static dictionary. Here the elements are the header of a meta-block, what says how many
literals and bytes to copy there are, a literal, a distance, and what the distance stands for.

§1.2 says who the text is for, and appendix D where the sources of the reference implementation are. What §11 says to compressors is "not
part of the definition of the format, and a compressor need not follow it in order to be compliant".
-/

namespace Compression.Brotli

/-! ## Where a decoder is -/

/-- "The ring buffer of the four last distances is initialized by the values 16, 15, 11, and 4 (i.e., the fourth-to-last is set to
16, the third-to-last to 15, the second-to-last to 11, and the last distance to 4) at the beginning of the *stream* (as opposed to
the beginning of the meta-block)" (§4). -/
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

/-- A compressed meta-block. -/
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
  /-- At a copy of `length` bytes. `isLast` says that the distance is the last one again, and `isFree` that it took no extra bits. -/
  | copy (m : MetaBlock) (length distance : Nat) (isLast isFree : Bool)
  /-- After the last byte of a compressed meta-block. -/
  | whole (m : MetaBlock)
  /-- After the last meta-block. -/
  | finish
deriving Repr, DecidableEq

/-- What follows a meta-block. -/
def State.after (isLast : Bool) (window : Window) (past : Past) : State := if isLast then .finish else .header window past

/-- What follows something that has given some of a meta-block's bytes: the meta-block ends with the last of them, and otherwise
goes on with `s`. -/
def MetaBlock.goOn (m : MetaBlock) (s : State) : State := if m.left = 0 then .whole m else s

/-- The end of a compressed meta-block, "detected by the number of uncompressed bytes produced" (§6). Only here is it known which block
types it had. -/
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
  | 0, some distance => .copy m length distance true true

/-! ## Commands (§5) -/

/-- "First, look up the cell with the 64 value range containing the insert-and-copy length code; this gives the insert length code and
the copy length code ranges, both 8 values long." "The insert length code within its range is determined by bits 3..5 (counted from the lsb) of the insert-and-copy length
code", and the copy length code "by bits 0..2". -/
def lengthCodes (s : Nat) : Nat × Nat :=
  let (insert, copy) := Gen.Brotli.cells[s / 64]!
  (insert + Gen.Brotli.insertCode.of s, copy + Gen.Brotli.copyCode.of s)

/-- What follows the lengths of a command. The number of literals is held to MLEN here (§9.3), before they are read, as the
reference decoder does when it gives out what it has. -/
def MetaBlock.insert (m : MetaBlock) (literals length : Nat) (distance : Option Nat) : Reader Error (Next State) :=
  if m.left < literals then .fail .tooLong else pure (.more .nothing (m.inCommand literals length distance))

/-- What begins a command: how many literals it has, and how many bytes it copies. "If the insert-and-copy length code is between
0 and 127, the distance code of the command is set to zero (the last distance reused)." -/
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

/-- The Context ID of a literal by its context mode, "LSB6, MSB6, UTF8, and Signed are denoted by integers 0, 1, 2, 3": "p1 is the
last uncompressed byte and p2 is the second-to-last uncompressed byte", and "At the start of the stream, p1 and p2 are initialized
to zero". -/
def contextOf (mode : Nat) (out : ByteArray) : Nat :=
  let p1 := if 1 ≤ out.size then out[out.size - 1]! else 0
  let p2 := if 2 ≤ out.size then out[out.size - 2]! else 0
  match mode with
  | 0 => Gen.Brotli.LSB6 p1 p2
  | 1 => Gen.Brotli.MSB6 p1 p2
  | 2 => Gen.Brotli.UTF8 p1 p2
  | _ => Gen.Brotli.Signed p1 p2

/-- A literal. "index of literal prefix code = CMAPL[64 * BTYPE_L + CIDL]" (§7.3). -/
def literal (rules : Rules) (m : MetaBlock) (more length : Nat) (distance : Option Nat) (out : ByteArray) :
    Reader Error (Next State) := do
  let { codes, .. } := m.header
  let literals ← codes.literalTypes.next rules m.literals
  let context := contextOf codes.modes[literals.type]! out
  let b ← codes.literals[codes.literalMap[Gen.Brotli.literalContexts * literals.type + context]!]!.read
  let m := { m with literals := { literals with left := literals.left - 1 }, left := m.left - 1 }
  pure (.more (.byte b.toUInt8) (m.goOn (m.inCommand more length distance)))

/-! ## Distances (§4) -/

/-- The distance of a symbol below 16, which is 0 when it "resolves to a zero or negative value": the last ones, and "last distance
- 1", "last distance + 1" and so on up to 3, and the same for the "second-to-last distance". -/
def Past.special (p : Past) (s : Nat) : Nat :=
  let (which, more) := Gen.Brotli.specialDistances[s]!
  let distance := match which with
    | 0 => p.last
    | 1 => p.second
    | 2 => p.third
    | _ => p.fourth
  (distance + more).toNat

/-- "index of distance prefix code = CMAPD[4 * BTYPE_D + CIDD]" (§7.3), where "The context IDs are 0, 1, 2, and 3 for copy lengths
2, 3, 4, and more than 4" (§7.2). -/
def distance (rules : Rules) (m : MetaBlock) (length : Nat) : Reader Error (Next State) := do
  let { codes, .. } := m.header
  let distances ← codes.distanceTypes.next rules m.distances
  let s ← codes.distances[codes.distanceMap[Gen.Brotli.distanceContexts * distances.type + min (length - 2) 3]!]!.read
  let m := { m with distances := { distances with left := distances.left - 1 } }
  let { npostfix, ndirect, .. } := codes
  if s < 16 then
    let distance := m.past.special s
    if distance = 0 then .fail .distance else pure (.more .nothing (.copy m length distance (s = 0) true))
  else if s < 16 + ndirect then pure (.more .nothing (.copy m length (s - 15) false true))
  else
    let dextra ← .number (Gen.Brotli.ndistbits npostfix ndirect s)
    pure (.more .nothing (.copy m length (Gen.Brotli.distance npostfix ndirect s dextra) false false))

/-! ## Copies and words (§8) -/

/-- The meta-block when a distance is pushed to the ring buffer. "When a distance symbol 0 appears, the distance it represents […] is
not pushed to the ring buffer of last distances" (§4). -/
def MetaBlock.push (m : MetaBlock) (distance : Nat) (isLast : Bool) : MetaBlock :=
  if isLast then m else { m with past := ⟨distance, m.past.last, m.past.second, m.past.third⟩ }

/-- What a copy adds, or a word: "if the number of literals to insert, the copy length, or the resulting dictionary word length
would cause MLEN to be exceeded, then the stream should be rejected as invalid" (§9.3).

A word can be empty after its transformation. The first of the transformations that do this has the number 34, so such a word is
more than 34,000 bytes farther away than any copy, and the symbol of its distance has extra bits. So every command takes bits or
gives bytes, and a stream comes to its end. That is made plain here, by an error that no stream has. The reference decoder has the
same one for empty words at a distance of up to 120. -/
def MetaBlock.give (m : MetaBlock) (p : Piece) (isFree : Bool) : Reader Error (Next State) :=
  if m.left < p.size then .fail .tooLong
  else if isFree && p.size = 0 then .fail .transform
  else
    let m := { m with left := m.left - p.size }
    pure (.more p (m.goOn (.command m)))

/-- A copy of `length` bytes from a distance. The "maximum backward distance value […] is the minimum of the window size and the
number of uncompressed bytes produced"; farther away are the bytes of `known`, the LZ77 dictionary (RFC 9841 §3.2), and after them
the words of the static dictionary, whose "distances […] are not pushed to the ring buffer of last distances" (§4). -/
def copy (rules : Rules) (known : ByteArray) (m : MetaBlock) (length distance : Nat) (isLast isFree : Bool) (out : ByteArray) :
    Reader Error (Next State) :=
  let most := min m.header.window.size out.size
  if distance ≤ most then (m.push distance isLast).give (.copy length distance) isFree
  else
    let before := distance - most
    if before ≤ known.size then
      if !rules.copiesCross && before < length then .fail .dictionaryEnd
      else if m.left < length then .fail .tooLong
      else (m.push distance isLast).give (.bytes (copyFrom known out (out.size - most) distance length .empty)) isFree
    else
      let word_id := before - known.size - 1
      let bits := Gen.Brotli.sizeBits[length]?.getD 0
      if bits = 0 then .fail .wordLength
      else match transform? (word_id >>> bits) (word length (word_id % 2 ^ bits)) with
        | none => .fail .transform
        | some bs => m.give (.bytes bs.toByteArray) isFree

/-! ## Streams (§9, §10) -/

/-- The next element of a stream. -/
def next (rules : Rules) (known : ByteArray) : State → (out : ByteArray) → Reader Error (Next State)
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
  | .copy m length distance isLast isFree, out => copy rules known m length distance isLast isFree out
  | .whole m, _ => m.finish rules
  | .finish, _ => do
    .zeros .lastPadding
    pure (.last .nothing)

/-- How many bytes of a meta-block are left. -/
def State.left : State → Nat
  | .uncompressed _ _ more => more + 1
  | .command m | .literal m .. | .distance m .. | .copy m .. => m.left
  | _ => 0

/-- How far a command is. -/
def State.rank : State → Nat
  | .copy _ _ _ _ isFree => if isFree then 1 else 4
  | .command _ => 3
  | .literal .. | .distance .. => 2
  | .metadata .. | .whole _ => 1
  | _ => 0

/-- The window that a stream has, once its header is read. "The decompressor must retain at least that amount of uncompressed data prior
to the current position in the stream, in order to be able to decompress what follows" (§2). All of the output is retained here, so no
window is allocated, as in "the decompressor implementation should, at first, allocate a smaller sliding window that fits the first
uncompressed meta-block, and afterwards, before decompressing each additional meta-block, it should increase the size of the sliding
window until the sliding window size specified in the compressed data is reached" (§12). And "decompressor implementations should perform
bounds-checking for each memory access that result from values decoded from the compressed stream and derivatives thereof" (§12): a
distance is held to what there is before anything is read. -/
def State.window : State → Nat
  | .header window _ | .metadata window .. | .uncompressed window .. => window.size
  | .command m | .literal m .. | .distance m .. | .copy m .. | .whole m => m.header.window.size
  | .start | .finish => 0

/-- Brotli streams. A bit counts for more than a meta-block has bytes, so that the header of one makes less of the input than it
says there is of the output. -/
@[inline] def format (rules : Rules) (known : ByteArray) : Format State Error where
  start := .start
  next := next rules known
  window := State.window
  budget left s := 2 ^ 27 * left + 4 * s.left + s.rank

/-- What a Brotli stream decodes to, with an LZ77 dictionary that both sides know. -/
def decode (data : ByteArray) (limits : Limits := {}) (rules : Rules := .standard) (dictionary : ByteArray := .empty) :
    Decoded Error :=
  (format rules dictionary).decode data limits

end Compression.Brotli
