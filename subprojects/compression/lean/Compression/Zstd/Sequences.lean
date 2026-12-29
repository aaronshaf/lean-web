import Compression.Format
import Compression.Gen.Zstd.Tables
import Compression.Zstd.Literals

/-!
# The sequences of a block (RFC 8878 §3.1.1.3.2 to §3.1.1.5)
-/

namespace Compression.Zstd

/-! ## The header of the section (§3.1.1.3.2.1) -/

/-- The decoding tables of the three symbol types, which Repeat_Mode uses again. -/
structure Tables where
  literalsLengths : Table
  offsets : Table
  matchLengths : Table
deriving Repr, DecidableEq

/-- Predefined_Mode: "The decoding table uses an accuracy log of 6 bits (64 states)", and for offset codes "of 5 bits (32
states)" (§3.1.1.3.2.2). -/
def predefined : Tables where
  literalsLengths := .of { log := 6, points := Gen.Zstd.literalsLengthDefault.toArray }
  offsets := .of { log := 5, points := Gen.Zstd.offsetDefault.toArray }
  matchLengths := .of { log := 6, points := Gen.Zstd.matchLengthDefault.toArray }

/-- The largest offset code: "A decoder is free to limit its maximum supported value for N. […] At the time of this writing, the
reference decoder supports a maximum N value of 31" (§3.1.1.3.2.1.1). -/
def mostOffsetCode : Nat := 31

/-- The table of a symbol type by its Compression_Mode, and the position after its description. `symbols` is how many codes
there are, and `mostLog` "the maximum allowed accuracy log". -/
def readTable (rules : Rules) (mode : Nat) (default : Table) (before : Option Table) (symbols mostLog : Nat) (block : ByteArray) (start : Nat) :
    Except Error (Table × Nat) :=
  match mode with
  | 0 => .ok (default, start)
  | 1 =>
    if block.size ≤ start then .error .tableEnd
    else
      let symbol := block[start]!.toNat
      if symbols ≤ symbol then .error .symbol else .ok (.always symbol, start + 1)
  | 2 => match readDistribution mostLog symbols rules.symbols block (8 * start) with
    | .ok distribution pos => .ok (.of distribution, pos / 8)
    | .needsInput => .error .tableEnd
    | .error e => .error e
  | _ => match before with
    | some table => .ok (table, start)
    | none => .error .noTable

/-- Number_of_Sequences, "a variable size field using between 1 and 3 bytes", and the position after it. -/
def readCount (block : ByteArray) (start : Nat) : Except Error (Nat × Nat) :=
  let byte (i : Nat) := block[start + i]!.toNat
  if block.size < start + 1 then .error .sequencesEnd
  else if byte 0 < 128 then .ok (byte 0, start + 1)
  else if byte 0 < 255 then
    if block.size < start + 2 then .error .sequencesEnd else .ok ((byte 0 - 128) * 256 + byte 1, start + 2)
  else if block.size < start + 3 then .error .sequencesEnd else .ok (byte 1 + byte 2 * 256 + 0x7F00, start + 3)

/-- What the section says before its bitstream. -/
structure SequencesHeader where
  /-- Number_of_Sequences. -/
  count : Nat
  tables : Tables
  /-- Where the bitstream begins. -/
  start : Nat

/-- Sequences_Section_Header and the tables after it, or nothing when there are no sequences: the test for zero is about the
number and not its first byte (erratum 9267), so 0 in two bytes has no sequences either. "Symbol_Compression_Modes is a single
byte, defining the compression mode of each symbol type." -/
def readSequencesHeader (rules : Rules) (block : ByteArray) (start : Nat) (before : Option Tables) :
    Except Error (Option SequencesHeader) := do
  let (count, start) ← readCount block start
  if count = 0 then
    if start < block.size then throw .extraData else return none
  if block.size ≤ start then throw .sequencesEnd
  let modes := block[start]!.toNat
  if modes % 4 ≠ 0 then throw .reservedModes
  let (literalsLengths, start) ← readTable rules (modes / 64) predefined.literalsLengths (before.map (·.literalsLengths))
    Gen.Zstd.literalsLengthCodes.size 9 block (start + 1)
  let (offsets, start) ← readTable rules (modes / 16 % 4) predefined.offsets (before.map (·.offsets))
    (mostOffsetCode + 1) 8 block start
  let (matchLengths, start) ← readTable rules (modes / 4 % 4) predefined.matchLengths (before.map (·.matchLengths))
    Gen.Zstd.matchLengthCodes.size 9 block start
  return some { count, tables := { literalsLengths, offsets, matchLengths }, start }

/-! ## Offsets (§3.1.1.5) -/

/-- Repeated_Offset1, Repeated_Offset2 and Repeated_Offset3: "They are sorted in recency order". "For the first block, the
starting offset history is populated with the following values: Repeated_Offset1 (1), Repeated_Offset2 (4), and Repeated_Offset3
(8), unless a dictionary is used, in which case they come from the dictionary." -/
structure Recent where
  first : Nat := 1
  second : Nat := 4
  third : Nat := 8
deriving Repr, DecidableEq

/-- The offset that an Offset_Value stands for, and the Repeated_Offsets after it. "If offset_value is 1, then the offset used
is Repeated_Offset1, etc. There is one exception: when the current sequence's literals_length is 0, repeated offsets are shifted
by 1, so an offset_value of 1 means Repeated_Offset2, an offset_value of 2 means Repeated_Offset3, and an offset_value of 3
means Repeated_Offset1 - 1_byte." -/
def Recent.resolve (r : Recent) (value literalsLength : Nat) : Nat × Recent :=
  if value > 3 then (value - 3, ⟨value - 3, r.first, r.second⟩)
  else match (if literalsLength = 0 then value + 1 else value) with
    | 1 => (r.first, r)
    | 2 => (r.second, ⟨r.second, r.first, r.third⟩)
    | 3 => (r.third, ⟨r.third, r.first, r.second⟩)
    | _ => (r.first - 1, ⟨r.first - 1, r.first, r.second⟩)

/-! ## Execution (§3.1.1.4) -/

/-- What a block is decoded in. -/
structure Context where
  rules : Rules
  /-- Window_Size. -/
  window : Nat
  /-- Block_Maximum_Size. -/
  most : Nat
  /-- How much the content of the frame may still have, when that is held to its size here. -/
  room : Option Nat
  /-- The content of the dictionary. -/
  known : ByteArray
  /-- All of the output, whose bytes from `start` on are the frame's. -/
  out : ByteArray
  start : Nat

/-- How much of the frame is decoded before the block. -/
def Context.decoded (c : Context) : Nat := c.out.size - c.start

/-- `count` bytes of `from` from `i` on, after `to`. -/
def appendSlice (source : ByteArray) : (count i : Nat) → (to : ByteArray) → ByteArray
  | 0, _, to => to
  | count + 1, i, to => appendSlice source count (i + 1) (to.push source[i]!)

/-- "To execute a sequence, first copy literals_length bytes from the decoded literals to the output. Then, match_length bytes
are copied from previous decoded data." `content` is what the block has so far, and `used` how many of its literals are in
there. "Previous decoded data" go "up to a distance of Window_Size, or the beginning of the Frame, whichever is smaller"
(§3.1.1.3), and before the beginning is the dictionary, "[a]s long as the amount of data decoded from this frame is less than or
equal to Window_Size […] even parts of the dictionary with offsets larger than Window_Size" (§5). -/
def execute (c : Context) (literals : ByteArray) (literalsLength matchLength offset used : Nat) (content : ByteArray) :
    Except Error (Nat × ByteArray) :=
  let size := content.size + literalsLength + matchLength
  if c.room.any (· < size) then .error .contentSize
  else if c.most < size then .error .blockSize
  else if literals.size < used + literalsLength then .error .literalsUsed
  else
    let decoded := c.decoded + content.size + literalsLength
    if offset = 0 || decoded + c.known.size < offset then .error .offset
    else if c.window < offset ∧ offset ≤ decoded then .error .windowOffset
    else if c.window < decoded ∧ decoded < offset ∧ ¬ c.rules.dictionaryByBlock then .error .windowOffset
    else
      let content := appendSlice literals literalsLength used content
      .ok (used + literalsLength, copyFrom c.known c.out c.start offset matchLength content)

/-! ## The bitstream (§3.1.1.3.2.1.2) -/

/-- The states of the three tables. -/
structure States where
  literalsLength : Nat
  offset : Nat
  matchLength : Nat

/-- "The bitstream starts with initial FSE state values, each using the required number of bits in their respective accuracy,
decoded previously from their normalized distribution. It starts with Literals_Length_State, followed by Offset_State, and
finally Match_Length_State." -/
def readStates (t : Tables) (stream : ByteArray) (pos : Nat) : Option (States × Nat) := do
  let (literalsLength, pos) ← takeBefore stream pos t.literalsLengths.log
  let (offset, pos) ← takeBefore stream pos t.offsets.log
  let (matchLength, pos) ← takeBefore stream pos t.matchLengths.log
  return ({ literalsLength, offset, matchLength }, pos)

/-- "[T]he next operation is to update states. Using the rules precalculated in the decoding tables, Literals_Length_State is
updated, followed by Match_Length_State, and then Offset_State." -/
def updateStates (l o m : Cell) (stream : ByteArray) (pos : Nat) : Option (States × Nat) := do
  let (literalsLength, pos) ← takeBefore stream pos l.bits
  let (matchLength, pos) ← takeBefore stream pos m.bits
  let (offset, pos) ← takeBefore stream pos o.bits
  return ({ literalsLength := l.base + literalsLength, offset := o.base + offset, matchLength := m.base + matchLength }, pos)

/-- What the sequences leave. -/
structure Executed where
  content : ByteArray
  /-- How many of the literals are used. -/
  used : Nat
  recent : Recent

/-- `count` sequences. "Decoding starts by reading the Number_of_Bits required to decode offset. It does the same for
Match_Length and then for Literals_Length. This sequence is then used for Sequence Execution (see Section 3.1.1.4). If it is not
the last sequence in the block, the next operation is to update states. […] At the end, the bitstream shall be entirely
consumed". An offset code "is also the number of additional bits to read", for "Offset_Value = (1 << offsetCode) +
readNBits(offsetCode)". -/
def runSequences (c : Context) (t : Tables) (literals stream : ByteArray) :
    (count pos : Nat) → States → Executed → Except Error Executed
  | 0, pos, _, e => if pos = 0 then .ok e else .error .sequencesStream
  | count + 1, pos, s, e =>
    let l := t.literalsLengths.cells[s.literalsLength]!
    let o := t.offsets.cells[s.offset]!
    let m := t.matchLengths.cells[s.matchLength]!
    let (literalsBase, literalsBits) := Gen.Zstd.literalsLengthCodes[l.symbol]!
    let (matchBase, matchBits) := Gen.Zstd.matchLengthCodes[m.symbol]!
    match takeBefore stream pos o.symbol with
    | none => .error .sequencesStream
    | some (offsetExtra, pos) => match takeBefore stream pos matchBits with
      | none => .error .sequencesStream
      | some (matchExtra, pos) => match takeBefore stream pos literalsBits with
        | none => .error .sequencesStream
        | some (literalsExtra, pos) =>
          let literalsLength := literalsBase + literalsExtra
          let (offset, recent) := e.recent.resolve (1 <<< o.symbol + offsetExtra) literalsLength
          match execute c literals literalsLength (matchBase + matchExtra) offset e.used e.content with
          | .error why => .error why
          | .ok (used, content) =>
            if count = 0 then runSequences c t literals stream 0 pos s { content, used, recent }
            else match updateStates l o m stream pos with
              | none => .error .sequencesStream
              | some (s, pos) => runSequences c t literals stream count pos s { content, used, recent }

/-! ## Blocks (§3.1.1.3) -/

/-- What a compressed block leaves for the blocks after it. -/
structure Entropy where
  /-- "The previous Huffman tree, required by Treeless_Literals_Block type." -/
  tree : Option Huffman := none
  /-- "Previous Finite State Entropy (FSE) decoding tables, required by Repeat_Mode". -/
  tables : Option Tables := none
  /-- "List of "recent offsets" from the previous Compressed_Block." -/
  recent : Recent := {}

/-- What a Compressed_Block decodes to. "When all sequences are decoded, if there are literals
left in the Literals_Section, these bytes are added at the end of the block" (§3.1.1.3.2). -/
def decodeBlock (c : Context) (before : Entropy) (block : ByteArray) : Except Error (ByteArray × Entropy) := do
  let literals ← literalsSection c.rules c.most c.room before.tree block
  let (executed, tables) ← match ← readSequencesHeader c.rules block literals.used before.tables with
    | none => pure ({ content := .empty, used := 0, recent := before.recent }, before.tables)
    | some header =>
      let stream := block.extract header.start block.size
      let some last := lastBit? stream | throw .sequencesStream
      let some (states, pos) := readStates header.tables stream last | throw .sequencesStream
      let executed ← runSequences c header.tables literals.bytes stream header.count pos states
        { content := .emptyWithCapacity (min c.most 131072), used := 0, recent := before.recent }
      pure (executed, some header.tables)
  let size := executed.content.size + (literals.bytes.size - executed.used)
  if c.room.any (· < size) then throw .contentSize
  if c.most < size then throw .blockSize
  let content := if executed.used = 0 && executed.content.size = 0 then literals.bytes
    else appendSlice literals.bytes (literals.bytes.size - executed.used) executed.used executed.content
  return (content, { tree := literals.tree, tables, recent := executed.recent })

end Compression.Zstd
