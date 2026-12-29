import Compression.Xxh64
import Compression.Zstd.Dictionary

/-!
# Zstandard frames (RFC 8878 §3.1)

An element is the header of a frame, that of a block, a block, or a byte of one that is not compressed. A compressed block is read
whole, because its streams begin at their ends.
-/

namespace Compression.Zstd

/-! ## The header of a frame (§3.1.1.1) -/

structure Header where
  /-- Window_Size. -/
  window : Nat
  /-- Frame_Content_Size, when it is there. -/
  size : Option Nat
  /-- Dictionary_ID, 0 when it is not there. -/
  dictionary : Nat
  hasChecksum : Bool
deriving Repr, DecidableEq

/-- Block_Maximum_Size, "the smallest of" Window_Size and 128 KB (§3.1.1.2.4). -/
def Header.most (h : Header) : Nat := min h.window 131072

/-- Whether the content is held to its size as soon as it is more. The text does not say when a decoder has to see that. The
reference decoder sees it at once when it has made no more room than for the content, and otherwise at the end. -/
def Header.isHeld (h : Header) : Bool :=
  match h.size with
  | none => false
  | some size => size ≤ max h.window 1024 + 2 * h.most + 64

/-- "windowLog = 10 + Exponent; windowBase = 1 << windowLog; windowAdd = (windowBase / 8) * Mantissa; Window_Size = windowBase +
windowAdd;" (§3.1.1.1.2) -/
def windowSize (descriptor : Nat) : Nat :=
  let base := 1 <<< (10 + descriptor / 8)
  base + base / 8 * (descriptor % 8)

/-- Frame_Content_Size: "Frame_Content_Size_Flag provides FCS_Field_Size, which is the number of bytes used by
Frame_Content_Size", 0 or 1, 2, 4 and 8. "When Frame_Content_Size_Flag is 0, FCS_Field_Size depends on Single_Segment_Flag: if
Single_Segment_Flag is set, FCS_Field_Size is 1. Otherwise, FCS_Field_Size is 0; Frame_Content_Size is not provided"
(§3.1.1.1.1.1). "When FCS_Field_Size is 2, the offset of 256 is added" (§3.1.1.1.4). -/
def readContentSize (flag : Nat) (isSingle : Bool) : Reader Error (Option Nat) := do
  match flag, isSingle with
  | 0, false => pure none
  | 0, true => return some (← .number 8)
  | 1, _ => return some ((← .number 16) + 256)
  | 2, _ => return some (← .number 32)
  | _, _ => return some (← .number 64)

/-- Frame_Header, after the magic number: "Decoding this byte is enough to tell the size of Frame_Header" (§3.1.1.1.1). "The
Window_Descriptor byte is optional. When Single_Segment_Flag is set, Window_Descriptor is not present. In this case, Window_Size
is Frame_Content_Size" (§3.1.1.1.2). The reserved bit is looked at after the other fields, as in the reference decoder. -/
def readFrameHeader : Reader Error Header := do
  let descriptor ← .number 8
  let isSingle := descriptor.testBit 5
  let window ← (if isSingle then pure none else return some (windowSize (← .number 8)) : Reader Error (Option Nat))
  let dictionary ← .number (8 * match descriptor % 4 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4)
  let size ← readContentSize (descriptor / 64) isSingle
  if descriptor.testBit 3 then .fail .reserved
  else pure { window := window.getD (size.getD 0), size, dictionary, hasChecksum := descriptor.testBit 2 }

/-! ## The elements of a frame -/

/-- What stays the same in a frame. -/
structure Frame where
  header : Header
  /-- Where in the output its content begins. -/
  start : Nat

/-- Where in a frame a decoder is. -/
inductive State where
  /-- At the magic number. -/
  | start
  /-- In a skippable frame, at the size of its data. -/
  | skippable
  /-- At the data of a skippable frame, of which there are `more` bytes after the first one. -/
  | userData (more : Nat)
  /-- At the header of a block. -/
  | block (f : Frame) (e : Entropy)
  /-- In a Raw_Block, with `more` bytes after the next one. -/
  | raw (f : Frame) (e : Entropy) (isLast : Bool) (more : Nat)
  /-- At the byte of an RLE_Block. -/
  | repeated (f : Frame) (e : Entropy) (isLast : Bool) (size : Nat)
  /-- At a Compressed_Block, with `more` bytes after the first one. -/
  | compressed (f : Frame) (e : Entropy) (isLast : Bool) (more : Nat)
  /-- At Content_Checksum. -/
  | checksum (f : Frame)

/-- A byte of the magic number: `zstandard` is that of a frame, and `skippable` says which ones a skippable frame may have. A
decoder sees at once when the number begins like neither. Gives which of the two are still possible. -/
def magicByte (zstandard : Nat) (skippable : Nat → Bool) (possible : Bool × Bool) : Reader Error (Bool × Bool) := do
  let b ← .number 8
  match possible.1 && b = zstandard, possible.2 && skippable b with
  | false, false => .fail .magic
  | is1, is2 => pure (is1, is2)

/-- The magic number, "4 bytes, little-endian format": "0xFD2FB528" for a Zstandard frame (§3.1.1), and "0x184D2A5?, which means
any value from 0x184D2A50 to 0x184D2A5F" for a skippable one (§3.1.2). Gives whether it is the first. -/
def readMagic : Reader Error Bool := do
  let possible ← magicByte 0x28 (· / 16 = 0x5) (true, true)
  let possible ← magicByte 0xB5 (· = 0x2A) possible
  let possible ← magicByte 0x2F (· = 0x4D) possible
  let possible ← magicByte 0xFD (· = 0x18) possible
  pure possible.1

/-- The end of a block, with the last piece of its content. "The frame will end after this last block. It may be followed by an
optional Content_Checksum" (§3.1.1.2.1), and the content has the size that the header gives. `decoded` is how much of it there
is. -/
def endBlock (f : Frame) (e : Entropy) (isLast : Bool) (piece : Piece) (decoded : Nat) : Reader Error (Next State) :=
  if !isLast then pure (.more piece (.block f e))
  else if f.header.size.any (· ≠ decoded) then .fail .contentSize
  else if f.header.hasChecksum then pure (.more piece (.checksum f))
  else pure (.last piece)

/-- Block_Header: "The lowest bit (Last_Block) signals whether this block is the last one. […] The next 2 bits represent the
Block_Type. […] The upper 21 bits of Block_Header represent the Block_Size" (§3.1.1.2). In an RLE_Block "Block_Size represents
the number of times this byte must be repeated". A Compressed_Block has two sections, each with a byte at least. -/
def readBlockHeader (f : Frame) (e : Entropy) (decoded : Nat) : Reader Error (Next State) := do
  let header ← .number 24
  let isLast := header % 2 = 1
  let size := header / 8
  match header / 2 % 4, size with
  | 0, 0 => endBlock f e isLast .nothing decoded
  | 0, more + 1 => if f.header.most < size then .fail .blockSize else pure (.more .nothing (.raw f e isLast more))
  | 1, _ => if f.header.most = 0 then .fail .blockSize else pure (.more .nothing (.repeated f e isLast size))
  | 2, 0 => .fail .literalsEnd
  | 2, more + 1 => if f.header.most < size then .fail .blockSize else pure (.more .nothing (.compressed f e isLast more))
  | _, _ => .fail .blockType

/-- The window that a frame asks for: "to properly decode compressed data, a decoder will need to allocate a buffer of at least
Window_Size bytes" (§3.1.1.1.2). -/
def State.window : State → Nat
  | .start | .skippable | .userData _ => 0
  | .block f _ | .raw f _ _ _ | .repeated f _ _ _ | .compressed f _ _ _ | .checksum f => f.header.window

/-- What the next block of a frame is decoded in. -/
def Frame.context (rules : Rules) (dictionary : Dictionary) (f : Frame) (out : ByteArray) : Context :=
  let decoded := out.size - f.start
  let isKnown := !rules.dictionaryByBlock || decoded < f.header.window || decoded = 0
  { rules
    window := f.header.window
    most := f.header.most
    room := if f.header.isHeld then f.header.size.map (· - decoded) else none
    known := if isKnown then dictionary.content else .empty
    out, start := f.start }

/-- The next element. -/
def next (rules : Rules) (dictionary : Dictionary) : State → (out : ByteArray) → Reader Error (Next State)
  | .start, out => do
    if ← readMagic then
      let header ← readFrameHeader
      if header.dictionary ≠ 0 ∧ header.dictionary ≠ dictionary.id then .fail .dictionary
      else pure (.more .nothing (.block { header, start := out.size } dictionary.entropy))
    else pure (.more .nothing .skippable)
  | .skippable, _ => do
    match ← .number 32 with
    | 0 => pure (.last .nothing)
    | more + 1 => pure (.more .nothing (.userData more))
  | .userData more, _ => do
    .skip (8 * (more + 1))
    pure (.last .nothing)
  | .block f e, out => readBlockHeader f e (out.size - f.start)
  | .raw f e isLast more, out => do
    let b ← .number 8
    let decoded := out.size - f.start + 1
    if f.header.isHeld && f.header.size.any (· < decoded) then .fail .contentSize
    else match more with
      | 0 => endBlock f e isLast (.byte b.toUInt8) decoded
      | more + 1 => pure (.more (.byte b.toUInt8) (.raw f e isLast more))
  | .repeated f e isLast size, out => do
    let b ← .number 8
    let decoded := out.size - f.start + size
    if f.header.most < size then .fail .blockSize
    else if f.header.isHeld && f.header.size.any (· < decoded) then .fail .contentSize
    else endBlock f e isLast (.bytes ⟨Array.replicate size b.toUInt8⟩) decoded
  | .compressed f e isLast more, out => do
    let block ← .bytes (more + 1)
    match decodeBlock (f.context rules dictionary out) e block with
    | .error e => .fail e
    | .ok (content, e) => endBlock f e isLast (.bytes content) (out.size - f.start + content.size)
  | .checksum f, out => do
    let check ← .number 32
    if check = (Xxh64.of (out.extract f.start out.size)).toNat % 2 ^ 32 then pure (.last .nothing) else .fail .checksum

/-! ## Decoding -/

/-- Zstandard frames, and skippable ones, which "simply need to be skipped, and their content ignored" (§3.1.2). -/
@[inline] def format (rules : Rules) (dictionary : Dictionary) : Format State Error where
  start := .start
  next := next rules dictionary
  budget left _ := left
  window := State.window

/-- What the first frame of some data decodes to. `dictionary` is one that both sides know. -/
def decode (data : ByteArray) (limits : Limits := {}) (rules : Rules := .standard) (dictionary : Dictionary := .none) :
    Decoded Error :=
  (format rules dictionary).decode data limits

/-- An element of a frame as one of a file: after a frame ends, another may begin. -/
@[inline] def inFile : Next State → Next State
  | .last p => .more p .start
  | element => element

/-- "Zstandard compressed data is made up of one or more frames" (§3.1). -/
@[inline] def frames (rules : Rules) (dictionary : Dictionary) : Format State Error where
  start := .start
  next s out := do pure (inFile (← next rules dictionary s out))
  budget left _ := left
  window := State.window

/-- What a file of frames decodes to: "The decompressed content of multiple concatenated frames is the concatenation of each
frame's decompressed content" (§3.1). -/
def decodeFrames (data : ByteArray) (limits : Limits := {}) (rules : Rules := .standard) (dictionary : Dictionary := .none) :
    Decoded Error :=
  (frames rules dictionary).decodeAll (· matches .start) data limits

end Compression.Zstd
