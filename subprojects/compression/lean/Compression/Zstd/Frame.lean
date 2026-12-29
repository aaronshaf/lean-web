import Compression.Gen.Zstd.Coding
import Compression.Xxh64
import Compression.Zstd.Dictionary

/-!
# Zstandard frames (RFC 8878 §3.1)

"This document describes the Zstandard format", and "readers are advised that this document is not an Internet Standards Track
specification; it is being published for informational purposes only" (§1). What its words mean (§2): "Content compressed by Zstandard is
transformed into a Zstandard frame. Multiple frames can be appended into a single file or stream. A frame is completely independent, has
a defined beginning and end, and has a set of parameters that tells the decoder how to decompress it"; and "A frame encapsulates one or
multiple blocks. Each block contains arbitrary content, which is described by its header, and has a guaranteed maximum content size that
depends upon frame parameters. Unlike frames, each block depends on previous blocks for proper decoding. However, each block can be
decompressed without waiting for its successor, allowing streaming operations."

"A compliant decompressor must be able to decompress at least one working set of parameters that conforms to the specifications presented
here. […] Whenever it does not support a parameter defined in the compressed stream, it must produce an unambiguous error code and
associated error message explaining which parameter is unsupported" (§3). `Rules.standard` supports all parameters, and what
a limit refuses ends with the name of the limit. "It is highly recommended to fuzz-test (i.e.,
provide invalid, unexpected, or random input and verify safe operation of) decoder implementations to test and harden their capability to
detect bad frames and deal with them without any adverse system side effect" (§8): `cargo xtask differential compression/node` does that
against the reference decoder.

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
def Header.most (h : Header) : Nat := min h.window Gen.Zstd.mostBlock

/-- Whether the content is held to its size as soon as it is more. The text does not say when a decoder has to see that. The
reference decoder sees it at once when it has made no more room than for the content, and otherwise at the end. -/
def Header.isHeld (h : Header) : Bool :=
  match h.size with
  | none => false
  | some size => size ≤ max h.window 1024 + 2 * h.most + 64

/-- "windowLog = 10 + Exponent; windowBase = 1 << windowLog; windowAdd = (windowBase / 8) * Mantissa; Window_Size = windowBase +
windowAdd;" (§3.1.1.1.2) -/
def windowSize (descriptor : Nat) : Nat :=
  Gen.Zstd.Window_Size (Gen.Zstd.Exponent.of descriptor) (Gen.Zstd.Mantissa.of descriptor)

/-- Frame_Content_Size: "Frame_Content_Size_Flag provides FCS_Field_Size, which is the number of bytes used by
Frame_Content_Size", 0 or 1, 2, 4 and 8. "When Frame_Content_Size_Flag is 0, FCS_Field_Size depends on Single_Segment_Flag: if
Single_Segment_Flag is set, FCS_Field_Size is 1. Otherwise, FCS_Field_Size is 0; Frame_Content_Size is not provided"
(§3.1.1.1.1.1). "When FCS_Field_Size is 2, the offset of 256 is added" (§3.1.1.1.4). -/
def readContentSize (flag : Nat) (isSingle : Bool) : Reader Error (Option Nat) := do
  let bytes := (if isSingle then Gen.Zstd.FCS_Field_Size_of_segment else Gen.Zstd.FCS_Field_Size)[flag]!
  if bytes = 0 then pure none
  else return some ((← .number (8 * bytes)) + if bytes = 2 then Gen.Zstd.contentSizeOffset else 0)

/-- Frame_Header, after the magic number: "Decoding this byte is enough to tell the size of Frame_Header" (§3.1.1.1.1). "The
Window_Descriptor byte is optional. When Single_Segment_Flag is set, Window_Descriptor is not present. In this case, Window_Size
is Frame_Content_Size" (§3.1.1.1.2).

"If this flag is set, data must be regenerated within a single continuous memory segment. […] As a consequence, the decoder must allocate
a memory segment of a size equal to or larger than Frame_Content_Size" (§3.1.1.1.1.2): the output is one segment here, whatever the flag
says. "For broader compatibility, decoders are recommended to support memory sizes of at least 8 MB": without a limit every size is.

"If this flag is set, a 32-bit Content_Checksum will be present at the frame's end" (§3.1.1.1.1.5). Of the unused bit "[a] decoder compliant
with this specification version shall not interpret this bit" (§3.1.1.1.1.3), so it isn't looked at. The reserved bit is, after the other
fields, as in the reference decoder. -/
def readFrameHeader : Reader Error Header := do
  let descriptor ← .number 8
  let isSingle := Gen.Zstd.Single_Segment_Flag.of descriptor = 1
  let window ← (if isSingle then pure none else return some (windowSize (← .number 8)) : Reader Error (Option Nat))
  let dictionary ← .number (8 * Gen.Zstd.DID_Field_Size[Gen.Zstd.Dictionary_ID_Flag.of descriptor]!)
  let size ← readContentSize (Gen.Zstd.Frame_Content_Size_Flag.of descriptor) isSingle
  if Gen.Zstd.reserved.of descriptor ≠ 0 then .fail .reserved
  else
    let hasChecksum := Gen.Zstd.Content_Checksum_Flag.of descriptor = 1
    pure { window := window.getD (size.getD 0), size, dictionary, hasChecksum }

/-! ## The elements of a frame -/

/-- What stays the same in a frame. -/
structure Frame where
  header : Header
  /-- Where in the output its content begins. -/
  start : Nat

/-- Where in a frame a decoder is. "After Magic_Number and Frame_Header, there are some number of blocks. Each frame must have at least 1
block, but there is no upper limit on the number of blocks per frame" (§3.1.1.2). -/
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
  /-- At the byte of an RLE_Block: "On the decompression side, this byte must be repeated Block_Size times" (§3.1.1.2.2). -/
  | repeated (f : Frame) (e : Entropy) (isLast : Bool) (size : Nat)
  /-- At a Compressed_Block, with `more` bytes after the first one. -/
  | compressed (f : Frame) (e : Entropy) (isLast : Bool) (more : Nat)
  /-- At Content_Checksum. -/
  | checksum (f : Frame)

/-- The byte `i` of a magic number, "4 bytes, little-endian format": "0xFD2FB528" for a Zstandard frame (§3.1.1), and "0x184D2A5?,
which means any value from 0x184D2A50 to 0x184D2A5F" for a skippable one (§3.1.2). A decoder sees at once when the number begins
like neither. Gives which of the two are still possible. -/
def magicByte (i : Nat) (possible : Bool × Bool) : Reader Error (Bool × Bool) := do
  let b ← .number 8
  let own (magic : Nat) : Nat := magic / 256 ^ i % 256
  -- Of a skippable frame's first byte only the upper half is fixed.
  let half := if i = 0 then 16 else 1
  match possible.1 && b = own Gen.Zstd.Magic_Number, possible.2 && b / half = own Gen.Zstd.skippableMagic / half with
  | false, false => .fail .magic
  | is1, is2 => pure (is1, is2)

/-- The magic number. Gives whether it is that of a Zstandard frame. -/
def readMagic : Reader Error Bool := do
  let possible ← magicByte 0 (true, true)
  let possible ← magicByte 1 possible
  let possible ← magicByte 2 possible
  let possible ← magicByte 3 possible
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
  let header ← .number (8 * Gen.Zstd.blockHeaderBytes)
  let isLast := Gen.Zstd.Last_Block.of header = 1
  let size := Gen.Zstd.Block_Size.of header
  match Gen.Zstd.BlockType.of (Gen.Zstd.Block_Type.of header), size with
  | .raw_Block, 0 => endBlock f e isLast .nothing decoded
  | .raw_Block, more + 1 =>
    if f.header.most < size then .fail .blockSize else pure (.more .nothing (.raw f e isLast more))
  | .rle_Block, _ => if f.header.most = 0 then .fail .blockSize else pure (.more .nothing (.repeated f e isLast size))
  | .compressed_Block, 0 => .fail .literalsEnd
  | .compressed_Block, more + 1 =>
    if f.header.most < size then .fail .blockSize else pure (.more .nothing (.compressed f e isLast more))
  | .reserved, _ => .fail .blockType

/-- The window that a frame asks for: "to properly decode compressed data, a decoder will need to allocate a buffer of at least
Window_Size bytes" (§3.1.1.1.2). -/
def State.window : State → Nat
  | .start | .skippable | .userData _ => 0
  | .block f _ | .raw f _ _ _ | .repeated f _ _ _ | .compressed f _ _ _ | .checksum f => f.header.window

/-- What the next block of a frame is decoded in. -/
def Frame.context (rules : Rules) (dictionary : Dictionary) (f : Frame) (out : ByteArray) : Context :=
  let decoded := out.size - f.start
  let isKnown := !rules.dictionaryByBlock || decoded < f.header.window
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
    match ← .number (8 * Gen.Zstd.frameSizeBytes) with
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
    let check ← .number (8 * Gen.Zstd.checksumBytes)
    if check = (Xxh64.of (out.extract f.start out.size)).toNat % 2 ^ 32 then pure (.last .nothing) else .fail .checksum

/-! ## Decoding -/

/-- Zstandard frames, and skippable ones, which "simply need to be skipped, and their content ignored" (§3.1.2). -/
@[inline] def format (rules : Rules) (dictionary : Dictionary) : Format State Error where
  start := .start
  next := next rules dictionary
  budget left _ := left
  window := State.window

/-- What the first frame of some data decodes to. `dictionary` is one that both sides know: "This dictionary must then be available at the
decoder for decompression of the payload to be possible" (§8). -/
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

/-- What a file of frames decodes to, or a body with the content coding `Gen.Zstd.coding`, "A stream of bytes compressed using the
Zstandard protocol" (§7.2), and what IANA registered of it (§7). The text before this one had no limit of the block's size for a
Raw_Block (appendix B: "Clarified application of Block_Maximum_Size"); here every block has it. "The decompressed content of multiple concatenated frames is the concatenation of each
frame's decompressed content" (§3.1). -/
def decodeFrames (data : ByteArray) (limits : Limits := {}) (rules : Rules := .standard) (dictionary : Dictionary := .none) :
    Decoded Error :=
  (frames rules dictionary).decodeAll (· matches .start) data limits

/-- The limits of a body with the content coding `Gen.Zstd.coding`: "To ensure interoperability, when using the "zstd" content coding,
decoders MUST support a Window_Size of up to and including 8 MB" (RFC 9659 §3). "Note that decoders still need to take into account that
they can receive oversized frames that do not follow the window size limit specified in this document and fail decoding when such invalid
frames are received" (RFC 9659 §4): they end with the limit `window`. The key words are those of BCP 14 (RFC 9659 §2). -/
def codingLimits : Limits := { window := some Gen.Zstd.mostCodingWindow }

/-! ## What is stored beside the data (§3.1.2, §8) -/

/-- A skippable frame. -/
structure Skippable where
  /-- Which of the 16 magic numbers it has: "All 16 values are valid to identify a skippable frame." -/
  variant : Nat
  /-- "User_Data: This field can be anything." -/
  userData : ByteArray
deriving DecidableEq

/-- The skippable frame that some bytes begin with, and how many bytes it has. -/
def skippableAt? (data : ByteArray) (start : Nat) : Option (Skippable × Nat) :=
  let magic := little data start Gen.Zstd.magicBytes
  let content := start + Gen.Zstd.magicBytes + Gen.Zstd.frameSizeBytes
  let stop := content + little data (start + Gen.Zstd.magicBytes) Gen.Zstd.frameSizeBytes
  if data.size < content || magic / 16 ≠ Gen.Zstd.skippableMagic / 16 || data.size < stop then none
  else some (⟨magic % 16, data.extract content stop⟩, stop - start)

/-- The skippable frames of a file from `start` on, as far as its frames are whole: `fuel` of them at most. -/
def skippablesFrom (dictionary : Dictionary) (data : ByteArray) : (fuel start : Nat) → List Skippable
  | 0, _ => []
  | fuel + 1, start => match skippableAt? data start with
    | some (found, size) => found :: skippablesFrom dictionary data fuel (start + size)
    | none =>
      let frame := decode (data.extract start data.size) {} .reference dictionary
      match frame.ended with
      | .done => skippablesFrom dictionary data fuel (start + frame.used)
      | _ => []

/-- The skippable frames of a file. "It should be noted that a skippable frame can be used to watermark a stream of concatenated frames
embedding any kind of tracking information (even just a Universally Unique Identifier (UUID)). Users wary of such possibility should scan
the stream of concatenated frames in an attempt to detect such frames for analysis or removal" (§3.1.2). -/
def skippables (data : ByteArray) (dictionary : Dictionary := .none) : List Skippable :=
  skippablesFrom dictionary data data.size 0

end Compression.Zstd
