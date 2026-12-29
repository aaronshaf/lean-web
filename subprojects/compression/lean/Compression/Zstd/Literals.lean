import Compression.Zstd.Huffman

/-!
# The literals of a block (RFC 8878 §3.1.1.3.1)
-/

namespace Compression.Zstd

/-- What a Literals_Section gives. -/
structure Literals where
  bytes : ByteArray
  /-- How many bytes of the block the section has. -/
  used : Nat
  /-- The Huffman tree for the Treeless_Literals_Blocks that follow. -/
  tree : Option Huffman

/-- The number in some bytes of a block, "little endian". -/
def little (block : ByteArray) (i count : Nat) : Nat := bytesFrom block i count

/-- "The Jump_Table is 6 bytes long and consists of three 2-byte little-endian fields, describing the compressed sizes of the
first 3 streams. Stream4_Size is computed from Total_Streams_Size minus the sizes of other streams." "The decompressed size of
each stream is equal to (Regenerated_Size+3)/4, except for the last stream, which may be up to 3 bytes smaller" (§3.1.1.3.1.6). -/
def readFourStreams (tree : Huffman) (streams : ByteArray) (count : Nat) : Except Error ByteArray := do
  let table := Gen.Zstd.jumpTableBytes
  -- One byte at least for each stream.
  if streams.size < table + 4 then throw .literalsEnd
  let size1 := little streams 0 2
  let size2 := little streams 2 2
  let size3 := little streams 4 2
  if streams.size < table + size1 + size2 + size3 then throw .jumpTable
  let each := (count + 3) / 4
  let start2 := table + size1
  let start3 := start2 + size2
  let start4 := start3 + size3
  let out ← readStream tree (streams.extract table start2) each (.emptyWithCapacity count)
  let out ← readStream tree (streams.extract start2 start3) each out
  let out ← readStream tree (streams.extract start3 start4) each out
  readStream tree (streams.extract start4 streams.size) (count - 3 * each) out

/-- What the first byte says of the header: "Size_Format for Raw_Literals_Block and RLE_Literals_Block uses 1 or 2 bits. […] Size_Format
for Compressed_Literals_Block and Treeless_Literals_Block always uses 2 bits" (§3.1.1.3.1.1). -/
def sizeFormat (type : Gen.Zstd.LiteralsBlockType) (first : Nat) : SizeFormat :=
  let format := Gen.Zstd.Size_Format.of first
  match type with
  | .raw_Literals_Block | .rle_Literals_Block => Gen.Zstd.plainFormats[format]!
  | .compressed_Literals_Block | .treeless_Literals_Block => Gen.Zstd.compressedFormats[format]!

/-- The Literals_Section at the beginning of a block. In a Raw_Literals_Block "[t]he data in Stream_1 is Regenerated_Size bytes long"
(§3.1.1.3.1.2), and in an RLE_Literals_Block "Stream_1 consists of a single byte that should be repeated Regenerated_Size times to generate
the decoded literals" (§3.1.1.3.1.3). "Both of these modes contain Huffman-coded data", of the other two; "For Treeless_Literals_Block, the
Huffman table comes from the previously compressed literals block, or from a dictionary" (§3.1.1.3.1.4). The Huffman_Tree_Description "is
only present when the Literals_Block_Type type is Compressed_Literals_Block (2). […] The size of Huffman_Tree_Description is determined
during the decoding process. It must be used to determine where streams begin", and "Total_Streams_Size = Compressed_Size -
Huffman_Tree_Description_Size" (§3.1.1.3.1.5).
 `most` is Block_Maximum_Size, `room` how much the content of the frame may
still have, and `tree` the one of the block before. -/
def literalsSection (rules : Rules) (most : Nat) (room : Option Nat) (tree : Option Huffman) (block : ByteArray) :
    Except Error Literals := do
  -- One byte for the header of each of the two sections.
  if block.size < 2 then throw .literalsEnd
  let type := Gen.Zstd.LiteralsBlockType.of (Gen.Zstd.Literals_Block_Type.of block[0]!.toNat)
  let format := sizeFormat type block[0]!.toNat
  match type with
  | .raw_Literals_Block | .rle_Literals_Block =>
    let isRaw := type = .raw_Literals_Block
    -- The header, and the byte that an RLE_Literals_Block repeats.
    if block.size < format.bytes + if isRaw then 0 else 1 then throw .literalsEnd
    let size := format.regenerated.of (little block 0 format.bytes)
    let used := format.bytes + if isRaw then size else 1
    if most < size then throw .literalsSize
    if room.any (· < size) then throw .contentSize
    if block.size < used then throw .literalsEnd
    if isRaw then return { bytes := block.extract format.bytes used, used, tree }
    return { bytes := ⟨Array.replicate size block[format.bytes]!⟩, used, tree }
  | .compressed_Literals_Block | .treeless_Literals_Block =>
    let isTreeless := type = .treeless_Literals_Block
    if isTreeless && !tree.isSome then throw .noTree
    -- Three bytes of header, one at least of the section, and one for the header of the other section.
    if block.size < 5 then throw .literalsEnd
    let header := little block 0 format.bytes
    let size := format.regenerated.of header
    let used := format.bytes + format.compressed.of header
    if most < size then throw .literalsSize
    if format.streams ≠ 1 && size < 6 then throw .fewLiterals
    if block.size < used then throw .literalsEnd
    if room.any (· < size) then throw .contentSize
    let own := block.extract format.bytes used
    let (tree, start) ← match (if isTreeless then tree else none) with
      | some tree => pure (tree, 0)
      | none => treeDescription rules own
    let streams := own.extract start own.size
    if !isTreeless && streams.size = 0 then throw .literalsEnd
    let bytes ← if format.streams = 1 then readStream tree streams size (.emptyWithCapacity size)
      else readFourStreams tree streams size
    return { bytes, used, tree := some tree }

end Compression.Zstd
