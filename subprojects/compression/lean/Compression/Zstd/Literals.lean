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
  -- Six bytes, and one at least for each stream.
  if streams.size < 10 then throw .literalsEnd
  let size1 := little streams 0 2
  let size2 := little streams 2 2
  let size3 := little streams 4 2
  if streams.size < 6 + size1 + size2 + size3 then throw .jumpTable
  let each := (count + 3) / 4
  let start2 := 6 + size1
  let start3 := start2 + size2
  let start4 := start3 + size3
  let out ← readStream tree (streams.extract 6 start2) each (.emptyWithCapacity count)
  let out ← readStream tree (streams.extract start2 start3) each out
  let out ← readStream tree (streams.extract start3 start4) each out
  readStream tree (streams.extract start4 streams.size) (count - 3 * each) out

/-- Raw_Literals_Block and RLE_Literals_Block: "Size_Format for Raw_Literals_Block and RLE_Literals_Block uses 1 or 2 bits."
Gives how many bytes the header has, by its first one. -/
def plainHeader (first : Nat) : Nat := match first / 4 % 4 with
  | 1 => 2
  | 3 => 3
  | _ => 1

/-- Regenerated_Size in a header of so many bytes, all of which are there. -/
def plainSize (block : ByteArray) (header : Nat) : Nat :=
  if header = 1 then block[0]!.toNat / 8 else little block 0 header / 16

/-- Compressed_Literals_Block and Treeless_Literals_Block: "Size_Format […] always uses 2 bits." Gives the size of the header,
Regenerated_Size and Compressed_Size. -/
def compressedHeader (block : ByteArray) : Nat × Nat × Nat :=
  match block[0]!.toNat / 4 % 4 with
  | 2 => let n := little block 0 4 / 16; (4, n % 2 ^ 14, n / 2 ^ 14)
  | 3 => let n := little block 0 5 / 16; (5, n % 2 ^ 18, n / 2 ^ 18)
  | _ => let n := little block 0 3 / 16; (3, n % 2 ^ 10, n / 2 ^ 10)

/-- The Literals_Section at the beginning of a block. `most` is Block_Maximum_Size, `room` how much the content of the frame may
still have, and `tree` the one of the block before. -/
def literalsSection (rules : Rules) (most : Nat) (room : Option Nat) (tree : Option Huffman) (block : ByteArray) :
    Except Error Literals := do
  -- One byte for the header of each of the two sections.
  if block.size < 2 then throw .literalsEnd
  let kind := block[0]!.toNat % 4
  if kind < 2 then
    let header := plainHeader block[0]!.toNat
    -- The header, and the byte that an RLE_Literals_Block repeats.
    if block.size < header + kind then throw .literalsEnd
    let size := plainSize block header
    let used := header + if kind = 0 then size else 1
    if most < size then throw .literalsSize
    if room.any (· < size) then throw .contentSize
    if block.size < used then throw .literalsEnd
    if kind = 0 then return { bytes := block.extract header used, used, tree }
    return { bytes := ⟨Array.replicate size block[header]!⟩, used, tree }
  else
    if kind = 3 && tree.isNone then throw .noTree
    -- Three bytes of header, one at least of the section, and one for the header of the other section.
    if block.size < 5 then throw .literalsEnd
    let (header, size, compressed) := compressedHeader block
    let isSingle := block[0]!.toNat / 4 % 4 = 0
    if most < size then throw .literalsSize
    if !isSingle && size < 6 then throw .fewLiterals
    if block.size < header + compressed then throw .literalsEnd
    if room.any (· < size) then throw .contentSize
    let own := block.extract header (header + compressed)
    let (tree, start) ← match kind, tree with
      | 3, some tree => pure (tree, 0)
      | _, _ => treeDescription rules own
    let streams := own.extract start own.size
    if kind = 2 && streams.size = 0 then throw .literalsEnd
    let bytes ← if isSingle then readStream tree streams size (.emptyWithCapacity size) else readFourStreams tree streams size
    return { bytes, used := header + compressed, tree := some tree }

end Compression.Zstd
