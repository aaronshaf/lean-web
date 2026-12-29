/-!
# What makes a Zstandard frame malformed (RFC 8878)
-/

namespace Compression.Zstd

inductive Error where
  /-- The magic number is neither that of a Zstandard frame, "0xFD2FB528", nor one of a skippable frame, "0x184D2A5?, which
  means any value from 0x184D2A50 to 0x184D2A5F" (§3.1.1, §3.1.2). -/
  | magic
  /-- The reserved bit of the frame's header: "Its value must be zero. A decoder compliant with this specification version must ensure it
  is not set. This bit may be used in a future revision to signal a feature that must be interpreted to decode the frame correctly"
  (§3.1.1.1.1.4). -/
  | reserved
  /-- The frame asks for a dictionary with another Dictionary_ID: "Any payload presented for decompression that references an
  unregistered reserved dictionary ID results in an error" (§3.1.1.1.3). -/
  | dictionary
  /-- What begins as a dictionary does not go on as one: its tables "[f]ollow the same format as the tables in compressed
  blocks", "Each repeat offset must have a value less than the dictionary size", and "Dictionary_ID can be any value, except 0".
  Or it is one of raw content that is too short: "they must be at least 8 bytes" (§5). -/
  | dictionaryFormat
  /-- "Reserved: This is not a block. […] If such a value is present, it is considered to be corrupt data, and a compliant
  decoder must reject it" (§3.1.1.2.2). -/
  | blockType
  /-- "Block_Size is limited by Block_Maximum_Size" (§3.1.1.2.3), and so is what the block decodes to: "This maximum is
  applicable to both the decompressed size and the compressed size of any block in the frame" (§3.1.1.2.4). -/
  | blockSize
  /-- The block ends before its Literals_Section does: "A compressed block consists of two sections: a Literals_Section (Section
  3.1.1.3.1) and a Sequences_Section (Section 3.1.1.3.2)" (§3.1.1.3). -/
  | literalsEnd
  /-- More literals than Block_Maximum_Size, which "is applicable to both the decompressed size and the compressed size of any
  block in the frame" (§3.1.1.2.4). -/
  | literalsSize
  /-- Four streams for fewer than six literals, which can not be split: "The decompressed size of each stream is equal to
  (Regenerated_Size+3)/4, except for the last stream" (§3.1.1.3.1.6, and erratum 7297). -/
  | fewLiterals
  /-- "Note that if this mode is triggered without any previous Huffman table in the frame (or dictionary, per Section 5), it
  should be treated as data corruption" (§3.1.1.3.1.1). -/
  | noTree
  /-- The weights are those of no tree: "The last symbol's Weight is deduced from previously decoded ones, by completing to the
  nearest power of 2. This power of 2 gives Max_Number_of_Bits the depth of the current tree" (§4.2.1). -/
  | weights
  /-- "This specification limits the maximum code length to 11 bits" (§4.2.1). -/
  | treeDepth
  /-- "Note that if Stream1_Size + Stream2_Size + Stream3_Size exceeds Total_Streams_Size, the data are considered corrupted"
  (§3.1.1.3.1.6). -/
  | jumpTable
  /-- "If a bitstream is not entirely and exactly consumed, hence reaching exactly its beginning position with all bits
  consumed, the decoding process is considered faulty" (§4.2.2); and "a last byte of 0 is not possible". -/
  | literalsStream
  /-- The block ends before the header of its Sequences_Section does, the second of the "two sections" (§3.1.1.3,
  §3.1.1.3.2.1). -/
  | sequencesEnd
  /-- The block goes on where "there are no sequences. The sequence section stops here" (§3.1.1.3.2.1). -/
  | extraData
  /-- "The last field, Reserved, must be all zeroes" (§3.1.1.3.2.1). -/
  | reservedModes
  /-- The block ends inside of the description of a table: "The bitstream consumes a round number of bytes" (§4.1.1), and these
  are the block's. -/
  | tableEnd
  /-- RLE_Mode, "a single byte, which contains the symbol's value" (§3.1.1.3.2.1), with a value that is no code. -/
  | symbol
  /-- "If this mode is used without any previous sequence table in the frame (or dictionary; see Section 5) to repeat, this
  should be treated as corruption" (§3.1.1.3.2.1). -/
  | noTable
  /-- "Note that the maximum allowed accuracy log for literals length code and match length code tables is 9, and the maximum
  accuracy log for the offset code table is 8" (§3.1.1.3.2.1); for weights "the maximum accuracy log is 6 bits" (§4.2.1.2). -/
  | accuracy
  /-- More symbols than there are codes, before all of the probability is given out: "If the number of symbols decoded is not
  equal to the expected, the header should be considered corrupt"; or one symbol that has all of it: "Note that there must be two
  or more symbols with nonzero probability" (§4.1.1). -/
  | distribution
  /-- The bitstream of the sequences: "The last byte of the compressed bitstream cannot be zero", and "At the end, the bitstream
  shall be entirely consumed; otherwise, the bitstream is considered corrupted" (§3.1.1.3.2.1.2). -/
  | sequencesStream
  /-- A sequence takes more literals than the block has left: "first copy literals_length bytes from the decoded literals to the
  output" (§3.1.1.4). -/
  | literalsUsed
  /-- An offset of zero, or one beyond the beginning of the content and of what the dictionary has before it: "match_length
  bytes are copied from previous decoded data" (§3.1.1.4), or from the dictionary, which "acts as a "past" in front of data"
  (§5). -/
  | offset
  /-- An offset that goes further than the window: "Note that all offsets leading to previously decoded data must be smaller
  than Window_Size" (§3.1.1.4), and "After the total output has surpassed Window_Size, however, this is no longer allowed, and
  the dictionary is no longer accessible" (§5). -/
  | windowOffset
  /-- Frame_Content_Size "is the original (uncompressed) size" (§3.1.1.1.4), and the content has another one. -/
  | contentSize
  /-- Content_Checksum is not the lower half of "the result of the XXH64() hash function [XXHASH] digesting the original
  (decoded) data as input, and a seed of zero" (§3.1.1). -/
  | checksum
deriving Repr, DecidableEq

end Compression.Zstd
