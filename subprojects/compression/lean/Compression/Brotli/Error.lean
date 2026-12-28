/-!
# What makes a Brotli stream malformed (RFC 7932)

The text says of each of these that "the stream should be rejected as invalid", or that a field "must" be something else. When
a stream has several, the error is the one that comes first in the stream, as in the reference decoder.
-/

namespace Compression.Brotli

inductive Error where
  /-- WBITS is the "bit pattern 0010001", which "is invalid and must not be used" (§9.1). -/
  | windowBits
  /-- "1 bit: reserved, must be zero" (§9.2). -/
  | reserved
  /-- MSKIPLEN: "if MSKIPBYTES is greater than 1, and the last byte is all zeros, then the stream should be rejected" (§9.2). -/
  | metadataLength
  /-- MLEN: "if MNIBBLES is greater than 4, and the last nibble is all zeros, then the stream should be rejected" (§9.2). -/
  | metaBlockLength
  /-- "0..7 bits: fill bits until the next byte boundary, must be all zeros", before metadata and uncompressed data (§9.2). -/
  | padding
  /-- "with any remaining bits in the last byte of the compressed stream filled with zeros" (§9.2). -/
  | lastPadding
  /-- A symbol of a simple prefix code "is greater than or equal to the alphabet size" (§3.4). -/
  | symbolRange
  /-- A symbol of a simple prefix code "is identical to a previous value" (§3.4). -/
  | symbolTwice
  /-- The code of code lengths: "the sum of (32 >> code length) over all the non-zero code lengths must equal to 32" (§3.5). -/
  | codeLengthSpace
  /-- A complex prefix code: "The sum of (32768 >> code length) over all the non-zero code lengths in the alphabet […] must be
  equal to 32768", and no repetition may go beyond the alphabet (§3.5). -/
  | codeSpace
  /-- "If a run length would result in more lengths in total than the size of the context map" (§7.3). -/
  | contextMapRepeat
  /-- A block ends, and the category has one block type and so no code for another (§6): "set block count, BLEN_i to 16777216"
  (§10) is as many symbols as a meta-block can have bytes. -/
  | blockSwitch
  /-- "if the number of literals to insert, the copy length, or the resulting dictionary word length would cause MLEN to be
  exceeded" (§9.3). -/
  | tooLong
  /-- "If a special distance symbol resolves to a zero or negative value" (§4). -/
  | distance
  /-- A copy from the LZ77 dictionary that goes on after its end, where the rules do not let it. The text does: "the reference
  continues to copy (length - LZ77_DICTIONARY_LENGTH + dictionary_address) bytes from the regular LZ77 window starting at the
  beginning" (RFC 9841 §3.2). -/
  | dictionaryEnd
  /-- "The copy length for a static dictionary reference must be between 4 and 24" (§8). -/
  | wordLength
  /-- "If transform_id is greater than 120" (§8). -/
  | transform
deriving Repr, DecidableEq

end Compression.Brotli
