import Compression.Reader

/-!
# Streams that are read from their end (RFC 8878 §4.1, §4.2.2)

"In zstd, the compressor writes bits forward into a block, and the decompressor must read the bitstream backwards"
(§3.1.1.3.2.1.2). "FSE encoding/decoding involves a state that is carried over between symbols, so decoding must be done in the opposite
direction as encoding. Therefore, all FSE bitstreams are read from end to beginning" (§4.1), and of the literals "Each bitstream must be
read backward, starting from the end and going up to the beginning. Therefore, it is necessary to know the size of each bitstream"
(§4.2.2). A position in such a stream is how many of its bits are left.
-/

namespace Compression.Zstd

/-- Where the useful bits of a stream begin, seen from its end: "After writing the last bit containing information, the
compressor writes a single 1 bit and then fills the rest of the byte with zero bits. The last byte of the compressed bitstream
cannot be zero for that reason" (§3.1.1.3.2.1.2). -/
def lastBit? (stream : ByteArray) : Option Nat :=
  if stream.size = 0 then none
  else
    let last := stream[stream.size - 1]!.toNat
    if last = 0 then none else some (8 * (stream.size - 1) + last.log2)

/-- The number in the `n` bits before a position. "Note that the order of the bits in the stream is not reversed; they are
simply read in the reverse order from which they were written" (§4.1). -/
def numberBefore (stream : ByteArray) (pos n : Nat) : Nat :=
  let start := pos - n
  (bytesFrom stream (start / 8) ((start % 8 + n + 7) / 8) >>> (start % 8)) &&& (1 <<< n - 1)

/-- The next number of `n` bits and the position after it, if there are as many. -/
def takeBefore (stream : ByteArray) (pos n : Nat) : Option (Nat × Nat) :=
  if n ≤ pos then some (numberBefore stream pos n, pos - n) else none

end Compression.Zstd
