import Compression.Bytes

/-!
# The words of xxHash ([XXHASH], 1.1)

What the code of the text is made of (`Compression.Gen.XxHash`). "All operations are performed modulo {32,64} bits. Arithmetic overflows
are expected. XXH32 uses 32-bit modular operations. XXH64 and XXH3 use 64-bit modular operations" (§1.1): `UInt32` and `UInt64`, whose
operations are these:

* "+: denotes modular addition" (§1.1), "-: denotes modular subtraction" (§1.1), and "*: denotes modular multiplication" (§1.1);
* "X >> s: denotes the value obtained by shifting X right by s bit positions. Upper s bits become 0", and "X << s: denotes the value
  obtained by shifting X left by s bit positions. Lower s bits become 0" (§1.1);
* "X xor Y: denotes the bit-wise XOR of X and Y (same width)", "X | Y: denotes the bit-wise OR of X and Y (same width)", and "~X:
  denotes the bit-wise negation of X" (§1.1).
-/

namespace Compression.XxHash

/-- "X <<< s: denotes the value obtained by circularly shifting (rotating) X left by s bit positions" (§1.1), for a number of positions
between 0 and the width. -/
@[inline] def rotate32 (x s : UInt32) : UInt32 := x <<< s ||| x >>> (32 - s)

@[inherit_doc rotate32] def rotate64 (x s : UInt64) : UInt64 := x <<< s ||| x >>> (64 - s)

/-- "When an operation ingests input or secret as multi-bytes values, it reads it using little-endian convention" (§1.1): the `count`
bytes from `i` on. "In particular, the result remains identical whatever the endianness and width of the cpu is" (§1). -/
def word (data : ByteArray) (i : Nat) : (count : Nat) → UInt64
  | 0 => 0
  | count + 1 => data[i]!.toUInt64 ||| word data (i + 1) count <<< 8

/-- The bytes from one place to another, all of which are there: `secret[8:24]`. -/
def slice (data : ByteArray) (first last : Nat) : ByteArray := cut data first (last - first)

/-- Bytes as words of 64 bits: "In XXH3 algorithms, the secret is always read similarly by treating a contiguous segment of the array as
one or more 32-bit or 64-bit values. The secret values are always read using little-endian convention" (§4.1). -/
def words (data : ByteArray) (count : Nat) : Array UInt64 := (Array.range count).map fun i => word data (8 * i) 8

/-- The same with words of 32 bits. -/
def words32 (data : ByteArray) (count : Nat) : Array UInt32 := (Array.range count).map fun i => (word data (4 * i) 4).toUInt32

/-- "Exception: In XXH3, if it is in the form (u128)x * (u128)y, it denotes 64-bit by 64-bit normal multiplication into a full 128-bit
result" (§1.1). -/
def full (x y : UInt64) : BitVec 128 := BitVec.ofNat 128 (x.toNat * y.toNat)

/-- The lower half of such a product. -/
def lowerHalf (x : BitVec 128) : UInt64 := x.toNat.toUInt64

/-- Its higher half. -/
def higherHalf (x : BitVec 128) : UInt64 := (x.toNat >>> 64).toUInt64

/-- The lower half of a word of 64 bits, in one. -/
def lowerHalf64 (x : UInt64) : UInt64 := x &&& 0xFFFFFFFF

/-- Its higher half. -/
def higherHalf64 (x : UInt64) : UInt64 := x >>> 32

/-- "The algorithm uses byte-swap operations. The byte-swap operation reverses the byte order in a 32-bit or 64-bit value. It is denoted
bswap32 and bswap64 for its 32-bit and 64-bit versions, respectively" (§5). -/
def bswap32 (x : UInt32) : UInt32 :=
  x <<< 24 ||| (x &&& (0xFF00 : UInt32)) <<< 8 ||| (x >>> 8) &&& (0xFF00 : UInt32) ||| x >>> 24

@[inherit_doc bswap32] def bswap64 (x : UInt64) : UInt64 :=
  (bswap32 x.toUInt32).toUInt64 <<< 32 ||| (bswap32 (x >>> 32).toUInt32).toUInt64

/-- The bytes of a digest: "For systems which require to store and/or display the result in binary or hexadecimal format, the canonical
format is defined to reproduce the same value as the natural decimal format, hence follows big-endian convention (most significant byte
first)" (§2.8, §3.8). "For systems requiring storing and/or displaying the result in binary or hexadecimal format, the canonical format
is defined to reproduce the same value as the natural decimal format, hence following big-endian convention (most significant byte
first)" (§4). -/
def canonical : (count : Nat) → (digest : Nat) → List UInt8
  | 0, _ => []
  | count + 1, digest => canonical count (digest / 256) ++ [digest.toUInt8]

/-- The bytes that are read are all that a word is made of. -/
theorem word_same {data data' : ByteArray} : (count i i' : Nat) → (∀ j, j < count → data[i + j]! = data'[i' + j]!) →
    word data i count = word data' i' count
  | 0, _, _, _ => rfl
  | count + 1, i, i', h => by
    rw [word, word, show data[i]! = data'[i']! from h 0 (Nat.succ_pos _)]
    rw [word_same count (i + 1) (i' + 1) fun j hj => by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1]
      exact h (j + 1) (Nat.succ_lt_succ hj)]

end Compression.XxHash
