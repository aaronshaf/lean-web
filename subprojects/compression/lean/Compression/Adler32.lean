/-!
# Adler-32 (RFC 1950 §2.2, §9)

"Adler-32 is composed of two sums accumulated per byte: s1 is the sum of all bytes, s2 is the sum of all s1 values. Both sums are
done modulo 65521. s1 is initialized to 1, s2 to zero. The Adler-32 checksum is stored as s2*65536 + s1".
-/

namespace Compression.Adler32

/-- The checksum after the bytes from `i` on, `left` of them. -/
def sums (data : ByteArray) : (left i : Nat) → (s1 s2 : UInt32) → UInt32
  | 0, _, s1, s2 => (s2 <<< 16) + s1
  | left + 1, i, s1, s2 =>
    let s1 := (s1 + data[i]!.toUInt32) % 65521
    sums data left (i + 1) s1 ((s2 + s1) % 65521)

/-- "Update a running Adler-32 checksum with the bytes buf[0..len-1] and return the updated checksum" (§9). -/
def update (adler : UInt32) (data : ByteArray) : UInt32 := sums data data.size 0 (adler &&& 0xFFFF) (adler >>> 16)

/-- The Adler-32 checksum of some bytes: "The Adler-32 checksum should be initialized to 1" (§9). -/
def of (data : ByteArray) : UInt32 := update 1 data

end Compression.Adler32
