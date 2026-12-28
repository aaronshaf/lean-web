/-!
# CRC-32 (RFC 1952 §8)

The cyclic redundancy check of gzip, "computed according to CRC-32 algorithm used in the ISO 3309 standard and in section
8.1.1.6.2 of ITU-T recommendation V.42" (§2.3.1), as the sample code computes it. PNG uses it too, and Brotli checks its
tables with it.
-/

namespace Compression.Crc32

/-- `k` steps of the division by the polynomial, one for each bit. -/
def divide : (k : Nat) → (c : UInt32) → UInt32
  | 0, c => c
  | k + 1, c => divide k (if c &&& 1 == 1 then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1)

/-- "Table of CRCs of all 8-bit messages." -/
def table : Array UInt32 := ((List.range 256).map fun n => divide 8 n.toUInt32).toArray

/-- The remainder after the bytes from `i` on, `left` of them. -/
def remainder (data : ByteArray) : (left i : Nat) → (c : UInt32) → UInt32
  | 0, _, c => c
  | left + 1, i, c => remainder data left (i + 1) (table[((c ^^^ data[i]!.toUInt32) &&& 0xFF).toNat]! ^^^ (c >>> 8))

/-- "Update a running crc with the bytes buf[0..len-1] and return the updated crc. The crc should be initialized to zero. Pre- and
post-conditioning (one's complement) is performed within this function". -/
def update (crc : UInt32) (data : ByteArray) : UInt32 := remainder data data.size 0 (crc ^^^ 0xFFFFFFFF) ^^^ 0xFFFFFFFF

/-- "Return the CRC of the bytes buf[0..len-1]." -/
def of (data : ByteArray) : UInt32 := update 0 data

end Compression.Crc32
