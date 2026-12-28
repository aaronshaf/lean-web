import Compression.Bytes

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

theorem remainder_same {data data' : ByteArray} : (left i i' : Nat) → (c : UInt32) →
    (∀ j, j < left → data[i + j]! = data'[i' + j]!) → remainder data left i c = remainder data' left i' c
  | 0, _, _, _, _ => rfl
  | left + 1, i, i', c, h => by
    rw [remainder, remainder, show data[i]! = data'[i']! from h 0 (Nat.succ_pos _)]
    refine remainder_same left (i + 1) (i' + 1) _ fun j hj => ?_
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1]
    exact h (j + 1) (Nat.succ_lt_succ hj)

theorem remainder_add {data : ByteArray} : (left more i : Nat) → (c : UInt32) →
    remainder data (left + more) i c = remainder data more (i + left) (remainder data left i c)
  | 0, more, i, c => by rw [Nat.zero_add]; rfl
  | left + 1, more, i, c => by
    rw [Nat.succ_add, remainder, remainder, remainder_add left more (i + 1), Nat.add_assoc, Nat.add_comm 1 left]

/-- spec 062 FR18: the check value of two byte strings, one after the other, is that of the first one updated with the second. -/
theorem update_append (crc : UInt32) (a b : ByteArray) : update crc (a ++ b) = update (update crc a) b := by
  unfold update
  rw [ByteArray.size_append, remainder_add, Nat.zero_add, UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero,
    remainder_same (data := a ++ b) (data' := a) a.size 0 0 _ fun j hj => by
      rw [Nat.zero_add]; exact getElem!_append_left b hj,
    remainder_same (data := a ++ b) (data' := b) b.size a.size 0 _ fun j hj => by
      rw [Nat.zero_add]; exact getElem!_append_right a hj]

end Compression.Crc32
