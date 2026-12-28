import Compression.Bytes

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

theorem unpack {s1 s2 : UInt32} (h1 : s1 < 65536) (h2 : s2 < 65536) :
    ((s2 <<< 16) + s1) &&& 0xFFFF = s1 ∧ ((s2 <<< 16) + s1) >>> 16 = s2 := by
  have h1 : s1.toNat < 65536 := h1
  have h2 : s2.toNat < 65536 := h2
  have h : ((s2 <<< 16) + s1).toNat = s2.toNat * 65536 + s1.toNat := by
    rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
    simp only [UInt32.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.reducePow]
    omega
  constructor
  · apply UInt32.toNat.inj
    rw [UInt32.toNat_and, h, show (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · apply UInt32.toNat.inj
    rw [UInt32.toNat_shiftRight, h]
    simp only [UInt32.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    omega

theorem small (s d : UInt32) : (s + d) % 65521 < 65536 := by
  show ((s + d) % 65521).toNat < 65536
  rw [UInt32.toNat_mod]
  exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)

theorem sums_same {data data' : ByteArray} : (left i i' : Nat) → (s1 s2 : UInt32) →
    (∀ j, j < left → data[i + j]! = data'[i' + j]!) → sums data left i s1 s2 = sums data' left i' s1 s2
  | 0, _, _, _, _, _ => rfl
  | left + 1, i, i', s1, s2, h => by
    rw [sums, sums, show data[i]! = data'[i']! from h 0 (Nat.succ_pos _)]
    refine sums_same left (i + 1) (i' + 1) _ _ fun j hj => ?_
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1]
    exact h (j + 1) (Nat.succ_lt_succ hj)

theorem sums_add {data : ByteArray} : (left more i : Nat) → {s1 s2 : UInt32} → s1 < 65536 → s2 < 65536 →
    sums data (left + more) i s1 s2 =
      sums data more (i + left) (sums data left i s1 s2 &&& 0xFFFF) (sums data left i s1 s2 >>> 16)
  | 0, more, i, s1, s2, h1, h2 => by rw [Nat.zero_add, sums, (unpack h1 h2).1, (unpack h1 h2).2, Nat.add_zero]
  | left + 1, more, i, s1, s2, _, _ => by
    rw [Nat.succ_add, sums, sums, sums_add left more (i + 1) (small ..) (small ..), Nat.add_assoc, Nat.add_comm 1 left]

/-- spec 062 FR18: the checksum of two byte strings, one after the other, is that of the first one updated with the second. -/
theorem update_append (adler : UInt32) (a b : ByteArray) : update adler (a ++ b) = update (update adler a) b := by
  have h1 : adler &&& 0xFFFF < 65536 := by
    show (adler &&& 0xFFFF).toNat < 65536
    rw [UInt32.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h2 : adler >>> 16 < 65536 := by
    show (adler >>> 16).toNat < 65536
    have := adler.toNat_lt
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    simp only [UInt32.reduceToNat, Nat.reduceMod, Nat.reducePow] at *
    omega
  unfold update
  rw [ByteArray.size_append, sums_add _ _ _ h1 h2, Nat.zero_add,
    sums_same (data := a ++ b) (data' := a) a.size 0 0 _ _ fun j hj => by
      rw [Nat.zero_add]; exact getElem!_append_left b hj,
    sums_same (data := a ++ b) (data' := b) b.size a.size 0 _ _ fun j hj => by
      rw [Nat.zero_add]; exact getElem!_append_right a hj]

end Compression.Adler32
