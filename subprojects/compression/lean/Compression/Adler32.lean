import Compression.Bytes
import Compression.Gen.Zlib.Adler32
import Compression.Loops

/-!
# Adler-32 (RFC 1950 §2.2, §8.2, §9)

"This algorithm is a 32-bit extension and improvement of the Fletcher algorithm, used in the ITU-T X.224 / ISO 8073 standard."
"Adler-32 is composed of two sums accumulated per byte: s1 is the sum of all bytes, s2 is the sum of all s1 values. Both sums are
done modulo 65521. s1 is initialized to 1, s2 to zero. The Adler-32 checksum is stored as s2*65536 + s1 in most-significant-byte
first (network) order" (§2.2). The code of the text does that, and it is what runs here (`Compression.Gen.Zlib.update_adler32`).
"If the bytes are a, b, c, the second sum is 3a + 2b + c + 3, and so is position and order sensitive, unlike the first sum, which
is just a checksum" (§8.2).
-/

namespace Compression.Adler32

/-- "Update a running Adler-32 checksum with the bytes buf[0..len-1] and return the updated checksum" (§9). -/
def update (adler : UInt32) (data : ByteArray) : UInt32 := Gen.Zlib.update_adler32 adler data data.size

/-- The Adler-32 checksum of some bytes: "The Adler-32 checksum should be initialized to 1" (§9). -/
def of (data : ByteArray) : UInt32 := Gen.Zlib.adler32 data data.size

/-! ## A checksum goes on -/

/-- What one byte does to both sums. -/
def round (data : ByteArray) (i : Nat) (s : UInt32 × UInt32) : UInt32 × UInt32 :=
  let s1 := (s.1 + data[i]!.toUInt32) % 65521
  (s1, (s.2 + s1) % 65521)

/-- The two sums in one number, "stored as s2*65536 + s1". -/
def pack (s : UInt32 × UInt32) : UInt32 := (s.2 <<< 16) + s.1

/-- The sums that a checksum has. -/
def unpack (adler : UInt32) : UInt32 × UInt32 := (adler &&& 0xFFFF, (adler >>> 16) &&& 0xFFFF)

theorem update_eq (adler : UInt32) (data : ByteArray) :
    update adler data = pack (count (round data) data.size 0 (unpack adler)) := by
  unfold update Gen.Zlib.update_adler32
  exact congrArg pack (forIn_range 0 data.size (unpack adler) (round data))

theorem of_eq (data : ByteArray) : of data = update 1 data := rfl

/-- Sums that fit into 16 bits. -/
def Small (s : UInt32 × UInt32) : Prop := s.1 < 65536 ∧ s.2 < 65536

theorem small_mod (s : UInt32) : s % 65521 < 65536 := by
  show (s % 65521).toNat < 65536
  rw [UInt32.toNat_mod]
  exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)

theorem small_and (s : UInt32) : s &&& 0xFFFF < 65536 := by
  show (s &&& 0xFFFF).toNat < 65536
  rw [UInt32.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem unpack_pack {s : UInt32 × UInt32} (hs : Small s) : unpack (pack s) = s := by
  obtain ⟨s1, s2⟩ := s
  have h1 : s1.toNat < 65536 := hs.1
  have h2 : s2.toNat < 65536 := hs.2
  have h : ((s2 <<< 16) + s1).toNat = s2.toNat * 65536 + s1.toNat := by
    rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
    simp only [UInt32.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.reducePow]
    omega
  have mask : (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 := rfl
  unfold unpack pack
  refine Prod.ext (UInt32.toNat.inj ?_) (UInt32.toNat.inj ?_)
  · show _ = s1.toNat
    rw [UInt32.toNat_and, h, mask, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · show _ = s2.toNat
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, h, mask, Nat.and_two_pow_sub_one_eq_mod]
    simp only [UInt32.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    omega

/-- spec 062 FR18: the checksum of two byte strings, one after the other, is that of the first one updated with the second. -/
theorem update_append (adler : UInt32) (a b : ByteArray) : update adler (a ++ b) = update (update adler a) b := by
  have hs : Small (count (round a) a.size 0 (unpack adler)) :=
    count_induction _ _ ⟨small_and _, small_and _⟩ fun _ _ _ => ⟨small_mod _, small_mod _⟩
  rw [update_eq, update_eq _ b, update_eq adler a, unpack_pack hs,
    ByteArray.size_append, count_add, Nat.zero_add,
    count_congr (g := round a) a.size 0 0 _ fun k hk s => by unfold round; rw [Nat.zero_add, getElem!_append_left b hk],
    count_congr (g := round b) b.size a.size 0 _ fun k hk s => by unfold round; rw [Nat.zero_add, getElem!_append_right a hk]]

end Compression.Adler32
