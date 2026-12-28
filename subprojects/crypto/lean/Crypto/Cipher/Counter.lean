import Crypto.Cipher.Block

/-!
# The standard incrementing function

SP 800-38A, B.1, and SP 800-38D, 6.2: the last bits of a block are a number, which grows by 1 modulo a power of 2, and the bits
before them stay.
-/

namespace Crypto

/-- A word whose last `n` bits are 1 and the others 0. -/
@[inline] def lastBits (n : Nat) : UInt64 := if n < 64 then (1 <<< n.toUInt64) - 1 else 0xffffffffffffffff

namespace Block

/-- The block after its last `m` bits, as a number, have been incremented modulo 2^m (SP 800-38A, B.1; SP 800-38D, 6.2). -/
def increment (m : Nat) (b : Block) : Block :=
  let mask := lastBits m
  let low := b.low + 1
  -- What does not fit the last 64 bits goes to those before them, if they count.
  let high := if low = 0 then b.high + 1 else b.high
  let maskHigh := lastBits (m - 64)
  ⟨(b.high &&& ~~~maskHigh) ||| (high &&& maskHigh), (b.low &&& ~~~mask) ||| (low &&& mask)⟩

/-- The number that a block is, its first bit the most significant. -/
def toNat (b : Block) : Nat := 2 ^ 64 * b.high.toNat + b.low.toNat

end Block

/-! ## It is the function of the standard -/

theorem toNat_lastBits (n : Nat) : (lastBits n).toNat = 2 ^ min n 64 - 1 := by
  unfold lastBits
  split
  · next h =>
    have one : ((1 : UInt64) <<< n.toUInt64).toNat = 2 ^ n := by
      have : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) h
      simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (a := n) (b := 2 ^ 64) (by omega)]
      omega
    have pos : 1 ≤ 2 ^ n := Nat.pow_pos (by omega)
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, one]; exact pos), one, Nat.min_eq_left (by omega)]
    rfl
  · next h => rw [Nat.min_eq_right (by omega)]; rfl

/-- A word whose last bits are those of another one. -/
theorem toNat_replaceLast (x y : UInt64) (n : Nat) :
    ((x &&& ~~~lastBits n) ||| (y &&& lastBits n)).toNat = 2 ^ min n 64 * (x.toNat / 2 ^ min n 64) + y.toNat % 2 ^ min n 64 := by
  have pos : 0 < 2 ^ min n 64 := Nat.pow_pos (by omega)
  have most : 2 ^ min n 64 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ pos)]
  apply Nat.eq_of_testBit_eq
  intro i
  have not : (~~~lastBits n).toNat.testBit i = (decide (i < 64) && !decide (i < min n 64)) := by
    rw [UInt64.toNat_not, toNat_lastBits, show UInt64.size - 1 - (2 ^ min n 64 - 1) = 2 ^ 64 - (2 ^ min n 64 - 1 + 1) by
      simp only [UInt64.size]; omega, Nat.testBit_two_pow_sub_succ (by omega), Nat.testBit_two_pow_sub_one]
  have high (h : ¬i < 64) : x.toNat.testBit i = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))
  simp only [UInt64.toNat_or, UInt64.toNat_and, not, toNat_lastBits, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases least : i < min n 64
  · simp [least, Nat.not_le.mpr least, Bool.and_comm]
  · by_cases word : i < 64
    · simp [least, word, Nat.not_lt.mp least, Nat.sub_add_cancel (Nat.not_lt.mp least)]
    · simp [least, word, Nat.not_lt.mp least, Nat.sub_add_cancel (Nat.not_lt.mp least), high word]

namespace Block

/-- Of the number x that the last `m` bits are, x + 1 mod 2^m; the bits before them stay (SP 800-38A, B.1). -/
theorem toNat_increment {m : Nat} (h : m ≤ 128) (b : Block) :
    (b.increment m).toNat = 2 ^ m * (b.toNat / 2 ^ m) + (b.toNat % 2 ^ m + 1) % 2 ^ m := by
  have low := b.low.toNat_lt
  have next : (b.low + 1).toNat = (b.low.toNat + 1) % 2 ^ 64 := by rw [UInt64.toNat_add]; rfl
  simp only [toNat, increment, toNat_replaceLast, next]
  generalize b.low.toNat = l at low next ⊢
  by_cases le : m ≤ 64
  · -- The last bits are in the second word.
    have word : 2 ^ 64 = 2 ^ m * 2 ^ (64 - m) := by rw [← Nat.pow_add, Nat.add_sub_cancel' le]
    rw [Nat.min_eq_left le, show min (m - 64) 64 = 0 by omega, Nat.pow_zero, Nat.div_one, Nat.mod_one, Nat.one_mul, Nat.add_zero,
      Nat.mod_mod_of_dvd _ ⟨_, word⟩, word, Nat.mul_assoc, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.mul_add_mod,
      Nat.mod_add_mod, Nat.mul_add, Nat.add_assoc]
  · -- They are the second word and some of the first one.
    have parts : 2 ^ m = 2 ^ 64 * 2 ^ (m - 64) := by rw [← Nat.pow_add]; congr 1; omega
    have carry : (b.low + 1 = 0) ↔ l + 1 = 2 ^ 64 := by
      rw [← UInt64.toNat_inj, next, UInt64.toNat_zero]
      omega
    have more : (if b.low + 1 = 0 then b.high + 1 else b.high).toNat % 2 ^ (m - 64) =
        (if l + 1 = 2 ^ 64 then b.high.toNat + 1 else b.high.toNat) % 2 ^ (m - 64) := by
      by_cases last : l + 1 = 2 ^ 64
      · rw [ite_eq_left (carry.mpr last), ite_eq_left last, UInt64.toNat_add]
        exact Nat.mod_mod_of_dvd _ ⟨2 ^ (128 - m), by rw [← Nat.pow_add]; congr 1; omega⟩
      · rw [ite_eq_right (fun zero => last (carry.mp zero)), ite_eq_right last]
    rw [show min (m - 64) 64 = m - 64 by omega, show min m 64 = 64 by omega, more, parts, ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt low, Nat.mod_mul, Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt low,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt low, Nat.mod_mod, Nat.add_zero, Nat.mul_zero, Nat.zero_add, Nat.mul_assoc]
    generalize b.high.toNat = high
    generalize 2 ^ (m - 64) = p
    simp only [Nat.add_zero]
    rw [show l + 2 ^ 64 * (high % p) + 1 = 2 ^ 64 * (high % p) + (l + 1) by omega, Nat.mul_add_mod, Nat.mul_add_div (by omega)]
    by_cases last : l + 1 = 2 ^ 64
    · rw [ite_eq_left last, last, Nat.mod_self, Nat.div_self (by omega), Nat.mod_add_mod]
      omega
    · have less : l + 1 < 2 ^ 64 := by omega
      rw [ite_eq_right last, Nat.mod_eq_of_lt less, Nat.div_eq_of_lt less]
      simp only [Nat.add_zero, Nat.mod_mod]
      omega

/-- After `n` steps, the number that the last `m` bits are has grown by n modulo 2^m (spec 063 FR5). -/
theorem toNat_increments {m : Nat} (h : m ≤ 128) (n : Nat) (b : Block) :
    (Nat.repeat (increment m) n b).toNat = 2 ^ m * (b.toNat / 2 ^ m) + (b.toNat % 2 ^ m + n) % 2 ^ m := by
  have pos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  induction n with
  | zero => rw [Nat.repeat, Nat.add_zero, Nat.mod_mod, Nat.div_add_mod]
  | succ n ih =>
    rw [Nat.repeat, toNat_increment h, ih, Nat.mul_add_div pos, Nat.div_eq_of_lt (Nat.mod_lt _ pos), Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_mod, Nat.mod_add_mod, Nat.add_assoc]

/-- The counter blocks of a text that has no more than 2^m blocks are all different (SP 800-38A, B.1) (spec 063 FR5). -/
theorem increments_ne {m i j : Nat} (h : m ≤ 128) (b : Block) (lt : i < j) (le : j < 2 ^ m) :
    Nat.repeat (increment m) i b ≠ Nat.repeat (increment m) j b := by
  intro same
  have same := congrArg toNat same
  rw [toNat_increments h, toNat_increments h] at same
  have zero := Nat.sub_mod_eq_zero_of_mod_eq (Nat.add_left_cancel same).symm
  rw [Nat.add_sub_add_left, Nat.mod_eq_of_lt (by omega)] at zero
  omega

end Block

end Crypto
