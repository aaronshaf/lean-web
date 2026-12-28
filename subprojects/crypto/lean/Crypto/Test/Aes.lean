import Crypto.Cipher.Aes

/-!
# Examples of AES

Examples that the standards publish, computed by the kernel, and the tables, computed from their definitions. NIST's vectors run in
the suite `crypto/cavp`.
-/

namespace Crypto.Test.Aes

open Crypto

/-- The block that a number of 128 bits is. -/
def block (n : Nat) : Block := ⟨(n >>> 64).toUInt64, n.toUInt64⟩

/-- What a cipher makes of a block, with AES under a key. -/
def encrypted (key : ByteArray) (plaintext : Nat) : Option Block := (Crypto.Aes.withKey key).map fun c => c.encrypt (block plaintext)

/-- spec 063 FR2: AES-128 (FIPS 197, Appendix B). -/
theorem aes128 : encrypted (ofNatBE 16 0x2b7e151628aed2a6abf7158809cf4f3c) 0x3243f6a8885a308d313198a2e0370734 =
    some (block 0x3925841d02dc09fbdc118597196a0b32) := by decide +kernel

/-- spec 063 FR2: AES-192 (SP 800-38A, F.1.3, the first block). -/
theorem aes192 : encrypted (ofNatBE 24 0x8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b) 0x6bc1bee22e409f96e93d7e117393172a =
    some (block 0xbd334f1d6e45f25ff712a214571fa5cc) := by decide +kernel

/-- spec 063 FR2: AES-256 (SP 800-38A, F.1.5, the first block). -/
theorem aes256 : encrypted (ofNatBE 32 0x603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4)
    0x6bc1bee22e409f96e93d7e117393172a = some (block 0xf3eed1bdb5d2a03c064b5a7e3db181f8) := by decide +kernel

/-- spec 063 FR15: AES has keys of 16, 24 and 32 bytes, and no others (FIPS 197, 5). -/
theorem aes_key_sizes (key : ByteArray) : (Crypto.Aes.withKey key).isSome ↔ key.size = 16 ∨ key.size = 24 ∨ key.size = 32 := by
  simp only [Crypto.Aes.withKey, Option.isSome_map]
  unfold Crypto.Aes.roundsFor
  split <;> simp_all

/-! ## The tables of AES

Bytes are numbers below 256 here, with the coefficient of x^i the bit of 2^i (FIPS 197, 4). -/

/-- The product of two bytes as polynomials modulo x^8 + x^4 + x^3 + x + 1 (4.2), one bit of the second one after the other. -/
def product (a b : Nat) : Nat := go 8 a b 0
where
  /-- `sum` and the products of `a` with the next `n` bits of `b`. The bit of `a` for x^7 becomes one for x^8, and the modulus
  takes it away. -/
  go : (n a b sum : Nat) → Nat
    | 0, _, _, sum => sum
    | n + 1, a, b, sum => go n (2 * a ^^^ a / 128 * 0b100011011) (b / 2) (sum ^^^ b % 2 * a)

/-- The bits of a byte, moved to the right by `n` places; those that fall out come back on the left. -/
def turned (b n : Nat) : Nat := (b / 2 ^ n + b * 2 ^ (8 - n)) % 256

/-- The affine transformation of 5.1.1 (5.3): each bit with the ones 4, 5, 6 and 7 places after it, and {01100011}. -/
def mix (b : Nat) : Nat := b ^^^ turned b 4 ^^^ turned b 5 ^^^ turned b 6 ^^^ turned b 7 ^^^ 0b01100011

/-- What undoes the affine transformation. That it does is part of what `sbox_values` checks. -/
def unmix (b : Nat) : Nat := turned b 2 ^^^ turned b 5 ^^^ turned b 7 ^^^ 0b00000101

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the S-box of AES is the one that FIPS 197, 5.1.1 defines: the affine transformation of the inverse of a byte,
or of {00} for {00}. -/
theorem sbox_values : ∀ b < 256, ∃ inverse,
    (if b = 0 then inverse = 0 else product b inverse = 1) ∧ (Crypto.Aes.sbox b.toUInt8).toNat = mix inverse := by
  have : ∀ b < 256, (if b = 0 then unmix (Crypto.Aes.sbox b.toUInt8).toNat = 0 else product b (unmix (Crypto.Aes.sbox b.toUInt8).toNat) = 1) ∧
      (Crypto.Aes.sbox b.toUInt8).toNat = mix (unmix (Crypto.Aes.sbox b.toUInt8).toNat) := by decide +kernel
  exact fun b h => ⟨_, this b h⟩

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the second table undoes the first one: it takes each value back to its place (FIPS 197, 5.3.2). -/
theorem invSbox_values : Crypto.Aes.sboxTable.data.toList.map Crypto.Aes.invSbox = (List.range 256).map Nat.toUInt8 := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the first table undoes the second one. -/
theorem sbox_invSbox_values : Crypto.Aes.invSboxTable.data.toList.map Crypto.Aes.sbox = (List.range 256).map Nat.toUInt8 := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR5: XTIMES() is the product with {02} (4.5). -/
theorem xtimes_values : ∀ b < 256, (Crypto.Aes.xtimes b.toUInt8).toNat = product b 2 := by decide +kernel

end Crypto.Test.Aes
