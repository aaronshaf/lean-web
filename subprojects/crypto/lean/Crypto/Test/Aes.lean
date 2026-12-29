import Crypto.Cipher.Aes

/-!
# Examples of AES

Examples that the standards publish, computed by the kernel. `Test/AesTables.lean` has the tables. NIST's vectors run in the suite
`crypto/cavp`.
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

end Crypto.Test.Aes
