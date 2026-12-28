import Crypto.Cipher.Aes
import Crypto.Cipher.Cbc
import Crypto.Cipher.Gcm
import Crypto.Cipher.KeyWrap
import Crypto.Test.Aes

/-!
# Examples of modes of operation

Examples that the standards publish, computed by the kernel, and a case on each side of each limit. NIST's and Wycheproof's vectors
run in the suites `crypto/cavp` and `crypto/wycheproof`.
-/

namespace Crypto.Test.Modes

open Crypto
open Crypto.Test.Aes (block)

/-- spec 063 FR2: CBC with AES-128 (SP 800-38A, F.2.1, the first two blocks). -/
theorem cbc_example :
    ((Crypto.Aes.withKey (ofNatBE 16 0x2b7e151628aed2a6abf7158809cf4f3c)).bind fun c =>
      Cbc.encrypt c (block 0x000102030405060708090a0b0c0d0e0f)
        (ofNatBE 32 0x6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51)) =
      some (ofNatBE 32 0x7649abac8119b246cee98e9b12e9197d5086cb9b507219ee95db113a917678b2) := by decide +kernel

/-- spec 063 FR2: CTR with AES-256 on a block and a half: a carry out of the last byte of the counter block, and the first bytes of
an output block (SP 800-38A, F.5.5, the first 24 bytes). -/
theorem ctr_example :
    ((Crypto.Aes.withKey (ofNatBE 32 0x603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4)).bind fun c =>
      Ctr.apply c 128 (block 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff) (ofNatBE 24 0x6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c)) =
      some (ofNatBE 24 0x601ec313775789a5b7a7f504bbf3d228f443e3ca4d62b59a) := by decide +kernel

/-- spec 063 FR2: GCM with AES-128, additional data and a tag of 96 bits: NIST's `gcmEncryptExtIV128`, the first case with
`PTlen = 104`, `AADlen = 160` and `Taglen = 96`. -/
theorem gcm_example :
    ((Crypto.Aes.withKey (ofNatBE 16 0x71ab626ec43877507b8839d0459b9617)).bind fun c =>
      Gcm.encrypt c (ofNatBE 12 0x3c510743b4d0eac01b11d277) (ofNatBE 13 0x0a70bf6813a8a93c2a020fdb6b)
        (ofNatBE 20 0xdd81936292cdd2fbe0dfad9df6a8ab3ae604b1b4) 12) =
      some (ofNatBE 25 0xb157ddb284c349e4e7210ba988ff3e52ce299484f4aa3981a4) := by decide +kernel

/-- Steps of key wrap from the one after `t` on, with AES-128 under the key of RFC 3394, 4.1. -/
def wrapSteps (t : Nat) (a r1 r2 : UInt64) : Option (UInt64 × Array UInt64) :=
  (Crypto.Aes.withKey (ofNatBE 16 0x000102030405060708090a0b0c0d0e0f)).map fun c => KeyWrap.wrapSteps c 3 t a #[r1, r2]

/-- spec 063 FR2: the first three and the last three of the twelve steps of key wrap, with the registers that RFC 3394, 4.1 gives. -/
theorem keyWrap_example :
    wrapSteps 0 KeyWrap.initialValue 0x0011223344556677 0x8899aabbccddeeff =
        some (0xfc967627be93720b, #[0xfe6e8d679c5d3460, 0xd132ee38147e76f8]) ∧
      wrapSteps 9 0xebe1ce91067024fa 0xbe114b343eb00981 0x64bae5818d0570bb =
        some (0x1fa68b0a8112b447, #[0xaef34bd8fb5a7b82, 0x9d3e862371d2cfe5]) := by
  constructor <;> decide +kernel

/-- spec 063 FR15: CBC takes whole blocks (SP 800-38A, 5.2), and with padding any string, whose ciphertext is not empty
(RFC 5652, 6.3). -/
theorem cbc_limits (c : BlockCipher) (iv : Block) :
    (Cbc.encrypt c iv (zeros 32)).isSome ∧ Cbc.encrypt c iv (zeros 31) = none ∧ Cbc.decrypt c iv (zeros 17) = none ∧
      (Cbc.encryptPadded c iv .empty).size = 16 ∧ Cbc.decryptPadded c iv .empty = none := by
  refine ⟨by simp [Cbc.encrypt], by simp [Cbc.encrypt], by simp [Cbc.decrypt], by simp [Cbc.encryptPadded, Cbc.pad], ?_⟩
  simp [Cbc.decryptPadded, Cbc.decrypt, Cbc.decryptBlocks, Cbc.unpad?]

/-- spec 063 FR15: a padding is 1 to 16 bytes that each say how many they are (RFC 5652, 6.3). -/
theorem padding_limits :
    Cbc.unpad? (ofNatBE 16 0x00112233445566778899aabbccddee01) = some (ofNatBE 15 0x00112233445566778899aabbccddee) ∧
      Cbc.unpad? (ofNatBE 16 0x10101010101010101010101010101010) = some .empty ∧
      Cbc.unpad? (ofNatBE 16 0x00112233445566778899aabbccddee00) = none ∧
      Cbc.unpad? (ofNatBE 32 0x1111111111111111111111111111111111111111111111111111111111111111) = none ∧
      Cbc.unpad? (ofNatBE 16 0x00112233445566778899aabbcc030203) = none := by decide +kernel

/-- spec 063 FR2: a counter of 32 bits, and a text of 9 bits: the first case of NIST's `ACVP-AES-CTR-1.0`. -/
theorem ctr_bits_example :
    ((Crypto.Aes.withKey (ofNatBE 16 0x15e82beba243a77e466bc9a7fc7f58cd)).bind fun c =>
      Ctr.applyBits c 32 (block 0x70d5931e75c4f63d32c932c200000001) ⟨ofNatBE 2 0x7a80, 7⟩).map (·.bytes) =
      some (ofNatBE 2 0x0400) := by decide +kernel

/-- spec 063 FR15: the last 1 to 128 bits of a counter block count, and a text has no more blocks than they do, however many bits
the last one has (SP 800-38A, B.1). -/
theorem ctr_limits (c : BlockCipher) (counter : Block) :
    Ctr.apply c 0 counter .empty = none ∧ (Ctr.apply c 1 counter (zeros 32)).isSome ∧ Ctr.apply c 1 counter (zeros 33) = none ∧
      (Ctr.apply c 128 counter .empty).isSome ∧ Ctr.apply c 129 counter .empty = none ∧
      (Ctr.applyBits c 1 counter ⟨zeros 32, 7⟩).isSome ∧ Ctr.applyBits c 1 counter ⟨zeros 33, 7⟩ = none := by
  simp [Ctr.applyBits, Ctr.apply, Ctr.blockCount]

/-- spec 063 FR15: the lengths that GCM has (SP 800-38D, 5.2.1): a plaintext of 2^39 - 256 bits and not a byte more, an
initialization vector that is not empty, vectors and additional data of fewer than 2^64 bits, and seven lengths of tags. -/
theorem gcm_limits :
    Gcm.supported 1 (2 ^ 36 - 32) (2 ^ 61 - 1) 16 ∧ !Gcm.supported 1 (2 ^ 36 - 31) 0 16 ∧ !Gcm.supported 1 0 (2 ^ 61) 16 ∧
      Gcm.supported (2 ^ 61 - 1) 0 0 16 ∧ !Gcm.supported (2 ^ 61) 0 0 16 ∧ !Gcm.supported 0 0 0 16 ∧
      (List.range 20).filter (Gcm.supported 12 0 0 ·) = [4, 8, 12, 13, 14, 15, 16] := by decide

/-- spec 063 FR15: key wrap takes two blocks of 64 bits or more, and only whole ones (RFC 3394, 2). -/
theorem keyWrap_limits (c : BlockCipher) :
    (KeyWrap.wrap c (zeros 16)).isSome ∧ KeyWrap.wrap c (zeros 8) = none ∧ KeyWrap.wrap c (zeros 17) = none ∧
      KeyWrap.unwrap c (zeros 16) = none ∧ KeyWrap.unwrap c (zeros 25) = none := by
  simp [KeyWrap.wrap, KeyWrap.unwrap]

end Crypto.Test.Modes
