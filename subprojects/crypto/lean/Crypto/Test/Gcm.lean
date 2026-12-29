import Crypto.Cipher.Aes
import Crypto.Cipher.Gcm

/-!
# Examples of the mode GCM

An example that the standard or NIST publishes, computed by the kernel, and a case on each side of each limit. NIST's and Wycheproof's
vectors run in the suites `crypto/cavp` and `crypto/wycheproof`.
-/

namespace Crypto.Test.Modes

open Crypto

/-- spec 063 FR2: GCM with AES-128, additional data and a tag of 96 bits: NIST's `gcmEncryptExtIV128`, the first case with
`PTlen = 104`, `AADlen = 160` and `Taglen = 96`. -/
theorem gcm_example :
    ((Crypto.Aes.withKey (ofNatBE 16 0x71ab626ec43877507b8839d0459b9617)).bind fun c =>
      Gcm.encrypt c (ofNatBE 12 0x3c510743b4d0eac01b11d277) (ofNatBE 13 0x0a70bf6813a8a93c2a020fdb6b)
        (ofNatBE 20 0xdd81936292cdd2fbe0dfad9df6a8ab3ae604b1b4) 12) =
      some (ofNatBE 25 0xb157ddb284c349e4e7210ba988ff3e52ce299484f4aa3981a4) := by decide +kernel

/-- spec 063 FR15: the lengths that GCM has (SP 800-38D, 5.2.1): a plaintext of 2^39 - 256 bits and not a byte more, an
initialization vector that is not empty, vectors and additional data of fewer than 2^64 bits, and seven lengths of tags. -/
theorem gcm_limits :
    Gcm.supported 1 (2 ^ 36 - 32) (2 ^ 61 - 1) 16 ∧ !Gcm.supported 1 (2 ^ 36 - 31) 0 16 ∧ !Gcm.supported 1 0 (2 ^ 61) 16 ∧
      Gcm.supported (2 ^ 61 - 1) 0 0 16 ∧ !Gcm.supported (2 ^ 61) 0 0 16 ∧ !Gcm.supported 0 0 0 16 ∧
      (List.range 20).filter (Gcm.supported 12 0 0 ·) = [4, 8, 12, 13, 14, 15, 16] := by decide

end Crypto.Test.Modes
