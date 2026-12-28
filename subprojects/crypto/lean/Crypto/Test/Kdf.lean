import Crypto.Kdf.Hkdf
import Crypto.Kdf.Pbkdf2

/-!
# Examples of what is made of hash functions

Examples that the standards publish, computed by the kernel. NIST's and Wycheproof's vectors run in the suites `crypto/cavp` and
`crypto/wycheproof`.
-/

namespace Crypto.Test.Kdf

set_option maxRecDepth 100000 in
/-- spec 063 FR1: HMAC with MD5 of "Hi There" (RFC 2202, 2). -/
theorem hmac_md5_example : hmac .md5 (ofNatBE 16 0x0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b) (ofNatBE 8 0x4869205468657265) =
    ofNatBE 16 0x9294727a3638bb1c13f48ef8158bfc9d := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: HMAC with SHA-256 of "Hi There" (RFC 4231, 4.2). -/
theorem hmac_example : hmac .sha256 (ofNatBE 20 0x0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b) (ofNatBE 8 0x4869205468657265) =
    ofNatBE 32 0xb0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7 := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1, FR15: HMAC-SHA-256-128 of "Test With Truncation" (RFC 4231, 4.6). A code has no more bits than its digest
(RFC 2104, 5), and one of 12 bits has 4 bits 0 at the end of its second byte. -/
theorem hmac_truncated_example :
    let code (t : Nat) := (hmacTruncated .sha256 t (ofNatBE 20 0x0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c)
      (ofNatBE 20 0x546573742057697468205472756e636174696f6e)).map (·.bytes)
    code 128 = some (ofNatBE 16 0xa3b6167473100ee06e0c796c2955552b) ∧ code 12 = some (ofNatBE 2 0xa3b0) ∧
      (code 256).isSome ∧ code 257 = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The input of the first test case of RFC 5869, A.1. -/
def ikm : ByteArray := ofNatBE 22 0x0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b
def salt : ByteArray := ofNatBE 13 0x000102030405060708090a0b0c
def info : ByteArray := ofNatBE 10 0xf0f1f2f3f4f5f6f7f8f9
def prk : ByteArray := ofNatBE 32 0x077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5
def okm : ByteArray :=
  ofNatBE 42 0x3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865

set_option maxRecDepth 100000 in
/-- spec 063 FR1: the first step of HKDF with SHA-256 (RFC 5869, A.1). -/
theorem hkdf_extract : Hkdf.extract .sha256 salt ikm = prk := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR1: the second step of HKDF with SHA-256 (RFC 5869, A.1). -/
theorem hkdf_expand : Hkdf.expand .sha256 prk info 42 = some okm := by decide +kernel

/-- spec 063 FR1: HKDF with SHA-256 (RFC 5869, A.1). -/
theorem hkdf_example : Hkdf.derive .sha256 ikm salt info 42 = some okm := by
  rw [Hkdf.derive, hkdf_extract, hkdf_expand]

/-- spec 063 FR15: HKDF gives 255 digests and not a byte more (RFC 5869, 2.3). -/
theorem hkdf_limit (prk info : ByteArray) : (Hkdf.expand .sha256 prk info 8160).isSome ∧ Hkdf.expand .sha256 prk info 8161 = none := by
  constructor <;> simp [Hkdf.expand, Hash.sha256]

set_option maxRecDepth 100000 in
/-- spec 063 FR1: PBKDF2 with HMAC and SHA-1 of "password" and "salt", with one iteration and with two (RFC 6070, 2). -/
theorem pbkdf2_example :
    let password := ofNatBE 8 0x70617373776f7264
    let salt := ofNatBE 4 0x73616c74
    Pbkdf2.derive .sha1 password salt 1 20 = some (ofNatBE 20 0x0c60c80f961f0e71f3a9b524af6012062fe037a6) ∧
      Pbkdf2.derive .sha1 password salt 2 20 = some (ofNatBE 20 0xea6c014dc72d6f8ccd1ed92ace1d41f0d8de8957) := by decide +kernel

/-- spec 063 FR15: there is no key without an iteration, none without a byte, and none of more than 2^32 - 1 digests
(RFC 8018, 5.2). -/
theorem pbkdf2_limits (password salt : ByteArray) :
    Pbkdf2.derive .sha256 password salt 0 32 = none ∧ Pbkdf2.derive .sha256 password salt 1 0 = none ∧
      Pbkdf2.derive .sha256 password salt 1 ((2 ^ 32 - 1) * 32 + 1) = none ∧ (Pbkdf2.derive .sha256 password salt 1 1).isSome := by
  simp [Pbkdf2.derive, Hash.sha256]

end Crypto.Test.Kdf
