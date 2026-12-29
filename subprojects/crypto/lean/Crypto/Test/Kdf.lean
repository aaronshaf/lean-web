import Crypto.Kdf.Hkdf

/-!
# Examples of HKDF

Examples that the standard publishes, computed by the kernel. NIST's and Wycheproof's vectors run in the suites `crypto/cavp` and
`crypto/wycheproof`.
-/

namespace Crypto.Test.Kdf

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

end Crypto.Test.Kdf
