import Crypto.Kdf.Pbkdf2

/-!
# Examples of PBKDF2

Examples that the standards publish, computed by the kernel. NIST's and Wycheproof's vectors run in the suites `crypto/cavp` and
`crypto/wycheproof`.
-/

namespace Crypto.Test.Kdf

set_option maxRecDepth 100000 in
/-- spec 063 FR1: PBKDF2 with HMAC and SHA-1 of "password" and "salt", with one iteration and with two (see RFC 6070, 2). -/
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
