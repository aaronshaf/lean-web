import Crypto.Curve.X25519

/-!
# Examples of X25519

RFC 7748's examples, computed by the kernel, and a case on each side of each limit. Wycheproof's and NIST's vectors run in the
suites `crypto/wycheproof` and `crypto/acvp`.
-/

namespace Crypto.Test.X25519

open Crypto

set_option maxRecDepth 100000 in
/-- spec 063 FR3: the two vectors of X25519 (see RFC 7748, 5.2). -/
theorem x25519_vectors :
    X25519.derive (ofNatBE 32 0xa546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4)
        (ofNatBE 32 0xe6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c) =
        some (ofNatBE 32 0xc3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552) ∧
      X25519.derive (ofNatBE 32 0x4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d)
        (ofNatBE 32 0xe5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493) =
        some (ofNatBE 32 0x95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR3: the first step of the iteration, from k = u = 9 (see RFC 7748, 5.2). -/
theorem x25519_iteration :
    X25519.derive X25519.basePoint X25519.basePoint =
      some (ofNatBE 32 0x422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079) := by decide +kernel

/-- Alice's and Bob's private keys, and their public keys (RFC 7748, 6.1). -/
def alice : ByteArray := ofNatBE 32 0x77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a
def bob : ByteArray := ofNatBE 32 0x5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb
def alicePublic : ByteArray := ofNatBE 32 0x8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a
def bobPublic : ByteArray := ofNatBE 32 0xde9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f
def shared : ByteArray := ofNatBE 32 0x4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742

set_option maxRecDepth 100000 in
/-- spec 063 FR3: Diffie-Hellman with X25519, both ways (RFC 7748, 6.1). -/
theorem x25519_diffie_hellman :
    X25519.derive alice X25519.basePoint = some alicePublic ∧ X25519.derive bob X25519.basePoint = some bobPublic ∧
      X25519.derive alice bobPublic = some shared ∧ X25519.derive bob alicePublic = some shared := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR15: X25519 takes 32 bytes for each of its inputs (RFC 7748, 5); with the point of order 1 or 2, u = 0, the result is
all zeros, which the check of 6.1 finds, and the secret of 6.1 is not. -/
theorem x25519_limits :
    X25519.derive (zeros 31) X25519.basePoint = none ∧ X25519.derive alice (zeros 33) = none ∧
      X25519.derive alice (zeros 32) = some (zeros 32) ∧ X25519.isAllZero (zeros 32) ∧ !X25519.isAllZero shared := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Crypto.Test.X25519
