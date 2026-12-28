import Crypto.Curve.Ed25519

/-!
# Examples of Ed25519

What the kernel computes cheaply: the base point's bytes, what decoding refuses, and a case on each side of each limit. A
signature takes two or three multiplications, more than a module's memory holds in the kernel: RFC 8032's vectors run in the
suite `crypto/wycheproof`, which has them, and NIST's in `crypto/acvp`.
-/

namespace Crypto.Test.Ed25519

open Crypto Crypto.Ed25519

set_option maxRecDepth 100000 in
/-- spec 063 FR3: the base point is y = 4/5 with x even, so its bytes are 0x58 and then 0x66 (RFC 8032, 5.1.2), and they decode
back to it (5.1.3); so does the neutral element. -/
theorem ed25519_encodings :
    encode B = ofNatBE 32 0x5866666666666666666666666666666666666666666666666666666666666666 ∧ decode (encode B) = some B ∧
      decode (encode .zero) = some .zero := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR15: what does not decode (RFC 8032, 5.1.3): y = p, which is not below p; y = 2, for which (y² - 1)/(d y² + 1) is
no square; y = 1 with x's bit 1, since x is 0 there; and a string of another length. -/
theorem ed25519_points_refused :
    decode (ofNatLE 32 p) = none ∧ decode (ofNatLE 32 2) = none ∧ decode (ofNatLE 32 (1 + 2 ^ 255)) = none ∧
      decode (zeros 31) = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR15: a private key has 32 bytes and a context at most 255 (RFC 8032, 5.1.6); a signature with S not below L is
refused (5.1.7), and so are a signature and a key of other lengths. -/
theorem ed25519_limits :
    publicKey (zeros 31) = none ∧ sign (zeros 33) .empty = none ∧ sign (zeros 32) .empty (some (zeros 256)) = none ∧
      verify .rfc (encode B) .empty (encode B ++ ofNatLE 32 L) = false ∧
      verify .rfc (encode B) .empty (encode B ++ zeros 31) = false ∧
      verify .rfc ((encode B).extract 0 31) .empty (encode B ++ zeros 32) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR3: dom2 of Ed25519ctx is its 32 letters, F = 0, the context's length and the context (RFC 8032, 2); Ed25519 has
none. -/
theorem ed25519ctx_prefix :
    dom2 (some (ofNatBE 3 0x666f6f)) = "SigEd25519 no Ed25519 collisions".toUTF8 ++ ofNatBE 5 0x0003666f6f ∧
      dom2 none = .empty := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR16: two keys that RFC 8032, 5.1.3 refuses and that BoringSSL and OpenSSL read as the neutral element: y = p + 1,
which is not below p, and y = 1 with x's bit 1, where x is 0. Any other point reads the same both ways
(`decodeLenient_of_decode`). -/
theorem ed25519_key_readings :
    decode (ofNatLE 32 (p + 1)) = none ∧ decodeLenient (ofNatLE 32 (p + 1)) = some .zero ∧
      decode (ofNatLE 32 (1 + 2 ^ 255)) = none ∧ decodeLenient (ofNatLE 32 (1 + 2 ^ 255)) = some .zero := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The rule that Chromium 159 follows: the equation without the cofactor, k modulo L, the key read leniently, and points of small
order accepted (spec 063, Annex A). -/
def chromium : Rule := { cofactored := false, reduceK := true, strictKey := false, refuseSmallOrder := false }

/-- The bytes of (0, -1), the point of order 2. -/
def orderTwo : ByteArray := ofNatLE 32 (p - 1)

set_option maxRecDepth 100000 in
/-- spec 063 FR16: each choice of a rule changes an answer. With the key and R both (0, -1), S = 0 and the message 00, the equation
holds for k modulo L, which is odd, and not for k, which is even, unless with the cofactor; and it is refused where small orders
are. With the key y = p + 1, the signature holds only where the key is read leniently. -/
theorem ed25519_rules :
    verify chromium orderTwo (zeros 1) (orderTwo ++ zeros 32) = true ∧
      verify { chromium with reduceK := false } orderTwo (zeros 1) (orderTwo ++ zeros 32) = false ∧
      verify { chromium with reduceK := false, cofactored := true } orderTwo (zeros 1) (orderTwo ++ zeros 32) = true ∧
      verify { chromium with refuseSmallOrder := true } orderTwo (zeros 1) (orderTwo ++ zeros 32) = false ∧
      verify chromium (ofNatLE 32 (p + 1)) (zeros 1) (encode .zero ++ zeros 32) = true ∧
      verify { chromium with strictKey := true } (ofNatLE 32 (p + 1)) (zeros 1) (encode .zero ++ zeros 32) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR16: the texts themselves differ. RFC 8032's rule accepts a signature by a key of small order; the pinned Web Crypto
standard's refuses it, and refuses a key that is no point as well. -/
theorem ed25519_texts :
    verify .rfc orderTwo (zeros 1) (orderTwo ++ zeros 32) = true ∧ verify .webCrypto orderTwo (zeros 1) (orderTwo ++ zeros 32) = false ∧
      verify .rfc (ofNatLE 32 (p + 1)) (zeros 1) (encode .zero ++ zeros 32) = false ∧
      verify .webCrypto (ofNatLE 32 (p + 1)) (zeros 1) (encode .zero ++ zeros 32) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Crypto.Test.Ed25519
