import Crypto.Basic.Bytes

/-!
# Poly1305

RFC 8439, 2.5: a one-time authenticator, computed with numbers modulo 2^130 - 5.
-/

namespace Crypto.Poly1305

/-- The prime 2^130 - 5. -/
def p : Nat := 2 ^ 130 - 5

/-- The accumulator after `n` blocks of the message, the first at a place in it (2.5.1). Each is a number with the first byte
the least significant, and one bit after its bytes. -/
def accumulate (r : Nat) (message : ByteArray) : (n i : Nat) → (a : Nat) → Nat
  | 0, _, a => a
  | n + 1, i, a =>
    let block := message.extract i (i + 16)
    accumulate r message n (i + 16) (r * (a + (toNatLE block + 256 ^ block.size)) % p)

/-- The tag, of 16 bytes, of a message under a one-time key, of which the first 32 bytes count (2.5). -/
def tag (key message : ByteArray) : ByteArray :=
  let r := toNatLE (key.extract 0 16) &&& 0x0ffffffc0ffffffc0ffffffc0fffffff
  let s := toNatLE (key.extract 16 32)
  ofNatLE 16 (accumulate r message ((message.size + 15) / 16) 0 0 + s)

/-- Poly1305 (2.5): the tag of a message under a one-time key; `none` when the key is not of 32 bytes. -/
def mac (key message : ByteArray) : Option ByteArray := if key.size = 32 then some (tag key message) else none

@[simp] theorem size_tag (key message : ByteArray) : (tag key message).size = 16 := by simp [tag]

end Crypto.Poly1305
