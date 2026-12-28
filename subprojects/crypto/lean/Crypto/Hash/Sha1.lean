import Crypto.Basic.Word
import Crypto.Hash.Padding

/-!
# SHA-1

FIPS 180-4, 6.1. The words of 32 bits are `UInt32`, whose addition is the one modulo 2^32 of FIPS 180-4, 3.2.
-/

namespace Crypto.Sha1

/-- The logical function `f` for the round `t` (4.1.1). -/
@[inline] def f (t : Nat) (x y z : UInt32) : UInt32 :=
  if t < 20 then (x &&& y) ^^^ (~~~x &&& z)
  else if t < 40 then x ^^^ y ^^^ z
  else if t < 60 then (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
  else x ^^^ y ^^^ z

/-- The constant for the round `t` (4.2.1). -/
@[inline] def k (t : Nat) : UInt32 :=
  if t < 20 then 0x5a827999 else if t < 40 then 0x6ed9eba1 else if t < 60 then 0x8f1bbcdc else 0xca62c1d6

/-- A hash value, H(i): five words. -/
structure State where
  (a b c d e : UInt32)
deriving DecidableEq

/-- The initial hash value (5.3.1). -/
def initial : State := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩

/-- The last `n` of the 80 rounds (6.1.2, step 3). `w0` is the word of the message schedule for the first of them, and
`w1` to `w15` are the 15 that come after it (step 1). -/
def rounds : (n : Nat) → (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e : UInt32) → State
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, b, c, d, e => ⟨a, b, c, d, e⟩
  | n + 1, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e =>
    let t := 79 - n
    rounds n w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 (rotl32 (w13 ^^^ w8 ^^^ w2 ^^^ w0) 1)
      (rotl32 a 5 + f t b c d + e + k t + w0) a (rotl32 b 30) c d

/-- The next hash value, from the block of 64 bytes at a place in a padded message (6.1.2). -/
def step (h : State) (padded : ByteArray) (start : Nat) : State :=
  let w := fun i => read32BE padded (start + 4 * i)
  let s := rounds 80 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (w 11) (w 12) (w 13) (w 14) (w 15)
    h.a h.b h.c h.d h.e
  ⟨s.a + h.a, s.b + h.b, s.c + h.c, s.d + h.d, s.e + h.e⟩

/-- The hash value after `n` blocks, the first of them at a place in a padded message. -/
def blocks (padded : ByteArray) : (n start : Nat) → State → State
  | 0, _, h => h
  | n + 1, start, h => blocks padded n (start + 64) (step h padded start)

/-- The digest of a string of fewer than 2^64 bits (6.1). -/
def digest (message : Bits) : ByteArray :=
  let padded := paddedMessage 64 8 message
  let h := blocks padded (padded.size / 64) 0 initial
  push32BE (push32BE (push32BE (push32BE (push32BE .empty h.a) h.b) h.c) h.d) h.e

@[simp] theorem size_digest (message : Bits) : (digest message).size = 20 := by simp [digest]

end Crypto.Sha1
