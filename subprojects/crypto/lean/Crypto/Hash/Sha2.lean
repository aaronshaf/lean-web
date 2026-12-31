import Crypto.Basic.Word
import Crypto.Hash.Padding

/-!
# The SHA-2 family

FIPS 180-4, 6.2 to 6.7: SHA-256 and SHA-224 on words of 32 bits, SHA-512, SHA-384, SHA-512/224 and SHA-512/256 on words of
64 bits. The two computations are the same but for the size of the words, the constants, and how far bits are rotated, so
they are one definition over `Words`. `UInt32` and `UInt64` add modulo 2^32 and 2^64, as FIPS 180-4, 3.2 does.
-/

namespace Crypto.Sha2

/-- What differs between the two sizes of words. -/
class Words (W : Type) extends Add W, AndOp W, XorOp W, Complement W where
  /-- The bytes of a word. -/
  bytes : Nat
  /-- The word at a place in bytes. -/
  read : ByteArray → Nat → W
  /-- Bytes, and then those of a word. -/
  push : ByteArray → W → ByteArray
  /-- Σ₀ (4.4, 4.10). -/
  bigSigma0 : W → W
  /-- Σ₁ (4.5, 4.11). -/
  bigSigma1 : W → W
  /-- σ₀ (4.6, 4.12). -/
  sigma0 : W → W
  /-- σ₁ (4.7, 4.13). -/
  sigma1 : W → W
  /-- The constants, one for each round (4.2.2, 4.2.3). -/
  k : List W

/-- SHA-224 and SHA-256 (4.1.2, 4.2.2). -/
instance words32 : Words UInt32 where
  bytes := 4
  read := read32BE
  push := push32BE
  bigSigma0 x := rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22
  bigSigma1 x := rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25
  sigma0 x := rotr32 x 7 ^^^ rotr32 x 18 ^^^ x >>> 3
  sigma1 x := rotr32 x 17 ^^^ rotr32 x 19 ^^^ x >>> 10
  k := [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- SHA-384, SHA-512 and SHA-512/t (4.1.3, 4.2.3). -/
instance words64 : Words UInt64 where
  bytes := 8
  read := read64BE
  push := push64BE
  bigSigma0 x := rotr64 x 28 ^^^ rotr64 x 34 ^^^ rotr64 x 39
  bigSigma1 x := rotr64 x 14 ^^^ rotr64 x 18 ^^^ rotr64 x 41
  sigma0 x := rotr64 x 1 ^^^ rotr64 x 8 ^^^ x >>> 7
  sigma1 x := rotr64 x 19 ^^^ rotr64 x 61 ^^^ x >>> 6
  k := [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

variable {W : Type} [Words W]

/-- Ch (4.2, 4.8). -/
@[inline] def ch (x y z : W) : W := (x &&& y) ^^^ (~~~x &&& z)

/-- Maj (4.3, 4.9). -/
@[inline] def maj (x y z : W) : W := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- A hash value, H(i): eight words. -/
structure State (W : Type) where
  (a b c d e f g h : W)
deriving DecidableEq

/-- The rounds that a list of constants is for (6.2.2 and 6.4.2, step 3). `w0` is the word of the message schedule for the
first of them, and `w1` to `w15` are the 15 that come after it (step 1). -/
@[specialize] def rounds : (k : List W) →
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h : W) → State W
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, b, c, d, e, f, g, h => ⟨a, b, c, d, e, f, g, h⟩
  | k :: ks, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e, f, g, h =>
    let t1 := h + Words.bigSigma1 e + ch e f g + k + w0
    let t2 := Words.bigSigma0 a + maj a b c
    rounds ks w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
      (Words.sigma1 w14 + w9 + Words.sigma0 w1 + w0) (t1 + t2) a b c (d + t1) e f g

/-- The next hash value, from the block at a place in a padded message (6.2.2, 6.4.2). -/
@[specialize] def step (h : State W) (padded : ByteArray) (start : Nat) : State W :=
  let w := fun i => Words.read (W := W) padded (start + Words.bytes W * i)
  let s := rounds Words.k (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (w 11) (w 12) (w 13) (w 14)
    (w 15) h.a h.b h.c h.d h.e h.f h.g h.h
  ⟨s.a + h.a, s.b + h.b, s.c + h.c, s.d + h.d, s.e + h.e, s.f + h.f, s.g + h.g, s.h + h.h⟩

/-- The hash value after `n` blocks, the first of them at a place in a padded message. -/
@[specialize] def blocks (padded : ByteArray) : (n start : Nat) → State W → State W
  | 0, _, h => h
  | n + 1, start, h => blocks padded n (start + 16 * Words.bytes W) (step h padded start)

/-- The bytes of a hash value. -/
@[specialize] def State.bytes (h : State W) : ByteArray :=
  [h.a, h.b, h.c, h.d, h.e, h.f, h.g, h.h].foldl Words.push .empty

/-- The final hash value of a string of bits, from an initial hash value. The length of the message has two words. -/
@[specialize] def final (initial : State W) (message : Bits) : ByteArray :=
  let padded := paddedMessage (16 * Words.bytes W) (2 * Words.bytes W) message
  (blocks padded (padded.size / (16 * Words.bytes W)) 0 initial).bytes

/-! ## The initial hash values (5.3) -/

/-- SHA-224 (5.3.2). -/
def initial224 : State UInt32 :=
  ⟨0xc1059ed8, 0x367cd507, 0x3070dd17, 0xf70e5939, 0xffc00b31, 0x68581511, 0x64f98fa7, 0xbefa4fa4⟩

/-- SHA-256 (5.3.3). -/
def initial256 : State UInt32 :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-- SHA-384 (5.3.4). -/
def initial384 : State UInt64 :=
  ⟨0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
   0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4⟩

/-- SHA-512 (5.3.5). -/
def initial512 : State UInt64 :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

/-- SHA-512/224 (5.3.6.1). -/
def initial512_224 : State UInt64 :=
  ⟨0x8c3d37c819544da2, 0x73e1996689dcd4d6, 0x1dfab7ae32ff9c82, 0x679dd514582f9fcf,
   0x0f6d2b697bd44da8, 0x77e36f7304c48942, 0x3f9d85a86a1d36c8, 0x1112e6ad91d692a1⟩

/-- SHA-512/256 (5.3.6.2). -/
def initial512_256 : State UInt64 :=
  ⟨0x22312194fc2bf72c, 0x9f555fa3c84c64c2, 0x2393b86b6f53b151, 0x963877195940eabd,
   0x96283ee2a88effe3, 0xbe5e1e2553863992, 0x2b0199fc2c85b8aa, 0x0eb72ddc81c52ca2⟩

/-! ## The functions: a final hash value, or its first bytes -/

/-- SHA-224 (6.3), of fewer than 2^64 bits. -/
def digest224 (message : Bits) : ByteArray := (final initial224 message).extract 0 28

/-- SHA-256 (6.2), of fewer than 2^64 bits. -/
def digest256 (message : Bits) : ByteArray := final initial256 message

/-- SHA-384 (6.5), of fewer than 2^128 bits. -/
def digest384 (message : Bits) : ByteArray := (final initial384 message).extract 0 48

/-- SHA-512 (6.4), of fewer than 2^128 bits. -/
def digest512 (message : Bits) : ByteArray := final initial512 message

/-- SHA-512/224 (6.6), of fewer than 2^128 bits. -/
def digest512_224 (message : Bits) : ByteArray := (final initial512_224 message).extract 0 28

/-- SHA-512/256 (6.7), of fewer than 2^128 bits. -/
def digest512_256 (message : Bits) : ByteArray := (final initial512_256 message).extract 0 32

/-! ## Sizes -/

@[simp] theorem size_final32 (initial : State UInt32) (message : Bits) : (final initial message).size = 32 := by
  simp [final, State.bytes, Words.push]

@[simp] theorem size_final64 (initial : State UInt64) (message : Bits) : (final initial message).size = 64 := by
  simp [final, State.bytes, Words.push]

end Crypto.Sha2
