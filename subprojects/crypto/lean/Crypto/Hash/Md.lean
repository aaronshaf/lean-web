import Crypto.Basic.Word
import Crypto.Hash.Padding

/-!
# MD4 and MD5

RFC 1320 and RFC 1321. Both are broken, and are here for what still asks for them: HTTP's Digest and NTLM (spec 063 FR1).

The two have four registers of 32 bits and change one of them at a time. They differ in the functions, the constants, the order
of the words and one addition, so the computation is one definition. Unlike in SHA-1, the first byte of a word is the least
significant one.
-/

namespace Crypto.Md

/-- The registers A, B, C and D. -/
structure State where
  (a b c d : UInt32)
deriving DecidableEq

/-- What the registers hold at first (3.3 of both), where the RFCs write the low-order byte first. -/
def initial : State := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476⟩

/-- What `[abcd k s i]` says of an operation (3.4 of both): the place of its word in the block, how far it rotates, and the
constant that it adds. -/
structure Operation where
  (k : Nat)
  (s t : UInt32)

/-- A round: its function of three registers, and its operations. -/
structure Round where
  f : UInt32 → UInt32 → UInt32 → UInt32
  operations : List Operation

/-- The operations of a round. The first one changes A, the next ones D, C, B, A and so on, so all registers move on by one place
each time; after the sixteen of a round they are back in theirs. `last` makes the new value of a register from what was rotated
and from the register after it. -/
def run (last : (b rotated : UInt32) → UInt32) (f : UInt32 → UInt32 → UInt32 → UInt32) (x : Nat → UInt32) :
    List Operation → State → State
  | [], h => h
  | o :: os, h => run last f x os ⟨h.d, last h.b (rotl32 (h.a + f h.b h.c h.d + x o.k + o.t) o.s), h.b, h.c⟩

/-- The registers after the block of 64 bytes at a place in a padded message (3.4 of both). -/
def step (last : (b rotated : UInt32) → UInt32) (rounds : List Round) (h : State) (padded : ByteArray) (start : Nat) : State :=
  let s := rounds.foldl (fun h r => run last r.f (fun k => read32LE padded (start + 4 * k)) r.operations h) h
  ⟨s.a + h.a, s.b + h.b, s.c + h.c, s.d + h.d⟩

/-- The registers after `n` blocks, the first of them at a place in a padded message. -/
def blocks (last : (b rotated : UInt32) → UInt32) (rounds : List Round) (padded : ByteArray) : (n start : Nat) → State → State
  | 0, _, h => h
  | n + 1, start, h => blocks last rounds padded n (start + 64) (step last rounds h padded start)

/-- The digest: the message with its padding (3.1 of both) and the low-order 64 bits of its length (3.2), through the rounds;
then the registers, each with its low-order byte first (3.5). -/
def digest (last : (b rotated : UInt32) → UInt32) (rounds : List Round) (message : Bits) : ByteArray :=
  let padded := closedMessage 64 8 message ++ ofNatLE 8 message.length
  let h := blocks last rounds padded (padded.size / 64) 0 initial
  push32LE (push32LE (push32LE (push32LE .empty h.a) h.b) h.c) h.d

@[simp] theorem size_digest (last : (b rotated : UInt32) → UInt32) (rounds : List Round) (message : Bits) :
    (digest last rounds message).size = 16 := by simp [digest]

/-- F of both: if `x` then `y` else `z`. -/
def f (x y z : UInt32) : UInt32 := x &&& y ||| ~~~x &&& z

/-- H of both. -/
def h (x y z : UInt32) : UInt32 := x ^^^ y ^^^ z

/-- A round, from the places of its words, how far its operations rotate, which repeats, and its constants. -/
def round (f : UInt32 → UInt32 → UInt32 → UInt32) (places : List Nat) (shifts constants : List UInt32) : Round where
  f := f
  operations := (places.zip ((shifts ++ shifts ++ shifts ++ shifts).zip constants)).map fun (k, s, t) => ⟨k, s, t⟩

end Crypto.Md

namespace Crypto.Md4

open Md

/-- G (RFC 1320, 3.4): what at least two of the three have. -/
def g (x y z : UInt32) : UInt32 := x &&& y ||| x &&& z ||| y &&& z

/-- The three rounds (RFC 1320, 3.4). -/
def rounds : List Round := [
  round f [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [3, 7, 11, 19] (.replicate 16 0),
  round g [0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15] [3, 5, 9, 13] (.replicate 16 0x5a827999),
  round h [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15] [3, 9, 11, 15] (.replicate 16 0x6ed9eba1)]

/-- MD4 (RFC 1320). -/
def digest (message : Bits) : ByteArray := Md.digest (fun _ rotated => rotated) rounds message

@[simp] theorem size_digest (message : Bits) : (digest message).size = 16 := Md.size_digest ..

end Crypto.Md4

namespace Crypto.Md5

open Md

/-- G (RFC 1321, 3.4). -/
def g (x y z : UInt32) : UInt32 := x &&& z ||| y &&& ~~~z

/-- I (RFC 1321, 3.4). -/
def i (x y z : UInt32) : UInt32 := y ^^^ (x ||| ~~~z)

/-- T[1] to T[64] (RFC 1321, 3.4, with the numbers of its appendix), which come from the sine: see
`Crypto.Test.Tables.md5_constants`. -/
def constants : List UInt32 := [
    0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
    0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
    0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
    0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed, 0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
    0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
    0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
    0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
    0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391]

/-- The four rounds (RFC 1321, 3.4). -/
def rounds : List Round := [
  round f [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [7, 12, 17, 22] constants,
  round g [1, 6, 11, 0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12] [5, 9, 14, 20] (constants.drop 16),
  round h [5, 8, 11, 14, 1, 4, 7, 10, 13, 0, 3, 6, 9, 12, 15, 2] [4, 11, 16, 23] (constants.drop 32),
  round i [0, 7, 14, 5, 12, 3, 10, 1, 8, 15, 6, 13, 4, 11, 2, 9] [6, 10, 15, 21] (constants.drop 48)]

/-- MD5 (RFC 1321). -/
def digest (message : Bits) : ByteArray := Md.digest (fun b rotated => b + rotated) rounds message

@[simp] theorem size_digest (message : Bits) : (digest message).size = 16 := Md.size_digest ..

end Crypto.Md5
