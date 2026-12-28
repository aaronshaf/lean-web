import Crypto.Basic.Lemmas

/-!
# ChaCha20

RFC 8439, 2.1 to 2.4: a stream cipher with a key of 256 bits, a nonce of 96 and a block counter of 32.
-/

namespace Crypto.ChaCha20

/-- QUARTERROUND on four words (2.1). -/
@[inline] def quarterRound (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b
  let d := rotl32 (d ^^^ a) 16
  let c := c + d
  let b := rotl32 (b ^^^ c) 12
  let a := a + b
  let d := rotl32 (d ^^^ a) 8
  let c := c + d
  let b := rotl32 (b ^^^ c) 7
  (a, b, c, d)

/-- The state: sixteen words (2.2). -/
structure State where
  (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32)
deriving DecidableEq

/-- `n` times a column round and a diagonal round (2.3). -/
def rounds : (n : Nat) → (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32) → State
  | 0, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15 =>
    ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩
  | n + 1, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15 =>
    let (x0, x4, x8, x12) := quarterRound x0 x4 x8 x12
    let (x1, x5, x9, x13) := quarterRound x1 x5 x9 x13
    let (x2, x6, x10, x14) := quarterRound x2 x6 x10 x14
    let (x3, x7, x11, x15) := quarterRound x3 x7 x11 x15
    let (x0, x5, x10, x15) := quarterRound x0 x5 x10 x15
    let (x1, x6, x11, x12) := quarterRound x1 x6 x11 x12
    let (x2, x7, x8, x13) := quarterRound x2 x7 x8 x13
    let (x3, x4, x9, x14) := quarterRound x3 x4 x9 x14
    rounds n x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15

/-- The state for a key of 32 bytes, a block counter and a nonce of 12 bytes (2.3). -/
def initial (key : ByteArray) (counter : UInt32) (nonce : ByteArray) : State :=
  let k := fun i => read32LE key (4 * i)
  ⟨0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, k 0, k 1, k 2, k 3, k 4, k 5, k 6, k 7,
   counter, read32LE nonce 0, read32LE nonce 4, read32LE nonce 8⟩

/-- The ChaCha20 block function (2.3): 64 bytes. -/
def block (key : ByteArray) (counter : UInt32) (nonce : ByteArray) : ByteArray :=
  let s := initial key counter nonce
  let t := rounds 10 s.x0 s.x1 s.x2 s.x3 s.x4 s.x5 s.x6 s.x7 s.x8 s.x9 s.x10 s.x11 s.x12 s.x13 s.x14 s.x15
  let out := push32LE (push32LE (push32LE (push32LE .empty (t.x0 + s.x0)) (t.x1 + s.x1)) (t.x2 + s.x2)) (t.x3 + s.x3)
  let out := push32LE (push32LE (push32LE (push32LE out (t.x4 + s.x4)) (t.x5 + s.x5)) (t.x6 + s.x6)) (t.x7 + s.x7)
  let out := push32LE (push32LE (push32LE (push32LE out (t.x8 + s.x8)) (t.x9 + s.x9)) (t.x10 + s.x10)) (t.x11 + s.x11)
  push32LE (push32LE (push32LE (push32LE out (t.x12 + s.x12)) (t.x13 + s.x13)) (t.x14 + s.x14)) (t.x15 + s.x15)

@[simp] theorem size_block (key : ByteArray) (counter : UInt32) (nonce : ByteArray) : (block key counter nonce).size = 64 := by
  simp [block]

/-- `stream`, and then the blocks of the key stream for `n` counters from `counter` on. -/
def keyStream (key nonce : ByteArray) : (n : Nat) → (counter : UInt32) → (stream : ByteArray) → ByteArray
  | 0, _, stream => stream
  | n + 1, counter, stream => keyStream key nonce n (counter + 1) (stream ++ block key counter nonce)

/-- How many blocks a text has, the last of which need not be whole. -/
def blockCount (text : ByteArray) : Nat := (text.size + 63) / 64

/-- A text combined with the key stream from a counter on (2.4). -/
def combine (key : ByteArray) (counter : UInt32) (nonce text : ByteArray) : ByteArray :=
  xor text (keyStream key nonce (blockCount text) counter .empty)

/-- ChaCha20 encryption, and decryption, which is the same (2.4). `none` when the key is not of 32 bytes or the nonce not of 12,
and when the block counter is no word of 32 bits, or does not reach the end of the text. -/
def apply (key : ByteArray) (counter : Nat) (nonce text : ByteArray) : Option ByteArray :=
  if key.size = 32 ∧ nonce.size = 12 ∧ counter < 2 ^ 32 ∧ counter + blockCount text ≤ 2 ^ 32 then
    some (combine key counter.toUInt32 nonce text)
  else none

/-! ## What is encrypted is decrypted -/

@[simp] theorem size_keyStream (key nonce : ByteArray) (n : Nat) (counter : UInt32) (stream : ByteArray) :
    (keyStream key nonce n counter stream).size = stream.size + 64 * n := by
  induction n generalizing counter stream with
  | zero => simp [keyStream]
  | succ n ih => rw [keyStream, ih, ByteArray.size_append, size_block]; omega

@[simp] theorem size_combine (key : ByteArray) (counter : UInt32) (nonce text : ByteArray) :
    (combine key counter nonce text).size = text.size := by
  simp [combine, blockCount]
  omega

/-- What is combined twice is what it was. -/
theorem combine_combine (key : ByteArray) (counter : UInt32) (nonce text : ByteArray) :
    combine key counter nonce (combine key counter nonce text) = text := by
  have count : blockCount (combine key counter nonce text) = blockCount text := by simp [blockCount]
  rw [combine, count, combine]
  exact xor_xor_self (by simp [blockCount]; omega)

/-- What is encrypted is decrypted. -/
theorem apply_apply {key nonce text result : ByteArray} {counter : Nat} (h : apply key counter nonce text = some result) :
    apply key counter nonce result = some text := by
  unfold apply at h
  split at h
  · next allowed =>
    simp only [Option.some.injEq] at h
    subst h
    have count : blockCount (combine key counter.toUInt32 nonce text) = blockCount text := by simp [blockCount]
    rw [apply, count, ite_eq_left allowed, combine_combine]
  · simp at h

end Crypto.ChaCha20
