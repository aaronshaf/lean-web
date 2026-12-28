import Crypto.Basic.Bits
import Crypto.Cipher.Counter

/-!
# Counter mode

SP 800-38A, 6.5, with the standard incrementing function (B.1) on the last bits of the counter block.
-/

namespace Crypto.Ctr

/-- `stream`, and then the output blocks (6.5) for `n` counter blocks from `counter` on. -/
def keyStream (cipher : BlockCipher) (m : Nat) : (n : Nat) → (counter : Block) → (stream : ByteArray) → ByteArray
  | 0, _, stream => stream
  | n + 1, counter, stream => keyStream cipher m n (counter.increment m) ((cipher.encrypt counter).push stream)

/-- How many blocks a text has, the last of which need not be whole. -/
def blockCount (text : ByteArray) : Nat := (text.size + 15) / 16

/-- A text combined with the output blocks from a counter block on, of which the last `m` bits count: of the last output block
only the first bytes, if the text ends in it (6.5). -/
def combine (cipher : BlockCipher) (m : Nat) (counter : Block) (text : ByteArray) : ByteArray :=
  xor text (keyStream cipher m (blockCount text) counter .empty)

/-- CTR encryption, and decryption, which is the same (6.5), from the first counter block on, of which the last `m` bits count.
`none` unless 1 ≤ m ≤ 128, and when the text has more than 2^m blocks: then a counter block would come back (B.1). -/
def apply (cipher : BlockCipher) (m : Nat) (counter : Block) (text : ByteArray) : Option ByteArray :=
  if 1 ≤ m ∧ m ≤ 128 ∧ blockCount text ≤ 2 ^ m then some (combine cipher m counter text) else none

/-- The same for a text of any number of bits (6.5): of the last output block, as many of the first bits count as the text has
there. The bytes that hold a string of bits have as many blocks as it. -/
def applyBits (cipher : BlockCipher) (m : Nat) (counter : Block) (text : Bits) : Option Bits :=
  (apply cipher m counter text.bytes).map fun result => { text with bytes := result }.clear

/-! ## What is encrypted is decrypted -/

@[simp] theorem size_keyStream (cipher : BlockCipher) (m n : Nat) (counter : Block) (stream : ByteArray) :
    (keyStream cipher m n counter stream).size = stream.size + 16 * n := by
  induction n generalizing counter stream with
  | zero => simp [keyStream]
  | succ n ih => rw [keyStream, ih, Block.size_push]; omega

@[simp] theorem size_combine (cipher : BlockCipher) (m : Nat) (counter : Block) (text : ByteArray) :
    (combine cipher m counter text).size = text.size := by
  simp [combine, blockCount]
  omega

/-- What is combined twice is what it was. -/
theorem combine_combine (cipher : BlockCipher) (m : Nat) (counter : Block) (text : ByteArray) :
    combine cipher m counter (combine cipher m counter text) = text := by
  have count : blockCount (combine cipher m counter text) = blockCount text := by simp [blockCount]
  rw [combine, count, combine]
  exact xor_xor_self (by simp [blockCount]; omega)

/-- What is encrypted is decrypted (spec 063 FR5). -/
theorem apply_apply {cipher : BlockCipher} {m : Nat} {counter : Block} {text result : ByteArray}
    (h : apply cipher m counter text = some result) : apply cipher m counter result = some text := by
  unfold apply at h
  split at h
  · next allowed =>
    simp only [Option.some.injEq] at h
    subst h
    have count : blockCount (combine cipher m counter text) = blockCount text := by simp [blockCount]
    rw [apply, count, ite_eq_left allowed, combine_combine]
  · simp at h

/-- What is encrypted is decrypted, for texts of any number of bits (spec 063 FR5). -/
theorem applyBits_applyBits {cipher : BlockCipher} {m : Nat} {counter : Block} {text result : Bits}
    (h : applyBits cipher m counter text = some result) : applyBits cipher m counter result = some text.clear := by
  unfold applyBits apply at h
  split at h
  · next allowed =>
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have count : blockCount (combine cipher m counter text.bytes) = blockCount text.bytes := by simp [blockCount]
    have count' (bits : Bits) : blockCount bits.clear.bytes = blockCount bits.bytes := by simp [blockCount]
    rw [applyBits, apply, count', count, ite_eq_left allowed, Option.map_some, combine, count', count, combine]
    exact congrArg some (Bits.clear_xor_clear_xor text (by simp [blockCount]; omega))
  · simp at h

end Crypto.Ctr
