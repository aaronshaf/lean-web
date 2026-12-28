import Crypto.Basic.Lemmas

/-!
# Block ciphers

What the modes of operation need of a block cipher with blocks of 128 bits, as AES is one.
-/

namespace Crypto

/-- A string of 128 bits: the first 64, and the last 64, each with its first bit the most significant. -/
structure Block where
  (high low : UInt64)
deriving DecidableEq

namespace Block

/-- 128 bits 0. -/
def zero : Block := ⟨0, 0⟩

@[inline] def xor (a b : Block) : Block := ⟨a.high ^^^ b.high, a.low ^^^ b.low⟩

/-- The 16 bytes from a place on, which have to be there. -/
@[inline] def read (bytes : ByteArray) (i : Nat) : Block := ⟨read64BE bytes i, read64BE bytes (i + 8)⟩

/-- Bytes, and then the 16 of a block. -/
@[inline] def push (b : Block) (bytes : ByteArray) : ByteArray := push64BE (push64BE bytes b.high) b.low

/-- The 16 bytes of a block. -/
def bytes (b : Block) : ByteArray := b.push .empty

@[simp] theorem size_push (b : Block) (bytes : ByteArray) : (b.push bytes).size = bytes.size + 16 := by simp [push]

@[simp] theorem size_bytes (b : Block) : b.bytes.size = 16 := by simp [bytes]

theorem xor_xor_self (a b : Block) : (a.xor b).xor b = a := by
  simp [xor, UInt64.xor_assoc]

theorem push_eq_append (b : Block) (bytes : ByteArray) : b.push bytes = bytes ++ b.bytes := by
  rw [Block.bytes, push, push, push64BE_eq_append, push64BE_eq_append bytes, push64BE_eq_append (push64BE .empty _),
    ByteArray.append_assoc]

theorem read_append_left {a b : ByteArray} {i : Nat} (h : i + 16 ≤ a.size) : read (a ++ b) i = read a i := by
  rw [read, read, read64BE_append_left (by omega), read64BE_append_left (by omega)]

theorem read_append_right {a b : ByteArray} {i : Nat} (h : i + 16 ≤ b.size) : read (a ++ b) (a.size + i) = read b i := by
  rw [read, read, read64BE_append_right (by omega), Nat.add_assoc, read64BE_append_right (by omega)]

/-- A block is read back from its bytes. -/
@[simp] theorem read_bytes (b : Block) : read b.bytes 0 = b := by
  have low : read64BE b.bytes 8 = b.low := by
    rw [bytes, push, push64BE_eq_append]
    exact (read64BE_append_right (a := push64BE .empty b.high) (i := 0) (by simp)).trans (read64BE_push64BE _)
  have high : read64BE b.bytes 0 = b.high := by
    rw [bytes, push, push64BE_eq_append, read64BE_append_left (by simp), read64BE_push64BE]
  rw [read, low, high]

/-- The bytes of a block that was read are those it was read from. -/
theorem bytes_read {bytes : ByteArray} {i : Nat} (h : i + 16 ≤ bytes.size) : (read bytes i).bytes = bytes.extract i (i + 16) := by
  rw [Block.bytes, push, read, push64BE_eq_append, push64BE_read64BE (by omega), push64BE_read64BE (by omega),
    ← ByteArray.extract_eq_extract_append_extract (i + 8) (by omega) (by omega)]

end Block

/-- A block cipher under some key: a permutation of blocks and its inverse. -/
structure BlockCipher where
  encrypt : Block → Block
  decrypt : Block → Block
  decrypt_encrypt : ∀ b, decrypt (encrypt b) = b
  encrypt_decrypt : ∀ b, encrypt (decrypt b) = b

/-- The inverse as a cipher of its own. -/
def BlockCipher.inverse (cipher : BlockCipher) : BlockCipher :=
  ⟨cipher.decrypt, cipher.encrypt, cipher.encrypt_decrypt, cipher.decrypt_encrypt⟩

end Crypto
