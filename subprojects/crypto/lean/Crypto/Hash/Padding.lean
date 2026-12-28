import Crypto.Basic.Bits

/-!
# The padding of messages

What SHA-1 and the SHA-2 family (FIPS 180-4, 5.1), MD4 (RFC 1320, 3.1) and MD5 (RFC 1321, 3.1) put after a message, so that it
fills whole blocks.
-/

namespace Crypto

/-- A message, a bit 1, and the fewest bits 0 after which `lengthBytes` more bytes fill the last block. -/
def closedMessage (blockBytes lengthBytes : Nat) (message : Bits) : ByteArray :=
  let closed := message.close
  closed ++ zeros ((blockBytes - (closed.size + lengthBytes) % blockBytes) % blockBytes)

/-- A message with the padding of FIPS 180-4, 5.1: closed, and then its length in bits as a number of `lengthBytes` bytes. -/
def paddedMessage (blockBytes lengthBytes : Nat) (message : Bits) : ByteArray :=
  closedMessage blockBytes lengthBytes message ++ ofNatBE lengthBytes message.length

/-- With its length after it, a closed message is a whole number of blocks. -/
theorem size_closedMessage_mod {blockBytes : Nat} (h : 0 < blockBytes) (lengthBytes : Nat) (message : Bits) :
    ((closedMessage blockBytes lengthBytes message).size + lengthBytes) % blockBytes = 0 := by
  simp only [closedMessage, ByteArray.size_append, size_zeros]
  generalize message.close.size = n
  have lt := Nat.mod_lt (n + lengthBytes) h
  have parts := Nat.div_add_mod (n + lengthBytes) blockBytes
  by_cases whole : (n + lengthBytes) % blockBytes = 0
  · rw [whole, Nat.sub_zero, Nat.mod_self, Nat.add_zero, whole]
  · rw [Nat.mod_eq_of_lt (by omega : blockBytes - (n + lengthBytes) % blockBytes < blockBytes)]
    have : n + (blockBytes - (n + lengthBytes) % blockBytes) + lengthBytes =
        blockBytes * ((n + lengthBytes) / blockBytes + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_mod_right]

/-- A padded message is a whole number of blocks. -/
theorem size_paddedMessage_mod {blockBytes : Nat} (h : 0 < blockBytes) (lengthBytes : Nat) (message : Bits) :
    (paddedMessage blockBytes lengthBytes message).size % blockBytes = 0 := by
  rw [paddedMessage, ByteArray.size_append, size_ofNatBE, size_closedMessage_mod h]

end Crypto
