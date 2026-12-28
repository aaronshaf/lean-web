import Crypto.Hash.Function

/-!
# HMAC

RFC 2104: a message authentication code from any hash function that works on blocks.
-/

namespace Crypto

/-- The two blocks that a key becomes (RFC 2104, 2). They serve for every text under the key (4). -/
structure HmacKey where
  /-- K XOR ipad -/
  inner : ByteArray
  /-- K XOR opad -/
  outer : ByteArray

/-- The blocks of a key (RFC 2104, 2): a key that is longer than a block is hashed first, and zeros fill the rest. -/
def hmacKey (hash : Hash) (key : ByteArray) : HmacKey :=
  let key := if hash.blockSize < key.size then hash.digest key else key
  let block := key ++ zeros (hash.blockSize - key.size)
  let with' := fun (pad : UInt8) => tabulate hash.blockSize fun i => block.get! i ^^^ pad
  ⟨with' 0x36, with' 0x5C⟩

/-- HMAC of a text under a key that is prepared (RFC 2104, 2): H(K XOR opad, H(K XOR ipad, text)). -/
def HmacKey.mac (hash : Hash) (key : HmacKey) (text : ByteArray) : ByteArray :=
  hash.digest (key.outer ++ hash.digest (key.inner ++ text))

/-- HMAC of a text (RFC 2104, 2). -/
def hmac (hash : Hash) (key text : ByteArray) : ByteArray := (hmacKey hash key).mac hash text

/-- HMAC-H-t (RFC 2104, 5): the `t` leftmost bits of the code. `none` when it has fewer. -/
def hmacTruncated (hash : Hash) (t : Nat) (key text : ByteArray) : Option Bits :=
  if t ≤ 8 * hash.outputSize then some (.first t (hmac hash key text)) else none

@[simp] theorem size_mac (hash : Hash) (key : HmacKey) (text : ByteArray) : (key.mac hash text).size = hash.outputSize := by
  simp [HmacKey.mac]

@[simp] theorem size_hmac (hash : Hash) (key text : ByteArray) : (hmac hash key text).size = hash.outputSize := size_mac ..

end Crypto
