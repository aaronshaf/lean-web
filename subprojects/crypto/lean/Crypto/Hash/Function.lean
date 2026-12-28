import Crypto.Hash.Md
import Crypto.Hash.Sha1
import Crypto.Hash.Sha2
import Crypto.Hash.Sha3

/-!
# Hash functions

What the constructions on top of a hash function need of it, and the functions there are.
-/

namespace Crypto

/-- A hash function on strings of bytes. The standards of SHA-1 and SHA-2 have no digest of a message of 2^64 bits or more, or of
2^128 for the functions on words of 64 bits (FIPS 180-4, 1). No computer holds such a message, so `digest` does not ask: it takes
the length modulo that number. -/
structure Hash where
  /-- How many bytes a block has: `B` in RFC 2104, 2. -/
  blockSize : Nat
  /-- How many bytes a digest has: `L` in RFC 2104, 2. -/
  outputSize : Nat
  /-- The digest of a message. -/
  digest : ByteArray → ByteArray
  size_digest : ∀ message, (digest message).size = outputSize

attribute [simp] Hash.size_digest

namespace Hash

def md4 : Hash := ⟨64, 16, fun m => Md4.digest ⟨m, 0⟩, by simp⟩
def md5 : Hash := ⟨64, 16, fun m => Md5.digest ⟨m, 0⟩, by simp⟩
def sha1 : Hash := ⟨64, 20, fun m => Sha1.digest ⟨m, 0⟩, by simp⟩
def sha224 : Hash := ⟨64, 28, fun m => Sha2.digest224 ⟨m, 0⟩, by simp [Sha2.digest224]⟩
def sha256 : Hash := ⟨64, 32, fun m => Sha2.digest256 ⟨m, 0⟩, by simp [Sha2.digest256]⟩
def sha384 : Hash := ⟨128, 48, fun m => Sha2.digest384 ⟨m, 0⟩, by simp [Sha2.digest384]⟩
def sha512 : Hash := ⟨128, 64, fun m => Sha2.digest512 ⟨m, 0⟩, by simp [Sha2.digest512]⟩
def sha512_224 : Hash := ⟨128, 28, fun m => Sha2.digest512_224 ⟨m, 0⟩, by simp [Sha2.digest512_224]⟩
def sha512_256 : Hash := ⟨128, 32, fun m => Sha2.digest512_256 ⟨m, 0⟩, by simp [Sha2.digest512_256]⟩

/-- The block sizes are those of FIPS 202, Table 3. -/
def sha3_224 : Hash := ⟨144, 28, fun m => Sha3.digest 28 m, fun _ => Sha3.size_digest (by decide) ..⟩
def sha3_256 : Hash := ⟨136, 32, fun m => Sha3.digest 32 m, fun _ => Sha3.size_digest (by decide) ..⟩
def sha3_384 : Hash := ⟨104, 48, fun m => Sha3.digest 48 m, fun _ => Sha3.size_digest (by decide) ..⟩
def sha3_512 : Hash := ⟨72, 64, fun m => Sha3.digest 64 m, fun _ => Sha3.size_digest (by decide) ..⟩

/-- SHAKE128 with an output of 256 bits and SHAKE256 with one of 512, as ECDSA and RSA's signatures take them (FIPS 186-5, 5.4
and 6.4). HMAC is not defined with them: the block size is the rate, for completeness only. -/
def shake128_256 : Hash := ⟨168, 32, fun m => Sha3.shake128 m 256, fun _ => Sha3.size_keccak (by decide) (by decide) ..⟩
def shake256_512 : Hash := ⟨136, 64, fun m => Sha3.shake256 m 512, fun _ => Sha3.size_keccak (by decide) (by decide) ..⟩

end Hash

end Crypto
