import Crypto.Cipher.Aes
import Crypto.Cipher.Cbc
import Crypto.Cipher.Rc4
import Crypto.Hash.Md
import Pdf.Filter.Decode

/-!
# Encrypted data (ISO 32000-2, 7.6.1 to 7.6.3 and 7.6.6)

In an encrypted file every string and the data of every stream are encrypted, each by itself, and nothing else is (0x4b619b2f, 0x4e7351bb).
All have one key, the one of the file, which a security handler finds from a password (0xe87031bb; `Pdf.Password`). With RC4 and AES-128,
which are for the versions 1 to 4, each object has another key, made from that one; with AES-256 and version 5 there is only one
(0xe7d7ca46, 0x800d875d, 0x38b54a1e). What a string is comes before its decryption: its escapes and its digits are read first (0x83cb8de8).
-/

namespace Pdf

open Crypto (Block ofNatLE)

/-- How data are encrypted: the method of a crypt filter (table 25, `CFM`). All data have RC4 where a file has no such filters. -/
inductive Method where
  /-- They aren't: the filter `Identity` (table 26, 0xc4aeffff). -/
  | identity
  /-- `V2` (0x2fd16c67) -/
  | rc4
  /-- `AESV2` (0xa54e3f09, 0xc58c17ea) -/
  | aes128
  /-- `AESV3` (0x5b1f3e8c, 0x55163889) -/
  | aes256
deriving DecidableEq, Repr, Inhabited

namespace Method

/-- The key for the data of an object (7.6.3.2, algorithm 1, steps a to d): the key of the file with the low bytes of the object's number
and generation behind it (0x195de0ad, 0x5b71ad72), and with AES four more (0x789ef750), of which as much of an MD5 digest is taken as is
needed (0xc17a1d35, 0xd8a34667). AES-256 has the key of the file as it is (7.6.3.3: 0x04c9a6fa, 0xd8b0cc9f, 0x40c717f8). -/
def objectKey (method : Method) (key : ByteArray) (number generation : Nat) : ByteArray :=
  let own := key ++ ofNatLE 3 number ++ ofNatLE 2 generation
  let digest (all : ByteArray) := (Crypto.Md5.digest { bytes := all }).extract 0 (min (key.size + 5) 16)
  match method with
  | .rc4 => digest own
  | .aes128 => digest (own ++ "sAlT".toUTF8)
  | .identity | .aes256 => key

/-- How many bytes a key has for a method. RC4 has any from 1 to 256, of which a file uses 5 to 16. -/
def takes (method : Method) (size : Nat) : Prop := match method with
  | .identity => True
  | .rc4 => 0 < size ∧ size ≤ 256
  | .aes128 => size = 16
  | .aes256 => size = 32

/-- Encrypt data with a key. RC4 is the same for both directions and does not change how many bytes there are (0xec98a51c). AES is in CBC
mode with a vector that whoever writes draws, and that stands before what comes out (0xf256e861, 0x6f1e3409, 0x67ee10e9); the last block is
filled up, and there is one more where that is full already (7.6.3.1: 0x95a5db6a, 0x7abbff6c, 0x649dfe2b). -/
def encrypt (method : Method) (key : ByteArray) (vector : Block) (data : ByteArray) : Option ByteArray :=
  match method with
  | .identity => some data
  | .rc4 => Crypto.Rc4.apply key data
  | .aes128 | .aes256 => (Crypto.Aes.withKey key).map fun cipher => vector.bytes ++ Crypto.Cbc.encryptPadded cipher vector data

/-- Decrypt data with a key; nothing where no data are encrypted to these. -/
def decrypt (method : Method) (key data : ByteArray) : Option ByteArray :=
  match method with
  | .identity => some data
  | .rc4 => Crypto.Rc4.apply key data
  | .aes128 | .aes256 =>
    if 16 ≤ data.size then
      (Crypto.Aes.withKey key).bind fun cipher => Crypto.Cbc.decryptPadded cipher (.read data 0) (data.extract 16 data.size)
    else none

/-- spec 070 FR8, FR22: decryption undoes encryption, by every method, with every key and vector and for all data. -/
theorem decrypt_encrypt {method : Method} {key : ByteArray} {vector : Block} {data result : ByteArray}
    (h : method.encrypt key vector data = some result) : method.decrypt key result = some data := by
  have aes (h : (Crypto.Aes.withKey key).map (fun cipher => vector.bytes ++ Crypto.Cbc.encryptPadded cipher vector data) = some result) :
      (if 16 ≤ result.size then
        (Crypto.Aes.withKey key).bind fun cipher => Crypto.Cbc.decryptPadded cipher (.read result 0) (result.extract 16 result.size)
      else none) = some data := by
    obtain ⟨cipher, is, rfl⟩ := Option.map_eq_some_iff.mp h
    have size : vector.bytes.size = 16 := by simp
    have behind (more : ByteArray) : (vector.bytes ++ more).extract 16 (vector.bytes ++ more).size = more := by
      rw [ByteArray.size_append, size]
      have := ByteArray.extract_append_size_add (a := vector.bytes) (b := more) (i := 0) (j := more.size)
      simpa [size] using this
    rw [ite_eq_left (by simp only [ByteArray.size_append, size]; omega), is, Option.bind_some, behind,
      Crypto.Block.read_append_left (by rw [size]; omega), Crypto.Block.read_bytes, Crypto.Cbc.decryptPadded_encryptPadded]
  cases method with
  | identity => simpa [encrypt, decrypt] using h.symm
  | rc4 => exact Crypto.Rc4.apply_apply h
  | aes128 => exact aes h
  | aes256 => exact aes h

/-- spec 070 FR8, FR22: with a key that has the bytes for its method, all data can be encrypted. -/
theorem encrypt_isSome {method : Method} {key : ByteArray} (h : method.takes key.size) (vector : Block) (data : ByteArray) :
    (method.encrypt key vector data).isSome := by
  cases method with
  | identity => rfl
  | rc4 => exact (Crypto.Rc4.apply_isSome data).mpr h
  | aes128 => simp [encrypt, Crypto.Aes.withKey, Crypto.Aes.roundsFor, show key.size = 16 from h]
  | aes256 => simp [encrypt, Crypto.Aes.withKey, Crypto.Aes.roundsFor, show key.size = 32 from h]

/-- spec 070 FR8, FR22: the key of an object has the bytes for its method if the key of the file has them. -/
theorem takes_objectKey {method : Method} {key : ByteArray} (h : method.takes key.size) (number generation : Nat) :
    method.takes (method.objectKey key number generation).size := by
  cases method with
  | identity => trivial
  | rc4 =>
    simp only [takes, objectKey, ByteArray.size_extract, Crypto.Md5.size_digest]
    omega
  | aes128 =>
    have : key.size = 16 := h
    simp only [takes, objectKey, ByteArray.size_extract, Crypto.Md5.size_digest]
    omega
  | aes256 => exact h

end Method
end Pdf
