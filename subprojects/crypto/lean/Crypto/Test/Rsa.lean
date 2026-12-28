import Crypto.Rsa.Signing
import Crypto.Number.Primes

/-!
# Examples of RSA

A case on each side of each limit, computed by the kernel with a key of 508 bits: its primes, 2^255 - 19 and the order of
edwards25519's base point, are two that the library has certificates for, so the theorems hold for it. NIST's and Wycheproof's
vectors, with keys of 1,024 to 8,192 bits, run in the suites.
-/

namespace Crypto.Test.Rsa

open Crypto Crypto.Rsa

/-- The two primes. -/
def p : Nat := 2 ^ 255 - 19
def q : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- The key with e = 65537, in both forms of the private key; it is there, by `rsa_key_limits`. -/
def made : PublicKey × Nat × PrivateKey := (ofPrimes p q 65537).getD (⟨1, 1⟩, 1, .exponent 1 1)
def pub : PublicKey := made.1
def key : PrivateKey := made.2.2
def plain : PrivateKey := .exponent pub.n made.2.1

/-- `n` bytes: the numbers from 1 on. -/
def bytes (n : Nat) : ByteArray := tabulate n fun i => (i + 1).toUInt8

set_option maxRecDepth 100000 in
/-- spec 063 FR15: a key needs two different odd primes and an e from 3 to n - 1 with an inverse modulo λ(n) (RFC 8017, 3.1): 3 divides
p - 1, and 2 divides every λ(n); and 13 is below 3 · 5 and has an inverse modulo 4, as 17 has, which is above. -/
theorem rsa_key_limits :
    (ofPrimes p q 65537).isSome ∧ ofPrimes p p 65537 = none ∧ ofPrimes p q 3 = none ∧ ofPrimes p q 2 = none ∧ ofPrimes p q 1 = none ∧
      ofPrimes 2 q 65537 = none ∧ (ofPrimes 3 5 13).isSome ∧ ofPrimes 3 5 17 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR15: the primitives take numbers below n (5), and I2OSP one that has room (4.1); the greatest, n - 1, is its own
encryption, since it is -1 and e is odd. -/
theorem rsa_number_limits :
    ep pub pub.n = none ∧ ep pub (pub.n - 1) = some (pub.n - 1) ∧ dp key pub.n = none ∧ dp key (pub.n - 1) = some (pub.n - 1) ∧
      i2osp 255 1 = some (ByteArray.empty.push 255) ∧ i2osp 256 1 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- OAEP with SHA-1 for the hash and the mask, the label 01 02 03 and the seed 01 … 14. -/
def oaep (message : ByteArray) : Option ByteArray := oaepEncrypt pub .sha1 (.mgf1 .sha1) message (bytes 3) (bytes 20)

set_option maxRecDepth 100000 in
/-- spec 063 FR3, FR15: OAEP with SHA-1 and a modulus of 64 bytes has room for 64 - 2 × 20 - 2 = 22 bytes (7.1.1): a message of 22
is encrypted and comes back, with either form of the key, and one of 23 is "too long". -/
theorem rsa_oaep_room :
    (oaep (bytes 22)).any (fun c =>
      oaepDecrypt key .sha1 (.mgf1 .sha1) c (bytes 3) == some (bytes 22) && oaepDecrypt plain .sha1 (.mgf1 .sha1) c (bytes 3) == some (bytes 22)) ∧
      oaep (bytes 23) = none := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR3, FR15: a ciphertext of OAEP does not decrypt with another label, a byte less or a changed byte (7.1.2), and the
seed has as many bytes as a digest (7.1.1, step 2.d). -/
theorem rsa_oaep_refusals :
    (oaep (bytes 22)).any (fun c =>
      oaepDecrypt key .sha1 (.mgf1 .sha1) c (bytes 4) == none && oaepDecrypt key .sha1 (.mgf1 .sha1) (c.extract 0 63) (bytes 3) == none &&
      oaepDecrypt key .sha1 (.mgf1 .sha1) (c.set! 63 (c.get! 63 ^^^ 1)) (bytes 3) == none) ∧
      oaepEncrypt pub .sha1 (.mgf1 .sha1) (bytes 22) (bytes 3) (bytes 19) = none := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR3, FR15: PKCS #1 v1.5 has room for 64 - 11 = 53 bytes (7.2.1), after 8 bytes of padding that are not 0; one more is
"too long", and a padding with a 0 is none. Fewer than 8 bytes of padding do not decrypt (7.2.2). -/
theorem rsa_pkcs1_encryption_limits :
    (pkcs1Encrypt pub (bytes 53) (bytes 8)).any (fun c =>
      pkcs1Decrypt key c == some (bytes 53) && pkcs1Decrypt plain c == some (bytes 53) && pkcs1Decrypt key (c.extract 0 63) == none) ∧
      pkcs1Encrypt pub (bytes 54) (bytes 7) = none ∧ pkcs1Encrypt pub (bytes 53) (zeros 8) = none ∧
      ((ep pub (os2ip ((((ByteArray.empty.push 0).push 2) ++ bytes 7).push 0 ++ bytes 54))).bind (i2osp · 64)).any
        (fun c => pkcs1Decrypt key c == none) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR3, FR15: a signature of PKCS #1 v1.5 with SHA-256 takes 51 + 11 = 62 bytes, and with SHA-384 67 + 11 = 78, for
which 64 are "too short" (9.2). A signature is refused for another message, another hash function of the same length, and a byte
less (8.2.2). -/
theorem rsa_pkcs1_signature_limits :
    (pkcs1Sign key .sha256 (bytes 3)).any (fun s =>
      pkcs1Verify pub .sha256 (bytes 3) s && !pkcs1Verify pub .sha256 (bytes 4) s && !pkcs1Verify pub .sha3_256 (bytes 3) s &&
      !pkcs1Verify pub .sha256 (bytes 3) (s.extract 0 63) && pkcs1Sign plain .sha256 (bytes 3) == some s) ∧
      pkcs1Sign key .sha384 (bytes 3) = none := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- PSS with SHA-1 for the hash and the mask, of the message 01 02 03. -/
def pss (salt : ByteArray) : Option ByteArray := pssSign key .sha1 (.mgf1 .sha1) (bytes 3) salt

set_option maxRecDepth 100000 in
/-- spec 063 FR3, FR15: PSS with SHA-1 has room for a salt of 64 - 20 - 2 = 42 bytes (9.1.1), and not for 43. -/
theorem rsa_pss_room :
    (pss (bytes 42)).any (fun s => pssVerify pub .sha1 (.mgf1 .sha1) (bytes 3) s 42) ∧ pss (bytes 43) = none := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR3, FR15: a signature of PSS is refused for another message, another length of the salt and a byte less (8.1.2,
9.1.2). -/
theorem rsa_pss_refusals :
    (pss (bytes 42)).any (fun s =>
      !pssVerify pub .sha1 (.mgf1 .sha1) (bytes 4) s 42 && !pssVerify pub .sha1 (.mgf1 .sha1) (bytes 3) s 41 &&
      !pssVerify pub .sha1 (.mgf1 .sha1) (bytes 3) (s.extract 0 63) 42) := by
  decide +kernel

end Crypto.Test.Rsa
