import Crypto.Test.Rsa

/-!
# Examples of RSA with OAEP

A case on each side of each limit, computed by the kernel with the key of `Test/Rsa.lean`.
-/

namespace Crypto.Test.Rsa

open Crypto Crypto.Rsa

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
      oaepDecrypt key .sha1 (.mgf1 .sha1) (c.set! 63 (c[63]! ^^^ 1)) (bytes 3) == none) ∧
      oaepEncrypt pub .sha1 (.mgf1 .sha1) (bytes 22) (bytes 3) (bytes 19) = none := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

end Crypto.Test.Rsa
