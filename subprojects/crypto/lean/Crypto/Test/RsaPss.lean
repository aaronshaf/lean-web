import Crypto.Test.Rsa

/-!
# Examples of RSA with PSS

A case on each side of each limit, computed by the kernel with the key of `Test/Rsa.lean`.
-/

namespace Crypto.Test.Rsa

open Crypto Crypto.Rsa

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
