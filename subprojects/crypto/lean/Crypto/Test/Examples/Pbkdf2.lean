import Crypto.Kdf.Pbkdf2

/-!
# The examples of PBKDF2

Those of RFC 6070, 2 but for the one with 16,777,216 iterations, which takes a minute as a program and far longer here.
-/

namespace Crypto.Test.Examples.Pbkdf2

open Crypto

def gives (password salt : String) (iterations size key : Nat) : Bool := Pbkdf2.derive .sha1 password.toUTF8 salt.toUTF8 iterations size == some (ofNatBE size key)

/-- spec 063 FR1: one iteration (see RFC 6070, 2). -/
def once : Bool := gives "password" "salt" 1 20 0x0c60c80f961f0e71f3a9b524af6012062fe037a6
#guard once

/-- spec 063 FR1: two (see RFC 6070, 2). -/
def twice : Bool := gives "password" "salt" 2 20 0xea6c014dc72d6f8ccd1ed92ace1d41f0d8de8957
#guard twice

/-- spec 063 FR1: 4,096 (see RFC 6070, 2). -/
def often : Bool := gives "password" "salt" 4096 20 0x4b007901b765489abead49d926f721d065a429c1
#guard often

/-- spec 063 FR1: a key of two blocks from longer inputs (see RFC 6070, 2). -/
def two_blocks : Bool := gives "passwordPASSWORDpassword" "saltSALTsaltSALTsaltSALTsaltSALTsalt" 4096 25 0x3d2eec4fe41c849b80c8d83662c0e44a8b291a964cf2f07038
#guard two_blocks

/-- spec 063 FR1: inputs with a zero in them, and a key shorter than a digest (see RFC 6070, 2). -/
def with_zeros : Bool := gives "pass\x00word" "sa\x00lt" 4096 16 0x56fa6aa75548099dcc37d7f03425e0c3
#guard with_zeros

end Crypto.Test.Examples.Pbkdf2
