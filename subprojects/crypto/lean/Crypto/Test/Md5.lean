import Crypto.Test.Md4

/-!
# Examples of MD5

The test suite of RFC 1321, computed by the kernel.
-/

namespace Crypto.Test.Hash

set_option maxRecDepth 100000 in
/-- spec 063 FR1: the MD5 test suite of RFC 1321, A.5. -/
theorem md5_examples :
    ofText .md5 "" = 0xd41d8cd98f00b204e9800998ecf8427e ∧
      ofText .md5 "a" = 0x0cc175b9c0f1b6a831c399e269772661 ∧
      ofText .md5 "abc" = 0x900150983cd24fb0d6963f7d28e17f72 ∧
      ofText .md5 "message digest" = 0xf96b697d7cb7938d525a2f31aaf161d0 ∧
      ofText .md5 "abcdefghijklmnopqrstuvwxyz" = 0xc3fcd3d76192e4007dfb496cca67e13b ∧
      ofText .md5 "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789" = 0xd174ab98d277d9f5a5611c2c9f419d9f ∧
      ofText .md5 "12345678901234567890123456789012345678901234567890123456789012345678901234567890" =
        0x57edf4a22be3c955ac49da2e2107b67a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Crypto.Test.Hash
