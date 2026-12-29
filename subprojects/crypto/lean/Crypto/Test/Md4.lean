import Crypto.Hash.Function

/-!
# Examples of MD4

The test suite of RFC 1320, computed by the kernel.
-/

namespace Crypto.Test.Hash

/-- The digest of a text, as a number. -/
def ofText (hash : Hash) (text : String) : Nat := toNatBE (hash.digest text.toUTF8)

set_option maxRecDepth 100000 in
/-- spec 063 FR1: the MD4 test suite of RFC 1320, A.5. -/
theorem md4_examples :
    ofText .md4 "" = 0x31d6cfe0d16ae931b73c59d7e0c089c0 ∧
      ofText .md4 "a" = 0xbde52cb31de33e46245e05fbdbd6fb24 ∧
      ofText .md4 "abc" = 0xa448017aaf21d8525fc10ae87aa6729d ∧
      ofText .md4 "message digest" = 0xd9130a8164549fe818874806e1c7014b ∧
      ofText .md4 "abcdefghijklmnopqrstuvwxyz" = 0xd79e1c308aa5bbcdeea8ed63df412da9 ∧
      ofText .md4 "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789" = 0x043f8582f241db351ce627e153e7f0e4 ∧
      ofText .md4 "12345678901234567890123456789012345678901234567890123456789012345678901234567890" =
        0xe33b4ddc9c38f2199c3e7b164fcc0536 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Crypto.Test.Hash
