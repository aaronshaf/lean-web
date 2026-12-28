import Crypto.Cipher.ChaCha20Poly1305

/-!
# Examples of ChaCha20 and Poly1305

Examples of RFC 8439, computed by the kernel, and a case on each side of each limit. Wycheproof's vectors run in the suite
`crypto/wycheproof`.
-/

namespace Crypto.Test.ChaCha20

open Crypto

/-- spec 063 FR2: the ChaCha20 block function (RFC 8439, 2.3.2). -/
theorem chacha20_example :
    Crypto.ChaCha20.block (ofNatBE 32 0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f) 1
        (ofNatBE 12 0x000000090000004a00000000) = ofNatBE 64
      0x10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4ed2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e := by
  decide +kernel

/-- spec 063 FR2: AEAD_CHACHA20_POLY1305 of a text of 114 bytes (RFC 8439, 2.8.2). -/
theorem chacha20Poly1305_example :
    (Crypto.ChaCha20Poly1305.aead (ofNatBE 32 0x808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f)).encrypt
        (ofNatBE 12 0x070000004041424344454647)
        (ofNatBE 114 0x4c616469657320616e642047656e746c656d656e206f662074686520636c617373206f66202739393a204966204920636f756c64206f6666657220796f75206f6e6c79206f6e652074697020666f7220746865206675747572652c2073756e73637265656e20776f756c642062652069742e)
        (ofNatBE 12 0x50515253c0c1c2c3c4c5c6c7) =
      some (ofNatBE 130 0xd31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b61161ae10b594f09e26a7e902ecbd0600691) := by
  decide +kernel

/-- spec 063 FR15: ChaCha20 has keys of 32 bytes, nonces of 12, and a block counter of 32 bits, also for an empty text
(RFC 8439, 2.3). -/
theorem chacha20_limits (key nonce : ByteArray) (hk : key.size = 32) (hn : nonce.size = 12) :
    (Crypto.ChaCha20.apply key (2 ^ 32 - 1) nonce (zeros 64)).isSome ∧ Crypto.ChaCha20.apply key (2 ^ 32 - 1) nonce (zeros 65) = none ∧
      Crypto.ChaCha20.apply key (2 ^ 32) nonce .empty = none ∧
      Crypto.ChaCha20.apply (zeros 31) 0 nonce .empty = none ∧ Crypto.ChaCha20.apply key 0 (zeros 8) .empty = none := by
  simp [Crypto.ChaCha20.apply, Crypto.ChaCha20.blockCount, hk, hn]

/-- spec 063 FR15: with Poly1305, the first counter is 1, so a text has 2^32 - 1 blocks at most (RFC 8439, 2.8). -/
theorem chacha20Poly1305_limits :
    Crypto.ChaCha20Poly1305.supported 32 12 274877906880 (2 ^ 64 - 1) ∧ !Crypto.ChaCha20Poly1305.supported 32 12 274877906881 0 ∧
      !Crypto.ChaCha20Poly1305.supported 32 12 0 (2 ^ 64) ∧ !Crypto.ChaCha20Poly1305.supported 16 12 0 0 ∧
      !Crypto.ChaCha20Poly1305.supported 32 24 0 0 := by decide

end Crypto.Test.ChaCha20
