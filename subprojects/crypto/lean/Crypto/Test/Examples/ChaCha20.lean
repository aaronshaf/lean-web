import Crypto.Cipher.ChaCha20Poly1305

/-!
# The examples of ChaCha20 and Poly1305

All that RFC 8439, 2 shows of its examples: the states before and after the rounds, the key stream, what Poly1305 adds up block by block, and what it gets of additional data and ciphertext.
The numbers are the text's.
-/

namespace Crypto.Test.Examples.ChaCha20

open Crypto Crypto.ChaCha20

/-- The state after the twenty rounds, before the first one is added to it. -/
def afterRounds (s : State) : State :=
  rounds 10 s.x0 s.x1 s.x2 s.x3 s.x4 s.x5 s.x6 s.x7 s.x8 s.x9 s.x10 s.x11 s.x12 s.x13 s.x14 s.x15

def wordsOf (s : State) : List UInt32 := [s.x0, s.x1, s.x2, s.x3, s.x4, s.x5, s.x6, s.x7, s.x8, s.x9, s.x10, s.x11, s.x12, s.x13, s.x14, s.x15]

/-- The words of a serialized block. -/
def wordsIn (block : ByteArray) : List UInt32 := (List.range 16).map fun i => read32LE block (4 * i)

/-- spec 063 FR2: the last line of a quarter round, with numbers for each of its operations (see RFC 8439, 2.1). -/
theorem operations :
    (0x77777777 + 0x01234567 : UInt32) = 0x789abcde ∧ (0x01020304 ^^^ 0x789abcde : UInt32) = 0x7998bfda ∧ rotl32 0x7998bfda 7 = 0xcc5fed3c := by decide

/-- spec 063 FR2: a quarter round of four numbers (see RFC 8439, 2.1.1). -/
theorem quarter_round : quarterRound 0x11111111 0x01020304 0x9b8d6f43 0x01234567 = (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb) := by decide +kernel

/-- spec 063 FR2: a quarter round of the places 2, 7, 8 and 13 of a state (see RFC 8439, 2.2.1). -/
theorem quarter_round_of_a_state :
    let s : State := ⟨0x879531e0, 0xc5ecf37d, 0x516461b1, 0xc9a62f8a, 0x44c20ef3, 0x3390af7f, 0xd9fc690b, 0x2a5f714c, 0x53372767, 0xb00a5631, 0x974c541a, 0x359e9963, 0x5c971061, 0x3d631689, 0x2098d9d6, 0x91dbd320⟩
    let (a, b, c, d) := quarterRound s.x2 s.x7 s.x8 s.x13
    { s with x2 := a, x7 := b, x8 := c, x13 := d } = (⟨0x879531e0, 0xc5ecf37d, 0xbdb886dc, 0xc9a62f8a, 0x44c20ef3, 0x3390af7f, 0xd9fc690b, 0xcfacafd2, 0xe46bea80, 0xb00a5631, 0x974c541a, 0x359e9963, 0x5c971061, 0xccc07c79, 0x2098d9d6, 0x91dbd320⟩ : State) := by decide +kernel

/-- The key of the first examples. -/
def key : ByteArray := ofNatBE 32 0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f

/-- spec 063 FR2: the block function: the state as it is set up, after its rounds, with the first added, and as bytes (see RFC 8439, 2.3.2). -/
def block_example : Bool :=
  let nonce := ofNatBE 12 0x000000090000004a00000000
  let s := initial key 1 nonce
  let serialized := ofNatBE 64 0x10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4ed2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e
  s == ⟨0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, 0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c, 0x00000001, 0x09000000, 0x4a000000, 0x00000000⟩ &&
    afterRounds s == ⟨0x837778ab, 0xe238d763, 0xa67ae21e, 0x5950bb2f, 0xc4f2d0c7, 0xfc62bb2f, 0x8fa018fc, 0x3f5ec7b7, 0x335271c2, 0xf29489f3, 0xeabda8fc, 0x82e46ebd, 0xd19c12b4, 0xb04e16de, 0x9e83d0cb, 0x4e3c50a2⟩ &&
    wordsIn (block key 1 nonce) == wordsOf ⟨0xe4e7f110, 0x15593bd1, 0x1fdd0f50, 0xc47120a3, 0xc7f4d1c7, 0x0368c033, 0x9aaa2204, 0x4e6cd4c3, 0x466482d2, 0x09aa9f07, 0x05d7c214, 0xa2028bd9, 0xd19c12b5, 0xb94e16de, 0xe883d0cb, 0x4e3c50a2⟩ && block key 1 nonce == serialized
#guard block_example

/-- spec 063 FR2: two blocks of the cipher: their states before and after, the key stream, the plaintext and the ciphertext (see RFC 8439, 2.4.2). -/
def cipher_example : Bool :=
  let nonce := ofNatBE 12 0x000000000000004a00000000
  let plaintext := ofNatBE 114 0x4c616469657320616e642047656e746c656d656e206f662074686520636c617373206f66202739393a204966204920636f756c64206f6666657220796f75206f6e6c79206f6e652074697020666f7220746865206675747572652c2073756e73637265656e20776f756c642062652069742e
  let ciphertext := ofNatBE 114 0x6e2e359a2568f98041ba0728dd0d6981e97e7aec1d4360c20a27afccfd9fae0bf91b65c5524733ab8f593dabcd62b3571639d624e65152ab8f530c359f0861d807ca0dbf500d6a6156a38e088a22b65e52bc514d16ccf806818ce91ab77937365af90bbf74a35be6b40b8eedf2785e42874d
  let stream := ofNatBE 114 0x224f51f3401bd9e12fde276fb8631ded8c131f823d2c06e27e4fcaec9ef3cf788a3b0aa372600a92b57974cded2b9334794cba40c63e34cdea212c4cf07d41b769a6749f3f630f4122cafe28ec4dc47e26d4346d70b98c73f3e9c53ac40c5945398b6eda1a832c89c167eacd901d7e2bf363
  initial key 1 nonce == ⟨0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, 0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c, 0x00000001, 0x00000000, 0x4a000000, 0x00000000⟩ &&
    initial key 2 nonce == ⟨0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, 0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c, 0x00000002, 0x00000000, 0x4a000000, 0x00000000⟩ &&
    wordsIn (block key 1 nonce) == wordsOf ⟨0xf3514f22, 0xe1d91b40, 0x6f27de2f, 0xed1d63b8, 0x821f138c, 0xe2062c3d, 0xecca4f7e, 0x78cff39e, 0xa30a3b8a, 0x920a6072, 0xcd7479b5, 0x34932bed, 0x40ba4c79, 0xcd343ec6, 0x4c2c21ea, 0xb7417df0⟩ &&
    wordsIn (block key 2 nonce) == wordsOf ⟨0x9f74a669, 0x410f633f, 0x28feca22, 0x7ec44dec, 0x6d34d426, 0x738cb970, 0x3ac5e9f3, 0x45590cc4, 0xda6e8b39, 0x892c831a, 0xcdea67c1, 0x2b7e1d90, 0x037463f3, 0xa11a2073, 0xe8bcfb88, 0xedc49139⟩ &&
    (block key 1 nonce ++ block key 2 nonce).extract 0 stream.size == stream &&
    "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.".toUTF8 == plaintext &&
    apply key 1 nonce plaintext == some ciphertext && apply key 1 nonce ciphertext == some plaintext
#guard cipher_example

/-- spec 063 FR2: Poly1305: the clamped r and s as numbers, and for each of the three blocks the accumulator, the block, their sum, its product with r and that modulo 2^130 - 5; then s is
added (see RFC 8439, 2.5.2). -/
def poly1305_example : Bool :=
  let material := ofNatBE 32 0x85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b
  let message := ofNatBE 34 0x43727970746f6772617068696320466f72756d2052657365617263682047726f7570
  let (r, s) := (toNatLE (material.extract 0 16) &&& 0x0ffffffc0ffffffc0ffffffc0fffffff, toNatLE (material.extract 16 32))
  let step (i before block sum product after : Nat) : Bool :=
    let own := message.extract (16 * i) (16 * i + 16)
    Poly1305.accumulate r message i 0 0 == before && toNatLE own == block && before + (block + 2 ^ (8 * own.size)) == sum && sum * r == product &&
      product % Poly1305.p == after && Poly1305.accumulate r message (i + 1) 0 0 == after
  "Cryptographic Forum Research Group".toUTF8 == message && s == 0x1bf54941aff6bf4afdb20dfb8a800301 && r == 0x806d5400e52447c036d555408bed685 &&
    step 0 0 0x6f4620636968706172676f7470797243 0x016f4620636968706172676f7470797243 0xb83fe991ca66800489155dcd69e8426ba2779453994ac90ed284034da565ecf 0x2c88c77849d64ae9147ddeb88e69c83fc &&
    step 1 0x2c88c77849d64ae9147ddeb88e69c83fc 0x6f7247206863726165736552206d7572 0x437febea505c820f2ad5150db0709f96e 0x21dcc992d0c659ba4036f65bb7f88562ae59b32c2b3b8f7efc8b00f78e548a26
      0x2d8adaf23b0337fa7cccfb4ea344b30de &&
    step 2 0x2d8adaf23b0337fa7cccfb4ea344b30de 0x7075 0x2d8adaf23b0337fa7cccfb4ea344ca153 0x16d8e08a0f3fe1de4fe4a15486aca7a270a29f1e6c849221e4a6798b8e45321f
      0x28d31b7caff946c77c8844335369d03a7 &&
    0x28d31b7caff946c77c8844335369d03a7 + s == 0x2a927010caf8b2bc2c6365130c11d06a8 && Poly1305.mac material message == some (ofNatBE 16 0xa8061dc1305136c6c22b8baf0c0127a9)
#guard poly1305_example

/-- spec 063 FR2: the key for Poly1305 that the block function gives: the state, the state after the rounds with the first added, and its first 32 bytes (see RFC 8439, 2.6.2). -/
def one_time_key : Bool :=
  let (key, nonce) := (ofNatBE 32 0x808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f, ofNatBE 12 0x000000000001020304050607)
  initial key 0 nonce == ⟨0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, 0x83828180, 0x87868584, 0x8b8a8988, 0x8f8e8d8c, 0x93929190, 0x97969594, 0x9b9a9998, 0x9f9e9d9c, 0x00000000, 0x00000000, 0x03020100, 0x07060504⟩ &&
    wordsIn (block key 0 nonce) == wordsOf ⟨0x8ba0d58a, 0xcc815f90, 0x27405081, 0x7194b24a, 0x37b633a8, 0xa50dfde3, 0xe2b8db08, 0x46a6d1fd, 0x7da03782, 0x9183a233, 0x148ad271, 0xb46773d1, 0x3cc1875a, 0x8607def1, 0xca5c3086, 0x7085eb87⟩ && (block key 0 nonce).extract 0 32 == ofNatBE 32 0x8ad5a08b905f81cc815040274ab29471a833b637e3fd0da508dbb8e2fdd1a646
#guard one_time_key

/-- spec 063 FR2: AEAD_CHACHA20_POLY1305: the one-time key with its states, r and s, the key stream, the ciphertext, what Poly1305 gets and the tag (see RFC 8439, 2.8.2). -/
def aead_example : Bool :=
  let key := ofNatBE 32 0x808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f
  let nonce := ofNatBE 4 0x07000000 ++ ofNatBE 8 0x4041424344454647
  let aad := ofNatBE 12 0x50515253c0c1c2c3c4c5c6c7
  let plaintext := ofNatBE 114 0x4c616469657320616e642047656e746c656d656e206f662074686520636c617373206f66202739393a204966204920636f756c64206f6666657220796f75206f6e6c79206f6e652074697020666f7220746865206675747572652c2073756e73637265656e20776f756c642062652069742e
  let ciphertext := ofNatBE 114 0xd31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b6116
  let stream := ofNatBE 114 0x9f7be95d01fd40ba15e28ffb36810aaec1c0883f09016ededd8ad087558203a54e9ecb38ac8e5e2bb8dab20ffadb52e87504b26ebe696d4f60a485cf11b81b59fcb1c45f4219eeacec6adec34e6669788edb41c49ca301e127e0acab3b44b9cf5c86bb95e06b0df2901ab645e4abe6221538
  let oneTimeKey := ofNatBE 32 0x7bac2b252db447af09b67a55a4e955840ae1d6731075d9eb2a9375783ed553ff
  let construction := ofNatBE 160 0x50515253c0c1c2c3c4c5c6c700000000d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b611600000000000000000000000000000c000000000000007200000000000000
  let tag := ofNatBE 16 0x1ae10b594f09e26a7e902ecbd0600691
  initial key 0 nonce == ⟨0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, 0x83828180, 0x87868584, 0x8b8a8988, 0x8f8e8d8c, 0x93929190, 0x97969594, 0x9b9a9998, 0x9f9e9d9c, 0x00000000, 0x00000007, 0x43424140, 0x47464544⟩ &&
    wordsIn (block key 0 nonce) == wordsOf ⟨0x252bac7b, 0xaf47b42d, 0x557ab609, 0x8455e9a4, 0x73d6e10a, 0xebd97510, 0x7875932a, 0xff53d53e, 0xdecc7ea2, 0xb44ddbad, 0xe49c17d1, 0xd8430bc9, 0x8c94b7bc, 0x8b7d4b4b, 0x3927f67d, 0x1669a432⟩ &&
    (block key 0 nonce).extract 0 32 == oneTimeKey && toNatLE (oneTimeKey.extract 0 16) &&& 0x0ffffffc0ffffffc0ffffffc0fffffff == 0x455e9a4057ab6080f47b42c052bac7b && toNatLE (oneTimeKey.extract 16 32) == 0xff53d53e7875932aebd9751073d6e10a &&
    (block key 1 nonce ++ block key 2 nonce).extract 0 stream.size == stream &&
    fillTo 16 aad ++ fillTo 16 ciphertext ++ ofNatLE 8 aad.size ++ ofNatLE 8 ciphertext.size == construction && Poly1305.tag oneTimeKey construction == tag &&
    (ChaCha20Poly1305.aead key).encrypt nonce plaintext aad == some (ciphertext ++ tag) && (ChaCha20Poly1305.aead key).decrypt nonce (ciphertext ++ tag) aad == some plaintext
#guard aead_example

end Crypto.Test.Examples.ChaCha20
