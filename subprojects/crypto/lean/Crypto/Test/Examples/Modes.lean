import Crypto.Cipher.Aes
import Crypto.Cipher.Cbc
import Crypto.Cipher.Ctr

/-!
# The examples of the modes ECB, CBC and CTR

All that SP 800-38A, F.1, F.2 and F.5 show: four blocks with each size of key, encrypted and decrypted, with what goes into the cipher and what comes out of it. The numbers are the text's.
-/

namespace Crypto.Test.Examples.Modes

open Crypto

inductive Mode where
  | ecb | cbc | ctr
deriving DecidableEq

/-- What the text shows of each block, in the order of its lines: the text that goes in, the input and the output of the cipher, and the text that comes out; in CTR mode, the input and the
output first. -/
def shown (mode : Mode) (decrypts : Bool) (c : BlockCipher) (counter : Block) (text : ByteArray) : (n i : Nat) → (chain : Block) → ByteArray
  | 0, _, _ => .empty
  | n + 1, i, chain =>
    let own := Block.read text (16 * i)
    let input := match mode with
      | .ecb => own
      | .cbc => if decrypts then own else own.xor chain
      | .ctr => (List.range i).foldl (fun b _ => b.increment 128) counter
    let output := if decrypts && mode != .ctr then c.decrypt input else c.encrypt input
    let result := match mode with
      | .ecb => output
      | .cbc => if decrypts then output.xor chain else output
      | .ctr => own.xor output
    let lines := if mode = .ctr then [input, output, own, result] else [own, input, output, result]
    lines.foldl (fun all b => all ++ b.bytes) .empty ++ shown mode decrypts c counter text n (i + 1) (if decrypts then own else result)

/-- Whether that is what the text shows, and the texts that come out are those that the mode gives. -/
def shows (mode : Mode) (decrypts : Bool) (key : ByteArray) (iv blocks : Nat) : Bool :=
  let all := ofNatBE 256 blocks
  let start := Block.read (ofNatBE 16 iv) 0
  let part (which : Nat) : ByteArray := (List.range 4).foldl (fun out (i : Nat) => out ++ all.extract (64 * i + 16 * which) (64 * i + 16 * which + 16)) .empty
  let (text, result) := if mode = .ctr then (part 2, part 3) else (part 0, part 3)
  (Aes.withKey key).any fun c =>
    shown mode decrypts c start text 4 0 start == all && match mode, decrypts with
      | .ecb, _ => true
      | .cbc, false => Cbc.encrypt c start text == some result
      | .cbc, true => Cbc.decrypt c start text == some result
      | .ctr, _ => Ctr.apply c 128 start text == some result

/-- spec 063 FR2: ECB encryption with a key of 128 bits (see SP 800-38A, F.1.1). -/
def ecb_encrypt_128 : Bool := shows .ecb false (ofNatBE 16 0x2b7e151628aed2a6abf7158809cf4f3c) 0
  0x6bc1bee22e409f96e93d7e117393172a6bc1bee22e409f96e93d7e117393172a3ad77bb40d7a3660a89ecaf32466ef973ad77bb40d7a3660a89ecaf32466ef97ae2d8a571e03ac9c9eb76fac45af8e51ae2d8a571e03ac9c9eb76fac45af8e51f5d3d58503b9699de785895a96fdbaaff5d3d58503b9699de785895a96fdbaaf30c81c46a35ce411e5fbc1191a0a52ef30c81c46a35ce411e5fbc1191a0a52ef43b1cd7f598ece23881b00e3ed03068843b1cd7f598ece23881b00e3ed030688f69f2445df4f9b17ad2b417be66c3710f69f2445df4f9b17ad2b417be66c37107b0c785e27e8ad3f8223207104725dd47b0c785e27e8ad3f8223207104725dd4
#guard ecb_encrypt_128

/-- spec 063 FR2: ECB decryption with a key of 128 bits (see SP 800-38A, F.1.2). -/
def ecb_decrypt_128 : Bool := shows .ecb true (ofNatBE 16 0x2b7e151628aed2a6abf7158809cf4f3c) 0
  0x3ad77bb40d7a3660a89ecaf32466ef973ad77bb40d7a3660a89ecaf32466ef976bc1bee22e409f96e93d7e117393172a6bc1bee22e409f96e93d7e117393172af5d3d58503b9699de785895a96fdbaaff5d3d58503b9699de785895a96fdbaafae2d8a571e03ac9c9eb76fac45af8e51ae2d8a571e03ac9c9eb76fac45af8e5143b1cd7f598ece23881b00e3ed03068843b1cd7f598ece23881b00e3ed03068830c81c46a35ce411e5fbc1191a0a52ef30c81c46a35ce411e5fbc1191a0a52ef7b0c785e27e8ad3f8223207104725dd47b0c785e27e8ad3f8223207104725dd4f69f2445df4f9b17ad2b417be66c3710f69f2445df4f9b17ad2b417be66c3710
#guard ecb_decrypt_128

/-- spec 063 FR2: ECB encryption with a key of 192 bits (see SP 800-38A, F.1.3). -/
def ecb_encrypt_192 : Bool := shows .ecb false (ofNatBE 24 0x8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b) 0
  0x6bc1bee22e409f96e93d7e117393172a6bc1bee22e409f96e93d7e117393172abd334f1d6e45f25ff712a214571fa5ccbd334f1d6e45f25ff712a214571fa5ccae2d8a571e03ac9c9eb76fac45af8e51ae2d8a571e03ac9c9eb76fac45af8e51974104846d0ad3ad7734ecb3ecee4eef974104846d0ad3ad7734ecb3ecee4eef30c81c46a35ce411e5fbc1191a0a52ef30c81c46a35ce411e5fbc1191a0a52efef7afd2270e2e60adce0ba2face6444eef7afd2270e2e60adce0ba2face6444ef69f2445df4f9b17ad2b417be66c3710f69f2445df4f9b17ad2b417be66c37109a4b41ba738d6c72fb16691603c18e0e9a4b41ba738d6c72fb16691603c18e0e
#guard ecb_encrypt_192

/-- spec 063 FR2: ECB decryption with a key of 192 bits (see SP 800-38A, F.1.4). -/
def ecb_decrypt_192 : Bool := shows .ecb true (ofNatBE 24 0x8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b) 0
  0xbd334f1d6e45f25ff712a214571fa5ccbd334f1d6e45f25ff712a214571fa5cc6bc1bee22e409f96e93d7e117393172a6bc1bee22e409f96e93d7e117393172a974104846d0ad3ad7734ecb3ecee4eef974104846d0ad3ad7734ecb3ecee4eefae2d8a571e03ac9c9eb76fac45af8e51ae2d8a571e03ac9c9eb76fac45af8e51ef7afd2270e2e60adce0ba2face6444eef7afd2270e2e60adce0ba2face6444e30c81c46a35ce411e5fbc1191a0a52ef30c81c46a35ce411e5fbc1191a0a52ef9a4b41ba738d6c72fb16691603c18e0e9a4b41ba738d6c72fb16691603c18e0ef69f2445df4f9b17ad2b417be66c3710f69f2445df4f9b17ad2b417be66c3710
#guard ecb_decrypt_192

/-- spec 063 FR2: ECB encryption with a key of 256 bits (see SP 800-38A, F.1.5). -/
def ecb_encrypt_256 : Bool := shows .ecb false (ofNatBE 32 0x603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4) 0
  0x6bc1bee22e409f96e93d7e117393172a6bc1bee22e409f96e93d7e117393172af3eed1bdb5d2a03c064b5a7e3db181f8f3eed1bdb5d2a03c064b5a7e3db181f8ae2d8a571e03ac9c9eb76fac45af8e51ae2d8a571e03ac9c9eb76fac45af8e51591ccb10d410ed26dc5ba74a31362870591ccb10d410ed26dc5ba74a3136287030c81c46a35ce411e5fbc1191a0a52ef30c81c46a35ce411e5fbc1191a0a52efb6ed21b99ca6f4f9f153e7b1beafed1db6ed21b99ca6f4f9f153e7b1beafed1df69f2445df4f9b17ad2b417be66c3710f69f2445df4f9b17ad2b417be66c371023304b7a39f9f3ff067d8d8f9e24ecc723304b7a39f9f3ff067d8d8f9e24ecc7
#guard ecb_encrypt_256

/-- spec 063 FR2: ECB decryption with a key of 256 bits (see SP 800-38A, F.1.6). -/
def ecb_decrypt_256 : Bool := shows .ecb true (ofNatBE 32 0x603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4) 0
  0xf3eed1bdb5d2a03c064b5a7e3db181f8f3eed1bdb5d2a03c064b5a7e3db181f86bc1bee22e409f96e93d7e117393172a6bc1bee22e409f96e93d7e117393172a591ccb10d410ed26dc5ba74a31362870591ccb10d410ed26dc5ba74a31362870ae2d8a571e03ac9c9eb76fac45af8e51ae2d8a571e03ac9c9eb76fac45af8e51b6ed21b99ca6f4f9f153e7b1beafed1db6ed21b99ca6f4f9f153e7b1beafed1d30c81c46a35ce411e5fbc1191a0a52ef30c81c46a35ce411e5fbc1191a0a52ef23304b7a39f9f3ff067d8d8f9e24ecc723304b7a39f9f3ff067d8d8f9e24ecc7f69f2445df4f9b17ad2b417be66c3710f69f2445df4f9b17ad2b417be66c3710
#guard ecb_decrypt_256

/-- spec 063 FR2: CBC encryption with a key of 128 bits (see SP 800-38A, F.2.1). -/
def cbc_encrypt_128 : Bool := shows .cbc false (ofNatBE 16 0x2b7e151628aed2a6abf7158809cf4f3c) 0x000102030405060708090a0b0c0d0e0f
  0x6bc1bee22e409f96e93d7e117393172a6bc0bce12a459991e134741a7f9e19257649abac8119b246cee98e9b12e9197d7649abac8119b246cee98e9b12e9197dae2d8a571e03ac9c9eb76fac45af8e51d86421fb9f1a1eda505ee1375746972c5086cb9b507219ee95db113a917678b25086cb9b507219ee95db113a917678b230c81c46a35ce411e5fbc1191a0a52ef604ed7ddf32efdff7020d0238b7c2a5d73bed6b8e3c1743b7116e69e2222951673bed6b8e3c1743b7116e69e22229516f69f2445df4f9b17ad2b417be66c37108521f2fd3c8eef2cdc3da7e5c44ea2063ff1caa1681fac09120eca307586e1a73ff1caa1681fac09120eca307586e1a7
#guard cbc_encrypt_128

/-- spec 063 FR2: CBC decryption with a key of 128 bits (see SP 800-38A, F.2.2). -/
def cbc_decrypt_128 : Bool := shows .cbc true (ofNatBE 16 0x2b7e151628aed2a6abf7158809cf4f3c) 0x000102030405060708090a0b0c0d0e0f
  0x7649abac8119b246cee98e9b12e9197d7649abac8119b246cee98e9b12e9197d6bc0bce12a459991e134741a7f9e19256bc1bee22e409f96e93d7e117393172a5086cb9b507219ee95db113a917678b25086cb9b507219ee95db113a917678b2d86421fb9f1a1eda505ee1375746972cae2d8a571e03ac9c9eb76fac45af8e5173bed6b8e3c1743b7116e69e2222951673bed6b8e3c1743b7116e69e22229516604ed7ddf32efdff7020d0238b7c2a5d30c81c46a35ce411e5fbc1191a0a52ef3ff1caa1681fac09120eca307586e1a73ff1caa1681fac09120eca307586e1a78521f2fd3c8eef2cdc3da7e5c44ea206f69f2445df4f9b17ad2b417be66c3710
#guard cbc_decrypt_128

/-- spec 063 FR2: CBC encryption with a key of 192 bits (see SP 800-38A, F.2.3). -/
def cbc_encrypt_192 : Bool := shows .cbc false (ofNatBE 24 0x8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b) 0x000102030405060708090a0b0c0d0e0f
  0x6bc1bee22e409f96e93d7e117393172a6bc0bce12a459991e134741a7f9e19254f021db243bc633d7178183a9fa071e84f021db243bc633d7178183a9fa071e8ae2d8a571e03ac9c9eb76fac45af8e51e12f97e55dbfcfa1efcf7796da0fffb9b4d9ada9ad7dedf4e5e738763f69145ab4d9ada9ad7dedf4e5e738763f69145a30c81c46a35ce411e5fbc1191a0a52ef8411b1ef0e2109e5001cf96f256346b5571b242012fb7ae07fa9baac3df102e0571b242012fb7ae07fa9baac3df102e0f69f2445df4f9b17ad2b417be66c3710a1840065cdb4e1f7d282fbd7db9d35f008b0e27988598881d920a9e64f5615cd08b0e27988598881d920a9e64f5615cd
#guard cbc_encrypt_192

/-- spec 063 FR2: CBC decryption with a key of 192 bits (see SP 800-38A, F.2.4). -/
def cbc_decrypt_192 : Bool := shows .cbc true (ofNatBE 24 0x8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b) 0x000102030405060708090a0b0c0d0e0f
  0x4f021db243bc633d7178183a9fa071e84f021db243bc633d7178183a9fa071e86bc0bce12a459991e134741a7f9e19256bc1bee22e409f96e93d7e117393172ab4d9ada9ad7dedf4e5e738763f69145ab4d9ada9ad7dedf4e5e738763f69145ae12f97e55dbfcfa1efcf7796da0fffb9ae2d8a571e03ac9c9eb76fac45af8e51571b242012fb7ae07fa9baac3df102e0571b242012fb7ae07fa9baac3df102e08411b1ef0e2109e5001cf96f256346b530c81c46a35ce411e5fbc1191a0a52ef08b0e27988598881d920a9e64f5615cd08b0e27988598881d920a9e64f5615cda1840065cdb4e1f7d282fbd7db9d35f0f69f2445df4f9b17ad2b417be66c3710
#guard cbc_decrypt_192

/-- spec 063 FR2: CBC encryption with a key of 256 bits (see SP 800-38A, F.2.5). -/
def cbc_encrypt_256 : Bool := shows .cbc false (ofNatBE 32 0x603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4) 0x000102030405060708090a0b0c0d0e0f
  0x6bc1bee22e409f96e93d7e117393172a6bc0bce12a459991e134741a7f9e1925f58c4c04d6e5f1ba779eabfb5f7bfbd6f58c4c04d6e5f1ba779eabfb5f7bfbd6ae2d8a571e03ac9c9eb76fac45af8e515ba1c653c8e65d26e929c4571ad475879cfc4e967edb808d679f777bc6702c7d9cfc4e967edb808d679f777bc6702c7d30c81c46a35ce411e5fbc1191a0a52efac3452d0dd87649c8264b662dc7a7e9239f23369a9d9bacfa530e2630423146139f23369a9d9bacfa530e26304231461f69f2445df4f9b17ad2b417be66c3710cf6d172c769621d8081ba318e24f2371b2eb05e2c39be9fcda6c19078c6a9d1bb2eb05e2c39be9fcda6c19078c6a9d1b
#guard cbc_encrypt_256

/-- spec 063 FR2: CBC decryption with a key of 256 bits (see SP 800-38A, F.2.6). -/
def cbc_decrypt_256 : Bool := shows .cbc true (ofNatBE 32 0x603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4) 0x000102030405060708090a0b0c0d0e0f
  0xf58c4c04d6e5f1ba779eabfb5f7bfbd6f58c4c04d6e5f1ba779eabfb5f7bfbd66bc0bce12a459991e134741a7f9e19256bc1bee22e409f96e93d7e117393172a9cfc4e967edb808d679f777bc6702c7d9cfc4e967edb808d679f777bc6702c7d5ba1c653c8e65d26e929c4571ad47587ae2d8a571e03ac9c9eb76fac45af8e5139f23369a9d9bacfa530e2630423146139f23369a9d9bacfa530e26304231461ac3452d0dd87649c8264b662dc7a7e9230c81c46a35ce411e5fbc1191a0a52efb2eb05e2c39be9fcda6c19078c6a9d1bb2eb05e2c39be9fcda6c19078c6a9d1bcf6d172c769621d8081ba318e24f2371f69f2445df4f9b17ad2b417be66c3710
#guard cbc_decrypt_256

/-- spec 063 FR2: CTR encryption with a key of 128 bits (see SP 800-38A, F.5.1). -/
def ctr_encrypt_128 : Bool := shows .ctr false (ofNatBE 16 0x2b7e151628aed2a6abf7158809cf4f3c) 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff
  0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeffec8cdf7398607cb0f2d21675ea9ea1e46bc1bee22e409f96e93d7e117393172a874d6191b620e3261bef6864990db6cef0f1f2f3f4f5f6f7f8f9fafbfcfdff00362b7c3c6773516318a077d7fc5073aeae2d8a571e03ac9c9eb76fac45af8e519806f66b7970fdff8617187bb9fffdfff0f1f2f3f4f5f6f7f8f9fafbfcfdff016a2cc3787889374fbeb4c81b17ba6c4430c81c46a35ce411e5fbc1191a0a52ef5ae4df3edbd5d35e5b4f09020db03eabf0f1f2f3f4f5f6f7f8f9fafbfcfdff02e89c399ff0f198c6d40a31db156cabfef69f2445df4f9b17ad2b417be66c37101e031dda2fbe03d1792170a0f3009cee
#guard ctr_encrypt_128

/-- spec 063 FR2: CTR decryption with a key of 128 bits (see SP 800-38A, F.5.2). -/
def ctr_decrypt_128 : Bool := shows .ctr true (ofNatBE 16 0x2b7e151628aed2a6abf7158809cf4f3c) 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff
  0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeffec8cdf7398607cb0f2d21675ea9ea1e4874d6191b620e3261bef6864990db6ce6bc1bee22e409f96e93d7e117393172af0f1f2f3f4f5f6f7f8f9fafbfcfdff00362b7c3c6773516318a077d7fc5073ae9806f66b7970fdff8617187bb9fffdffae2d8a571e03ac9c9eb76fac45af8e51f0f1f2f3f4f5f6f7f8f9fafbfcfdff016a2cc3787889374fbeb4c81b17ba6c445ae4df3edbd5d35e5b4f09020db03eab30c81c46a35ce411e5fbc1191a0a52eff0f1f2f3f4f5f6f7f8f9fafbfcfdff02e89c399ff0f198c6d40a31db156cabfe1e031dda2fbe03d1792170a0f3009ceef69f2445df4f9b17ad2b417be66c3710
#guard ctr_decrypt_128

/-- spec 063 FR2: CTR encryption with a key of 192 bits (see SP 800-38A, F.5.3). -/
def ctr_encrypt_192 : Bool := shows .ctr false (ofNatBE 24 0x8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b) 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff
  0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff717d2dc639128334a6167a488ded79216bc1bee22e409f96e93d7e117393172a1abc932417521ca24f2b0459fe7e6e0bf0f1f2f3f4f5f6f7f8f9fafbfcfdff00a72eb3bb14a556734b7bad6ab16100c5ae2d8a571e03ac9c9eb76fac45af8e51090339ec0aa6faefd5ccc2c6f4ce8e94f0f1f2f3f4f5f6f7f8f9fafbfcfdff012efeae2d72b722613446dc7f4c2af91830c81c46a35ce411e5fbc1191a0a52ef1e36b26bd1ebc670d1bd1d665620abf7f0f1f2f3f4f5f6f7f8f9fafbfcfdff02b9e783b30dd7924ff7bc9b97beaa8740f69f2445df4f9b17ad2b417be66c37104f78a7f6d29809585a97daec58c6b050
#guard ctr_encrypt_192

/-- spec 063 FR2: CTR decryption with a key of 192 bits (see SP 800-38A, F.5.4). -/
def ctr_decrypt_192 : Bool := shows .ctr true (ofNatBE 24 0x8e73b0f7da0e6452c810f32b809079e562f8ead2522c6b7b) 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff
  0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff717d2dc639128334a6167a488ded79211abc932417521ca24f2b0459fe7e6e0b6bc1bee22e409f96e93d7e117393172af0f1f2f3f4f5f6f7f8f9fafbfcfdff00a72eb3bb14a556734b7bad6ab16100c5090339ec0aa6faefd5ccc2c6f4ce8e94ae2d8a571e03ac9c9eb76fac45af8e51f0f1f2f3f4f5f6f7f8f9fafbfcfdff012efeae2d72b722613446dc7f4c2af9181e36b26bd1ebc670d1bd1d665620abf730c81c46a35ce411e5fbc1191a0a52eff0f1f2f3f4f5f6f7f8f9fafbfcfdff02b9e783b30dd7924ff7bc9b97beaa87404f78a7f6d29809585a97daec58c6b050f69f2445df4f9b17ad2b417be66c3710
#guard ctr_decrypt_192

/-- spec 063 FR2: CTR encryption with a key of 256 bits (see SP 800-38A, F.5.5). -/
def ctr_encrypt_256 : Bool := shows .ctr false (ofNatBE 32 0x603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4) 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff
  0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff0bdf7df1591716335e9a8b15c860c5026bc1bee22e409f96e93d7e117393172a601ec313775789a5b7a7f504bbf3d228f0f1f2f3f4f5f6f7f8f9fafbfcfdff005a6e699d536119065433863c8f657b94ae2d8a571e03ac9c9eb76fac45af8e51f443e3ca4d62b59aca84e990cacaf5c5f0f1f2f3f4f5f6f7f8f9fafbfcfdff011bc12c9c01610d5d0d8bd6a3378eca6230c81c46a35ce411e5fbc1191a0a52ef2b0930daa23de94ce87017ba2d84988df0f1f2f3f4f5f6f7f8f9fafbfcfdff022956e1c8693536b1bee99c73a31576b6f69f2445df4f9b17ad2b417be66c3710dfc9c58db67aada613c2dd08457941a6
#guard ctr_encrypt_256

/-- spec 063 FR2: CTR decryption with a key of 256 bits (see SP 800-38A, F.5.6). -/
def ctr_decrypt_256 : Bool := shows .ctr true (ofNatBE 32 0x603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4) 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff
  0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff0bdf7df1591716335e9a8b15c860c502601ec313775789a5b7a7f504bbf3d2286bc1bee22e409f96e93d7e117393172af0f1f2f3f4f5f6f7f8f9fafbfcfdff005a6e699d536119065433863c8f657b94f443e3ca4d62b59aca84e990cacaf5c5ae2d8a571e03ac9c9eb76fac45af8e51f0f1f2f3f4f5f6f7f8f9fafbfcfdff011bc12c9c01610d5d0d8bd6a3378eca622b0930daa23de94ce87017ba2d84988d30c81c46a35ce411e5fbc1191a0a52eff0f1f2f3f4f5f6f7f8f9fafbfcfdff022956e1c8693536b1bee99c73a31576b6dfc9c58db67aada613c2dd08457941a6f69f2445df4f9b17ad2b417be66c3710
#guard ctr_decrypt_256

end Crypto.Test.Examples.Modes
