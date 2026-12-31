import Crypto.Curve.X448

/-!
# Examples of X448

RFC 7748's examples, and a case on each side of each limit. Wycheproof's and NIST's vectors run in the suites
`crypto/wycheproof` and `crypto/acvp`.
-/

namespace Crypto.Test.X448

open Crypto

/-- Bytes from their digits, as the text prints them. -/
def of (digits : Nat) : ByteArray := ofNatBE 56 digits

/-- spec 063 FR3: the two vectors of X448 and the first step of the iteration, from k = u = 5 (see RFC 7748, 5.2). -/
def x448_vectors : Bool :=
  X448.derive
      (of 0x3d262fddf9ec8e88495266fea19a34d28882acef045104d0d1aae121700a779c984c24f8cdd78fbff44943eba368f54b29259a4f1c600ad3)
      (of 0x06fce640fa3487bfda5f6cf2d5263f8aad88334cbd07437f020f08f9814dc031ddbdc38c19c6da2583fa5429db94ada18aa7a7fb4ef8a086) ==
    some (of 0xce3e4ff95a60dc6697da1db1d85e6afbdf79b50a2412d7546d5f239fe14fbaadeb445fc66a01b0779d98223961111e21766282f73dd96b6f) &&
  X448.derive
      (of 0x203d494428b8399352665ddca42f9de8fef600908e0d461cb021f8c538345dd77c3e4806e25f46d3315c44e0a5b4371282dd2c8d5be3095f)
      (of 0x0fbcc2f993cd56d3305b0b7d9e55d4c1a8fb5dbb52f8e9a1e9b6201b165d015894e56c4d3570bee52fe205e28a78b91cdfbde71ce8d157db) ==
    some (of 0x884a02576239ff7a2f2f63b2db6a9ff37047ac13568e1e30fe63c4a7ad1b3ee3a5700df34321d62077e63633c575c1c954514e99da7c179d) &&
  X448.derive X448.basePoint X448.basePoint ==
    some (of 0x3f482c8a9f19b01e6c46ee9711d9dc14fd4bf67af30765c2ae2b846a4d23a8cd0db897086239492caf350b51f833868b9bc2b3bca9cf4113)

#guard x448_vectors

/-- Alice's and Bob's private keys, and their public keys (RFC 7748, 6.2). -/
def alice : ByteArray :=
  of 0x9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28dd9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b
def bob : ByteArray :=
  of 0x1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d
def alicePublic : ByteArray :=
  of 0x9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0
def bobPublic : ByteArray :=
  of 0x3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b43027d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609
def shared : ByteArray :=
  of 0x07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282bb60c0b56fd2464c335543936521c24403085d59a449a5037514a879d

/-- spec 063 FR3: Diffie-Hellman with X448, both ways (RFC 7748, 6.2). -/
def x448_diffie_hellman : Bool :=
  X448.derive alice X448.basePoint == some alicePublic && X448.derive bob X448.basePoint == some bobPublic &&
    X448.derive alice bobPublic == some shared && X448.derive bob alicePublic == some shared

#guard x448_diffie_hellman

/-- spec 063 FR15: X448 takes 56 bytes for each of its inputs, a coordinate that is not below p is taken modulo p, and with u =
0 the result is all zeros (RFC 7748, 5 and 6.2). -/
def x448_limits : Bool :=
  (X448.derive (zeros 55) X448.basePoint).isNone && (X448.derive alice (zeros 57)).isNone &&
    X448.derive alice (zeros 56) == some (zeros 56) && X448.derive alice (ofNatLE 56 (X448.p + 5)) == some alicePublic

#guard x448_limits

end Crypto.Test.X448
