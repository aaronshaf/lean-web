import Crypto.Curve.Ed25519
import Crypto.Curve.X25519
import Crypto.Curve.X448

/-!
# The examples of X25519 and X448

The examples of both functions (see RFC 7748, 5.2): each scalar and coordinate also as a number, and the functions called again and again on their own results. After 1,000,000 times, which the text has too, nothing is
compared here: that takes minutes. `Test/X25519.lean` and `Test/X448.lean` have the kernel compute the results.
-/

namespace Crypto.Test.Examples.X25519

open Crypto

/-- Whether a function gives a result, with the scalar and the coordinate that the text decodes. -/
def gives (derive : ByteArray → ByteArray → Option ByteArray) (decodeScalar decodeU : ByteArray → Nat) (size scalar scalarNumber u uNumber result : Nat) : Bool :=
  decodeScalar (ofNatBE size scalar) == scalarNumber && decodeU (ofNatBE size u) == uNumber && derive (ofNatBE size scalar) (ofNatBE size u) == some (ofNatBE size result)

/-- spec 063 FR3: the first vector of X25519 (see RFC 7748, 5.2). -/
def x25519_1 : Bool := gives X25519.derive X25519.decodeScalar X25519.decodeU 32
  0xa546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4 31029842492115040904895560451863089656472772604678260265531221036453811406496
  0xe6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c 34426434033919594451155107781188821651316167215306631574996226621102155684838
  0xc3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552
#guard x25519_1

/-- spec 063 FR3: the second vector of X25519 (see RFC 7748, 5.2). -/
def x25519_2 : Bool := gives X25519.derive X25519.decodeScalar X25519.decodeU 32
  0x4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d 35156891815674817266734212754503633747128614016119564763269015315466259359304
  0xe5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493 8883857351183929894090759386610649319417338800022198945255395922347792736741
  0x95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957
#guard x25519_2

/-- spec 063 FR3: the first vector of X448 (see RFC 7748, 5.2). -/
def x448_1 : Bool := gives X448.derive X448.decodeScalar X448.decodeU 56
  0x3d262fddf9ec8e88495266fea19a34d28882acef045104d0d1aae121700a779c984c24f8cdd78fbff44943eba368f54b29259a4f1c600ad3 599189175373896402783756016145213256157230856085026129926891459468622403380588640249457727683869421921443004045221642549886377526240828
  0x06fce640fa3487bfda5f6cf2d5263f8aad88334cbd07437f020f08f9814dc031ddbdc38c19c6da2583fa5429db94ada18aa7a7fb4ef8a086 382239910814107330116229961234899377031416365240571325148346555922438025162094455820962429142971339584360034337310079791515452463053830
  0xce3e4ff95a60dc6697da1db1d85e6afbdf79b50a2412d7546d5f239fe14fbaadeb445fc66a01b0779d98223961111e21766282f73dd96b6f
#guard x448_1

/-- spec 063 FR3: the second vector of X448 (see RFC 7748, 5.2). -/
def x448_2 : Bool := gives X448.derive X448.decodeScalar X448.decodeU 56
  0x203d494428b8399352665ddca42f9de8fef600908e0d461cb021f8c538345dd77c3e4806e25f46d3315c44e0a5b4371282dd2c8d5be3095f 633254335906970592779259481534862372382525155252028961056404001332122152890562527156973881968934311400345568203929409663925541994577184
  0x0fbcc2f993cd56d3305b0b7d9e55d4c1a8fb5dbb52f8e9a1e9b6201b165d015894e56c4d3570bee52fe205e28a78b91cdfbde71ce8d157db 622761797758325444462922068431234180649590390024811299761625153767228042600197997696167956134770744996690267634159427999832340166786063
  0x884a02576239ff7a2f2f63b2db6a9ff37047ac13568e1e30fe63c4a7ad1b3ee3a5700df34321d62077e63633c575c1c954514e99da7c179d
#guard x448_2

/-- spec 063 FR3: the numbers of curve25519 and of edwards25519 as RFC 7748 prints them: p, (A - 2) / 4, the order of the group and the base points (see RFC 7748, 4.1). -/
theorem edwards25519_values :
    X25519.p = 2 ^ 255 - 19 ∧ X25519.p = 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed ∧ 4 * X25519.a24 + 2 = 486662 ∧ X25519.basePoint = ofNatLE 32 9 ∧ Ed25519.p = 2 ^ 255 - 19 ∧
      Ed25519.d.val = 37095705934669439343138083508754565189542113879843219016388785533085940283555 ∧ Ed25519.L = 2 ^ 252 + 0x14def9dea2f79cd65812631a5cf5d3ed ∧
      Ed25519.B.x.val = 15112221349535400772501151409588531511454012693041857206046113283949847762202 ∧
      Ed25519.B.y.val = 46316835694926478169428394003475163141307993866256225615783033603165251855960 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- spec 063 FR3: the numbers of curve448: p, (A - 2) / 4 and the base point (see RFC 7748, 4.2). -/
theorem curve448_values :
    X448.p = 2 ^ 448 - 2 ^ 224 - 1 ∧ X448.p = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff ∧
      4 * X448.a24 + 2 = 156326 ∧ X448.basePoint = ofNatLE 56 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- What is left in k after so many calls, where k and u begin as the base point and u is the k before. -/
def iterated (derive : ByteArray → ByteArray → Option ByteArray) (base : ByteArray) (times : Nat) : ByteArray :=
  ((List.range times).foldl (fun (k, u) _ => ((derive k u).getD .empty, k)) (base, base)).1

/-- spec 063 FR3: X25519 called once and 1,000 times (see RFC 7748, 5.2). -/
def x25519_iterated : Bool :=
  X25519.basePoint == ofNatBE 32 0x0900000000000000000000000000000000000000000000000000000000000000 &&
    iterated X25519.derive X25519.basePoint 1 == ofNatBE 32 0x422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079 &&
    iterated X25519.derive X25519.basePoint 1000 == ofNatBE 32 0x684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51
#guard x25519_iterated

/-- spec 063 FR3: X448 called once and 1,000 times (see RFC 7748, 5.2). -/
def x448_iterated : Bool :=
  X448.basePoint == ofNatBE 56 0x0500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 &&
    iterated X448.derive X448.basePoint 1 == ofNatBE 56 0x3f482c8a9f19b01e6c46ee9711d9dc14fd4bf67af30765c2ae2b846a4d23a8cd0db897086239492caf350b51f833868b9bc2b3bca9cf4113 &&
    iterated X448.derive X448.basePoint 1000 == ofNatBE 56 0xaa3b4749d55b9daf1e5b00288826c467274ce3ebbdd5c17b975e09d4af6c67cf10d087202db88286e2b79fceea3ec353ef54faa26e219f38
#guard x448_iterated

end Crypto.Test.Examples.X25519
