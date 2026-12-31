-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 10.5 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 10.5. -/
def default_partition_probs : Table where
  name := "default_partition_probs"
  «section» := "10.5"
  sizes := [.name "PARTITION_CONTEXTS", .between .minus (.name "PARTITION_TYPES") (.num 1)]
  values := .numbers [16, 3] 8 (6) [
    0x104061a34260a42181cd806080b13492e39143e3534ab21212f2c5d4c4d23565143a86c6273707f8e99398d8774c1]

/-- Vp9 10.5. -/
def default_y_mode_probs : Table where
  name := "default_y_mode_probs"
  «section» := "10.5"
  sizes := [.name "BLOCK_SIZE_GROUPS", .between .minus (.name "INTRA_MODES") (.num 1)]
  values := .numbers [4, 9] 8 (18) [
    0xb434e67e6b01475cb1c112eafde9e013e9b3c161bb2c793003272502117b0907e000e2f]

/-- Vp9 10.5. -/
def default_uv_mode_probs : Table where
  name := "default_uv_mode_probs"
  «section» := "10.5"
  sizes := [.name "INTRA_MODES", .between .minus (.name "INTRA_MODES") (.num 1)]
  values := .numbers [10, 9] 8 (5) [
    0x509e1109a3bb951b00518c391c4e45ad35004b932c15936a9725004e5c3f2b86ab7e27005c5b100899eec714013e72701d55869695072b62311779cbab470273,
    0x783e0e62bbb0661060737920757f6f3b024844180e8fd3971b00]

/-- Vp9 10.5. -/
def default_skip_prob : Table where
  name := "default_skip_prob"
  «section» := "10.5"
  sizes := [.name "SKIP_CONTEXTS"]
  values := .numbers [3] 8 (64) [
    0x4080]

/-- Vp9 10.5. -/
def default_is_inter_prob : Table where
  name := "default_is_inter_prob"
  «section» := "10.5"
  sizes := [.name "IS_INTER_CONTEXTS"]
  values := .numbers [4] 8 (9) [
    0xd8b25d00]

/-- Vp9 10.5. -/
def default_comp_mode_prob : Table where
  name := "default_comp_mode_prob"
  «section» := "10.5"
  sizes := [.name "COMP_MODE_CONTEXTS"]
  values := .numbers [5] 8 (41) [
    0x374e8ec6]

/-- Vp9 10.5. -/
def default_comp_ref_prob : Table where
  name := "default_comp_ref_prob"
  «section» := "10.5"
  sizes := [.name "REF_CONTEXTS"]
  values := .numbers [5] 8 (50) [
    0xb0ab494c00]

/-- Vp9 10.5. -/
def default_single_ref_prob : Table where
  name := "default_single_ref_prob"
  «section» := "10.5"
  sizes := [.name "REF_CONTEXTS", .num 2]
  values := .numbers [5, 2] 8 (16) [
    0xe7de9a9c7e7e3a3d0011]

/-- Vp9 10.5. -/
def default_mv_sign_prob : Table where
  name := "default_mv_sign_prob"
  «section» := "10.5"
  sizes := [.num 2]
  values := .numbers [2] 1 (128) [
    0x0]

/-- Vp9 10.5. -/
def default_mv_bits_prob : Table where
  name := "default_mv_bits_prob"
  «section» := "10.5"
  sizes := [.num 2, .name "MV_OFFSET_BITS"]
  values := .numbers [2, 10] 7 (136) [
    0xd18b15870a0c0c0803462c561c283030200]

/-- Vp9 10.5. -/
def default_mv_class0_bit_prob : Table where
  name := "default_mv_class0_bit_prob"
  «section» := "10.5"
  sizes := [.num 2]
  values := .numbers [2] 4 (208) [
    0x8]

/-- Vp9 10.5. -/
def default_tx_probs : Table where
  name := "default_tx_probs"
  «section» := "10.5"
  sizes := [.name "TX_SIZES", .name "TX_SIZE_CONTEXTS", .between .minus (.name "TX_SIZES") (.num 1)]
  values := .numbers [4, 2, 3] 8 (0) [
    0xd340525880300650f009814000042000064000000000000]

/-- Vp9 10.5. -/
def default_inter_mode_probs : Table where
  name := "default_inter_mode_probs"
  «section» := "10.5"
  sizes := [.name "INTER_MODE_CONTEXTS", .between .minus (.name "INTER_MODES") (.num 1)]
  values := .numbers [7, 3] 8 (2) [
    0x1c1b171d4f0f2c3e06405c053da405538f0520ab00]

/-- Vp9 10.5. -/
def default_interp_filter_probs : Table where
  name := "default_interp_filter_probs"
  «section» := "10.5"
  sizes := [.name "INTERP_FILTER_CONTEXTS", .between .minus (.name "SWITCHABLE_FILTERS") (.num 1)]
  values := .numbers [4, 2] 8 (3) [
    0x8d92001ffc219fe8]

/-- Vp9 10.5. -/
def default_mv_joint_probs : Table where
  name := "default_mv_joint_probs"
  «section» := "10.5"
  sizes := [.num 3]
  values := .numbers [3] 7 (32) [
    0x101000]

/-- Vp9 10.5. -/
def default_mv_class_probs : Table where
  name := "default_mv_class_probs"
  «section» := "10.5"
  sizes := [.num 2, .between .minus (.name "MV_CLASSES") (.num 1)]
  values := .numbers [2, 10] 7 (128) [
    0xa11a34060c10300163ac68d018405100860]

/-- Vp9 10.5. -/
def default_mv_class0_fr_probs : Table where
  name := "default_mv_class0_fr_probs"
  «section» := "10.5"
  sizes := [.num 2, .name "CLASS0_SIZE", .num 3]
  values := .numbers [2, 2, 3] 7 (64) [
    0xc100081000304002040]

/-- Vp9 10.5. -/
def default_mv_class0_hp_prob : Table where
  name := "default_mv_class0_hp_prob"
  «section» := "10.5"
  sizes := [.num 2]
  values := .numbers [2] 1 (160) [
    0x0]

/-- Vp9 10.5. -/
def default_mv_fr_probs : Table where
  name := "default_mv_fr_probs"
  «section» := "10.5"
  sizes := [.num 2, .num 3]
  values := .numbers [2, 3] 6 (64) [
    0x20000800]

/-- Vp9 10.5. -/
def default_mv_hp_prob : Table where
  name := "default_mv_hp_prob"
  «section» := "10.5"
  sizes := [.num 2]
  values := .numbers [2] 1 (128) [
    0x0]

/-- Vp9 10.5. -/
def default_coef_probs : Table where
  name := "default_coef_probs"
  «section» := "10.5"
  sizes := [.name "TX_SIZES", .name "BLOCK_TYPES", .name "REF_TYPES", .name "COEF_BANDS", .name "PREV_COEF_CONTEXTS", .name "UNCONSTRAINED_NODES"]
  values := .numbers [4, 2, 2, 6, 6, 3] 8 (0) [
    0x69f5b0fc97a2add8e452f1c015f3a037f4b079d5b0dbb721dc984282013014c2c027242088c52119f6323a96b1f000000000000000000472a08883154b71dc3,
    0x941d0000000000000000009b6319cc757ce26bbf1f0c03511e0c7c281da3303ad43977e9399c1d0f014b2702723b069a5211cc7543e494661f11014d2a017943,
    0x6938039b530bcf7233e88872221201472601724201975804c67e17dc9f3b1a0d013c2001693a01905203c17b1bd597292111014527017644029d5d08c27e25d2,
    0x5ae6a3591c10015731029b5715c06f31d88368dd895500000000000000000089412abc3f84dc31d62a10034c190c72241ca6313dd73979ea4195221101412101,
    0x220c882c1eb63a42e3467ef14f8d2512014b24017a3a04af5811e07c42f0927c261301552d01874804b3610fde8537eda76c211101512a0287460ab7641ddc89,
    0xe08d2fefa7632714014f2901834802b1670ade9144eda753392101633803955709bf7519e0925eec9e52000000000000000000c06d2eeb6f8ff963e52f140260,
    0x381f06852934bb227d3d170869260e892c1fb83a45e7488cf44e9d3415015429017c3d03b15d11e48147f3917f2f1601552c01854902b2680a,
    0x6503c9910cd9b01d180e014529016f4301945d02b9830ac8a3172d1c01523301724902916006af7f11b99a1f1d13013f2901654308805717936633996d250000,
    0x3925015f3d028d5a05b1750ece9540dbac21000000000000000000905a12d86a6cf569ca1d1501453001764e03a76d06d79a19e9c039170e013f27016f45019c,
    0x19a6003cc8f14e3c039160c01371f01643a018f5601c68e07e0ba20140c01371f01643a01915701c68d08ddb51e150c01392101683c01945901c68c0bdcb321,
    0xb9402a1801593302854c06ad660fd18d2cd9ac47190f01543204905413b26b31cb786acb814a00000000000000000069301da92f71d723d4201301452a017044,
    0xb5632aeb6890fb56e1221201492a017c4602b16b07e09c1eeecc411e0f01452601784301ae6905dd9d19ebc4411e1201512e01834a03af6708d8941fe7,
    0x15eebe3e1d1101492a017f4b01ac6b02de9f1bf0b9491c11014c2c01804a01ab6a03dd9b1eefb74b5435027b4d06a2670cc8881de5a570efaf55000000000000,
    0x210156360a6c431b7c4b397f4b320000000000000000001e10015f1e05991b07291701502e01814c01b47104e2a11bf0c73d2012014728017a4801ac6b02de9f,
    0xcc9603e3c70f170e01361f015633017d4e01ab7b06b9a212170e01331f01513201754b029a700da390171b11013c2601593b027a5307946c1a977d2b120c0134,
    0x13c2401653c01905802be830cd3b0233424016a480598650eb57b1fc79968cfa629000000000000000000693403c43b13f03713140b01351e015f3701925b01,
    0x2b169c2f60d91dd3180d013820016339018f5601c08902d8c40d140b01311c015b35018b5401c08704d7be14140c01351e016038018e5601bf8608d5b71c1c10,
    0x1b1001412601663e01925d04c48c1ed3ba391d1201462c016d450396620ac0842acba1471c12014c310280500fa4662eba746fc1784e00000000000000000057,
    0x25cc8e3fdea1b3e8a3640000000000000000008c342bdc2f92f81de91c10013e2401683c01975e01cf9b05e5db1a1a0f013e24016239018e5801c4910ed9c72f,
    0xd0101a0e014227017041019b5e01cc9308e3c2281d0e014628017444019f6102cf9414e6bb411e12014d2d01794703a46407d19220e6b55561441289591aae71,
    0x553b05795210986d259a7f32100a013720025e340c74421a804c29804b250000000000000000001d11015022078c26111f11014a2901754301a06201cf9703e4,
    0x1deb2924110b012d1b014f3001805301c29602dfde0a120b01311e014e3001744a01a97c09bcaf1e110b012d1b01482c017047029d6e11a78e28140d01362301,
    0x24016138018c5602c78d17dfca481e1201412601673c01925a05c88b24dfbe553d310a785317a87139c3876ed7a2b1dea5550000000000000000006f1b0ac124,
    0xad685fac6a2f00000000000000000047260a7b253dc915b5170e013822016139018b5401b88401d4eb0f160d013d23016339018d5601c8910de1da371b10013d,
    0x12c1a015335018e6001cc9411dfba31100a01321f01613d01925d03c28218d29937130c01412c02734b129a661cbd822cc7933e171101513204834d129f5d2a,
    0x6809db9e2ef2c56f895a37ba8042dc9e68eab1b0f3bfeaf7ba7e000000000000000000a21119de1152f70dc5170e01311d015332017c4e01b48802d4d90d110b,
    0x61001433301795401a67301d9b408f0f32b4f3c014d3701864f01b47302e7b11ff6dc54662b016632017c4f01a26d03e0a827f5d0685b1101502c017d4102ab]

end Codecs.Vp9
