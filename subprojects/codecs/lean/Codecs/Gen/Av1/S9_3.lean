-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 9.3 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 9.3. -/
def Mi_Width_Log2 : Table where
  name := "Mi_Width_Log2"
  «section» := "9.3"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [22] 3 (0) [
    0x22650b648db491240]

/-- Av1 9.3. -/
def Mi_Height_Log2 : Table where
  name := "Mi_Height_Log2"
  «section» := "9.3"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [22] 3 (0) [
    0x142c2b2c71a68a208]

/-- Av1 9.3. -/
def Num_4x4_Blocks_Wide : Table where
  name := "Num_4x4_Blocks_Wide"
  «section» := "9.3"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [22] 5 (1) [
    0x1e338460ffdef79ce718c6108400]

/-- Av1 9.3. -/
def Num_4x4_Blocks_High : Table where
  name := "Num_4x4_Blocks_High"
  «section» := "9.3"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [22] 5 (1) [
    0x6f09c03fbfef3bce338c2308020]

/-- Av1 9.3. -/
def Size_Group : Table where
  name := "Size_Group"
  «section» := "9.3"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [22] 2 (0) [
    0xa50fffea540]

/-- Av1 9.3. -/
def Max_Tx_Size_Rect : Table where
  name := "Max_Tx_Size_Rect"
  «section» := "9.3"
  sizes := [.name "BLOCK_SIZES"]
  values := .written (.list [.name "TX_4X4", .name "TX_4X8", .name "TX_8X4", .name "TX_8X8", .name "TX_8X16", .name "TX_16X8", .name "TX_16X16", .name "TX_16X32", .name "TX_32X16", .name "TX_32X32", .name "TX_32X64", .name "TX_64X32", .name "TX_64X64", .name "TX_64X64", .name "TX_64X64", .name "TX_64X64", .name "TX_4X16", .name "TX_16X4", .name "TX_8X32", .name "TX_32X8", .name "TX_16X64", .name "TX_64X16"])

/-- Av1 9.3. -/
def Partition_Subsize : Table where
  name := "Partition_Subsize"
  «section» := "9.3"
  sizes := [.num 10, .name "BLOCK_SIZES"]
  values := .written (.list [.list [.name "BLOCK_4X4", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_8X8", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_16X16", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_32X32", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_64X64", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_128X128", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_8X4", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_16X8", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_32X16", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_64X32", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_128X64", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_4X8", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_8X16", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_16X32", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_32X64", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_64X128", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_4X4", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_8X8", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_16X16", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_32X32", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_64X64", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_8X4", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_16X8", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_32X16", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_64X32", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_128X64", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_8X4", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_16X8", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_32X16", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_64X32", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_128X64", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_4X8", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_8X16", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_16X32", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_32X64", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_64X128", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_4X8", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_8X16", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_16X32", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_32X64", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_64X128", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_16X4", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_32X8", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_64X16", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_4X16", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_8X32", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_16X64", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID", .name "BLOCK_INVALID"]])

/-- Av1 9.3. -/
def Split_Tx_Size : Table where
  name := "Split_Tx_Size"
  «section» := "9.3"
  sizes := [.name "TX_SIZES_ALL"]
  values := .written (.list [.name "TX_4X4", .name "TX_4X4", .name "TX_8X8", .name "TX_16X16", .name "TX_32X32", .name "TX_4X4", .name "TX_4X4", .name "TX_8X8", .name "TX_8X8", .name "TX_16X16", .name "TX_16X16", .name "TX_32X32", .name "TX_32X32", .name "TX_4X8", .name "TX_8X4", .name "TX_8X16", .name "TX_16X8", .name "TX_16X32", .name "TX_32X16"])

/-- Av1 9.3. -/
def Mode_To_Txfm : Table where
  name := "Mode_To_Txfm"
  «section» := "9.3"
  sizes := [.name "UV_INTRA_MODES_CFL_ALLOWED"]
  values := .written (.list [.name "DCT_DCT", .name "ADST_DCT", .name "DCT_ADST", .name "DCT_DCT", .name "ADST_ADST", .name "ADST_DCT", .name "DCT_ADST", .name "DCT_ADST", .name "ADST_DCT", .name "ADST_ADST", .name "ADST_DCT", .name "DCT_ADST", .name "ADST_ADST", .name "DCT_DCT"])

/-- Av1 9.3. -/
def Palette_Color_Context : Table where
  name := "Palette_Color_Context"
  «section» := "9.3"
  sizes := [.between .plus (.name "PALETTE_MAX_COLOR_CONTEXT_HASH") (.num 1)]
  values := .numbers [9] 3 (-1) [
    0x2728040]

/-- Av1 9.3. -/
def Palette_Color_Hash_Multipliers : Table where
  name := "Palette_Color_Hash_Multipliers"
  «section» := "9.3"
  sizes := [.name "PALETTE_NUM_NEIGHBORS"]
  values := .numbers [3] 1 (1) [
    0x6]

/-- Av1 9.3. -/
def Sm_Weights_Tx_4x4 : Table where
  name := "Sm_Weights_Tx_4x4"
  «section» := "9.3"
  sizes := [.num 4]
  values := .numbers [4] 8 (64) [
    0x1555bf]

/-- Av1 9.3. -/
def Sm_Weights_Tx_8x8 : Table where
  name := "Sm_Weights_Tx_8x8"
  «section» := "9.3"
  sizes := [.num 8]
  values := .numbers [8] 8 (32) [
    0x512294972a5df]

/-- Av1 9.3. -/
def Sm_Weights_Tx_16x16 : Table where
  name := "Sm_Weights_Tx_16x16"
  «section» := "9.3"
  sizes := [.num 16]
  values := .numbers [16] 8 (16) [
    0x1040a111b263444566b819ab4d1ef]

/-- Av1 9.3. -/
def Sm_Weights_Tx_32x32 : Table where
  name := "Sm_Weights_Tx_32x32"
  «section» := "9.3"
  sizes := [.num 32]
  values := .numbers [32] 8 (8) [
    0x1020406090d11151a1f252c333a424b545d67727d8995a1aebccad9e8f7]

/-- Av1 9.3. -/
def Sm_Weights_Tx_64x64 : Table where
  name := "Sm_Weights_Tx_64x64"
  «section» := "9.3"
  sizes := [.num 64]
  values := .numbers [64] 8 (4) [
    0x10102020304050608090b0c0e10121517191c1f2225282b2e3235393d4145494e52575c61666b70757b81868c92989fa5acb2b9c0c7ced6dde5ecf4fb]

/-- Av1 9.3. -/
def Mode_To_Angle : Table where
  name := "Mode_To_Angle"
  «section» := "9.3"
  sizes := [.name "INTRA_MODES"]
  values := .numbers [13] 8 (0) [
    0x43cb9d71872db45a00]

/-- Av1 9.3. -/
def Dr_Intra_Derivative : Table where
  name := "Dr_Intra_Derivative"
  «section» := "9.3"
  sizes := [.num 90]
  values := .numbers [90] 10 (0) [
    0x8c0000028000000002d000000cc000003900000100000004700000140000005a0000000066000001d000000840000025c00000b20000035c000011100000000005d0000022300000ffc0000000,
    0xc00000070000002c00000000000f0000004c00000170000006c000001f]

/-- Av1 9.3. -/
def Intra_Filter_Taps : Table where
  name := "Intra_Filter_Taps"
  «section» := "9.3"
  sizes := [.name "INTRA_FILTER_MODES", .num 8, .num 7]
  values := .numbers [5, 8, 7] 5 (-12) [
    0x332cc633828be4e735337324e726ae6324e4e1cc63248646ce6b52c9b2cd6a595632ce3b30c632c6,
    0x6119c6328c2338c632847338c631506338c6224c6338c3598c6338263b8c6314c8338c621926338c,
    0x7358c8328f72d926328f5b2cc6328ae320c6311c6320c6238c6320c4718c632086728c6308ce328c,
    0x6330265b4c6308cbb34c60d986334c1334c633407be0f739708320f72e506320f5d9ec6320b63a8f,
    0xab70d630b76b30c6130c6330d1e98c]

/-- Av1 9.3. -/
def Tx_Size_Sqr : Table where
  name := "Tx_Size_Sqr"
  «section» := "9.3"
  sizes := [.name "TX_SIZES_ALL"]
  values := .written (.list [.name "TX_4X4", .name "TX_8X8", .name "TX_16X16", .name "TX_32X32", .name "TX_64X64", .name "TX_4X4", .name "TX_4X4", .name "TX_8X8", .name "TX_8X8", .name "TX_16X16", .name "TX_16X16", .name "TX_32X32", .name "TX_32X32", .name "TX_4X4", .name "TX_4X4", .name "TX_8X8", .name "TX_8X8", .name "TX_16X16", .name "TX_16X16"])

/-- Av1 9.3. -/
def Tx_Size_Sqr_Up : Table where
  name := "Tx_Size_Sqr_Up"
  «section» := "9.3"
  sizes := [.name "TX_SIZES_ALL"]
  values := .written (.list [.name "TX_4X4", .name "TX_8X8", .name "TX_16X16", .name "TX_32X32", .name "TX_64X64", .name "TX_8X8", .name "TX_8X8", .name "TX_16X16", .name "TX_16X16", .name "TX_32X32", .name "TX_32X32", .name "TX_64X64", .name "TX_64X64", .name "TX_16X16", .name "TX_16X16", .name "TX_32X32", .name "TX_32X32", .name "TX_64X64", .name "TX_64X64"])

/-- Av1 9.3. -/
def Tx_Width : Table where
  name := "Tx_Width"
  «section» := "9.3"
  sizes := [.name "TX_SIZES_ALL"]
  values := .numbers [19] 6 (4) [
    0x3c31c10c03c71c30c10403c70c100]

/-- Av1 9.3. -/
def Tx_Height : Table where
  name := "Tx_Height"
  «section» := "9.3"
  sizes := [.name "TX_SIZES_ALL"]
  values := .numbers [19] 6 (4) [
    0xcf0470031cf0c70430013c70c100]

/-- Av1 9.3. -/
def Tx_Width_Log2 : Table where
  name := "Tx_Width_Log2"
  «section» := "9.3"
  sizes := [.name "TX_SIZES_ALL"]
  values := .numbers [19] 3 (2) [
    0x1132846d2244688]

/-- Av1 9.3. -/
def Tx_Height_Log2 : Table where
  name := "Tx_Height_Log2"
  «section» := "9.3"
  sizes := [.name "TX_SIZES_ALL"]
  values := .numbers [19] 3 (2) [
    0xa161389940c688]

/-- Av1 9.3. -/
def Wedge_Bits : Table where
  name := "Wedge_Bits"
  «section» := "9.3"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [22] 3 (0) [
    0x900000024924800]

/-- Av1 9.3. -/
def Sig_Ref_Diff_Offset : Table where
  name := "Sig_Ref_Diff_Offset"
  «section» := "9.3"
  sizes := [.num 3, .name "SIG_REF_DIFF_OFFSET_NUM", .num 2]
  values := .numbers [3, 5, 2] 3 (0) [
    0x40c2048818401202409048]

/-- Av1 9.3. -/
def Adjusted_Tx_Size : Table where
  name := "Adjusted_Tx_Size"
  «section» := "9.3"
  sizes := [.name "TX_SIZES_ALL"]
  values := .written (.list [.name "TX_4X4", .name "TX_8X8", .name "TX_16X16", .name "TX_32X32", .name "TX_32X32", .name "TX_4X8", .name "TX_8X4", .name "TX_8X16", .name "TX_16X8", .name "TX_16X32", .name "TX_32X16", .name "TX_32X32", .name "TX_32X32", .name "TX_4X16", .name "TX_16X4", .name "TX_8X32", .name "TX_32X8", .name "TX_16X32", .name "TX_32X16"])

/-- Av1 9.3. -/
def Gaussian_Sequence : Table where
  name := "Gaussian_Sequence"
  «section» := "9.3"
  sizes := [.num 2048]
  values := .numbers [2048] 12 (-1752) [
    0x75446867884c6a4ac06505fc7986d447c4b065096458cac0618408614888848964674aa44fc7e89806e45f48cc4909243c47046308c45dc76456059844c7489f861c6703fc5543446d07e8abcbb87b8a0c6f0354698784684754784624910710,
    0x5182442086bc7088083c06785886ec828a5c540b9c63895860c7b44188784746785d069c578a106b475882c8ec7ac68872469c7cc5e48685c07b87d05b47d463c6b05b469c8509383883107d03f44c88486846087cc8a89586706cc8f48646c0,
    0xa18a287ec5b81fc7389107585608345f87c06309e8684634a248205f08d088c6645407507106505105485ac80c7c871890c6e08a866c7805604347ec7646dc7142705ec9685f86148c06505808c04b483c7447e44146d83247147cc4d05b4740,
    0x9502844c87e0650af86a86d8c502f08007d85246807606f48f47c89245ac64485496c5902c45f47a85185587545bc58c7307e46ec9dca008e86f4c6c6e8a7c4506b470479c6dc7f06743d07647b88008ac6187785549b057458c5588a8968570,
    0x58c49c47c5585ac75059853c7b07f476c73876c60461088478c6008408fc3bcabc6745fc6686805f85943486d066c8845b08fc5584b44b02ec6605c884c6509604dc7a44e47d863073c80c6d45b861061c5f0be885c3d843c7549f45804884f4,
    0x9086e87e450067c67c8104648186bc66c90096c864b049187246983b878c2dc9086743e8470518428820464a7c63ca584ec7907d082c8d87007643b4584650000a6c6ec5f45145a483048873c6b06087c84d470472494c68074c9906286246d0,
    0x6942e442484498c6786346944a44b48e43643a03d0878364b706a888c3406288f05f8800488a6047cab4400880a3852454c86c9609546287783646984cc79c77455092842c56077c5f4b00acc6407306448087fc7f48587dc6748c46a44388dc,
    0x4cc348758ae87e08806f069424477c1506908b88947348788f47204289845383e886c5683f07847244c884483c87c5247685d47e83047b85287106204546f06785207487a07f06b884c8c87cc5b46e4434b9c298a5457858c89c27ca444f87dc,
    0x52cb5c3d00c06345708208004d81106084a057486c6bc588a605b07b03e071c77c714360a547148006c44a447c7905386107b85cc8205d466c3f46748684f485073c53c7c47149cc6605486f0a844dc7ec8184cc7e88ec6806dc6cca44718574,
    0x70c6047ac8e4a1464889874c6206c08e8a487e060c490aa483c5e04503787a4ad06287f499095474c27c38874c500ae84a85b822c5b074c3d04bc8e46543e87448345c03c84c08a45c869878874c7206907186f880c5d06446007506684e077c,
    0x48878c6f06d08049908b48482486dc5c01948802e8740a4c5146f87e465492c5f899844461052884c81488c22cae0800bcc6d061c79c5a47407d44e49187f083075485866c9a86e84988c44989a48cc5e0a646b0438a103685444f07e47a06e4,
    0x88843c7f03e045c66880c5a46c87f877c5fc9144a04744643b8a645d05544b896850c9e83908fc55047c7145406647a86a84308c85546f88407208a85e04547b48148f46f489c84477463c6487a88185345d87e86847cc6389ac8cc80885c614,
    0x66817c67c4947103883a88a49181009245942e85306887ac83c8609b45f83a87104d065079876c7407006b82c46c0734ae88486186f069c5e06985fc6e86b45748208d48f453c6dc86068c9546544948884e46ac92879c85882c9346147c8844,
    0xb346ac56c3eca244fc75c4dc98c5f4a187509985f08a48b0a985805fc730a8869436068069086c47c9a464459c5446286905247c492485c9cc50c68c8207504bc5a877c4d09b45445bc6705cc57475c70072072c69c6a870864c70c8447a04e8,
    0x3f8a345245144cc8506289d06188bc7d83646bc96483c90c550b647345d82f061ca6460c8b06ac60c5b46747d85e85d47f47088bc6d06488d47fc5a048082481c5786c08d026c838a548d49b849847461c55873883c7144249008847242b8288,
    0x8187b0ae08185d46407e06108908606108745088988005c867c3f49d8ae04208e07b492465c5485907f8bac9409647d076c3985183d87f463c72439c59c80069c2e443c7e06147986ec75c8685e89bc46c3284249005007248ac4fc8d07547ac,
    0x40c7587f8a8c5b463c9006e0a505106a87109105b831472875c550730a5888c61460858090c5c48f44085cc8e49c4824708c005fc30470496078c94c8e85aca7487455880874c70857874c72c5d86a484c75c5288bc8f0b6cb142e07746986d0,
    0x5285346546805e07e49d848053881c6d49c05809c85f084c4a060c8e87104f8814928538a0083864c77881466466071cd4c7943b063c8c46fc63c80c6a82e451055c4d468c8108a87988c8bdc6ac6b86606bc5043ac5d4480838a44640b805b4,
    0x5d46a47bc4287ac9606a85dc4746a472861c7ec4d04008647989209e04c4698b0c8284a84d04606c47389b05649d07a48248103f88904dc7006ec35088c5d45f4694a0c628ad478c5acd7067c6004f884859873466c8e048c21859c86c5b8728,
    0x76065871c8587184d46f89ac7bc778a706885948781e45946b888088c9dc94091c96c9047204ec5d46506c87505787dc4985d890455056056c5dc8b47384a46e48b48146246649604c8794990ab46006808bc7707083bca0878c5445c853c884,
    0x6607484945084d04087d88583905047e86c47588bc6107a87b858038870884c6e47bc62092469881861493477c8a49308387907183608bc6d87cc688854b108a437461469478073c7a46545b8544a2c7986844644f86603347d469460c7d07c8,
    0x8949609102908ec670b3875c4844346f08046b06ec83c7c4a942d07c08f873856c6dc4f85e097c6589bc3d084c83c7786d84287787306b87807289ac50061430c4ac7286607f09206486d86407a072c700a148605309089984c847860857495c,
    0x4d43a46005f47606688fc8848308688288403cc58079075835c5cc69042086ca789b8444514acc55c5f457c4643a861c4046288147b4598574968a50880930b60b507f491050c704780988a707509a46185fc9cc6f0880ca847c5607948548d4,
    0x9acab45e880469c5d41e44dc5d078c9d82d034066c5585606c042c46c4507708148d06448fc56c9044c87f89a863c8ac5706a0880b0404c6d87787989444945687e439c33c74c6586244b477ca106cc5bc4d059c73c5e48505ac74c65073482c,
    0x8405b03f86e47cca6c8205082c469c2e0a3c5fc6a875c5f46b8800b484f888c56474884ca84cd840476457c8483904183b45547fc524504a4c78c83c67c53c71073c480a38c0c8647e4a1c6b86006d46a085036846cb1c7989043f8604498560,
    0x8344d083072c6783e49b44545647dc6645b8204684a6477881897c7745b07fc5c4620510ac0a38a8c5948bc6807ec6a061042466446849c45c34c6407305644847a475c8c03bc55c5bc7048186e89b05344388688f86a08489ec67c66c5608ac,
    0x74c4e057462c9cc45440c2488747c085c7246143948ac5f48a42e87f86805909088d05b87bc6147445806449085d48b4b30660a7864051c8bc4144447d460455c32cb9857056c5804e087ccc47807886b0a980fc54c4346502c47b06847c8428,
    0x58456863c6cc91456c4aca305005185e87bc5903445708485d83b46188c060463c9fc5a84809343606447d07c07884d8608b3c9d86104ac49c4cc6a45686bc6d45807d86707408e08a0aaca146cc4346f45c84c47788984786308b47088e8888,
    0x4c47282a068c3c049879889053878c3881d06042709f84046f826060480446852c4d03d433ca885dc78c7747546f0a6880c6f448c63c5b45c05047049b49208dc7785e06dc84088c68892840c8107cc68c7444883884947e47f86403e87d4888,
    0x7348845684384ac4e873078c3a8af46b07bc5d48ec59c50c4388184c08246bcb586e46e865058c45044036c7e85cc5dc6402e45407988047c09806809c44a07a84486746a49008d439896055843c76833c9948a077c758b3076c3a4854654578,
    0xa2c4e46145c45b857c9084088287d04946987788086507e09085a096829081c4fc8d442079453c6d87d46b85387cc9045085806dc87c5f0970748968758a904885d08b06b035484c75082058c73870084c6f87e49f04ac62879c7d454086c83c,
    0x4f4884a887f87f06c86f86889ec6b85b06f874076c76c78468c9107385f85c05f06b84347687f08f46b82b83f073c8445004c85ac254608430640a486204d058477c7949a4644a744b08d8ad47806cc7aca4ca3470c71074c3d02f82705ec4b8]

/-- Av1 9.3, by a formula of its words. -/
def Block_Width : Table where
  name := "Block_Width"
  «section» := "9.3"
  sizes := [.name "BLOCK_SIZES"]
  values := .written (.list [.between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 0)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 1)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 2)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 3)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 4)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 5)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 6)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 7)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 8)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 9)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 10)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 11)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 12)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 13)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 14)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 15)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 16)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 17)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 18)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 19)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 20)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_Wide") (.num 21))])

/-- Av1 9.3, by a formula of its words. -/
def Block_Height : Table where
  name := "Block_Height"
  «section» := "9.3"
  sizes := [.name "BLOCK_SIZES"]
  values := .written (.list [.between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 0)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 1)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 2)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 3)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 4)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 5)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 6)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 7)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 8)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 9)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 10)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 11)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 12)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 13)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 14)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 15)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 16)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 17)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 18)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 19)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 20)), .between .times (.num 4) (.at (.name "Num_4x4_Blocks_High") (.num 21))])

end Codecs.Av1
