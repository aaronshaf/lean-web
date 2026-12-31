-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 9.4 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 9.4. -/
def Default_Intra_Frame_Y_Mode_Cdf : Table where
  name := "Default_Intra_Frame_Y_Mode_Cdf"
  «section» := "9.4"
  sizes := [.name "INTRA_MODE_CONTEXTS", .name "INTRA_MODE_CONTEXTS", .between .plus (.name "INTRA_MODES") (.num 1)]
  values := .numbers [5, 5, 14] 16 (0) [
    0x63ef57774e4148b140753cf333d12f5a000080007ece78ee739160aa56504e1e4c5a4ac04978403a3c2e370b000080007b4f74e97298663064145e455ac75a0f590457182a132744000080007ab175dc6ff25f7259f8558053c450ef4f4f4c3c46922ef000008000770271a56e055e7d5acc5541527650ca4efa4b8a42833ce4,
    0x37971d77000080007dd2797871e160494d7147e846fc440042bf3c483961215900008000771c71a26d0b5f955b6d569a5467525550f84ed131ed1d14000080007c327a2c74d16bda6737653964c361ea61365ff05e23175f000080007acc7712715663255dd75a3158e8554853c051704c812727000080007edb796176356745,
    0x712f5d46541348814604449d43483a6a2dd629de000080007d56784a77036f8b6ec269ca674266fe668c65a8196918270000800078bb721b6c5f5ab3562e50d74eb34c944b1e484a349e25d7000080007d4d76617362648161df5b695831572855f4538735173145000080007cfa790573eb65915fc455e050ed45f13f433c88,
    0x411b252c23581e22000080007d12757e71be601d54224a7e47f9465c44eb3a9c26032103000080007e5679b6732d62894c0c47e446d3441f42d138bc35fd200b000080007e9978c5740061e453ab4d0c4b73495a47cd3c80383f313a000080007ecf7811757867c16569543b4ae347f8436f4075268223ea000080007dfc764f,
    0x7e05773b74cc6762655b58464e8a4b96475044d022c520a4000080007e1579a773d563245eac56bf517f455c3e143ae8353a255b000080007edd79ae7606666b636959cd51b14a8341c23e6b35673122000080007ee57907750164a958be4aa44617410c3bd52ce82828228b000080007f107b3076b56877494f4301426241b1,
    0x80007f517c3a7a7b71fc7068597748e13c1a290d268320601dc2000080007ee278a37331602758e14a034677427a3eaa33442e272a5300008000]

/-- Av1 9.4. -/
def Default_Y_Mode_Cdf : Table where
  name := "Default_Y_Mode_Cdf"
  «section» := "9.4"
  sizes := [.name "BLOCK_SIZE_GROUPS", .between .plus (.name "INTRA_MODES") (.num 1)]
  values := .numbers [4, 14] 16 (0) [
    0x80006d91698867cf630860e45c975bed5add5a8a593653354ebb0000800077c3742272b06cb669c16230604e5eb15d835b6451f34d3a000080007884752074056df86ae463b760495d8e5b1658674d8548f100008000768d73f5722c6d296b1a67ee660b640160b45ee55bc15911]

/-- Av1 9.4. -/
def Default_Uv_Mode_Cfl_Not_Allowed_Cdf : Table where
  name := "Default_Uv_Mode_Cfl_Not_Allowed_Cdf"
  «section» := "9.4"
  sizes := [.name "INTRA_MODES", .between .plus (.name "UV_INTRA_MODES_CFL_NOT_ALLOWED") (.num 1)]
  values := .numbers [13, 14] 16 (0) [
    0x6df46d3669ad632a26e226ca266b2624000080007eed7a7b77946fa16a0c6561647f640662f3375b36493547000080007d1d7c21782c749e747e720e706c705570206ff726bb2675000080007c34746873416ec76cb06c5b6c1069ee69a6695d69012529000080007cd978dd756b6e546d1369af67986582643d63225e585867,
    0x4d804a6c000080007ea0782f76b46f1b3f913e7b3d6e3c823bc93632355d2efa000080007ecd7cd977b3725371c83f303d843d393ce63a8232ee3255000080007f9b7e567c5d762575f86f87456f453641b540e0383f375f000080007f267ad179b9740f73127275721d3ac83598356d35152e31000080007e6b7c00797d6e53,
    0x800040de3ea73d893b973b3e3ae63acb3a9f3a903a6f35bf2f5c000080007c4b67ad652857d255935365526f506a4f734e1d4a3c4282000080007d947aa569ad5be75a4f56b7553853f452e351ee4cc148c3000080007daf76ab70bd5a8658bf557d53db529e51b45063]

/-- Av1 9.4. -/
def Default_Uv_Mode_Cfl_Allowed_Cdf : Table where
  name := "Default_Uv_Mode_Cfl_Allowed_Cdf"
  «section» := "9.4"
  sizes := [.name "INTRA_MODES", .between .plus (.name "UV_INTRA_MODES_CFL_ALLOWED") (.num 1)]
  values := .numbers [13, 15] 16 (0) [
    0x17b4172814f8137b000080005e765b5d56be541047c341653aba39c138c837481dee1bff1a54000080006837607f5ec05a62550e54bf51d54fd74fa14f2e4ed115031499000080007320699860755ea4565353cb52cf524f4fcc4ef74e594d4411b4000080005e9457b752034e763e723d283a33375f35ff337d32642bc828a7,
    0x28b12619254d242722e51e651cfb176e0000800060d95d9c5aa457404a73498b2607248c2429235921511a5419d000008000616c5f875cd35a94514350ca4ec922e2223d1c9e1c24136112d0000080006a286795632a60cc55dd54f9539a527a251a1ce11c4f1ae914fa00008000670865ab6324614f578b56ed55614f5b4aaa,
    0x29192693242020281f801e791e0a1da91d501cd613df0c480000800062785bdf4ffa4cdc3d143b3b372d3561344a32f9315f29c327730000800064ee5cde58a84e863e1e3b8337a535d3344232a331082d0a291a00008000611d5b93551d50ea3cae3a9c36d83538340a329d31062c2229a400008000658560bc5a6357de49d2,
    0x80007178]

/-- Av1 9.4. -/
def Default_Angle_Delta_Cdf : Table where
  name := "Default_Angle_Delta_Cdf"
  «section» := "9.4"
  sizes := [.name "DIRECTIONAL_MODES", .between .plus (.paren (.between .plus (.between .times (.num 2) (.name "MAX_ANGLE_DELTA")) (.num 1))) (.num 1)]
  values := .numbers [8, 8] 16 (0) [
    0x800077bf52fc450c30ab28bc0e150000800070f558214f753c5d2b5808c000008000771f546044f230c527c00a6800008000709758d94c8438ad2aaf06c9000080006eed554a42f23b2b2bda11e5000080007a365a2b4b9a35832b0a0ec400008000767a695e5bbf226115e808fd000080007609696d58f81d8f13a80884]

/-- Av1 9.4. -/
def Default_Intrabc_Cdf : Table where
  name := "Default_Intrabc_Cdf"
  «section» := "9.4"
  sizes := [.between .plus (.num 2) (.num 1)]
  values := .numbers [3] 16 (0) [
    0x80007743]

/-- Av1 9.4. -/
def Default_Partition_W8_Cdf : Table where
  name := "Default_Partition_W8_Cdf"
  «section» := "9.4"
  sizes := [.name "PARTITION_CONTEXTS", .num 5]
  values := .numbers [4, 5] 16 (0) [
    0x800064fd495f26a8000080006fd55c7f30ea000080006f7c4d8f36680000800076b863a64abc]

/-- Av1 9.4. -/
def Default_Partition_W16_Cdf : Table where
  name := "Default_Partition_W16_Cdf"
  «section» := "9.4"
  sizes := [.name "PARTITION_CONTEXTS", .num 11]
  values := .numbers [4, 11] 16 (0) [
    0x800079c36cb5674460ca5a0d517c21a618da0a66000080007d7566e063c15fb4575850083b0733d5152600008000748a701d681b61d35da357c641912b231ef5000080007c9e776b73a170956c1068525ffb51c13ced]

/-- Av1 9.4. -/
def Default_Partition_W32_Cdf : Table where
  name := "Default_Partition_W32_Cdf"
  «section» := "9.4"
  sizes := [.name "PARTITION_CONTEXTS", .num 11]
  values := .numbers [4, 11] 16 (0) [
    0x80007c9b75e97490731a71856fc60aec08a00572000080007d2f6b8669bf67b163415fe0274e2331177f00008000717c6d8969476646643c61a02f1823641e09000080007b3875e2734f71796e436bff5a5451b8481e]

/-- Av1 9.4. -/
def Default_Partition_W64_Cdf : Table where
  name := "Default_Partition_W64_Cdf"
  «section» := "9.4"
  sizes := [.name "PARTITION_CONTEXTS", .num 11]
  values := .numbers [4, 11] 16 (0) [
    0x80007e4c7c897bff7b567aa279de05cf04bc0366000080007dee765a7570743571bd700b209c1def173900008000759873be71296f636e5a6d2825191d421a4c000080007bec78ac773c7635748d737e5a26542b4ea9]

/-- Av1 9.4. -/
def Default_Partition_W128_Cdf : Table where
  name := "Default_Partition_W128_Cdf"
  «section» := "9.4"
  sizes := [.name "PARTITION_CONTEXTS", .num 9]
  values := .numbers [4, 9] 16 (0) [
    0x80007f987f697f1a7ec0049403c602c7000080007f467f137de37d1b1bd21a141535000080007e737e527ddb7d3c204c1b4e19cf000080007f7f7f6b7f1b7ee46f716e3b6cfb]

/-- Av1 9.4. -/
def Default_Tx_8x8_Cdf : Table where
  name := "Default_Tx_8x8_Cdf"
  «section» := "9.4"
  sizes := [.name "TX_SIZE_CONTEXTS", .between .plus (.name "MAX_TX_DEPTH") (.num 1)]
  values := .numbers [3, 3] 16 (0) [
    0x80005f00000080004e00000080004e00]

/-- Av1 9.4. -/
def Default_Tx_16x16_Cdf : Table where
  name := "Default_Tx_16x16_Cdf"
  «section» := "9.4"
  sizes := [.name "TX_SIZE_CONTEXTS", .between .plus (.name "MAX_TX_DEPTH") (.num 2)]
  values := .numbers [3, 4] 16 (0) [
    0x8000788048f50000800075dc2ff00000800075dc2ff0]

/-- Av1 9.4. -/
def Default_Tx_32x32_Cdf : Table where
  name := "Default_Tx_32x32_Cdf"
  «section» := "9.4"
  sizes := [.name "TX_SIZE_CONTEXTS", .between .plus (.name "MAX_TX_DEPTH") (.num 2)]
  values := .numbers [3, 4] 16 (0) [
    0x800064025eee000080003b4c32ba000080003b4c32ba]

/-- Av1 9.4. -/
def Default_Tx_64x64_Cdf : Table where
  name := "Default_Tx_64x64_Cdf"
  «section» := "9.4"
  sizes := [.name "TX_SIZE_CONTEXTS", .between .plus (.name "MAX_TX_DEPTH") (.num 2)]
  values := .numbers [3, 4] 16 (0) [
    0x800058e741a3000080002cd31696000080002cd31696]

/-- Av1 9.4. -/
def Default_Txfm_Split_Cdf : Table where
  name := "Default_Txfm_Split_Cdf"
  «section» := "9.4"
  sizes := [.name "TXFM_PARTITION_CONTEXTS", .num 3]
  values := .numbers [21, 3] 16 (0) [
    0x80003ed8000080005781000080006e0500008000384000008000542a000080006d6f000080003790000080004b6c0000800067b5000080002c11000080004e24000080006a2b000080002afd000080002a87000080004967000080002f65000080004714000080005efb00008000516f000080005d26000080006fa5]

/-- Av1 9.4. -/
def Default_Filter_Intra_Mode_Cdf : Table where
  name := "Default_Filter_Intra_Mode_Cdf"
  «section» := "9.4"
  sizes := [.num 6]
  values := .numbers [6] 16 (0) [
    0x80007376433b31e822f5]

/-- Av1 9.4. -/
def Default_Filter_Intra_Cdf : Table where
  name := "Default_Filter_Intra_Cdf"
  «section» := "9.4"
  sizes := [.name "BLOCK_SIZES", .num 3]
  values := .numbers [22, 3] 16 (0) [
    0x40000000800040000000800046b5000080004f050000800028800000800031e20000800040000000800040000000800040000000800040000000800040000000800040000000800057470000800031d40000800037dd0000800030780000800024b2000080003107000080001eba000080001705000080001a5700008000120d,
    0x8000]

/-- Av1 9.4. -/
def Default_Segment_Id_Cdf : Table where
  name := "Default_Segment_Id_Cdf"
  «section» := "9.4"
  sizes := [.name "SEGMENT_ID_CONTEXTS", .between .plus (.name "MAX_SEGMENTS") (.num 1)]
  values := .numbers [3, 9] 16 (0) [
    0x80007fa77f877e8d70da70336f476b87000080007e587883751c6167581d473637c2000080007f156ed56ca147393edd1ed515f6]

/-- Av1 9.4. -/
def Default_Segment_Id_Predicted_Cdf : Table where
  name := "Default_Segment_Id_Predicted_Cdf"
  «section» := "9.4"
  sizes := [.name "SEGMENT_ID_PREDICTED_CONTEXTS", .num 3]
  values := .written (.list [.list [.between .times (.num 128) (.num 128), .num 32768, .num 0], .list [.between .times (.num 128) (.num 128), .num 32768, .num 0], .list [.between .times (.num 128) (.num 128), .num 32768, .num 0]])

/-- Av1 9.4. -/
def Default_Mv_Class0_Hp_Cdf : Table where
  name := "Default_Mv_Class0_Hp_Cdf"
  «section» := "9.4"
  sizes := [.num 3]
  values := .written (.list [.between .times (.num 160) (.num 128), .num 32768, .num 0])

/-- Av1 9.4. -/
def Default_Mv_Hp_Cdf : Table where
  name := "Default_Mv_Hp_Cdf"
  «section» := "9.4"
  sizes := [.num 3]
  values := .written (.list [.between .times (.num 128) (.num 128), .num 32768, .num 0])

/-- Av1 9.4. -/
def Default_Mv_Sign_Cdf : Table where
  name := "Default_Mv_Sign_Cdf"
  «section» := "9.4"
  sizes := [.num 3]
  values := .written (.list [.between .times (.num 128) (.num 128), .num 32768, .num 0])

/-- Av1 9.4. -/
def Default_Mv_Bit_Cdf : Table where
  name := "Default_Mv_Bit_Cdf"
  «section» := "9.4"
  sizes := [.name "MV_OFFSET_BITS", .num 3]
  values := .written (.list [.list [.between .times (.num 136) (.num 128), .num 32768, .num 0], .list [.between .times (.num 140) (.num 128), .num 32768, .num 0], .list [.between .times (.num 148) (.num 128), .num 32768, .num 0], .list [.between .times (.num 160) (.num 128), .num 32768, .num 0], .list [.between .times (.num 176) (.num 128), .num 32768, .num 0], .list [.between .times (.num 192) (.num 128), .num 32768, .num 0], .list [.between .times (.num 224) (.num 128), .num 32768, .num 0], .list [.between .times (.num 234) (.num 128), .num 32768, .num 0], .list [.between .times (.num 234) (.num 128), .num 32768, .num 0], .list [.between .times (.num 240) (.num 128), .num 32768, .num 0]])

/-- Av1 9.4. -/
def Default_Mv_Class0_Bit_Cdf : Table where
  name := "Default_Mv_Class0_Bit_Cdf"
  «section» := "9.4"
  sizes := [.num 3]
  values := .written (.list [.between .times (.num 216) (.num 128), .num 32768, .num 0])

/-- Av1 9.4. -/
def Default_New_Mv_Cdf : Table where
  name := "Default_New_Mv_Cdf"
  «section» := "9.4"
  sizes := [.name "NEW_MV_CONTEXTS", .num 3]
  values := .numbers [6, 3] 16 (0) [
    0x80001244000080002fbe0000800020c2000080003beb0000800040f6000080005de3]

/-- Av1 9.4. -/
def Default_Zero_Mv_Cdf : Table where
  name := "Default_Zero_Mv_Cdf"
  «section» := "9.4"
  sizes := [.name "ZERO_MV_CONTEXTS", .num 3]
  values := .numbers [2, 3] 16 (0) [
    0x8000041e00008000087f]

/-- Av1 9.4. -/
def Default_Ref_Mv_Cdf : Table where
  name := "Default_Ref_Mv_Cdf"
  «section» := "9.4"
  sizes := [.name "REF_MV_CONTEXTS", .num 3]
  values := .numbers [6, 3] 16 (0) [
    0x80004dd3000080005ef8000080006fce0000800045b8000080005e7c000080005da6]

/-- Av1 9.4. -/
def Default_Drl_Mode_Cdf : Table where
  name := "Default_Drl_Mode_Cdf"
  «section» := "9.4"
  sizes := [.name "DRL_MODE_CONTEXTS", .num 3]
  values := .numbers [3, 3] 16 (0) [
    0x80004a01000080005ff0000080003330]

/-- Av1 9.4. -/
def Default_Is_Inter_Cdf : Table where
  name := "Default_Is_Inter_Cdf"
  «section» := "9.4"
  sizes := [.name "IS_INTER_CONTEXTS", .num 3]
  values := .numbers [4, 3] 16 (0) [
    0x800067aa000080004eda000080004116000080000326]

/-- Av1 9.4. -/
def Default_Comp_Mode_Cdf : Table where
  name := "Default_Comp_Mode_Cdf"
  «section» := "9.4"
  sizes := [.name "COMP_INTER_CONTEXTS", .num 3]
  values := .numbers [5, 3] 16 (0) [
    0x80000b55000080002990000080002eff000080005de30000800068cc]

/-- Av1 9.4. -/
def Default_Skip_Mode_Cdf : Table where
  name := "Default_Skip_Mode_Cdf"
  «section» := "9.4"
  sizes := [.name "SKIP_MODE_CONTEXTS", .num 3]
  values := .numbers [3, 3] 16 (0) [
    0x80001fbf0000800050e4000080007f6d]

/-- Av1 9.4. -/
def Default_Skip_Cdf : Table where
  name := "Default_Skip_Cdf"
  «section» := "9.4"
  sizes := [.name "SKIP_CONTEXTS", .num 3]
  values := .numbers [3, 3] 16 (0) [
    0x800011e0000080004083000080007bb7]

/-- Av1 9.4. -/
def Default_Comp_Ref_Cdf : Table where
  name := "Default_Comp_Ref_Cdf"
  «section» := "9.4"
  sizes := [.name "REF_CONTEXTS", .between .minus (.name "FWD_REFS") (.num 1), .num 3]
  values := .numbers [3, 3, 3] 16 (0) [
    0x80006b9800008000795300008000780b000080003b380000800057a9000080004db30000800005df0000800024fc000080001352]

/-- Av1 9.4. -/
def Default_Comp_Bwd_Ref_Cdf : Table where
  name := "Default_Comp_Bwd_Ref_Cdf"
  «section» := "9.4"
  sizes := [.name "REF_CONTEXTS", .between .minus (.name "BWD_REFS") (.num 1), .num 3]
  values := .numbers [3, 2, 3] 16 (0) [
    0x8000771900008000778e000080003b4700008000431e00008000058f0000800008bb]

/-- Av1 9.4. -/
def Default_Single_Ref_Cdf : Table where
  name := "Default_Single_Ref_Cdf"
  «section» := "9.4"
  sizes := [.name "REF_CONTEXTS", .between .minus (.name "SINGLE_REFS") (.num 1), .num 3]
  values := .numbers [3, 6, 3] 16 (0) [
    0x800076600000800068fb000080007c970000800079da000080007647000080007430000080003aef000080002b060000800060c5000080004cbf00008000416f00008000424d0000800005a40000800003880000800021ca00008000108c000080000613000080001321]

/-- Av1 9.4. -/
def Default_Compound_Mode_Cdf : Table where
  name := "Default_Compound_Mode_Cdf"
  «section» := "9.4"
  sizes := [.name "COMPOUND_MODE_CONTEXTS", .between .plus (.name "COMPOUND_MODES") (.num 1)]
  values := .numbers [8, 9] 16 (0) [
    0x32f600008000778070206e366b6464d65ed142e50000800065be62505e8359244e9c442e29e50000800078266e626cfa6b28629a5b1d49d8000080006736648861eb5e764ff7425833f2000080006f14632b5ee7597a54544efd29a8000080007034622b5de758dd52994bfc29ea00008000690b50ba4ad444e93dc035ff1e50,
    0x800072926f1a6b2b65565fb95aae]

/-- Av1 9.4. -/
def Default_Interp_Filter_Cdf : Table where
  name := "Default_Interp_Filter_Cdf"
  «section» := "9.4"
  sizes := [.name "INTERP_FILTER_CONTEXTS", .between .plus (.name "INTERP_FILTERS") (.num 1)]
  values := .numbers [16, 4] 16 (0) [
    0x800053963a790000800003af0259000080007d5d0b93000080007d09792e000080007f7c6b0b0000800008c70131000080007fc81018000080007fd47ca600008000642551990000800004800302000080007d7912fe000080007cd179e6000080007f606e54000080000b7a01a6000080007fcf15c0000080007fd07cbf]

/-- Av1 9.4. -/
def Default_Motion_Mode_Cdf : Table where
  name := "Default_Motion_Mode_Cdf"
  «section» := "9.4"
  sizes := [.name "BLOCK_SIZES", .between .plus (.name "MOTION_MODES") (.num 1)]
  values := .numbers [22, 4] 16 (0) [
    0x80007f2e7efb000080007a67789e0000800076bd70e20000800077ed734c0000800068ce54af000080006d9e4f880000800071bc6694000080005ef42d56000080005c3614030000800068ba4bdb0000800063b8150f0000800060bd12820000800060b81de30000800055552aab0000800055552aab0000800055552aab,
    0x800079e3742e000080007b6a712d000080007836673f000080007a9e707f0000800055552aab0000800055552aab]

/-- Av1 9.4. -/
def Default_Mv_Joint_Cdf : Table where
  name := "Default_Mv_Joint_Cdf"
  «section» := "9.4"
  sizes := [.between .plus (.name "MV_JOINTS") (.num 1)]
  values := .numbers [5] 16 (0) [
    0x80004b802c001000]

/-- Av1 9.4. -/
def Default_Mv_Class_Cdf : Table where
  name := "Default_Mv_Class_Cdf"
  «section» := "9.4"
  sizes := [.num 2, .between .plus (.name "MV_CLASSES") (.num 1)]
  values := .numbers [2, 12] 16 (0) [
    0x80007fff7ffa7ff57fe47f907f277e407c7279007000000080007fff7ffa7ff57fe47f907f277e407c7279007000]

/-- Av1 9.4. -/
def Default_Mv_Class0_Fr_Cdf : Table where
  name := "Default_Mv_Class0_Fr_Cdf"
  «section» := "9.4"
  sizes := [.num 2, .name "CLASS0_SIZE", .between .plus (.name "MV_JOINTS") (.num 1)]
  values := .numbers [2, 2, 5] 16 (0) [
    0x80005e405300300000008000680060004000000080005e405300300000008000680060004000]

/-- Av1 9.4. -/
def Default_Mv_Fr_Cdf : Table where
  name := "Default_Mv_Fr_Cdf"
  «section» := "9.4"
  sizes := [.num 2, .between .plus (.name "MV_JOINTS") (.num 1)]
  values := .numbers [2, 5] 16 (0) [
    0x800053004400200000008000530044002000]

/-- Av1 9.4. -/
def Default_Palette_Y_Size_Cdf : Table where
  name := "Default_Palette_Y_Size_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_BLOCK_SIZE_CONTEXTS", .between .plus (.name "PALETTE_SIZES") (.num 1)]
  values := .numbers [7, 8] 16 (0) [
    0x8000714769995e7a54ae513d3a5c000080006ce3643d523c421b3a2825ef0000800075a86b8f610755674aec31b5000080006f7561ef543c474636f0204f000080006f725efb501443ad31c51e6c000080006da95c724c583f432c9d1be300008000723963b753e646e532c81f10]

/-- Av1 9.4. -/
def Default_Palette_Uv_Size_Cdf : Table where
  name := "Default_Palette_Uv_Size_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_BLOCK_SIZE_CONTEXTS", .between .plus (.name "PALETTE_SIZES") (.num 1)]
  values := .numbers [7, 8] 16 (0) [
    0x8000650954c44a1328c1153b04f5000080006f8b63b55480323d210309a0000080006a4757df45bc332322b60eb8000080006b1c57fb46a93a9124f80c9c0000800072f6650753eb464f2bfc114a000080007bd4749869435c1d3cd516cf000080007e107a6373a969f84e0b2209]

/-- Av1 9.4. -/
def Default_Palette_Size_2_Y_Color_Cdf : Table where
  name := "Default_Palette_Size_2_Y_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 3]
  values := .numbers [5, 3] 16 (0) [
    0x80007b7300008000699c000080002939000080004000000080007026]

/-- Av1 9.4. -/
def Default_Palette_Size_3_Y_Color_Cdf : Table where
  name := "Default_Palette_Size_3_Y_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 4]
  values := .numbers [5, 4] 16 (0) [
    0x80007e817cab000080006da859ea00008000761a19900000800064612d0c00008000771a6ce5]

/-- Av1 9.4. -/
def Default_Palette_Size_4_Y_Color_Cdf : Table where
  name := "Default_Palette_Size_4_Y_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 5]
  values := .numbers [5, 5] 16 (0) [
    0x80007dfa7c517aa8000080006ebd5fa64adf00008000748068d51c50000080006a785456250600008000755d6d8e63e4]

/-- Av1 9.4. -/
def Default_Palette_Size_5_Y_Color_Cdf : Table where
  name := "Default_Palette_Size_5_Y_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 6]
  values := .numbers [5, 6] 16 (0) [
    0x80007eaa7d937c957b9e00008000735a685c5c7a4d9800008000795b72c16bad109f000080006dbd5e094f8c21dd00008000764a6fa0694b60cb]

/-- Av1 9.4. -/
def Default_Palette_Size_6_Y_Color_Cdf : Table where
  name := "Default_Palette_Size_6_Y_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 7]
  values := .numbers [5, 7] 16 (0) [
    0x80007e617d3b7c407b3e7a260000800073d46b2b62b3596f49e40000800077cf70706940611e189c000080006d4e60ba50ed435a1d130000800075796f13695a633f5a5c]

/-- Av1 9.4. -/
def Default_Palette_Size_7_Y_Color_Cdf : Table where
  name := "Default_Palette_Size_7_Y_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 8]
  values := .numbers [5, 8] 16 (0) [
    0x80007e877d7b7c8a7bb67adb79de00008000755d6dd766535f89576548700000800077f470f96a4363925bb21d88000080006f9363df58994a083c571b2600008000766e71036c246760626f5a41]

/-- Av1 9.4. -/
def Default_Palette_Size_8_Y_Color_Cdf : Table where
  name := "Default_Palette_Size_8_Y_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 9]
  values := .numbers [5, 9] 16 (0) [
    0x80007e887d997cb77bd97b107a2679340000800076f071676b84658a5f6258324b950000800078b472d06d4e679661d25a8e161300008000721468815edf546645b03c191aec0000800075f3709b6b7266f0624b5d4b54b9]

/-- Av1 9.4. -/
def Default_Palette_Size_2_Uv_Color_Cdf : Table where
  name := "Default_Palette_Size_2_Uv_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 3]
  values := .numbers [5, 3] 16 (0) [
    0x80007b7a0000800072490000800022090000800040000000800071a1]

/-- Av1 9.4. -/
def Default_Palette_Size_3_Uv_Color_Cdf : Table where
  name := "Default_Palette_Size_3_Uv_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 4]
  values := .numbers [5, 4] 16 (0) [
    0x80007b97779000008000633d4eb1000080006d381b79000080006a9d2fff0000800071d962a9]

/-- Av1 9.4. -/
def Default_Palette_Size_4_Uv_Color_Cdf : Table where
  name := "Default_Palette_Size_4_Uv_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 5]
  values := .numbers [5, 5] 16 (0) [
    0x80007cb679a076fb000080006ead5688478e00008000726d65c5170d000080006a4e577226a00000800074cf6a275e92]

/-- Av1 9.4. -/
def Default_Palette_Size_5_Uv_Color_Cdf : Table where
  name := "Default_Palette_Size_5_Uv_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 6]
  values := .numbers [5, 6] 16 (0) [
    0x80007f067e197d2c7c64000080006fcc653b52d24af5000080007b6e7782730908d10000800070ca611b53a020dd0000800075226c85638759c4]

/-- Av1 9.4. -/
def Default_Palette_Size_6_Uv_Color_Cdf : Table where
  name := "Default_Palette_Size_6_Uv_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 7]
  values := .numbers [5, 7] 16 (0) [
    0x80007dcf7bf77aa478e977d200008000738e687e5b175030433a0000800078c7710e68ff61e81159000080006f0860384cb440161c8b000080007754700b680d5ff756c9]

/-- Av1 9.4. -/
def Default_Palette_Size_7_Uv_Color_Cdf : Table where
  name := "Default_Palette_Size_7_Uv_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 8]
  values := .numbers [5, 8] 16 (0) [
    0x80007e457cef7bf67af779e4790c0000800073fa6960607a54c847933e11000080007ad275ae70206b2d66b70d7800008000701d639f553946543aa4199100008000772a7021695261d45a8052f7]

/-- Av1 9.4. -/
def Default_Palette_Size_8_Uv_Color_Cdf : Table where
  name := "Default_Palette_Size_8_Uv_Color_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_COLOR_CONTEXTS", .num 9]
  values := .numbers [5, 9] 16 (0) [
    0x80007e427d1a7c517bbf7b1c7a6179d60000800076b66ef266a25da656d84e74462d000080007b8276ba72276d5668fd64d20d57000080007259672b5c8350bc44903a5516e700008000776371346c01668660b65af853c2]

/-- Av1 9.4. -/
def Default_Palette_Y_Mode_Cdf : Table where
  name := "Default_Palette_Y_Mode_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_BLOCK_SIZE_CONTEXTS", .name "PALETTE_Y_MODE_CONTEXTS", .num 3]
  values := .numbers [7, 3, 3] 16 (0) [
    0x80000081000080001f0a000080007ec20000800005f1000080000faf000080007e090000800005b6000080001ca9000080007e35000080000388000080000de9000080007d1e00008000030d000080000d48000080007c4f0000800003d4000080000b2b000080007ca80000800004ed000080000d5b000080007bbc]

/-- Av1 9.4. -/
def Default_Palette_Uv_Mode_Cdf : Table where
  name := "Default_Palette_Uv_Mode_Cdf"
  «section» := "9.4"
  sizes := [.name "PALETTE_UV_MODE_CONTEXTS", .num 3]
  values := .numbers [2, 3] 16 (0) [
    0x800053f0000080007ecd]

/-- Av1 9.4. -/
def Default_Delta_Q_Cdf : Table where
  name := "Default_Delta_Q_Cdf"
  «section» := "9.4"
  sizes := [.between .plus (.name "DELTA_Q_SMALL") (.num 2)]
  values := .numbers [5] 16 (0) [
    0x80007fa57d786e00]

/-- Av1 9.4. -/
def Default_Delta_Lf_Cdf : Table where
  name := "Default_Delta_Lf_Cdf"
  «section» := "9.4"
  sizes := [.between .plus (.name "DELTA_LF_SMALL") (.num 2)]
  values := .numbers [5] 16 (0) [
    0x80007fa57d786e00]

/-- Av1 9.4. -/
def Default_Intra_Tx_Type_Set1_Cdf : Table where
  name := "Default_Intra_Tx_Type_Set1_Cdf"
  «section» := "9.4"
  sizes := [.num 2, .name "INTRA_MODES", .num 8]
  values := .numbers [2, 13, 8] 16 (0) [
    0x80005f394f392d9612f7108904a6000080005cca468a1a510dc20b1601b7000080006c2e404829a624f4109105ce000080007272645d28b01f3117ba114700008000762c5be7467c3c7f363d149f000080005a574bd72ece0e5c0caf02a0000080006dbe46df2a7625ed0d070234000080006cb15bab31cf24f51f6305ff,
    0x8000583f4ad7386b1e201d9801e4000080006b5e4b483ae73928225c0146000080006c325cda407238c235ae074e000080005de84ce73cef2967153c0d510000800056ff405122c9148711110115000080005d323e8a22b41aa310d801bf000080005dd042e71c82128b0e9600ca00008000729748d427af21c710d80415,
    0x80005f9a3d0d29b1248d1f26016b000080005b213ea923eb1eeb1cee006e0000800071764130286924661d9c02e500008000542d43892bfa204e1f7b03730000800058903eeb1ae515b014af01370000800063993a03244a22b5193a0513000080006a0256531719148112f6028f00008000764751a0427f3e173bec0466,
    0x80005c2a4b7b3be72b9d18bc0db7000080004e1c3bcb26d01fb01ddf0099]

/-- Av1 9.4. -/
def Default_Intra_Tx_Type_Set2_Cdf : Table where
  name := "Default_Intra_Tx_Type_Set2_Cdf"
  «section» := "9.4"
  sizes := [.num 3, .name "INTRA_MODES", .num 6]
  values := .numbers [3, 13, 6] 16 (0) [
    0x66664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a,
    0x3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a00008000,
    0x80005db72de51176003c000080006cff5a5e0b6200190000800077e5489b3b6d01810000800041552d9e16ff016a00008000682b2ecc1a690091000080006b5b58f4320e04670000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd3333199a0000800066664ccd,
    0x800048732ef715b407b000008000434c2ee115ef0053000080005a4b2bfa17bc010d0000800053fb312015a1002f0000800072d4326a1a3f007700008000441f32ec18b0009d0000800053c838af0d040025]

/-- Av1 9.4. -/
def Default_Inter_Tx_Type_Set1_Cdf : Table where
  name := "Default_Inter_Tx_Type_Set1_Cdf"
  «section» := "9.4"
  sizes := [.num 2, .num 17]
  values := .numbers [2, 17] 16 (0) [
    0x8000781d70b869ec61b257f54fb8450a3bfd291a21ae1e7f164f12aa0a0d066d0000800077a770f36c4f63825d7e594054004f2a448139c5341225ed1e0f15b8116a]

/-- Av1 9.4. -/
def Default_Inter_Tx_Type_Set2_Cdf : Table where
  name := "Default_Inter_Tx_Type_Set2_Cdf"
  «section» := "9.4"
  sizes := [.num 13]
  values := .numbers [13] 16 (0) [
    0x800077416f6e67e35e19543949ef3dcb326b146909750302]

/-- Av1 9.4. -/
def Default_Inter_Tx_Type_Set3_Cdf : Table where
  name := "Default_Inter_Tx_Type_Set3_Cdf"
  «section» := "9.4"
  sizes := [.num 4, .num 3]
  values := .numbers [4, 3] 16 (0) [
    0x800002ec0000800007ce000080001047000080004000]

/-- Av1 9.4. -/
def Default_Compound_Idx_Cdf : Table where
  name := "Default_Compound_Idx_Cdf"
  «section» := "9.4"
  sizes := [.name "COMPOUND_IDX_CONTEXTS", .num 3]
  values := .numbers [6, 3] 16 (0) [
    0x800012240000800024760000800033cb000080001b8d000080003241000080004744]

/-- Av1 9.4. -/
def Default_Comp_Group_Idx_Cdf : Table where
  name := "Default_Comp_Group_Idx_Cdf"
  «section» := "9.4"
  sizes := [.name "COMP_GROUP_IDX_CONTEXTS", .num 3]
  values := .numbers [6, 3] 16 (0) [
    0x80005892000080004dde00008000601200008000499800008000596b0000800067ef]

/-- Av1 9.4. -/
def Default_Compound_Type_Cdf : Table where
  name := "Default_Compound_Type_Cdf"
  «section» := "9.4"
  sizes := [.name "BLOCK_SIZES", .between .plus (.name "COMPOUND_TYPES") (.num 1)]
  values := .numbers [22, 3] 16 (0) [
    0x4000000080004000000080001e15000080002e2c00008000400000008000400000008000400000008000400000008000400000008000400000008000400000008000400000008000181c00008000202900008000238c00008000262a000080002cce000080003373000080005b87000080004000000080004000000080004000,
    0x8000]

/-- Av1 9.4. -/
def Default_Inter_Intra_Cdf : Table where
  name := "Default_Inter_Intra_Cdf"
  «section» := "9.4"
  sizes := [.between .minus (.name "BLOCK_SIZE_GROUPS") (.num 1), .num 3]
  values := .numbers [3, 3] 16 (0) [
    0x8000761d000080006bcd000080006907]

/-- Av1 9.4. -/
def Default_Inter_Intra_Mode_Cdf : Table where
  name := "Default_Inter_Intra_Mode_Cdf"
  «section» := "9.4"
  sizes := [.between .minus (.name "BLOCK_SIZE_GROUPS") (.num 1), .between .plus (.name "INTERINTRA_MODES") (.num 1)]
  values := .numbers [3, 5] 16 (0) [
    0x800065462d11108e000080006714270c09a9000080006ac42b4a0753]

/-- Av1 9.4. -/
def Default_Wedge_Index_Cdf : Table where
  name := "Default_Wedge_Index_Cdf"
  «section» := "9.4"
  sizes := [.name "BLOCK_SIZES", .between .plus (.num 16) (.num 1)]
  values := .numbers [22, 17] 16 (0) [
    0x6c6864665e3f575a4f8746ae3d87324a2afd21d719c711580986000080007800700068006000580050004800400038003000280020001800100008000000800078007000680060005800500048004000380030002800200018001000080000008000780070006800600058005000480040003800300028002000180010000800,
    0x3c093538233f20a31f991c9218850da3047600008000789d702a685f5f97596451e14adb42f8385d2c0a24561bc4162b0e290694000080007ba8774173106b4e5fc853544613381521cf1f511e5f1c2d124b0e9a0adb0000800073bd660f59374bde481443d73fc338fc1e5b1cc71c321a5217750cc203260000800079c3730a,
    0x2800200018001000080000008000780070006800600058005000480040003800300028002000180010000800000080007924705e696c62df5d9b5616509e4a003d96303826711e7417d50f6c06bf000080007ab873826d2865745b8a50354376372c27a2247823141f63165f10630ab600008000736e659c57f94b7146c2415a,
    0x800000080007800700068006000580050004800400038003000280020001800100008000000800078007000680060005800500048004000380030002800200018001000080000008000780070006800600058005000480040003800300028002000180010000800000080007800700068006000580050004800400038003000,
    0x70d36a7b645461995edc5c9759f90867083f08280803078503db009a00008000780070006800600058005000480040003800300028002000180010000800000080007800700068006000580050004800400038003000280020001800100008000000800078007000680060005800500048004000380030002800200018001000,
    0x800078007000680060005800500048004000380030002800200018001000080000008000780070006800600058005000480040003800300028002000180010000800000080007cbd78f0758971f56a7361e1599752180ad20ab10a880a4b05d5052a046f0000800078bf]

/-- Av1 9.4. -/
def Default_Wedge_Inter_Intra_Cdf : Table where
  name := "Default_Wedge_Inter_Intra_Cdf"
  «section» := "9.4"
  sizes := [.name "BLOCK_SIZES", .num 3]
  values := .numbers [22, 3] 16 (0) [
    0x40000000800040000000800040000000800040000000800040000000800040000000800040000000800040000000800040000000800040000000800040000000800040000000800068f800008000730400008000737c000080006b8a00008000685000008000617d000080004e44000080004000000080004000000080004000,
    0x8000]

/-- Av1 9.4. -/
def Default_Use_Obmc_Cdf : Table where
  name := "Default_Use_Obmc_Cdf"
  «section» := "9.4"
  sizes := [.name "BLOCK_SIZES", .num 3]
  values := .numbers [22, 3] 16 (0) [
    0x68ff000080005dc80000800051a5000080005c70000080004000000080004000000080007f7e000080007b480000800079260000800075b00000800056430000800059270000800064d9000080003b2600008000385700008000441800008000245500008000249b0000800028c5000080004000000080004000000080004000,
    0x8000]

/-- Av1 9.4. -/
def Default_Comp_Ref_Type_Cdf : Table where
  name := "Default_Comp_Ref_Type_Cdf"
  «section» := "9.4"
  sizes := [.name "COMP_REF_TYPE_CONTEXTS", .num 3]
  values := .numbers [5, 3] 16 (0) [
    0x800057cb000080001d4b0000800023ce0000800008160000800004ae]

/-- Av1 9.4. -/
def Default_Uni_Comp_Ref_Cdf : Table where
  name := "Default_Uni_Comp_Ref_Cdf"
  «section» := "9.4"
  sizes := [.name "REF_CONTEXTS", .between .minus (.name "UNIDIR_COMP_REFS") (.num 1), .num 3]
  values := .numbers [3, 3, 3] 16 (0) [
    0x80006856000080006220000080007c1e000080003ba600008000375d000080005a70000080000c38000080000f190000800014a4]

/-- Av1 9.4. -/
def Default_Cfl_Sign_Cdf : Table where
  name := "Default_Cfl_Sign_Cdf"
  «section» := "9.4"
  sizes := [.between .plus (.name "CFL_JOINT_SIGNS") (.num 1)]
  values := .numbers [9] 16 (0) [
    0x80007e266eb7695c47e5341c084b058a]

/-- Av1 9.4. -/
def Default_Cfl_Alpha_Cdf : Table where
  name := "Default_Cfl_Alpha_Cdf"
  «section» := "9.4"
  sizes := [.name "CFL_ALPHA_CONTEXTS", .between .plus (.name "CFL_ALPHABET_SIZE") (.num 1)]
  values := .numbers [6, 17] 16 (0) [
    0x7fd47fd07fcc7fc87fc47fc07fbc7fb87fb47f3b7e1a7aaa696e000080007fb97fb57fb17fad7fa97fa57fa17f897f487f0b7e5d7a806f1d576c2d0c000080007fac7fa87fa47fa07f9c7f877f6c7f3d7ee77e8b7da779c06de75c33381d000080007fd47fd07fcc7fc87fc47fc07fbc7fb87fb47fb07f917ee17aa950ef1dd5,
    0x80007f947f907f6e7f527f087e9d7d907c637904765e71606cfd64b354ae3992000080007f6e7f517f407f307f047ed07e8a7e417d7e7c857a49779070e865ca4360000080007fdc7fd8]

/-- Av1 9.4. -/
def Default_Use_Wiener_Cdf : Table where
  name := "Default_Use_Wiener_Cdf"
  «section» := "9.4"
  sizes := [.between .plus (.num 2) (.num 1)]
  values := .numbers [3] 16 (0) [
    0x80002d32]

/-- Av1 9.4. -/
def Default_Use_Sgrproj_Cdf : Table where
  name := "Default_Use_Sgrproj_Cdf"
  «section» := "9.4"
  sizes := [.between .plus (.num 2) (.num 1)]
  values := .numbers [3] 16 (0) [
    0x800041d7]

/-- Av1 9.4. -/
def Default_Restoration_Type_Cdf : Table where
  name := "Default_Restoration_Type_Cdf"
  «section» := "9.4"
  sizes := [.between .plus (.name "RESTORE_SWITCHABLE") (.num 1)]
  values := .numbers [4] 16 (0) [
    0x8000583524c5]

/-- Av1 9.4. -/
def Default_Txb_Skip_Cdf : Table where
  name := "Default_Txb_Skip_Cdf"
  «section» := "9.4"
  sizes := [.name "COEFF_CDF_Q_CTXS", .name "TX_SIZES", .name "TXB_SKIP_CONTEXTS", .num 3]
  values := .numbers [4, 5, 13, 3] 16 (0) [
    0x46b000008000151b000080007f190000800066c400008000489f00008000411000008000279200008000060d000080007b3c000080007d750000800076220000800026e9000080007520000080004c11000080001de6000080007ee7000080006b51000080004f410000800055af000080002f50000080001704000080007c69,
    0x800062b9000080001c7200008000071a000080004600000080004000000080004000000080004000000080007135000080003be8000080000ec2000080007dc50000800064de00008000579f000080005c0e00008000467700008000150f00008000750500008000400000008000400000008000400000008000753300008000,
    0x80004000000080004000000080004000000080004000000080004000000080007627000080002aab0000800040000000800008710000800006660000800000750000800018a4000080007ba900008000140c0000800000920000800076fe000080003d0c000080000556000080007f70000080007b42000080002aab0000,
    0x1143000080007e8f000080006b7e0000800054760000800044c40000800029c100008000072c000080007c26000080004000000080004000000080004000000080006e78000080004616000080001577000080007d0d0000800069bb0000800051e900008000510f000080003363000080001d920000800076a3000080004000,
    0x80002db7000080000415000080006866000080004000000080004000000080004000000080006eb5000080003d8c000080001077000080007e28000080006d0a000080005af80000800060e600008000467f000080002847000080007c9d000080004000000080004000000080004000000080006eb9000080003fa600008000,
    0x80004000000080004000000080004000000080004000000080007f6000008000777700008000599a000080005fc700008000228f0000800000bc0000800067d8000080007adc0000800056f90000800002810000800072ce0000800053410000800015cf000080007cc200008000657200008000487a00008000506e0000,
    0x7cf20000800067a8000080004eaf0000800046cb000080002b91000080000c9e000080007cd5000080004000000080004000000080004000000080006439000080003e9a0000800010170000800077b200008000602b000080004549000080004c5200008000327c00008000236c0000800073ae000080004000000080004000,
    0x80000ef80000800077cd0000800040000000800040000000800040000000800068bf000080003d4a000080000e40000080007da9000080006e98000080005f7a000080005f25000080004a920000800029c4000080007e6b00008000400000008000400000008000400000008000624300008000390b000080000bea00008000,
    0x80004000000080004000000080004000000080007e83000080006cb800008000683500008000657900008000458a000080000c6f000080006f9d0000800073030000800051f6000080000c0a000080006f3400008000491f000080001404000080007a62000080005b11000080004d460000800049c9000080002d8f0000,
    0x5e68000080003f3600008000391a000080001d680000800007fc000080007c9f000080004000000080004000000080004000000080005125000080002e55000080000a990000800071900000800057ce000080003ac5000080004422000080002879000080001a49000080006907000080004000000080004000000080004000,
    0x80007bb70000800040000000800040000000800040000000800058ae00008000333d000080000d70000080007d8b000080007075000080005c7a000080005e5a0000800043a60000800020ee000080007efe000080004000000080004000000080004000000080004ebb000080002bba000080000ae200008000793d00008000,
    0x80004000000080004000000080007eb900008000754a000080006ccc000080006d000000800050600000800020f1000080007b330000800062f800008000393500008000070e000080006080000080003eca000080001230000080007afc00008000608b0000800048cb0000800041d4000080002de20000800008080000,
    0x80004000000080004000000080004000000080004000]

/-- Av1 9.4. -/
def Default_Eob_Pt_16_Cdf : Table where
  name := "Default_Eob_Pt_16_Cdf"
  «section» := "9.4"
  sizes := [.name "COEFF_CDF_Q_CTXS", .name "PLANE_TYPES", .num 2, .num 6]
  values := .numbers [4, 2, 2, 6] 16 (0) [
    0x5c0e474133d62b830000800027480a56045102cc000080003a7822b113210fb000008000426122a2100009c1000080004aa437b3251a1dd50000800018c3074302fd02010000800022f2142d09f7084d0000800039371e530d1a07700000800038e325d813560caf000080001177075b029f017200008000131f07bc040f0348,
    0x80006e224b492a0f1c8100008000740d65bc55064c77000080003c3212af081a04c6000080005675399a22fe1a34000080004d2b283913a80c7800008000]

/-- Av1 9.4. -/
def Default_Eob_Pt_32_Cdf : Table where
  name := "Default_Eob_Pt_32_Cdf"
  «section» := "9.4"
  sizes := [.name "COEFF_CDF_Q_CTXS", .name "PLANE_TYPES", .num 2, .num 7]
  values := .numbers [4, 2, 2, 7] 16 (0) [
    0x23e000080003ea91fe211640bbb09d3000080005eaa35661ff5101c0a1200008000659e49a7366c287020ca0000800021720b65044b01b90139000080002a21103707e304e103dd000080004a6e2c5d1af60c6b06fa000080004fb12e121da410b10a4c000080001d710cfe0523019500d200008000198e083603d102080190,
    0x80007b8c692e519b2a911e13000080007bff744a69825eda564600008000503b243a0e5b06a60484000080005a5f351020fe164d120900008000642c417828af157e0dd600008000726162114f893faf349c00008000334813e1072c0335]

/-- Av1 9.4. -/
def Default_Eob_Pt_64_Cdf : Table where
  name := "Default_Eob_Pt_64_Cdf"
  «section» := "9.4"
  sizes := [.name "COEFF_CDF_Q_CTXS", .name "PLANE_TYPES", .num 2, .num 8]
  values := .numbers [4, 2, 2, 8] 16 (0) [
    0x800069dc37c525e716eb0c3707830000800071605856491a3920297421a100008000315216d50a030405025d019100008000343919fc0e8008cd05a604ec0000800057d039722a9f130c0a8c061b000080005b4a451435f6276614b80db10000800032c52233157605b302da014f000080001e4e0cc106f8044d01f20149,
    0x80007ece755667524bd1305a2216000080007d317a4b75536e6c646c5e94000080005ee337491ef60f8309100509000080006cd958193fe62f1c1d7518a3000080006f4b52de3a8627fb18920fc20000800078066dfc613653a242e63aca000080003d191b5c0bb80523032a01f1000080004cfa30001c6c11e70ad40946]

/-- Av1 9.4. -/
def Default_Eob_Pt_128_Cdf : Table where
  name := "Default_Eob_Pt_128_Cdf"
  «section» := "9.4"
  sizes := [.name "COEFF_CDF_Q_CTXS", .name "PLANE_TYPES", .num 2, .num 9]
  values := .numbers [4, 2, 2, 9] 16 (0) [
    0x9060000800078da6b105d8c4c8b3c892bc01f6d00008000444026f1148d08ff026a016000d9000080004b362172129e0a9a05d003a502ad000080006880506e4742379816ed0d900806000080006bd85d7c4e413dec32501d20147d0000800044593112250712de04e602bb017300008000312a178c0e60082b047401e200db,
    0x65ce5ef9000080006edf566e3cd121150cc706c303760000800073c35fd8485530c11d4113150d90000080007e10771d6d545a7c39b126a11883000080007c7776cf6d2c5f6d4ecd3f76353b00008000551336d51c770ac803b0022e01620000800060433db5248b139809df06ca05560000800076205120460b3a951d2f1040,
    0x80007fc87f3b7c96764e529e33e223cd000080007e597c9a79f1759b6ee1]

/-- Av1 9.4. -/
def Default_Eob_Pt_256_Cdf : Table where
  name := "Default_Eob_Pt_256_Cdf"
  «section» := "9.4"
  sizes := [.name "COEFF_CDF_Q_CTXS", .name "PLANE_TYPES", .num 2, .num 10]
  values := .numbers [4, 2, 2, 10] 16 (0) [
    0x3ae0314f1fd41902000080006a9e58d33cba28cc0bde06d503fb018f000080005b04461833cc247118771037083d05a8000080006a7d64095c8150ac29f31d0b1022089b000080005e684df24496312122a617400ca809d80000800063ef59734db043bd15e40bb6073a03e6000080003d242c5821a318180e05075f02480136,
    0x7c0d767e6899565a3e342e2c1bc914e4000080007fc47c62786d71a455423c9c258a19ab000080007a2d73346af25f295112444835e22cfa00008000746765a746b72cdb14020da00936043c0000800071f864a64da937ba24f417960f500c110000800078dc60f55cfa577d27af16660cb4068a0000800072c1674f593f4928,
    0x80007fb77e937d267a4c6dc1625a44fd270e000080007d5e7aa078cf75d770de6a0460155a46000080007b3b714859bf405a224918a3117a099500008000]

/-- Av1 9.4. -/
def Default_Eob_Pt_512_Cdf : Table where
  name := "Default_Eob_Pt_512_Cdf"
  «section» := "9.4"
  sizes := [.name "COEFF_CDF_Q_CTXS", .name "PLANE_TYPES", .num 11]
  values := .numbers [4, 2, 11] 16 (0) [
    0x7d7272236aa464d45e9e56244c8439b12eef0000800079666efa5ae3453e369b25d619500f600a40000080007c436eec676e5d2655144b323dcb26fb1c6100008000704d60084c863bf22e5f1e6013ab08e604ce0000800071d4661151b746423e91342a270c192e13e70000800065cd5b7449643a6e27fa15360e7b03d70281,
    0x80007cd478647579741471a96c0a648e5a035265000080007d3c79a66f285e474bef39052aab1e81172700008000]

/-- Av1 9.4. -/
def Default_Eob_Pt_1024_Cdf : Table where
  name := "Default_Eob_Pt_1024_Cdf"
  «section» := "9.4"
  sizes := [.name "COEFF_CDF_Q_CTXS", .name "PLANE_TYPES", .num 12]
  values := .numbers [4, 2, 12] 16 (0) [
    0x510e454b30b22569000080007945722d683a5a73499c39ff29191b810ef70ae000008000789c6ed96d7b679f5edc58c542bc24720e070a70000080006d82645c556045bb33a125ea16460c4903b402b8000080007c286f826a77536a409a292510920b7207c407490000800064e6582b467f342118d00c58065702ef01a50189,
    0x80007f3a746f741c732e70f16d9568eb63e1579a5059000080007d32796a728e6b2a5d364eda3d922eb9208e1a2a000080007d3864f3638b60195aaf562d]

/-- Av1 9.4. -/
def Default_Eob_Extra_Cdf : Table where
  name := "Default_Eob_Extra_Cdf"
  «section» := "9.4"
  sizes := [.name "COEFF_CDF_Q_CTXS", .name "TX_SIZES", .name "PLANE_TYPES", .name "EOB_COEF_CONTEXTS", .num 3]
  values := .numbers [4, 5, 2, 9, 3] 16 (0) [
    0x324900008000322d000080004281000080004fb10000800040000000800040000000800040000000800040000000800040000000800040000000800034410000800057fd000080004a7d000080004000000080004000000080004000000080004000000080004000000080004000000080001dc5000080004347000080004241,
    0x80002f04000080003dc200008000360200008000451f000080003f2a00008000432a000080005d61000080004000000080004000000080004000000080004000000080003a50000080003aa9000080003b920000800050dd0000800050c900008000400000008000400000008000400000008000400000008000370e00008000,
    0x800061640000800022650000800027a6000080004c680000800048000000800050f1000080004c80000080004697000080003fc7000080006b07000080004000000080004000000080002eea0000800037400000800045de000080003f4b000080004a4d00008000513f000080005d970000800040000000800040000000,
    0x400000008000400000008000400000008000400000008000400000008000537a00008000577b0000800043a80000800031110000800042c8000080004000000080004800000080005555000080005b6e0000800070540000800035d70000800044fe000080003b02000080004dca00008000411e000080002efb000080005161,
    0x800040000000800040000000800040000000800040000000800040000000800039e20000800054a3000080004f6f000080004000000080004000000080004000000080004000000080004000000080004000000080002c5d000080004eff00008000443f00008000400000008000400000008000400000008000400000008000,
    0x80005214000080005789000080004000000080004000000080004000000080004000000080003e0d000080003eaa0000800048da00008000560c00008000566500008000400000008000400000008000400000008000400000008000394100008000424a000080003c070000800050b6000080004fce0000800040000000,
    0x439b0000800048d9000080004cde000080004543000080004f5a00008000658700008000400000008000400000008000499c0000800047ec000080004b440000800049e40000800045490000800057d0000080005e9c000080004000000080004000000080004c37000080004eed000080003c6d0000800043f3000080003d22,
    0x80005a2c00008000349d000080004da6000080005be40000800051820000800040b0000080004156000080002c280000800067ed0000800071450000800057c7000080004f49000080003b83000080004b50000080004547000080004fd00000800053dd0000800067d9000080003d0e00008000448d00008000552600008000,
    0x80004386000080004bf4000080004e7a000080004000000080004000000080004000000080004000000080004000000080004000000080003a25000080005020000080004a270000800040000000800040000000800040000000800040000000800040000000800040000000800040000000800040000000800040000000,
    0x4000000080004000000080003a0e000080004ab30000800050910000800050b8000080005038000080004000000080004000000080004000000080004000000080004a910000800051ae000080004a0f0000800053ef000080004ac3000080004000000080004000000080004000000080004000000080004000000080004000,
    0x80005b10000080004000000080004000000080003cca000080004eb10000800051d700008000504a000080004e21000080005b8a0000800056190000800040000000800040000000800053e6000080005b210000800047b1000080004f2b00008000444d0000800053fe000080004d7900008000400000008000400000008000,
    0x800049ea0000800045ae0000800041610000800069760000800060910000800075f6000080003d1a00008000269f000080004fa4000080004d580000800048cd00008000614e0000800067d30000800042b8000080004219000080005eb70000800049f6000080004672000080004a0d00008000408e0000800054670000,
    0x4000000080004000000080004000000080004000000080004000000080004f26000080005135000080004ed1000080004000000080004000000080004000000080004000000080004000000080004000000080004000000080004000000080004000000080005882000080003da00000800043b50000800048cc000080004c3b,
    0x8000504f000080004e9d000080004000000080004000000080004000000080004000000080004ebf000080005741000080004ad7000080005241000080004f0e000080004000000080004000000080004000000080004000000080004000000080004000000080005b720000800051770000800053a800008000400000008000,
    0x8000454c00008000544800008000563b0000800061ae0000800058e0000080004000000080004000000080004f6b000080005752000080004c660000800057d70000800053de00008000502f000080004de50000800040000000800040000000800040000000800040000000800043b50000800057180000800054cb0000,
    0x4b3500008000769d0000800024cf000080002556000080005015000080005d610000800050e400008000617500008000604800008000293c000080004bc80000800052ba00008000532e000080004de9000080004f430000800048470000800057560000800053c2000080004000000080004000000080004b0b0000800054ba,
    0x80004000000080004000000080004000000080004000000080004000000080004000000080004000000080004000000080004000000080003c99000080004a2d0000800050110000800040ea0000800044bb00008000502d000080004c9d0000800056520000800065d000008000]

/-- Av1 9.4. -/
def Default_Dc_Sign_Cdf : Table where
  name := "Default_Dc_Sign_Cdf"
  «section» := "9.4"
  sizes := [.name "COEFF_CDF_Q_CTXS", .name "PLANE_TYPES", .name "DC_SIGN_CONTEXTS", .num 3]
  values := .written (.list [.list [.list [.list [.between .times (.num 128) (.num 125), .num 32768, .num 0], .list [.between .times (.num 128) (.num 102), .num 32768, .num 0], .list [.between .times (.num 128) (.num 147), .num 32768, .num 0]], .list [.list [.between .times (.num 128) (.num 119), .num 32768, .num 0], .list [.between .times (.num 128) (.num 101), .num 32768, .num 0], .list [.between .times (.num 128) (.num 135), .num 32768, .num 0]]], .list [.list [.list [.between .times (.num 128) (.num 125), .num 32768, .num 0], .list [.between .times (.num 128) (.num 102), .num 32768, .num 0], .list [.between .times (.num 128) (.num 147), .num 32768, .num 0]], .list [.list [.between .times (.num 128) (.num 119), .num 32768, .num 0], .list [.between .times (.num 128) (.num 101), .num 32768, .num 0], .list [.between .times (.num 128) (.num 135), .num 32768, .num 0]]], .list [.list [.list [.between .times (.num 128) (.num 125), .num 32768, .num 0], .list [.between .times (.num 128) (.num 102), .num 32768, .num 0], .list [.between .times (.num 128) (.num 147), .num 32768, .num 0]], .list [.list [.between .times (.num 128) (.num 119), .num 32768, .num 0], .list [.between .times (.num 128) (.num 101), .num 32768, .num 0], .list [.between .times (.num 128) (.num 135), .num 32768, .num 0]]], .list [.list [.list [.between .times (.num 128) (.num 125), .num 32768, .num 0], .list [.between .times (.num 128) (.num 102), .num 32768, .num 0], .list [.between .times (.num 128) (.num 147), .num 32768, .num 0]], .list [.list [.between .times (.num 128) (.num 119), .num 32768, .num 0], .list [.between .times (.num 128) (.num 101), .num 32768, .num 0], .list [.between .times (.num 128) (.num 135), .num 32768, .num 0]]]])

/-- Av1 9.4. -/
def Default_Coeff_Base_Eob_Cdf : Table where
  name := "Default_Coeff_Base_Eob_Cdf"
  «section» := "9.4"
  sizes := [.name "COEFF_CDF_Q_CTXS", .name "TX_SIZES", .name "PLANE_TYPES", .name "SIG_COEF_CONTEXTS_EOB", .num 4]
  values := .numbers [4, 5, 2, 4, 4] 16 (0) [
    0x80007ea77a43000080007e4f7859000080007de177d8000080006cac3140000080007b0373d0000080007d9e7b3e000080007bd7771b00008000676d1655000080007c8973be000080007f6d7baa000080007ea7773000008000754a5375000080007114615e000080007c86787c000080007ad673a000008000717f45ad,
    0x80007f52726b000080006d1069cc000080007e997d590000800056db35b7000080007f397d85000080007faa7c50000080007bae78700000800009e406fb000080007f0e7c1f000080007e757c00000080007eac7ac4000080005d3949a9000080007c5979ac000080007ed47e53000080007b8977c700008000314406fa,
    0x80007dce7783000080007f7d7c5b000080007f4679e80000800079ec67e20000800075366a96000080007d38791f000080007b3d73e70000800074c044980000800055552aab0000800055552aab0000800055552aab0000800055552aab000080007f897e9c000080007f657ec9000080007cbf797e000080000d7906bd,
    0x80007f337cba000080007fa67e1b000080007f267be2000080006c144323000080007f067da6000080007fb77f7f000080007ec37d2600008000626e0a54000080007f527cb9000080007f1c7be1000080007eef79a60000800078f866a7000080007cfc7890000080007eb27d82000080007d5f7a530000800074ec3b87,
    0x800055552aab0000800055552aab0000800055552aab0000800055552aab000080007f887891000080007fd47e3d000080007cf3791d00008000072a01de00008000796f73d90000800079ff727f00008000789471cd00008000665f5345000080007f677df4000080007fb57dd0000080007cb378230000800008d10414,
    0x80007f987d43000080007f407d58000080007f567ce300008000787a69ec000080007db87b3e000080007ed97da3000080007e1e7bda0000800077194681000080007efa7ace000080007f107c13000080007f6f7c3c0000800079776a7a0000800078966ffa000080007d67799b000080007d1477e70000800078364e7c,
    0x80007f3e7740000080007f73753e000080007e6a785a0000800071b158d1000080007f687c2a000080007fda7e52000080007f6e7dcd000080004b650af9000080007f7a7bb9000080007fb17edf000080007faf7da900008000769e6384000080007f497e32000080007fd97f9b000080007f2e7e100000800071a53236,
    0x80007fbe7ddb000080007fb07d9b000080007fd87daa000080007b606ce5000080007cf676b4000080007e517b76000080007eef7be30000800079de57e10000800055552aab0000800055552aab0000800055552aab0000800055552aab000080007f01788c000080007ff47ed2000080007ca57845000080000d3603a7,
    0x80007f107b64000080007f637dc4000080007fd37eaf00008000772b6769000080007e1f7c3b000080007fc27f45000080007f557ddb00008000777f4e0c000080007fcf7df2000080007f3f7d61000080007f807d140000800079af6ba6000080007dd77af1000080007f327d99000080007ee37ccf00008000794353d1,
    0x800055552aab0000800055552aab0000800055552aab0000800055552aab000080007f2476cb000080007ff47f7a000080007e817a630000800061913046000080007fc87c17000080007f567bf4000080007fbd7d98000080007b116f42000080007f0b7a25000080007fd07ed4000080007fb77e9c0000800076ff6047]

/-- Av1 9.4. -/
def Default_Coeff_Base_Cdf : Table where
  name := "Default_Coeff_Base_Cdf"
  «section» := "9.4"
  sizes := [.name "COEFF_CDF_Q_CTXS", .name "TX_SIZES", .name "PLANE_TYPES", .name "SIG_COEF_CONTEXTS", .num 5]
  values := .numbers [4, 5, 2, 42, 5] 16 (0) [
    0x800060004000200000008000600040002000000080002b991c260b040000800048c8322714870000800060ca49451fd70000800075b6660b32f3000080007cb9775250bb00008000263718d5099f00008000531f3b2518a400008000697d527e24e600008000771d660c3134000080007c85742d46a20000800031b722e20fc2,
    0x274b193e0b11000080003643246b1077000080004cf53632173b0000800070735cf22bca00008000778c6ba13d7800008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000,
    0x35b11a1100008000721e63803983000080007a8c744e5752000080001c10113c06000000800031f2206d0bce000080005b08452620790000800076f169f739ed000080007dbe7a465879000080001a8c101505c9000080003e6628670eea000080005fc048be20fe000080007628668c34d3000080007b5e76b94c9500008000,
    0x197f000080006f32595926c2000080007b9370fc3e09000080007f0d7c835f7c000080003ae426580dd2000080005bcd41de1985000080006f6259a22724000080007b086f243b5c000080007edb7b325a00000080005501403c189e000080006000400020000000800060004000200000008000246a168608140000800048e6,
    0x80007dd178324ee9000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800043442c271012000080005c8b4246,
    0x800046ae301e12210000800066cb50f42494000080007c5774d248c5000080007f497cd66066000080002cea1cf70a74000080004fc1380d1577000080006bb856e427d4000080007cc7759948f1000080007f457d195f290000800045ed2d3f10ac0000800055da3bc3171c0000800067954eda20ba000080007a1a6da739a2,
    0x29291a9c0a4100008000572b3f8c1b03000080006c4759492b000000800078626d9040dd000080007dce7ab863730000800036b1275811b80000800060004000200000008000600040002000000080003ac723360d50000080005c2844b01ddc000080007ab37269496b000080007ed57c626359000080002d3b1cdb0ac60000,
    0x543624980000800078a76a943650000080007d8377a34f97000080002f861e8a0b5e0000800057053dd818a0000080006d1856c22603000080007a676ddd3a70000080007e897b7358c000008000348622490d370000800061fc491e1eec00008000745261de2eb6000080007c87730e41f0000080007ef37c2c5ec100008000,
    0x67f200008000282619a2096f000080005a1140b619440000800070355c022a51000080007bd071d9413f000080007eb77c355edf0000800042062c6c12780000800065254ce0231500008000750d636131fb000080007d1274264315000080007e7a7aee5da2000080002c371c390a6b00008000527f3a761731000080006a08,
    0x80007eaa7bd860c60000800055c54183179500008000600040002000000080003413224d0cab000080005ef047d61d5d0000800072c261992ef8000080007d1c75b0461a000080007f447d4061f400008000303b1f960bb9000080006086493a1dd70000800074fe649c3084000080007d757722489e000080007f937e8b,
    0x80005e3845371c6000008000719c5eb82c3f000080007cea75834a2b000080007f7f7e6a6bbd0000800047a83084121c0000800068b14fe320e400008000773366253102000080007ddf768648e3000080007f9c7ddc63ee0000800034f422d20cb2000080005a1f41bd1a4d000080006c70592c296a0000800079506fad41be,
    0x7e5479f95174000080007fa57eb667d4000080004ff336eb14f400008000690b5086217c0000800076cb66833213000080007e1478484d09000080007f907e1a6530000080003be6277e0e7c000080005c0442c61ab0000080006e1658dc27cd000080007a936fab40c1000080007ee77c576525000080003f292a100f9b0000,
    0x3252123e0000800062e749031ed800008000749261d72f82000080007e8379e95396000080007fc97edf6ad700008000492c3427139a00008000681051bd23f800008000749d62b63181000080007e107901537c000080007fb87ead6ad60000800043752fb1115e000080006960515921f300008000750f6464309300008000,
    0x6d7700008000301f1f720bb1000080005f8b47271d760000800071f35f762daa000080007c17737c45b4000080007f4e7d856896000080001ff6145807610000800048643305147a0000800059a8462a1fd300008000676c55c12b1d0000800077d26e8f545d00008000358c28dc156f000080006000400020000000800049c1,
    0x8000792c6a7c3624000080007e94794b4caf000080007f8e7ee26e6c000080002fba1f3f0c03000080005e9246a61e110000800070bc5dc32cdd000080007b1670b542fd000080007eeb7d086bc700008000366023df0da40000800060c348621e52000080007395623a2f84000080007cd275ae48db000080007f4f7e48,
    0x80007fdb7f42702400008000428e2cbb10ae000080006bde54b3227c0000800078ed6a3e34af000080007ea17aa252b1000080007fdf7f8f740f00008000371f241f0d4b00008000604747141cb200008000707b5dbd2e30000080007d4b76f94a0b000080007f407e3c6a700000800045f42f82130c000080006bca546d2585,
    0x7ccd74c3478e000080007fcf7f337509000080002a461c0909a10000800053d63f5018e00000800064d050b123a7000080006c9b5ce731ee000080007c5a77ed668b000080004cff37de162900008000600040002000000080004c0633e31387000080006f1757f224ca000080007a596b9e357c000080007ee27a094e980000,
    0x400c1c44000080006cdd5935290000008000771e69023664000080007dd178334482000080007fa47ed66fec00008000342220aa0bfb000080004faa37f214ee0000800068f7540b27a0000080007c4174d94778000080007f537e3673c5000080003cba295e0fa20000800064074c931edc0000800072ad5fc22c6100008000,
    0x46b6000080007fd87e6d562c000080007fd47f7b6e1c000080006f2254542559000080007a9767a62fdf000080007c866e9e36ad000080007e457a8748ba000080007fd07df364d90000800052333bb11862000080006ec0591127be0000800079906cb4389e000080007ee97bbc59de000080007fea7faf7817000080005475,
    0x800021be1825087c000080003d4231181a0c00008000745d715e6a320000800020441bb8141500008000600040002000000080005da2416717ac000080006c1c4e391ed10000800073e05c9727dd000080007cdb73f14768000080007f747d6d5e7000008000789164c02fe6000080007cff70c03774000080007f1077e2,
    0x80007f057dc56e050000800029021ad708c0000080004b45341b13190000800063274e4f218c0000800076526ba03e19000080007f247d5073c7000080001b8e10e205fa0000800033e622600d3a000080004dc639f8196c000080006f43601b34ae000080007eb479b165e30000800008ce055101bb0000800011b30d330466,
    0x600040002000000080006000400020000000800060004000200000008000600040002000000080003b6427d20e3c000080006a88519e212c0000800079536bb2394d000080007f217c165b38000080007fec7fd479ec0000800020451541071200008000458d310a13ff000080006c2c605f37f5000080007b5076db50ff0000,
    0x1b65099d00008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000,
    0x1135000080007cd2769d39a5000080007f267f147a44000080002ca31bd70983000080003d092adc0c3f0000800052a338dc184300008000724f5ffb34f2000080007d7577ee5db3000080000ab005dc02a50000800015390f5905e100008000384024400e000000800057914a5d24fa00008000790a73a060ad00008000249b,
    0x800041542acb109d0000800065ed4c341fce0000800077ac6820357e000080007f3c7bb059e4000080007fec7fcc7c7000008000210813f50842000080004b093a7c16120000800073735e5e2bac000080007c04759c4b2c000080007f4f7e1a753800008000372c27b9069f000080001c9a102402440000800048792d5c,
    0x8000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000,
    0x2a8d1bc806540000800046a331a90e8e00008000658051be213c000080007c96740e570a00008000032a01ca006a000080002f281e510a1b0000800053b13b140ec5000080002aab20001555000080006db75b6e492500008000051f03d702590000800060004000200000008000600040002000000080006000400020000000,
    0x7ad157d6000080007fec7fde79c0000080002c001f6e06db00008000538e40002000000080006b1257c025d6000080007964737a43d3000080007f3b7db178ea0000800022e91a2f08ba0000800053333bbc17770000800073cf679e2cb3000080007d0077004780000080007fac7eda75d3000080000da708bc02d900008000,
    0x20000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800034a722b70c27000080005a5243e31b4400008000742a641b3221000080007ed7,
    0x800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000,
    0x8000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000,
    0x6000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000,
    0x68cf3754000080007dfb78b94f66000080003e372e4e17990000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000,
    0x2000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800032bd21e50f4c00008000503738de1a0200008000668e4f0124da0000800078e26b183a82000080007dfe7a8e5c0f000080002a8b1bef0b960000800052e33a6919100000800067d950a72620000080007805,
    0x800078eb6d593b6f000080007d727a9c595f000080003878284c166500008000463533a41de60000800056eb41bb22ec00008000757964f33306000080007b63736946a800008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000,
    0x80006000400020000000800024fd1640076f000080004f193bf0208400008000759c699b42e8000080007d657ade67bc000080001c0210f805ec000080002e151d4d0a75000080005adc46f524cb0000800077fe6d3b4184000080007e967d2163960000800019840f600558000080003bf026550d720000800061924bf524b5,
    0x600040002000000080004b73323412760000800062b547d01c1b0000800073ef601e2b6c000080007d5f758f4416000080007f7a7e2066c90000800041b92aaf0f57000080005f6044781a450000800072ae5dbf29e4000080007cbf73063f6d000080007f5c7d155c0b000080005f304a3b2107000080006000400020000000,
    0x45b01b7500008000703559f92815000080007cb973c14154000080007ee37ba0592600008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000,
    0x481a000080007f3e7d3b676700008000347c21080b65000080004b0231a11248000080006720507123ec000080007b9072cb4625000080007f1f7cb06380000080002d141b760912000080004a20329c12a60000800067d3535125c4000080007b1872924591000080007eeb7c9462d20000800053fe363e1303000080005fd0,
    0x80007daf77594a6e000080007f7d7e6f62b2000080002d861d500acc0000800057343eee1979000080006d635a872b37000080007a8c717744d0000080007ec97c3560e600008000450e35af1a7b00008000600040002000000080006000400020000000800043362add0ee40000800065644c0820d0000080007ca57457,
    0x80002d2f1ca70a3d000080004f8f3684147b0000800067954ff321fe000080007a5d6f4b3ec6000080007ebb7c6f5a68000080002ee41dcb0a9d0000800053f83a431638000080006aec538b23bf000080007b2670f03f7d000080007f0a7dd065840000800036fa23cc0d4500008000608046f21c8f00008000746f627c2f6b,
    0x74ae664834ae000080007e287a5152ba000080007fb67f406d8e0000800028ba19d009240000800057523ed7184a00008000710b5fe22ebb000080007d6177ab4a92000080007f467e2464f40000800043982d41126d00008000653e4c41218c00008000766b65f933bb000080007e55794a4e16000080007f767e54680c0000,
    0x43f21a5f0000800071dd5eaa2bf5000080007c2872f14265000080007f0d7c5d5f54000080005f6d4b8b21bf00008000600040002000000080003277208d0b96000080005a39421f1a1400008000723b617b307d000080007e0c796450c2000080007fae7f106c3e000080002fe31f160b11000080005cab45cf1bed00008000,
    0x43a1000080007f687d8864e1000080003e86287a0e5e000080005e5544f81ad10000800072325f582bd3000080007d64766c48a2000080007f9d7eca6e34000080004b643319125b00008000690a506c20160000800078ad694a335a000080007eba79c04c8f000080007fca7ed766ab000080003b5726660da2000080005ddc,
    0x8000683d52f4230e0000800077a86a563572000080007e817a944fb9000080007fba7eec66c00000800052c33949153d000080006cbe54f4230400008000799d6c3b36c5000080007ed57aec5172000080007fc27ef46ad8000080003f8529a40eb8000080005f5545751b230000800073205f972bbd000080007d15749d,
    0x800048453a5e1d8300008000600040002000000080004db733c712c30000800068764e7a1ff800008000785b6742330f000080007f0f7ad251ff000080007fd87ecb6865000080004b4634c2142c000080006a8b558a268e0000800078b66a76375c000080007eb97a0a50c0000080007fc77e6566a10000800042262d91108a,
    0x739b61fd2ee3000080007dd078894e64000080007fc07f46721800008000346b21be0be4000080005bd6420d19420000800070b45cea2afd000080007cbb750f492c000080007f977e6c68980000800023f716ae07ed000080004961327c129e00008000626b4c6220dd00008000762d6872383a000080007e1f79ca5f5a0000,
    0x7f106e3800008000493c31861256000080006d1b54af2343000080007aad6d693848000080007f407c695656000080007fdf7fa4714a00008000332821190bbf000080005e0a450c1b2600008000738b61b22e8b000080007dae77964bdd000080007f9d7ed16adf0000800036b7238f0cad000080005e7d45561b2300008000,
    0x25df000080007bd470323a10000080007f657cd757b3000080007fec7fb3734e0000800043702d8610a5000080006b415491237d00008000799c6d9338fc000080007f037ca65a17000080007fe37faf75b500008000388d253d0db500008000615b49711d8d00008000743764d731d4000080007e3e7a205171000080007faa,
    0x800063cc49851c7900008000745861452c7b000080007d5574f143f4000080007faa7e06696d0000800035a322af0c4e00008000557a3b4f165b00008000695c53be242900008000778f6a0d39b6000080007e687b1a626f0000800054b8423e194100008000600040002000000080004c2e342e134400008000702c59b4,
    0x80007ef57b735514000080007fe87f9f76540000800042d62d57111a000080006748500422320000800076c2668e3349000080007e0777ae4ba4000080007fc17eff6fc60000800039a525ae0d660000800056343c4a1708000080006e8c592a26c1000080007c9f74054417000080007fb77ef57420000080003ed629510e96,
    0x719461342dac000080007c5874214008000080007f187b1053c9000080007fca7e86615a000080007fec7fb96b2b0000800070f6580425c5000080007af26bec33e3000080007dfe77a1435b000080007f377d32513a000080007fdd7f376506000080004a79331f131a000080006e675737258b000080007a3b6cb537ea0000,
    0x7b9e64d90000800012a80baf042b000080002b221c280a340000800039aa281b0f1a000080004b80378e171a000080005f9f4fe2360d0000800026a21ab70c06000080006000400020000000800062bb43801c3800008000719a55501feb000080007aab68d92fcc000080007f33798049dd000080007fdf7e225e8100008000,
    0x1855000080006f905b49290e000080007c4a74e94908000080007f977ec2723e000080002f0f1e630ae20000800056843d9c171b000080006b0455662582000080007a8071494308000080007f707e3b72ca0000800020a014850721000080004b4c3318125300008000612648991ca00000800076b166e2358c000080007f11,
    0x80006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080003c89281d0e3500008000695a50741ff600008000789668e63289000080007ef77aff5486000080007fec7fc67821000080002db91d180a30000080005a554073,
    0x80005cb7478d1e4c00008000740568ea500600008000420a2f76147c00008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000,
    0x44942d9d0e6e000080004b4936fd1254000080006b5059b92804000080007c6a755546c7000080007fa87f0879640000800039ac248b0c24000080005cf84322188100008000685f53ec23e400008000779b6b8b3e74000080007f137c7269ab000080001edf13810709000080002025145607e400008000335a24280d7c0000,
    0x40002000000080006000400020000000800060004000200000008000509538ac1831000080006f9b59e02cfd000080007a366d9c3ca0000080007ee97bec5d69000080007fec7fdb7cd2000080003fb029d20ef9000080005f2444fe1bcf00008000726960f42e9b000080007d7878375213000080007fd07f45756c00008000,
    0x2000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000,
    0x80007cbe7ac06dfc00008000177b0e8504cb0000800029611ba8098f0000800043d13077127600008000693e5502289b000080007d8776d3592a00008000063f03fd015400008000126c0aba044b000080001ac51041055d00008000223319e90a880000800051cb46da336a00008000103c0af7040b0000800060004000,
    0x8000630949801c9e00008000742361f72fca000080007e7578a756d6000080007fec7fd47c190000800032f321580bf80000800059bd427b19fc000080006dc95c4c2bd4000080007b5075034e3a000080007f9e7edd778a000080002d061c9f09bc00008000529c3c9b173e00008000673f51fe23bc0000800076a56c6a4213,
    0x60004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800040e82a9b0f5d0000,
    0x4000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000,
    0x2000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000,
    0x800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000,
    0x800054363a091914000080006af652f127ae000080007a596c6b3b45000080007f0f7c265c4d0000800050963f6322c00000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000,
    0x600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080003e2e2ad0150c0000800056503e3a1ec9000080006b1a540a2acd000080007b5b6f05407d000080007ef07d0961030000800031661fdb0cc50000,
    0x10e205c8000080003c02259d0cbd0000800060f84b11260e00008000797c6db33c25000080007e407cee66940000800053f144492d2b000080005bc648e72ffd000080006443518932e800008000788d6a553b60000080007d5d7835510900008000600040002000000080006000400020000000800060004000200000008000,
    0x648b00008000691056282a38000080006000400020000000800060004000200000008000320e1d5c0963000080005ab343cc23f400008000788f6c2e450d000080007e887d0f714d00008000263b171607e500008000371722e50bec000080005cc44772254f0000800078366c0b41d9000080007ecc7e006bcf000080001d4b,
    0x800060004000200000008000600040002000000080006000400020000000800054aa3941162a00008000689b4deb204d00008000783066e93114000080007e9e791c4a5e000080007fc17f096ce80000800046972e1410bf00008000613d45671b250000800074c8612e2c5f000080007ddd75fb4388000080007fa47e39,
    0x80007eb07cad69e30000800068c94cc223f900008000686253da2775000080007823670d3445000080007ec679bc4c65000080007f9f7e3f648e00008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000,
    0x552339ef161e000080006f1a535d21fc000080007eb679bf4e40000080007fb47eb86c300000800042d52a0f0ca300008000540c3926155f000080006e4857aa27f9000080007d1f753548c4000080007f657d9e69500000800030d81b120940000080004c2e3271123400008000688c53ba27d80000800079e370dd46880000,
    0x28ca0ea80000800061cf46711b5300008000755962202dfc000080007e4978684d6a000080007fbb7f3d6a4400008000373d239e0cb0000080005b0d40c718d60000800070335bb32a8b000080007c4b73b447ce000080007f797e16688a00008000528c438e25e8000080006000400020000000800060004000200000008000,
    0x33a5000080007ec87ad65231000080007fbc7f5c6e290000800033a720950bb20000800052cc384d1537000080006934505a219d000080007ad56e693b81000080007f117d78612b0000800032fb201e0b770000800052f7384415870000800069b1509b2275000080007af36eef3bfc000080007f2f7e006a56000080003ee2,
    0x800038a1243e0cae0000800058dc400b188900008000714060ab30df000080007dc9795f5475000080007fbb7f6b74b2000080002cc01bee099c0000800053c63aba159c000080006e3c5c252d34000080007d1577614cf9000080007f737ec0706000008000498e312913420000800065b54bb9203f00008000770b6665,
    0x80007feb7f6f6ef000008000459c2d911086000080006008447e1a4000008000747862362d9e000080007dfc76f445e2000080007fa57e65655a0000800068aa565f2b0800008000600040002000000080003c36267b0d630000800059543f00177c0000800070865c772be1000080007e1b792351de000080007fc87f717413,
    0x618a46631ae8000080007540627b2e12000080007e5b786f4a61000080007fb57ed368f60000800040ea28e00eeb000080005e0d432f191f0000800072665e0b2aa7000080007def774f48f9000080007fc17f2371350000800051a136e713c9000080006ade510e202a0000800079ce6afc3504000080007f3f7bb452ac0000,
    0x7aed5655000080007fd87f286e030000800041c129650e41000080005a024179199100008000703760f231d7000080007d0f78d95446000080007f9d7ef36dce0000800059b83e29180000008000706e584f2452000080007bbc6ffd3bd3000080007f657d075a77000080007fe87f9e738a000080004a30304b111200008000,
    0x220e00008000791e6ccc3abe000080007f0f7c8d662900008000525144e32648000080006000400020000000800052f236ce13090000800068334d951e4500008000787e67cb34f5000080007f5b7c315658000080007fe87f776ef00000800051db3697147900008000637c48fc1c870000800075bf63803368000080007ed0,
    0x80003b0e26190d40000080005cde422c19140000800072655e782b85000080007dc9781f4dab000080007fd17f797527000080003c8a26e20d86000080005d6c41ec184e00008000719a5b7c27e3000080007d6475664786000080007fbd7ef86b9f000080002e951d8e0a4c00008000502236fc14080000800067765054,
    0x80006e235c1b2cd7000080007da678f34ff1000080007fb77f4e751d000080004dcf345112ee000080006d0a534f2172000080007af16d1837ca000080007f727d20599c000080007fec7fcd75470000800038ad24430cac000080005c1e418218960000800072275dd82ae7000080007df477ee4d8a000080007fc87f686f31,
    0x600040002000000080004a7b31ed11de000080006b5652fa2161000080007aab6dd3399b000080007f747d6d5c4d000080007fec7fd479260000800041d52b740f140000800064cf4c0c1eac0000800076e7687235d7000080007ebc7bec5a42000080007fe37fb379aa000080003456219d0bd70000800056393d20171c0000,
    0x767d4506000080007fce7f5174ed000080004a2e322d11d60000800069054f351e3d00008000789f67fc30f0000080007ee579a24a9c000080007fe87f366e400000800041522b1f0f4c00008000606546191a4c0000800072165c8a292e000080007c2b71483e8f000080007f6d7cf165e10000800060704cee23e100008000,
    0x15d1000080006ebc576e2444000080007abb6e1a39a7000080007f477c9e5945000080007fec7fc2796e000080004c47338e125f000080006a07512120420000800079766a27340f000080007ee279c74ba6000080007fe27f316ed9000080003e9128950f880000800057873f6c18630000800070ed5c302891000080007d9b,
    0x80007f777b074dd7000080007fe37efd5d7d0000800056733ba51ace000080006f6b5b862721000080007aab70004946000080007f867e216419000080007fe97f5c7113000080005b5843e819d70000800070005842284200008000721e68c239f2000080007f3b7d6b4d89000080007fea7f8c6e8300008000556c3b58,
    0x80006b035327220c000080007adf6e5e3926000080007f877d88681b0000800021d315840762000080004aab33e6131a000080005ec747751c72000080006f975cde2ba5000080007b80719752e3000080003cad2c0a116800008000600040002000000080005f7546ba176e000080006a744e7e1b7200008000779d65a72e7f,
    0x7fec7fcb78c00000800034db21cd0b9a000080005f76444f194400008000731c5e1a28b6000080007dc976b146cd000080007fda7f59736300008000336b20e60b7f00008000531739c91523000080006ad853712346000080007b9171363efe000080007fb27f0e7502000080002f761e140a730000800055f83be315ef0000,
    0x4000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800046842ee61087000080006a9a50951f7a0000800078c5681030dd000080007ef17a8d50ba00008000,
    0xe1b000080004dbe3805161e000080005d3046c31de0000080006f885f403084000080007e607ad56ac800008000638c509927da00008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000,
    0x80007ef87b065430000080007fec7fc67a7d0000800040fd2cb4139100008000568e423e160d000080006fd75b482bf1000080007d9277254892000080007feb7fb27d160000800049c632fb11820000800066244bfc1d190000800075fb62f82cf9000080007dfd772948fa000080007fe07f6878e1000080003c1e2858,
    0x8000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800057cd3c1d18150000800073a25e4930a4000080007bd0706b4308000080007f277ca36107000080007fec7fe47e6c000080004c1e34411446000080006e0c5652235b000080007a6c6c1d3643,
    0x633a518236b2000080002b451c710a0f00008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000,
    0x3d1f16f6000080006c8656ac26a1000080007b5771e4440d000080007f487dfc74d4000080002d551c8809d9000080004dad356313a1000080005f7c47461c0d000080007510630c3129000080007ecb7a0760900000800018f70f6d05400000800030f6206b0b310000800042912e52117a000080004cca3ad018c700008000,
    0x2000000080006000400020000000800047dc2fa010f0000080006c5550f01f740000800079be686c3118000080007f227a605231000080007fec7fe07c11000080003c6c27860db400008000628f46f51b2d0000800073d9601e2ae6000080007d3175f34860000080007fc97f3875e700008000340b21d90afe00008000566b,
    0x800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000,
    0x8000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000,
    0x6000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000,
    0x4000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000,
    0x3ff8000080007f927ea2677d000080003d7326aa0e470000800055fd39531635000080006bef50c2218e000080007c236d89356b000080007fa27e055fda00008000572f40581b960000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000,
    0x80006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080004ac3319615e5000080005eef43121ff000008000712a58792962000080007d5a729e,
    0x80007a9c6e55463d000080007f6c7ed5730f000080001ec90f8404cc000080003aea200108eb000080005f0c46d024940000800079046cb13baa000080007ec97dd46ef1000080006b76607b4db7000080006ba758503d9500008000724161143f75000080007cf373f748b4000080007f1e7c9e5d5000008000600040002000,
    0x74185d7f284f000080007e35763c3fcb000080007fd47ed069b1000080006cc05656246800008000600040002000000080006000400020000000800043d128aa0aeb0000800069ef4f1f2a13000080007ce373844f61000080007f7b7ed2795c000080003d63257909460000800048e12e350e9f0000800066804e822aa90000,
    0x400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080005ad43d351e2f000080006bf34c4c1b890000800079e369293194000080007f4b7b134b1a000080007fec7f7071620000800049782a840e05000080005e2a4040182d00008000,
    0x1766000080006d1c56fa289d000080007ce474ac4a65000080007f487d5b6d4e00008000555540001555000080006a36677d46cf000080007c0569da3c39000080007f9d7d4b576f000080007fec7f716d9800008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000,
    0x800060004000200000008000600040002000000080006db736db2492000080006eb4567d2983000080007f957d4f5830000080007fe57f44701000008000492536db12490000800066273b14162700008000754162812b65000080007f397b21541e000080007fce7ef56e26000080003b001b0007000000800053fc3581,
    0x80007cc2714d3bca000080007fa17edc6ee1000080004b8c3190117f00008000653c48fe1bd400008000766561062a43000080007e8f777c44a7000080007fd57f536baa00008000428f2afb0f13000080005f1042c019130000800071e65af82696000080007cfa72293d2f000080007fb37e4a644600008000567e42341e4a,
    0x55d33b2d1802000080006b4c5186240c00008000786b66c832fa000080007ece79f44cc2000080007fce7f7672240000800045082c710fcf000080005dd440f8185800008000704456772383000080007d0471e83cf7000080007f9b7ed06a90000080003f08281b0e240000800059023cf3175e000080006ea2546f22e90000,
    0x5c4328d9000080007e1f77764baa000080007fd27f737791000080004b0e314f112e0000800061cb46231a7100008000725c5dbe2be0000080007d6b75fe4c22000080007fc47f6578cc0000800032591e5c0a0a000080004f9434021187000080006902533f26b7000080007b42727f433c000080007f6f7ee175d900008000,
    0x1ed8000080007b5d6c7d324f000080007f6a7bfb50a9000080007fec7faa74de000080004f1830aa1a91000080006401498c190b00008000764e62232cb5000080007e1e76794267000080007fc77e9668530000800066684f2f21b200008000600040002000000080004e8a33b4122500008000610244e5192b0000800072e1,
    0x80007fec7fd679ba0000800051f23429101e00008000664048661c540000800076fb635c2cad000080007e97784046fb000080007fcb7f066de9000080004e7533721341000080005daf445219880000800072b55e4f299d000080007e2676fc42b0000080007fdb7f517244000080005c923a16148c000080006e5454f7,
    0x80006e3b54da1fe90000800079eb66bf31a3000080007f317b265254000080007fde7ed76b5c0000800045a3325113b90000800059fa376114c8000080006d1d578a2bce000080007cb075fe4cf5000080007f667e0970a60000800061b244d01b0a000080007328585d24ab000080007d2e72313d0d000080007fbd7dde59e9,
    0x36d7228b0ba70000800054063951149e000080006a7a51522051000080007adb6d3738c1000080007f717c9a5dc10000800054ed42051ec4000080006000400020000000800063d747ae1c290000800074a254041e26000080007bba6adc33c2000080007f8d7c865160000080007fe97f3c6c690000800069a24bce179d0000,
    0x5c0d27a9000080007dee75d14471000080007fd67f476f9a0000800042d42bb50f09000080005f78433b18c80000800073625cb127f5000080007e0e764a4459000080007fe37f7a75ee00008000455f2d410fa20000800061dc462219ca0000800074205dff27f0000080007e2d7662443f000080007fdc7f3e6d7000008000,
    0x7ba000008000332e1fee0a8e000080004e563451127400008000689f53dc27b0000080007bb473584484000080007fad7f1c783f00008000561e3ae815ac000080006e9554fd22d0000080007ae36bbd34eb000080007f627c60542a000080007fec7fcb77e10000800042802b220f43000080005f7b43bd19370000800072c2,
    0x80007fbe7e11681a000080005e1f47c11e9900008000600040002000000080004e8f340b12540000800069464f621d070000800078a5680131c8000080007f0d7b62537d000080007fec7fd37b5d0000800049b02fe5110e0000800066884b781c880000800075e364623084000080007e51797651da000080007fe67fae,
    0x80005c043f30169f0000800072005bf62796000080007dfc75d6416b000080007fd07f14759d000080005a133e26162d000080006c3f51241f37000080007992678d2fdd000080007f3a7a674c79000080007fec7f9a748a000080004b283301138e00008000633848d41aec0000800073bd5e122b2f000080007dbf75093ff3,
    0x7d6079c3423f000080007fa97e156b8800008000643748011b5c0000800073715dbf287c000080007c1c6f9c3984000080007f6a7c5e59ad000080007fec7fdf7d23000080005d3342bf19ac000080006b0d52e0209a00008000789569bf328e000080007f0d7aaa4db6000080007fec7f72733400008000438428ae110a0000,
    0x55554000000080005d173a2f174600008000772c53dd1a7c000080007def744d5134000080007f917dd56f8300008000638e471c1c72000080005b6e4925092500008000700060002c00000080007bbc73333ae1000080007f677d026c4300008000517445d122e9000080005aab40002000000080006d3a5c2928f600008000,
    0x75b6000080003d6a27370d85000080005da141be18070000800070a958f82516000080007cfd72e73dea000080007fc57e58699a0000800030611e5b0a4800008000511c371914300000800067884e5e1f4100008000796f6a1a3490000080007ec87a065854000080004d3537e0176800008000600040002000000080006aab,
    0x80007a006a513265000080007f207aff508a000080007fec7fd67a65000080003dd027f10dd80000800060d2450a19130000800073f55de727d8000080007e24765a42f3000080007fdf7f4a6f72000080003c75262c0d4a0000800058943d67160f000080006e3a556923be000080007cc972ee3d16000080007fdb7f39,
    0x80006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000510c376f13f0000080006e0b54e621b0,
    0x7f0379db4bc8000080007fec7f957965000080004b733360136000008000612445de1ad70000800071d5597b260f000080007b516d30375b000080007f9f7e1770570000800067c152622bc600008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000,
    0x43581aca000080006fc059c62515000080007b4d6e293886000080007f6f7c195594000080007fec7fcc7b4000008000462734ec13b10000800060924ab4182400008000724d60ec30de000080007e4d77c145c4000080007fec7fc27bd100008000571a3c0d1551000080006faf565220b200008000794068ea31d000008000,
    0x20000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000643447811b110000800075065eaa27df000080007d1872213e56000080007f9a7d615ede000080007ff47ff07f1f000080005e49,
    0x8000566d3e3f17bc000080006e83590c27dc00008000756a697945a0000080003d422a5f102900008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000,
    0x80007fe97f6972c7000080003b5026a70d30000080005bf4415518a1000080006ec4580e2554000080007c73737041c4000080007fce7f3e778200008000395924d30cf6000080005bb7412017c2000080006eb456d724a9000080007b2b6e6c3b05000080007f967d1064f000008000279318b408cc0000800041b02ab90f0c,
    0x6000400020000000800060004000200000008000600040002000000080006000400020000000800051aa371d13d7000080007004560d2240000080007b316be53387000080007f587b7b51aa000080007fec7fe07b4c0000800042742c5e0f4500008000681b4c0d1d2c0000800077df65562da8000080007e91785949cb0000,
    0x4000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000,
    0x2000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000,
    0x800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000,
    0x8000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000,
    0x800060004000200000008000600040002000000080006000400020000000]

/-- Av1 9.4. -/
def Default_Coeff_Br_Cdf : Table where
  name := "Default_Coeff_Br_Cdf"
  «section» := "9.4"
  sizes := [.name "COEFF_CDF_Q_CTXS", .name "TX_SIZES", .name "PLANE_TYPES", .name "LEVEL_CONTEXTS", .between .plus (.name "BR_CDF_SIZE") (.num 1)]
  values := .numbers [4, 5, 2, 21, 5] 16 (0) [
    0x8000388828ca1618000080004284316f1b9c000080004f233d1823d8000080005d514c122f9b0000800068c25ab23e6a0000800058e44def38380000800013070cf506a00000800029321c950edb0000800030fa22de1286000080003c4a2c3f181a000080004c2f3acb2208000080005ced4c9130f8000080005e6e50ee37da,
    0x36c4276b14f400008000420731181b3f0000800050373edc252000008000600350ae34de0000800066ae59793e5f00008000210e16e40bda0000800035c026aa14d9000080003e802e03197b00008000499f386c20b400008000558c44d52a54000080005fa150f135d80000800053b246812f68000080001c4c13800a140000,
    0x4d402f73000080006b295bc33d2c000080007104654949ca0000800071e4677a4d6f000080002cd81f69108700008000440832351bc4000080004f1a3c5822b5000080005c6249b12c900000800069d959b93b3600008000741768504c540000800078d8708f59f8000080001c32134609ca000080002e5120b2110500008000,
    0x2f4600008000685559733ce90000800059624e4e385e0000800013b80d5206c800008000273b1b2a0e16000080002ed02126117b0000800039ba29fb16e400008000497338392041000080005a4549db2e30000080005f5e517e384600008000376927ba1540000080004a7a37c51eef00008000549141862600000080005fa8,
    0x8000637d54c03c640000800026fe1b7c0e7b00008000437e32341bf1000080004e283bf6229f000080005ae748f92c9f00008000671557d73a7e000080006e6a628d47ab000080005f2754513da9000080001eb6153e0b060000800038d929011634000080004298313b1b57000080004f263ce02363000080005d034ba8,
    0x80002b491e460fea0000800041862ffb1a73000080004cab39df20e70000800059a646d82a9e0000800066b955d037c600008000707862c9460300008000748469284d900000800019c6119c08f3000080002b021e0f102b0000800032fc244c133a000080003e022db8191c000080004b843ab32213000080005a974b312f8a,
    0x228217c50beb0000800029831d0b0f050000800031d023e21363000080003d8f2ea91a5e000080004d5c3e962642000080004d333f69294300008000353626111455000080004bfb3924203a0000800055c942ca276f0000800061784f9a31d6000080006c0f5d413f8900008000713d65fe4bab00008000700065da4d8c0000,
    0x41422620000080005f6e4dde3079000080006a765bf43e500000800070d265d74b6a000080005441492a34190000800019bb11ae092d00008000345825b7144c000080003ccd2cd218cc00008000474936b61fc800008000532942c7293d0000800058cb49df301b000080004ce940142bee000080000ef60a24051f00008000,
    0x1f3000008000549f433a29c2000080005a504aa42ed00000800059f24ad735fb00008000134c0ce006870000800024ab191d0bdc00008000284a1bfa0e2e00008000301122c412d9000080003c302f4d1ae60000800048f83b7e25c00000800051d5412c2a76000080002ad11e72102a000080004982378c1f4400008000538d,
    0x8000180112a30b4b00008000147c0e4e091b000080003132244413d6000080004e563b9324010000800056cc448929c4000080005fd44e5d315e000080006a405a083da300008000713865d649f50000800071d568174d180000800020e8168b0bac0000800032442322149a000080003efc30061ad400008000479d374a,
    0x80006d555f434768000080000b1b078d03d100008000149b0d96073a0000800015b20fa0084f0000800018081104090e000080001ce514c50b63000080002a291e70108800008000443d33e61df80000800006d004950258000080001cd915240a2900008000246c17e70d590000800023ef1abd0dc00000800026011dc711f6,
    0xce30942043e000080002adf22e90fec000080002aab212f0bda00008000268c1d170974000080001d4817d80bb60000800010b40da30909000080002a56240d16d200008000233518f90d2a00008000443033591d1e000080004d593c3e23b2000080005671462e2b2f0000800060d551d73615000080006649588f3dec0000,
    0x394d21ea0000800050ee3ba6218c00008000567145bf2820000080005e654afa32a20000800067c155c03d4b00008000641352c93c2d0000800010250b5c05c10000800015bb0dda072a000080001f7a159d093c0000800029391d6c1021000080002e86232f13360000800042e33582215f000080004fdc436625f200008000,
    0x2000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000339525a41306000080004c2c,
    0x800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000,
    0x8000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000,
    0x57474ccb38880000800014ea0e2107370000800029831c690e930000800031e8234512d1000080003dbf2d151899000080004da43bde22ed0000800060194f4133660000800060ad535d3a9300008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000,
    0x1c6e0ed1000080003b242aa116ff00008000434431ba1b73000080004e8a3c2e22f9000080005c484b452f260000800065b258003c7a00008000536a469730b000008000207f16480b8a00008000387c286315a80000800042fc31991b9000008000513d3ef024c30000800060894fb43264000080006b8d5e6241a600008000,
    0x1d700000800053bf406724c200008000619b4ed430b7000080006e8b5f5a405a0000800076526c12512700008000783a70e75b80000080002246174e0bb100008000332023c31298000080003b562aa016970000800045fb33f51c9400008000544142c127cd00008000631e544738aa00008000649556d83cd30000800028cf,
    0x80003b862b471791000080004bb23a102192000080005e3a4e1432fa00008000636956c03e7f0000800040462e8e19300000800051a13e3922f9000080005be9483e2afa00008000675e55953624000080007129638d459b00008000754a6b0a513c00008000743c6a9a52620000800034ed257213b8000080004861352e,
    0x800069315a363ca900008000705765854b76000080005ab850ec3d9100008000232f185a0ca0000080003b502aed174800008000454533991cb80000800052663feb25760000800060ea4fb23249000080006c6e5eab41b9000080005d8d535c3dac0000800015c80ebb076c0000800028611be30e5800008000303b21eb11ca,
    0x74e26a0a4f0b0000800076f66ee458d9000080001eb514f40a8e000080002dd31fda109300008000359425e813e000008000410c30431a2c000080004f8d3e5e24d5000080005def4f3b34cf000080005fb752e13a33000080002cb01f7b109800008000452c33321c71000080004f8e3cd022fb000080005c594a2d2d8e0000,
    0x4d0c34ed000080003c3f2bbf17f20000800050ce3dad2355000080005b4547ef2adf0000800066b954cc35c000008000707162f745750000800074bc6aec51f500008000710467b9516d00008000343a256013fa0000800047ba350d1d400000800051903e3c23a2000080005e434b962e40000080006bf55ca33e1800008000,
    0xbae0000800037b6281715820000800040602f981a51000080004baa3a0921a100008000591c47e72c6300008000656056673a5b000080005ce551f33bb10000800012420c58063e0000800024d3196a0d24000080002c3c1f2f104600008000367a279f156e00008000456d35331eef0000800056e647ce2e44000080005a76,
    0x80002b311e40104700008000362b271214d300008000432632a41bee0000800052ec43bd2b8e00008000592d4ca13688000080002e82211f118e000080004a6838021f8a000080005512425226ea0000800061a850063240000080006daa5f9541d60000800075316b7e524e000080006b1962a54f190000800020bc169a,
    0x800062dd51ce3432000080006df9604442b40000800074c76ade50530000800076196cb35668000080002ceb1fcc10b100008000427031331a56000080004aac38a920c200008000570844da28d50000800062e1523f34d0000080006d7e600a42480000800070f0643c49400000800016360ec8075b0000800025ae19e50d98,
    0x38032a5d17b400008000404531261cd40000800053f342ab2722000080000c8c085904210000800024c018550c77000080002cf31f4b105d00008000377827971556000080003f622f5b1a91000080003ef331dd1f0a000080003d6d2ab216490000800038a12910164c000080004f5f3d2423360000800058a7462d2a2a0000,
    0x3dfb2933000080003e3233ba20560000800028581ca50f2700008000472235b91e8200008000502d3e50248d000080005afc49a42dc80000800065aa56243973000080006ca9601444f0000080006c7e616249450000800013170cfe069d0000800026351b360e74000080002b6f1f4a10d800008000310b23ee13ea00008000,
    0x54f40000800026b31abf0e1000008000297c1b210e31000080002ce4202511250000800031162485143f000080003a162bec18a5000080004f343eac263c00008000678e5565329700008000148e0d820698000080002b781cb80f9100008000366325f012cb00008000434232cf1ab10000800050813de223920000800049e7,
    0x80006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080003c1e2bca17fa0000800051d8404e249c000080005b1a48fe2d1800008000650f54bd3689000080006d315e893fe700008000737867d54bec00008000762f6de9,
    0x8000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000,
    0x6000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000,
    0x4160258e0000800066dc579e3bf30000800063a556cf3f0a0000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000,
    0x471a000080005f40524b3ac8000080002bf41e690fae000080003e832c99180e00008000489b353e1d4b0000800055eb42fe27440000800064f25493365e000080006f23637d478d000080005a894f3c3b5c000080001aea11eb08ce000080002c9c1e810ea40000800034eb24d012cb00008000420b2ff319c8000080005354,
    0x800027a01aae0e1300008000356d256612a30000800040a62f0b1960000080004d8439dc205d000080005d3e4abd2d29000080006a315b7c3e11000080006cf75fb543f20000800038a2285f152500008000487035081d700000800051463d80220b000080005a7e46db2a570000800066f4560337de000080006f896302,
    0x800060bf48b327ed0000800060ea4c102e26000080006f9f5f0f3bde0000800076dc6bde4e75000080007b6773ff5d2d000080007ada74545e3400008000401b2cd5163e000080004cb13aa82184000080005742441127940000800065b15385346900008000714562f843af00008000772f6d0b534c0000800075f86c385498,
    0x4bf7393220690000800058c0461129ad00008000665e55dc37f5000080007036640247e4000080005d0c53233df3000080001a8b11d708f5000080002ac91d4d0eed00008000330a23e312ab000080003f0b2dee18fb000080004fe73dcf23fd0000800062cf533837850000800064aa576c3f56000080004f6138de1e090000,
    0x32fc1b4600008000543541b826c30000800063c954d4394200008000616a52a33861000080003a4029bb1663000080004dfb3a5c20cb00008000579143d1275c0000800062f450a5323d000080006e0f5fbe41580000800073e46a0e50bb000080005f9b547f4094000080002dfa203b10e40000800041fd30651a5a00008000,
    0x4dae0000800079f571da5a3a0000800074126b86560b000080003b942c6b160d000080004f673a63218b0000800058234371273600008000649d531c33bf000080006f9d60fc41fe00008000747d6ae8510e00008000759d6cb956c200008000259e18fb0cc70000800032d623ca12f4000080003aca2907152b000080004539,
    0x8000616256533f500000800016e80f6e07c200008000264e1a5e0d77000080002dd5202f108c0000800038782905162a0000800047e2372d1ff1000080005a394b03314d000080005e19513e3866000080004ac835e91dc9000080005c77475b25a500008000616b4e612ed9000080006d8e5cc33cf90000800076406acd,
    0x8000390428fb15e7000080004f293bc221a400008000599a4639298500008000659253ea35060000800070f1635944fc0000800078016f6256d00000800072126b1e5923000080002a541d930f65000080003e5c2d5e18bd0000800047de35aa1e060000800053a840e426270000800061234f9d31ec000080006bc15dd94099,
    0x4aa9377b20750000800053d2419127e8000080005ff94e3d3014000080006cba5e2d3de00000800075bb6c6651b1000080007779700c579b000080001cf413eb0a1100008000295c1cf10e480000800030e62287124a000080003ad12ae017f2000080004bcb39f92089000080005d3d4dd43348000080005aa64d5835010000,
    0x21e511f1000080003b502a8916e3000080004787365e1ee9000080004bd73d6626fb0000800047b839c22350000080004b1a38801fbd000080005b71475329ce0000800062c84ff8318b000080006ad85a4a3b8100008000730365eb47ed00008000781f6ef5558b00008000791670e55a7e000080003bcb2ba0179b00008000,
    0x3214000080006c2a5d3f3f2900008000733967d24c5b0000800073c86a6e52d700008000209d168e0ba10000800034e925b81411000080003c182c3518590000800044f9340d1d73000080004f133d9e24ca0000800056d1468a2c9b0000800058b547bd2e1b0000800014480d8f06c2000080002a271ce40eec0000800030de,
    0x80006621595e3b83000080006f6e63a04e5d000080001f3b15fc0b360000800030bd1eea1109000080003876271912680000800047ac33c81c7000008000543c42302677000080005ab94db734c1000080004eac43b1303300008000333e24c213ad000080004dac3ac8214e0000800056c643b427f00000800061ba4fea,
    0x8000600040002000000080004a3d38251f03000080005b5049072b4a00008000628350653203000080006c6a5c613e44000080007365673749e500008000797471b3582a000080007c96778a6438000080003a9a2944161d00008000487d328c1ac70000800051183fe824f000008000539b41012636000080005e5b4df632b9,
    0x6000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000,
    0x4000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000,
    0x2000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000,
    0x80006f825f8d3ea00000800076646c2050fd0000800068305b1e42f900008000241d17d20aeb0000800030061fe50ef80000800039722662123500008000475b32b61a42000080005a854607279c000080006cbb5e0441d6000080006b9f5ee1478b00008000600040002000000080006000400020000000800060004000,
    0x8000716a64ee468e0000800076b46d3053b10000800050893a8e23ca000080005e7e46992af30000800063a7512a2c5e000080006fd05ccb3993000080007587686b4a53000080007a1d717457750000800076706c5454b1000080004421305a1966000080004e0e39061e74000080005646402d244a0000800061f94e7d2d85,
    0x7cbe77396ae7000080004d212aab155500008000537a33f11f89000080005d954b612d3a0000800067244d71339200008000778169f84b2d000080007c5c74c85f4d000080007baf75d05afe000080002e831a780e5f0000800041e023801322000080003f0f2bf616460000800051f43a981e260000800060e84da92eb40000,
    0x16e40b33000080002e7e1fd3108c000080003776268a137c00008000436d30d21a2c000080005543416424e900008000697b5a6d3cb1000080006cf260ed4762000080006aab40001555000080006ccd599a399a000080006ea55d4a363d0000800076d15c6a3840000080007a436f2c5a23000080007cc477cf614800008000,
    0x281500008000645d50803080000080006de95c4f3c620000800076216a7f4c190000800079d771f65a13000080007266678f4ff2000080003f7f2d70188b000080004f8b3be4214d00008000592245d627f900008000644a516e31cd000080006f4c603540bd0000800075c46b554fac0000800065f55a8342e40000800021ce,
    0x8000643150e933b200008000738c66d448230000800078f1710958c400008000780a6f8759ac000080002d021d1c0ccd000080003a0d25e811820000800041f22e9617f10000800049b137af1e2f000080005cf149ca2a0f000080006a135b033dc1000080006dd0600a44d0000080004cd2393f1f50000080005add465b,
    0x80004d403a9a216800008000636c539e373b0000800069c95cb542d900008000503734e8206d00008000595939aa22da000080006e3b5c292c46000080006ffa5f24394d0000800073a368a95169000080007d97779b644a0000800079ab71496174000080003a882e691d9000008000600047b620630000800057d144b82bad,
    0x7a4b72935ab00000800076026e3e586f0000800034b5252813ed00008000465333ac1c9500008000506c3d012252000080005cd24a072be6000080006a3059cf3a580000800073ae68564b5a0000800069ad5f384730000080001a7e11c908cf0000800028921afe0d8d000080002fdd21a81167000080003c122b7016ef0000,
    0x717b5eb70000800026af1bf60d7000008000305d20fe12050000800038e828b314e9000080003ffc302119ae000080004fe43caa20cb000080006280519534da00008000677858d23dcc00008000455833581bff00008000570a438026d60000800060b04d912ea2000080006b415a493aa60000800074c7688a4a8300008000,
    0x309a00008000681a51d330cf000080006dcd59fc383800008000738c64504a6e0000800078876f2557a0000080007bd274f660e1000080007d39775e618a00008000566f3927245e0000800059073f9727cb00008000630848bb29ea00008000661952b73278000080006ee560c040720000800076a16d9a56660000800079f8,
    0x80004aeb378c1ed00000800055d8427726b80000800061d74f9031b6000080006a205aed3d52000080006e7860953fbf000080001b9e11f908b4000080002d5d1e1f0eed00008000348824af12e400008000409f2de51819000080004f7a3bc12184000080005cfe4cf131cd00008000587849612f820000800066664f66,
    0x80004d56378a1cdd000080005fa74a5f2afd00008000689f5c1c421a000080005aba4e63369d000080003e482d4418860000800053b43fd624c3000080005d5a49d72c180000800067ad560236eb00008000711562fc44200000800077306d04523a0000800078e370e85ad1000080002fdc218e118c00008000427a2ffc1a79,
    0x7ba9725054a4000080007c2c751a6085000080007ccd794f6c38000080004e2437d01a0c00008000591240a9244a00008000614c4c1c314c0000800069d8597e3a160000800076e5675647d80000800079986fd3530e0000800073eb692d525a0000800027871ccb0eec000080003d2b2bcd17ca0000800043362cf115de0000,
    0x400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080005f9d4d5e3052000080006dc859f2380b0000800072815f66400f00008000757a6958477700008000,
    0x2000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000,
    0x800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000,
    0x800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000000080006000400020000000800060004000200000008000600040002000]

end Codecs.Av1
