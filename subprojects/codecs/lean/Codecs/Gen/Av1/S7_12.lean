-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.12 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.12.2. -/
def Dc_Qlookup : Table where
  name := "Dc_Qlookup"
  «section» := "7.12.2"
  sizes := [.num 3, .num 256]
  values := .numbers [3, 256] 15 (4) [
    0x7000dc01b0035006a00d00198032006200c4018002f005c00b4016002c005600a80148028004e009c01300250048008c01100220042008000f801e003a007000e001b0034006400c0017002c005800a8014002600480088010001e003c007000d0018002c0050009001000200038006000a00100020000,
    0x10c0210041007f00fa01ec03c807700ea01d0039007100e001b8036806b00d401a0033806500c80188030805f00bc017002d805900b0015802a005300a20144028004f009c0134026804c0096012802500490090011c0230046008a0110021804200840104020003f007c00f801e803c007600e801d0039,
    0x2a805400a58146028404f809c8135026204b009401240240047008c0114022004300848105020203f407c80f601e603bc07600e901ca038806f00db01b0035406900cf0198032406300c3017e02f005d00b7016a02c805800ad015402a005280a20140027404d0098012c02500490090011c02300450088,
    0xa6813f8266049c08de111820f03fa07b00edc1cc837c06c20d1c197831806060bbc16e02c905700aa014c028a04f809b81310256049408fc11a822b0442085c107020603fa07d40f681e503bc075c0e781c9038406ec0da81af0352068c0ce8197032406300c3818102f805dc0b9016d02d0058c0af0159,
    0x1bc036c06b80d301a0033006400c4018202f405c80b5016402b805500a60144027c04d80970126023c04580880108020003e007800e801c0036806900ca018402e805900ac0148027004a008e010c020003c007000d4018802e0056009c0120021003c006c00c001500240040006800b001200180028000,
    0x44408681088209040007dc0f781e603c007680ea01ce039007080de01b6036006a80d2019e033006480c6018602fe05e40b9816d02cc05800ad0153029a05280a38143028004f409c8136026404bc0960128024a048408f011b022e0450088010d0212041808100ff01f603dc07a00f001da03a407280e2,
    0xabe153429d05270a2c141027984e109a012f8257049e091c11f4236845c089a10f82180421082210081f983e507b00f2c1de83af07420e501c3037706d80d801aa034806760cbc191831706140bf817982e905be0b5416502c0056c0aac150029605160a0013b026d04ca097412a824c048808f0119822b,
    0x29be501899e927d239644988440ff51eda3bac7390dfe1b2434ac6660c7018342f205be0b3315dc2ab45378a3413fa27204cb0966126e242c47008b8112221ac423882410041f843e107a20f0a1da03a587300e2a1bec37106c90d621a60341066b0ca818f431406130bfa17a02ea05c00b5816602c20572,
    0x6ea0d981ab834806720ca818d030b05f80bb016e82cd057c0ab814f028f04fe09bc12f8250048008c01100210040007c00f001d1038206c40d08191030405c80b10153028604d00920115020c03dc07480da019802f805800a2012a022003d806f00c6015c0260042007000b8012801d002a00380040000,
    0x112621c4427082c10121f9c3e207a10f121dc43ac87420e541c4837c86e10d921ac434c06800cce193831b061d0c0817ac2e905b90b40161c2b685540a7414b428f85120a0813dc27484dc099c130025904a4092e122423d846c08bc11402210434084a105c20483fa07d80f741e703c007620e881c98384,
    0x2b1254f8a7994a728c450749eb939126944c0c9619282248248008df117b22804414864908d20a2404c7eb0fa11ed63cd477f8ec81d2239647108de91b7236246ac8d2919f0331c64b0c65186630005ec0baf170c2d7459a0b0a15c02ad85460a61146c282c4f009bf133e25f84ae093b123423e046b88b5,
    0xa70f40966814a018e73128e115bfe07b80eed9ce9b8036caad2e599d31ca60eabcb56fe2cd6578caaf94e528dd50029cad33225a349cc90dd1c622ed44a086dd094209c40247e44f891e943c3e76ace9b9ccc38c26fdcdca1b32359e69b4d0919b732b66400c55985630025eacbae170d2d7a59b4b0e95d3]

/-- Av1 7.12.2. -/
def Ac_Qlookup : Table where
  name := "Ac_Qlookup"
  «section» := "7.12.2"
  sizes := [.num 3, .num 256]
  values := .numbers [3, 256] 15 (4) [
    0x840104020003f007c00f401e003b007400e401c0037006c00d401a0033006400c4018002f005c00b4016002b005400a40140027004c0094012002300440084010001f003c007400e001b0034006400c0017002c005400a001300240044008000f001c0034006000b001400240040007000c00140020000,
    0x152029805180a0013a026804b809401240240047008c0114022004300840104020003f007c00f401e003b007400e401c0037006c00d401a0033006400c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240240047008c01140220043,
    0x430083810201fa03e207a00ef81d6039a07100de01b4035806900ce0194031a06180bf817802e205a80b1815d02ae05440a58145027e04e4099812d0250048c08f01190228043c0850105020003ec07b80f301de03ac07380e301be036c06b80d3019e032c06380c4018202f805d80b8016a02c805780ac,
    0xe401bf436d86b90d3019e032c06390c3617f42f005c30b4e162c2b805550a76148428404ef09ae12fc254049108f61194228043b084c10481ff03eb07b00f141d983a1071e0df81b6835c06980cf0196031d061c0bfc17882e305aa0b1c15d02ad05400a4c143827b04de098c12c024d048408dc1160222,
    0x20403f807c80f501e003b007380e301bc036806a80d10198032006180bf017402d805880ad0150029004f809a012c02440468088010801fc03d807600e401b8034806500c0017002c0054009e012c0238043007e00ec01b8033005e00b001400240042007400d001700280044007000c0012001c0028000,
    0x5580a8014a028804f809c0132025804a0092011f8237045e089c10f8217041e081c0ff01f603dc07980ef01d6039c07180de81b5035a06940ce8195031a06200c2018002f805dc0b9816f02d605980b1015e02b205540a8814d029005100a0013b026e04cc097012a024a048408e81180228043c0858107,
    0x10d6210c40d87f30f9e1eac3c387630e7e1c6c37d86db0d761a6c33d865b0c7e188c30385eb0b9e16cc2cb857f0acc153829b051e0a0c13b826b04be09541258241046e08b41118219041e08140fd81f303d6078c0ed81d30396070a0dd41b28355068a0cd41928319061a0c0417a82e905ba0b4416282b8,
    0x39187000dbc1af034d867b0cb618f030f06000bc617182d5058e0ae6156029f05240a1613c826d04c20956125023f046808a610f8214841508020fb81ed83c8076b8e8f1c8e380c6df8d7b1a7633ec65d8c7f1886301c5e78b9716be2c9c5798abf1516295c51389f7138e265c4b5893f1226239c45d8893,
    0x8040fc01ef03cc07720e9c1ca038206e00d741a50338064a0c4c18002ed05b60b2015b02a3052009f81358258048c08cc110020e03f607a40eb81c4036406800c7017c02d405640a38136024a045008180f301c4034806180b301480258043807a00d8017c0298047007800c8014001f002e003c0048000,
    0x15742a2452c8a2913f027204cb8967128c249848288e51188229044188621084208440007e00f7e1e783bf075d0e781c7037d86da0d721a6433c06570c6e189430a06030be417842e785be0b5a16702c505790ace15582a205330a42143c27f04ec09b4132425b84a509261204237845d089610e42138415,
    0x436e845d03b9fd73e8e7adcf139d973a0e71d8dfb1b7635ec69d8cfb1976320c6254c1297b52e8a5b54b3296052b485510a72148428484f109b193032566498c90991c222e44488869108220623f847d08f611e403b807500e601c3e377c6cf8d5e1a3c337864f0c6d187a30305ee0bac16f62d2c58d8aea,
    0xe477c02f6f5ebcbd3779eef2dde3cbc3d5802af1d5c6ab55563aab9d558aa7d5492a85d4f2a9b5530aa55d494a8fd51a2a29d43ea8535056a00d3eea7b74f229db4ba497252e065b84b5f969f2cfe597cb2096232c0a57a4ae695b12b2a55ec2b085470a5a145427e84e5099a12dc250848b08ea117c2257]

/-- Av1 7.12.2, from its words. -/
def dc_q : Function where
  name := "dc_q"
  «section» := "7.12.2"
  parameters := ["b"]
  body := [
    .give (some (.at (.at (.name "Dc_Qlookup") (.between .right (.paren (.between .minus (.name "BitDepth") (.num 8))) (.num 1))) (.call "Clip3" [.num 0, .num 255, .name "b"])))]

/-- Av1 7.12.2, from its words. -/
def ac_q : Function where
  name := "ac_q"
  «section» := "7.12.2"
  parameters := ["b"]
  body := [
    .give (some (.at (.at (.name "Ac_Qlookup") (.between .right (.paren (.between .minus (.name "BitDepth") (.num 8))) (.num 1))) (.call "Clip3" [.num 0, .num 255, .name "b"])))]

/-- Av1 7.12.2, from its words. -/
def get_qindex : Function where
  name := "get_qindex"
  «section» := "7.12.2"
  parameters := ["ignoreDeltaQ", "segmentId"]
  body := [
    .branch (.between .eq (.call "seg_feature_active_idx" [.name "segmentId", .name "SEG_LVL_ALT_Q"]) (.num 1))
      (.block [
        .assign (.name "data") .is (.at (.at (.name "FeatureData") (.name "segmentId")) (.name "SEG_LVL_ALT_Q")),
        .assign (.name "qindex") .is (.between .plus (.name "base_q_idx") (.name "data")),
        .branch (.between .and (.between .eq (.name "ignoreDeltaQ") (.num 0)) (.between .eq (.name "delta_q_present") (.num 1)))
          (.block [
            .assign (.name "qindex") .is (.between .plus (.name "CurrentQIndex") (.name "data"))]) .skip,
        .give (some (.call "Clip3" [.num 0, .num 255, .name "qindex"]))])
      (.branch (.between .and (.between .eq (.name "ignoreDeltaQ") (.num 0)) (.between .eq (.name "delta_q_present") (.num 1)))
        (.block [
          .give (some (.name "CurrentQIndex"))])
        (.block [
          .give (some (.name "base_q_idx"))]))]

/-- Av1 7.12.2, from its words. -/
def get_dc_quant : Function where
  name := "get_dc_quant"
  «section» := "7.12.2"
  parameters := ["plane"]
  body := [
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .give (some (.call "dc_q" [.between .plus (.call "get_qindex" [.num 0, .name "segment_id"]) (.name "DeltaQYDc")]))])
      (.branch (.between .eq (.name "plane") (.num 1))
        (.block [
          .give (some (.call "dc_q" [.between .plus (.call "get_qindex" [.num 0, .name "segment_id"]) (.name "DeltaQUDc")]))])
        (.block [
          .give (some (.call "dc_q" [.between .plus (.call "get_qindex" [.num 0, .name "segment_id"]) (.name "DeltaQVDc")]))]))]

/-- Av1 7.12.2, from its words. -/
def get_ac_quant : Function where
  name := "get_ac_quant"
  «section» := "7.12.2"
  parameters := ["plane"]
  body := [
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .give (some (.call "ac_q" [.call "get_qindex" [.num 0, .name "segment_id"]]))])
      (.branch (.between .eq (.name "plane") (.num 1))
        (.block [
          .give (some (.call "ac_q" [.between .plus (.call "get_qindex" [.num 0, .name "segment_id"]) (.name "DeltaQUAc")]))])
        (.block [
          .give (some (.call "ac_q" [.between .plus (.call "get_qindex" [.num 0, .name "segment_id"]) (.name "DeltaQVAc")]))]))]

/-- Av1 7.12.3, from its words. -/
def process_7_12_3 : Function where
  name := "process_7_12_3"
  «section» := "7.12.3"
  parameters := ["plane", "x", "y", "txSz"]
  body := [
    .branch (.paren (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "txSz") (.name "TX_32X32")) (.between .eq (.name "txSz") (.name "TX_16X32"))) (.between .eq (.name "txSz") (.name "TX_32X16"))) (.between .eq (.name "txSz") (.name "TX_16X64"))) (.between .eq (.name "txSz") (.name "TX_64X16"))))
      (.block [
        .assign (.name "dqDenom") .is (.num 2)])
      (.branch (.paren (.between .or (.between .or (.between .eq (.name "txSz") (.name "TX_64X64")) (.between .eq (.name "txSz") (.name "TX_32X64"))) (.between .eq (.name "txSz") (.name "TX_64X32"))))
        (.block [
          .assign (.name "dqDenom") .is (.num 4)])
        (.block [
          .assign (.name "dqDenom") .is (.num 1)])),
    .assign (.name "log2W") .is (.at (.name "Tx_Width_Log2") (.name "txSz")),
    .assign (.name "log2H") .is (.at (.name "Tx_Height_Log2") (.name "txSz")),
    .assign (.name "w") .is (.between .left (.num 1) (.name "log2W")),
    .assign (.name "h") .is (.between .left (.num 1) (.name "log2H")),
    .assign (.name "tw") .is (.call "Min" [.num 32, .name "w"]),
    .assign (.name "th") .is (.call "Min" [.num 32, .name "h"]),
    .branch (.paren (.between .or (.between .or (.between .or (.between .eq (.name "PlaneTxType") (.name "FLIPADST_DCT")) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_ADST"))) (.between .eq (.name "PlaneTxType") (.name "V_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_FLIPADST"))))
      (.block [
        .assign (.name "flipUD") .is (.num 1)])
      (.block [
        .assign (.name "flipUD") .is (.num 0)]),
    .branch (.paren (.between .or (.between .or (.between .or (.between .eq (.name "PlaneTxType") (.name "DCT_FLIPADST")) (.between .eq (.name "PlaneTxType") (.name "ADST_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "H_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_FLIPADST"))))
      (.block [
        .assign (.name "flipLR") .is (.num 1)])
      (.block [
        .assign (.name "flipLR") .is (.num 0)]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "th") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "tw") (.num 1)))) (.step (.after (.name "j") true))
          (.block [
            .branch (.between .and (.between .eq (.name "i") (.num 0)) (.between .eq (.name "j") (.num 0)))
              (.block [
                .assign (.name "q") .is (.call "get_dc_quant" [.name "plane"])])
              (.block [
                .assign (.name "q") .is (.call "get_ac_quant" [.name "plane"])]),
            .branch (.between .and (.between .and (.between .eq (.name "using_qmatrix") (.num 1)) (.between .lt (.name "PlaneTxType") (.name "IDTX"))) (.between .lt (.at (.at (.name "SegQMLevel") (.name "plane")) (.name "segment_id")) (.num 15)))
              (.block [
                .assign (.name "q2") .is (.call "Round2" [.between .times (.name "q") (.at (.at (.at (.name "Quantizer_Matrix") (.at (.at (.name "SegQMLevel") (.name "plane")) (.name "segment_id"))) (.between .gt (.name "plane") (.num 0))) (.between .plus (.between .plus (.at (.name "Qm_Offset") (.name "txSz")) (.between .times (.name "i") (.name "tw"))) (.name "j"))), .num 5])])
              (.block [
                .assign (.name "q2") .is (.name "q")]),
            .assign (.name "dq") .is (.between .times (.at (.name "Quant") (.between .plus (.between .times (.name "i") (.name "tw")) (.name "j"))) (.name "q2")),
            .assign (.name "sign") .is (.choice (.paren (.between .lt (.name "dq") (.num 0))) (.before .minus (.num 1)) (.num 1)),
            .assign (.name "dq2") .is (.between .over (.between .times (.name "sign") (.paren (.between .bitAnd (.call "Abs" [.name "dq"]) (.num 16777215)))) (.name "dqDenom")),
            .assign (.at (.at (.name "Dequant") (.name "i")) (.name "j")) .is (.call "Clip3" [.before .minus (.paren (.between .left (.num 1) (.paren (.between .plus (.num 7) (.name "BitDepth"))))), .between .minus (.paren (.between .left (.num 1) (.paren (.between .plus (.num 7) (.name "BitDepth"))))) (.num 1), .name "dq2"])])]),
    .invoke "process_7_13_3" [.name "txSz"] [],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "h") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "w") (.num 1)))) (.step (.after (.name "j") true))
          (.block [
            .assign (.name "xx") .is (.choice (.name "flipLR") (.paren (.between .minus (.between .minus (.name "w") (.name "j")) (.num 1))) (.name "j")),
            .assign (.name "yy") .is (.choice (.name "flipUD") (.paren (.between .minus (.between .minus (.name "h") (.name "i")) (.num 1))) (.name "i")),
            .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "yy"))) (.between .plus (.name "x") (.name "xx"))) .is (.call "Clip1" [.between .plus (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "yy"))) (.between .plus (.name "x") (.name "xx"))) (.at (.at (.name "Residual") (.name "i")) (.name "j"))])])])]

end Codecs.Av1
