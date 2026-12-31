-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 8.3 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 8.3.2. -/
def Intra_Mode_Context : Table where
  name := "Intra_Mode_Context"
  «section» := "8.3.2"
  sizes := [.name "INTRA_MODES"]
  values := .numbers [13] 3 (0) [
    0x443924688]

/-- Av1 8.3.2. -/
def get_above_tx_width : Function where
  name := "get_above_tx_width"
  «section» := "8.3.2"
  parameters := ["row", "col"]
  body := [
    .branch (.between .eq (.name "row") (.name "MiRow"))
      (.block [
        .branch (.before .not (.name "AvailU"))
          (.block [
            .give (some (.num 64))])
          (.branch (.between .and (.at (.at (.name "Skips") (.between .minus (.name "row") (.num 1))) (.name "col")) (.at (.at (.name "IsInters") (.between .minus (.name "row") (.num 1))) (.name "col")))
            (.block [
              .give (some (.at (.name "Block_Width") (.at (.at (.name "MiSizes") (.between .minus (.name "row") (.num 1))) (.name "col"))))]) .skip)]) .skip,
    .give (some (.at (.name "Tx_Width") (.at (.at (.name "InterTxSizes") (.between .minus (.name "row") (.num 1))) (.name "col"))))]

/-- Av1 8.3.2. -/
def get_left_tx_height : Function where
  name := "get_left_tx_height"
  «section» := "8.3.2"
  parameters := ["row", "col"]
  body := [
    .branch (.between .eq (.name "col") (.name "MiCol"))
      (.block [
        .branch (.before .not (.name "AvailL"))
          (.block [
            .give (some (.num 64))])
          (.branch (.between .and (.at (.at (.name "Skips") (.name "row")) (.between .minus (.name "col") (.num 1))) (.at (.at (.name "IsInters") (.name "row")) (.between .minus (.name "col") (.num 1))))
            (.block [
              .give (some (.at (.name "Block_Height") (.at (.at (.name "MiSizes") (.name "row")) (.between .minus (.name "col") (.num 1)))))]) .skip)]) .skip,
    .give (some (.at (.name "Tx_Height") (.at (.at (.name "InterTxSizes") (.name "row")) (.between .minus (.name "col") (.num 1)))))]

/-- Av1 8.3.2. -/
def check_backward : Function where
  name := "check_backward"
  «section» := "8.3.2"
  parameters := ["refFrame"]
  body := [
    .give (some (.paren (.between .and (.paren (.between .ge (.name "refFrame") (.name "BWDREF_FRAME"))) (.paren (.between .le (.name "refFrame") (.name "ALTREF_FRAME"))))))]

/-- Av1 8.3.2. -/
def count_refs : Function where
  name := "count_refs"
  «section» := "8.3.2"
  parameters := ["frameType"]
  body := [
    .assign (.name "c") .is (.num 0),
    .branch (.name "AvailU")
      (.block [
        .branch (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "frameType"))
          (.step (.after (.name "c") true)) .skip,
        .branch (.between .eq (.at (.name "AboveRefFrame") (.num 1)) (.name "frameType"))
          (.step (.after (.name "c") true)) .skip]) .skip,
    .branch (.name "AvailL")
      (.block [
        .branch (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "frameType"))
          (.step (.after (.name "c") true)) .skip,
        .branch (.between .eq (.at (.name "LeftRefFrame") (.num 1)) (.name "frameType"))
          (.step (.after (.name "c") true)) .skip]) .skip,
    .give (some (.name "c"))]

/-- Av1 8.3.2. -/
def ref_count_ctx : Function where
  name := "ref_count_ctx"
  «section» := "8.3.2"
  parameters := ["counts0", "counts1"]
  body := [
    .branch (.between .lt (.name "counts0") (.name "counts1"))
      (.give (some (.num 0)))
      (.branch (.between .eq (.name "counts0") (.name "counts1"))
        (.give (some (.num 1)))
        (.give (some (.num 2))))]

/-- Av1 8.3.2. -/
def Compound_Mode_Ctx_Map : Table where
  name := "Compound_Mode_Ctx_Map"
  «section» := "8.3.2"
  sizes := [.num 3, .name "COMP_NEWMV_CTXS"]
  values := .numbers [3, 5] 3 (0) [
    0x1f5924689248]

/-- Av1 8.3.2. -/
def get_coeff_base_ctx : Function where
  name := "get_coeff_base_ctx"
  «section» := "8.3.2"
  parameters := ["txSz", "plane", "blockX", "blockY", "pos", "c", "isEob"]
  body := [
    .assign (.name "adjTxSz") .is (.at (.name "Adjusted_Tx_Size") (.name "txSz")),
    .assign (.name "bwl") .is (.at (.name "Tx_Width_Log2") (.name "adjTxSz")),
    .assign (.name "width") .is (.between .left (.num 1) (.name "bwl")),
    .assign (.name "height") .is (.at (.name "Tx_Height") (.name "adjTxSz")),
    .assign (.name "txType") .is (.call "compute_tx_type" [.name "plane", .name "txSz", .name "blockX", .name "blockY"]),
    .branch (.name "isEob")
      (.block [
        .branch (.between .eq (.name "c") (.num 0))
          (.block [
            .give (some (.between .minus (.name "SIG_COEF_CONTEXTS") (.num 4)))]) .skip,
        .branch (.between .le (.name "c") (.between .over (.paren (.between .left (.name "height") (.name "bwl"))) (.num 8)))
          (.block [
            .give (some (.between .minus (.name "SIG_COEF_CONTEXTS") (.num 3)))]) .skip,
        .branch (.between .le (.name "c") (.between .over (.paren (.between .left (.name "height") (.name "bwl"))) (.num 4)))
          (.block [
            .give (some (.between .minus (.name "SIG_COEF_CONTEXTS") (.num 2)))]) .skip,
        .give (some (.between .minus (.name "SIG_COEF_CONTEXTS") (.num 1)))]) .skip,
    .assign (.name "txClass") .is (.call "get_tx_class" [.name "txType"]),
    .assign (.name "row") .is (.between .right (.name "pos") (.name "bwl")),
    .assign (.name "col") .is (.between .minus (.name "pos") (.paren (.between .left (.name "row") (.name "bwl")))),
    .assign (.name "mag") .is (.num 0),
    .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.name "SIG_REF_DIFF_OFFSET_NUM")) (.step (.after (.name "idx") true))
      (.block [
        .assign (.name "refRow") .is (.between .plus (.name "row") (.at (.at (.at (.name "Sig_Ref_Diff_Offset") (.name "txClass")) (.name "idx")) (.num 0))),
        .assign (.name "refCol") .is (.between .plus (.name "col") (.at (.at (.at (.name "Sig_Ref_Diff_Offset") (.name "txClass")) (.name "idx")) (.num 1))),
        .branch (.between .and (.between .and (.between .and (.between .ge (.name "refRow") (.num 0)) (.between .ge (.name "refCol") (.num 0))) (.between .lt (.name "refRow") (.name "height"))) (.between .lt (.name "refCol") (.name "width")))
          (.block [
            .assign (.name "mag") .plus (.call "Min" [.call "Abs" [.at (.name "Quant") (.between .plus (.paren (.between .left (.name "refRow") (.name "bwl"))) (.name "refCol"))], .num 3])]) .skip]),
    .assign (.name "ctx") .is (.call "Min" [.between .right (.paren (.between .plus (.name "mag") (.num 1))) (.num 1), .num 4]),
    .branch (.between .eq (.name "txClass") (.name "TX_CLASS_2D"))
      (.block [
        .branch (.between .and (.between .eq (.name "row") (.num 0)) (.between .eq (.name "col") (.num 0)))
          (.block [
            .give (some (.num 0))]) .skip,
        .give (some (.between .plus (.name "ctx") (.at (.at (.at (.name "Coeff_Base_Ctx_Offset") (.name "txSz")) (.call "Min" [.name "row", .num 4])) (.call "Min" [.name "col", .num 4]))))]) .skip,
    .assign (.name "idx") .is (.choice (.paren (.between .eq (.name "txClass") (.name "TX_CLASS_VERT"))) (.name "row") (.name "col")),
    .give (some (.between .plus (.name "ctx") (.at (.name "Coeff_Base_Pos_Ctx_Offset") (.call "Min" [.name "idx", .num 2]))))]

/-- Av1 8.3.2. -/
def get_tx_class : Function where
  name := "get_tx_class"
  «section» := "8.3.2"
  parameters := ["txType"]
  body := [
    .branch (.between .or (.between .or (.paren (.between .eq (.name "txType") (.name "V_DCT"))) (.paren (.between .eq (.name "txType") (.name "V_ADST")))) (.paren (.between .eq (.name "txType") (.name "V_FLIPADST"))))
      (.block [
        .give (some (.name "TX_CLASS_VERT"))])
      (.branch (.between .or (.between .or (.paren (.between .eq (.name "txType") (.name "H_DCT"))) (.paren (.between .eq (.name "txType") (.name "H_ADST")))) (.paren (.between .eq (.name "txType") (.name "H_FLIPADST"))))
        (.block [
          .give (some (.name "TX_CLASS_HORIZ"))])
        (.give (some (.name "TX_CLASS_2D"))))]

/-- Av1 8.3.2. -/
def Coeff_Base_Ctx_Offset : Table where
  name := "Coeff_Base_Ctx_Offset"
  «section» := "8.3.2"
  sizes := [.name "TX_SIZES_ALL", .num 5, .num 5]
  values := .numbers [19, 5, 5] 5 (0) [
    0xad4c6ad4c60d4c6082b5ad6b5ad6a6ad6a6356a6306a63040000000056b5302b5318153182031820,
    0x5ac15ad6b5ad6b5356b531ab53183531820ad6b5ad6b5a9ab5a98d5a98c1a98c1056b5ad6b5ad4d5,
    0xa9ab5a98cb5ad6b5ad6b00000002b5ac215ad610ad4d0854c680015ad6a0ad6a6056a63016b5ac0b,
    0x854c6802b5ad6b5ad6a6ad6a632d6b5ad6b5ac15ad610ad6b0856b5842b53421531a00ad6b5ad6b5,
    0xad6b0856b5842b53421531a00ad6b5ad6b5a9ab5a98cb5ad6b5ad6b056b5842b5ac215ad610ad4d0,
    0x5ad6b5ad6b00000002b5ac215ad610ad4d0854c680015ad6a0ad6a6056a63016b5ac0b5ac15ad610,
    0xad6b5ad6a6ad6a632d6b5ad6b5ac15ad610ad6b0856b5842b53421531a00ad6b5ad6b5a9ab5a98cb,
    0x56b5842b5ac215ad610ad4d0854c6802b5]

/-- Av1 8.3.2. -/
def Coeff_Base_Pos_Ctx_Offset : Table where
  name := "Coeff_Base_Pos_Ctx_Offset"
  «section» := "8.3.2"
  sizes := [.num 3]
  values := .written (.list [.name "SIG_COEF_CONTEXTS_2D", .between .plus (.name "SIG_COEF_CONTEXTS_2D") (.num 5), .between .plus (.name "SIG_COEF_CONTEXTS_2D") (.num 10)])

/-- Av1 8.3.2. -/
def Mag_Ref_Offset_With_Tx_Class : Table where
  name := "Mag_Ref_Offset_With_Tx_Class"
  «section» := "8.3.2"
  sizes := [.num 3, .num 3, .num 2]
  values := .numbers [3, 3, 2] 2 (0) [
    0x214814514]

/-- Av1 8.3.2. -/
def Filter_Intra_Mode_To_Intra_Dir : Table where
  name := "Filter_Intra_Mode_To_Intra_Dir"
  «section» := "8.3.2"
  sizes := [.name "INTRA_FILTER_MODES"]
  values := .written (.list [.name "DC_PRED", .name "V_PRED", .name "H_PRED", .name "D157_PRED", .name "DC_PRED"])

/-- Av1 8.3.2. -/
def is_samedir_ref_pair : Function where
  name := "is_samedir_ref_pair"
  «section» := "8.3.2"
  parameters := ["ref0", "ref1"]
  body := [
    .give (some (.between .eq (.paren (.between .ge (.name "ref0") (.name "BWDREF_FRAME"))) (.paren (.between .ge (.name "ref1") (.name "BWDREF_FRAME")))))]

/-- Av1 8.3.2, from its words. -/
def «S use_intrabc» : Function where
  name := "S use_intrabc"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.name "TileIntrabcCdf"]))]

/-- Av1 8.3.2, from its words. -/
def «S intra_frame_y_mode» : Function where
  name := "S intra_frame_y_mode"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "abovemode") .is (.at (.name "Intra_Mode_Context") (.choice (.name "AvailU") (.at (.at (.name "YModes") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.name "DC_PRED"))),
    .assign (.name "leftmode") .is (.at (.name "Intra_Mode_Context") (.choice (.name "AvailL") (.at (.at (.name "YModes") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.name "DC_PRED"))),
    .give (some (.call "read_symbol" [.at (.at (.name "TileIntraFrameYModeCdf") (.name "abovemode")) (.name "leftmode")]))]

/-- Av1 8.3.2, from its words. -/
def «S y_mode» : Function where
  name := "S y_mode"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.at (.name "Size_Group") (.name "MiSize")),
    .give (some (.call "read_symbol" [.at (.name "TileYModeCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S uv_mode» : Function where
  name := "S uv_mode"
  «section» := "8.3.2"
  parameters := []
  body := [
    .branch (.between .and (.between .eq (.name "Lossless") (.num 1)) (.between .eq (.call "get_plane_residual_size" [.name "MiSize", .num 1]) (.name "BLOCK_4X4")))
      (.block [
        .give (some (.call "read_symbol" [.at (.name "TileUVModeCflAllowedCdf") (.name "YMode")]))])
      (.branch (.between .and (.between .eq (.name "Lossless") (.num 0)) (.paren (.between .le (.call "Max" [.at (.name "Block_Width") (.name "MiSize"), .at (.name "Block_Height") (.name "MiSize")]) (.num 32))))
        (.block [
          .give (some (.call "read_symbol" [.at (.name "TileUVModeCflAllowedCdf") (.name "YMode")]))])
        (.block [
          .give (some (.call "read_symbol" [.at (.name "TileUVModeCflNotAllowedCdf") (.name "YMode")]))]))]

/-- Av1 8.3.2, from its words. -/
def «S angle_delta_y» : Function where
  name := "S angle_delta_y"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileAngleDeltaCdf") (.between .minus (.name "YMode") (.name "V_PRED"))]))]

/-- Av1 8.3.2, from its words. -/
def «S angle_delta_uv» : Function where
  name := "S angle_delta_uv"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileAngleDeltaCdf") (.between .minus (.name "UVMode") (.name "V_PRED"))]))]

/-- Av1 8.3.2, from its words. -/
def «S partition» : Function where
  name := "S partition"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "bsl") .is (.at (.name "Mi_Width_Log2") (.name "bSize")),
    .assign (.name "above") .is (.between .and (.name "AvailU") (.paren (.between .lt (.at (.name "Mi_Width_Log2") (.at (.at (.name "MiSizes") (.between .minus (.name "r") (.num 1))) (.name "c"))) (.name "bsl")))),
    .assign (.name "left") .is (.between .and (.name "AvailL") (.paren (.between .lt (.at (.name "Mi_Height_Log2") (.at (.at (.name "MiSizes") (.name "r")) (.between .minus (.name "c") (.num 1)))) (.name "bsl")))),
    .assign (.name "ctx") .is (.between .plus (.between .times (.name "left") (.num 2)) (.name "above")),
    .branch (.between .eq (.name "bsl") (.num 1))
      (.block [
        .give (some (.call "read_symbol" [.at (.name "TilePartitionW8Cdf") (.name "ctx")]))])
      (.branch (.between .eq (.name "bsl") (.num 2))
        (.block [
          .give (some (.call "read_symbol" [.at (.name "TilePartitionW16Cdf") (.name "ctx")]))])
        (.branch (.between .eq (.name "bsl") (.num 3))
          (.block [
            .give (some (.call "read_symbol" [.at (.name "TilePartitionW32Cdf") (.name "ctx")]))])
          (.branch (.between .eq (.name "bsl") (.num 4))
            (.block [
              .give (some (.call "read_symbol" [.at (.name "TilePartitionW64Cdf") (.name "ctx")]))])
            (.block [
              .give (some (.call "read_symbol" [.at (.name "TilePartitionW128Cdf") (.name "ctx")]))]))))]

/-- Av1 8.3.2, from its words. -/
def «S split_or_horz» : Function where
  name := "S split_or_horz"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "bsl") .is (.at (.name "Mi_Width_Log2") (.name "bSize")),
    .assign (.name "above") .is (.between .and (.name "AvailU") (.paren (.between .lt (.at (.name "Mi_Width_Log2") (.at (.at (.name "MiSizes") (.between .minus (.name "r") (.num 1))) (.name "c"))) (.name "bsl")))),
    .assign (.name "left") .is (.between .and (.name "AvailL") (.paren (.between .lt (.at (.name "Mi_Height_Log2") (.at (.at (.name "MiSizes") (.name "r")) (.between .minus (.name "c") (.num 1)))) (.name "bsl")))),
    .assign (.name "ctx") .is (.between .plus (.between .times (.name "left") (.num 2)) (.name "above")),
    .branch (.between .eq (.name "bsl") (.num 1))
      (.block [
        .assign (.name "partitionCdf") .is (.at (.name "TilePartitionW8Cdf") (.name "ctx"))])
      (.branch (.between .eq (.name "bsl") (.num 2))
        (.block [
          .assign (.name "partitionCdf") .is (.at (.name "TilePartitionW16Cdf") (.name "ctx"))])
        (.branch (.between .eq (.name "bsl") (.num 3))
          (.block [
            .assign (.name "partitionCdf") .is (.at (.name "TilePartitionW32Cdf") (.name "ctx"))])
          (.branch (.between .eq (.name "bsl") (.num 4))
            (.block [
              .assign (.name "partitionCdf") .is (.at (.name "TilePartitionW64Cdf") (.name "ctx"))])
            (.block [
              .assign (.name "partitionCdf") .is (.at (.name "TilePartitionW128Cdf") (.name "ctx"))])))),
    .assign (.name "psum") .is (.paren (.between .minus (.between .plus (.between .minus (.between .plus (.between .minus (.between .plus (.between .minus (.between .plus (.between .minus (.at (.name "partitionCdf") (.name "PARTITION_VERT")) (.at (.name "partitionCdf") (.between .minus (.name "PARTITION_VERT") (.num 1)))) (.at (.name "partitionCdf") (.name "PARTITION_SPLIT"))) (.at (.name "partitionCdf") (.between .minus (.name "PARTITION_SPLIT") (.num 1)))) (.at (.name "partitionCdf") (.name "PARTITION_HORZ_A"))) (.at (.name "partitionCdf") (.between .minus (.name "PARTITION_HORZ_A") (.num 1)))) (.at (.name "partitionCdf") (.name "PARTITION_VERT_A"))) (.at (.name "partitionCdf") (.between .minus (.name "PARTITION_VERT_A") (.num 1)))) (.at (.name "partitionCdf") (.name "PARTITION_VERT_B"))) (.at (.name "partitionCdf") (.between .minus (.name "PARTITION_VERT_B") (.num 1))))),
    .branch (.between .ne (.name "bSize") (.name "BLOCK_128X128"))
      (.assign (.name "psum") .plus (.between .minus (.at (.name "partitionCdf") (.name "PARTITION_VERT_4")) (.at (.name "partitionCdf") (.between .minus (.name "PARTITION_VERT_4") (.num 1))))) .skip,
    .assign (.at (.name "cdf") (.num 0)) .is (.between .minus (.paren (.between .left (.num 1) (.num 15))) (.name "psum")),
    .assign (.at (.name "cdf") (.num 1)) .is (.between .left (.num 1) (.num 15)),
    .assign (.at (.name "cdf") (.num 2)) .is (.num 0),
    .give (some (.call "read_symbol" [.name "cdf"]))]

/-- Av1 8.3.2, from its words. -/
def «S split_or_vert» : Function where
  name := "S split_or_vert"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "bsl") .is (.at (.name "Mi_Width_Log2") (.name "bSize")),
    .assign (.name "above") .is (.between .and (.name "AvailU") (.paren (.between .lt (.at (.name "Mi_Width_Log2") (.at (.at (.name "MiSizes") (.between .minus (.name "r") (.num 1))) (.name "c"))) (.name "bsl")))),
    .assign (.name "left") .is (.between .and (.name "AvailL") (.paren (.between .lt (.at (.name "Mi_Height_Log2") (.at (.at (.name "MiSizes") (.name "r")) (.between .minus (.name "c") (.num 1)))) (.name "bsl")))),
    .assign (.name "ctx") .is (.between .plus (.between .times (.name "left") (.num 2)) (.name "above")),
    .branch (.between .eq (.name "bsl") (.num 1))
      (.block [
        .assign (.name "partitionCdf") .is (.at (.name "TilePartitionW8Cdf") (.name "ctx"))])
      (.branch (.between .eq (.name "bsl") (.num 2))
        (.block [
          .assign (.name "partitionCdf") .is (.at (.name "TilePartitionW16Cdf") (.name "ctx"))])
        (.branch (.between .eq (.name "bsl") (.num 3))
          (.block [
            .assign (.name "partitionCdf") .is (.at (.name "TilePartitionW32Cdf") (.name "ctx"))])
          (.branch (.between .eq (.name "bsl") (.num 4))
            (.block [
              .assign (.name "partitionCdf") .is (.at (.name "TilePartitionW64Cdf") (.name "ctx"))])
            (.block [
              .assign (.name "partitionCdf") .is (.at (.name "TilePartitionW128Cdf") (.name "ctx"))])))),
    .assign (.name "psum") .is (.paren (.between .minus (.between .plus (.between .minus (.between .plus (.between .minus (.between .plus (.between .minus (.between .plus (.between .minus (.at (.name "partitionCdf") (.name "PARTITION_HORZ")) (.at (.name "partitionCdf") (.between .minus (.name "PARTITION_HORZ") (.num 1)))) (.at (.name "partitionCdf") (.name "PARTITION_SPLIT"))) (.at (.name "partitionCdf") (.between .minus (.name "PARTITION_SPLIT") (.num 1)))) (.at (.name "partitionCdf") (.name "PARTITION_HORZ_A"))) (.at (.name "partitionCdf") (.between .minus (.name "PARTITION_HORZ_A") (.num 1)))) (.at (.name "partitionCdf") (.name "PARTITION_HORZ_B"))) (.at (.name "partitionCdf") (.between .minus (.name "PARTITION_HORZ_B") (.num 1)))) (.at (.name "partitionCdf") (.name "PARTITION_VERT_A"))) (.at (.name "partitionCdf") (.between .minus (.name "PARTITION_VERT_A") (.num 1))))),
    .branch (.between .ne (.name "bSize") (.name "BLOCK_128X128"))
      (.assign (.name "psum") .plus (.between .minus (.at (.name "partitionCdf") (.name "PARTITION_HORZ_4")) (.at (.name "partitionCdf") (.between .minus (.name "PARTITION_HORZ_4") (.num 1))))) .skip,
    .assign (.at (.name "cdf") (.num 0)) .is (.between .minus (.paren (.between .left (.num 1) (.num 15))) (.name "psum")),
    .assign (.at (.name "cdf") (.num 1)) .is (.between .left (.num 1) (.num 15)),
    .assign (.at (.name "cdf") (.num 2)) .is (.num 0),
    .give (some (.call "read_symbol" [.name "cdf"]))]

/-- Av1 8.3.2, from its words. -/
def «S tx_depth» : Function where
  name := "S tx_depth"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "maxTxWidth") .is (.at (.name "Tx_Width") (.name "maxRectTxSize")),
    .assign (.name "maxTxHeight") .is (.at (.name "Tx_Height") (.name "maxRectTxSize")),
    .branch (.between .and (.name "AvailU") (.at (.at (.name "IsInters") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")))
      (.block [
        .assign (.name "aboveW") .is (.at (.name "Block_Width") (.at (.at (.name "MiSizes") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")))])
      (.branch (.name "AvailU")
        (.block [
          .assign (.name "aboveW") .is (.call "get_above_tx_width" [.name "MiRow", .name "MiCol"])])
        (.block [
          .assign (.name "aboveW") .is (.num 0)])),
    .branch (.between .and (.name "AvailL") (.at (.at (.name "IsInters") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))))
      (.block [
        .assign (.name "leftH") .is (.at (.name "Block_Height") (.at (.at (.name "MiSizes") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))))])
      (.branch (.name "AvailL")
        (.block [
          .assign (.name "leftH") .is (.call "get_left_tx_height" [.name "MiRow", .name "MiCol"])])
        (.block [
          .assign (.name "leftH") .is (.num 0)])),
    .assign (.name "ctx") .is (.between .plus (.paren (.between .ge (.name "aboveW") (.name "maxTxWidth"))) (.paren (.between .ge (.name "leftH") (.name "maxTxHeight")))),
    .branch (.between .eq (.name "maxTxDepth") (.num 4))
      (.give (some (.call "read_symbol" [.at (.name "TileTx64x64Cdf") (.name "ctx")])))
      (.branch (.between .eq (.name "maxTxDepth") (.num 3))
        (.give (some (.call "read_symbol" [.at (.name "TileTx32x32Cdf") (.name "ctx")])))
        (.branch (.between .eq (.name "maxTxDepth") (.num 2))
          (.give (some (.call "read_symbol" [.at (.name "TileTx16x16Cdf") (.name "ctx")])))
          (.give (some (.call "read_symbol" [.at (.name "TileTx8x8Cdf") (.name "ctx")])))))]

/-- Av1 8.3.2, from its words. -/
def «S txfm_split» : Function where
  name := "S txfm_split"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "above") .is (.between .lt (.call "get_above_tx_width" [.name "row", .name "col"]) (.at (.name "Tx_Width") (.name "txSz"))),
    .assign (.name "left") .is (.between .lt (.call "get_left_tx_height" [.name "row", .name "col"]) (.at (.name "Tx_Height") (.name "txSz"))),
    .assign (.name "size") .is (.call "Min" [.num 64, .call "Max" [.at (.name "Block_Width") (.name "MiSize"), .at (.name "Block_Height") (.name "MiSize")]]),
    .assign (.name "maxTxSz") .is (.call "find_tx_size" [.name "size", .name "size"]),
    .assign (.name "txSzSqrUp") .is (.at (.name "Tx_Size_Sqr_Up") (.name "txSz")),
    .assign (.name "ctx") .is (.between .plus (.between .plus (.between .plus (.between .times (.paren (.between .ne (.name "txSzSqrUp") (.name "maxTxSz"))) (.num 3)) (.between .times (.paren (.between .minus (.between .minus (.name "TX_SIZES") (.num 1)) (.name "maxTxSz"))) (.num 6))) (.name "above")) (.name "left")),
    .give (some (.call "read_symbol" [.at (.name "TileTxfmSplitCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S segment_id» : Function where
  name := "S segment_id"
  «section» := "8.3.2"
  parameters := []
  body := [
    .branch (.between .lt (.name "prevUL") (.num 0))
      (.assign (.name "ctx") .is (.num 0))
      (.branch (.between .and (.paren (.between .eq (.name "prevUL") (.name "prevU"))) (.paren (.between .eq (.name "prevUL") (.name "prevL"))))
        (.assign (.name "ctx") .is (.num 2))
        (.branch (.between .or (.between .or (.paren (.between .eq (.name "prevUL") (.name "prevU"))) (.paren (.between .eq (.name "prevUL") (.name "prevL")))) (.paren (.between .eq (.name "prevU") (.name "prevL"))))
          (.assign (.name "ctx") .is (.num 1))
          (.assign (.name "ctx") .is (.num 0)))),
    .give (some (.call "read_symbol" [.at (.name "TileSegmentIdCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S seg_id_predicted» : Function where
  name := "S seg_id_predicted"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.between .plus (.at (.name "LeftSegPredContext") (.name "MiRow")) (.at (.name "AboveSegPredContext") (.name "MiCol"))),
    .give (some (.call "read_symbol" [.at (.name "TileSegmentIdPredictedCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S new_mv» : Function where
  name := "S new_mv"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileNewMvCdf") (.name "NewMvContext")]))]

/-- Av1 8.3.2, from its words. -/
def «S zero_mv» : Function where
  name := "S zero_mv"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileZeroMvCdf") (.name "ZeroMvContext")]))]

/-- Av1 8.3.2, from its words. -/
def «S ref_mv» : Function where
  name := "S ref_mv"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileRefMvCdf") (.name "RefMvContext")]))]

/-- Av1 8.3.2, from its words. -/
def «S drl_mode» : Function where
  name := "S drl_mode"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileDrlModeCdf") (.at (.name "DrlCtxStack") (.name "idx"))]))]

/-- Av1 8.3.2, from its words. -/
def «S is_inter» : Function where
  name := "S is_inter"
  «section» := "8.3.2"
  parameters := []
  body := [
    .branch (.between .and (.name "AvailU") (.name "AvailL"))
      (.assign (.name "ctx") .is (.choice (.paren (.between .and (.name "LeftIntra") (.name "AboveIntra"))) (.num 3) (.between .or (.name "LeftIntra") (.name "AboveIntra"))))
      (.branch (.between .or (.name "AvailU") (.name "AvailL"))
        (.assign (.name "ctx") .is (.between .times (.num 2) (.paren (.choice (.name "AvailU") (.name "AboveIntra") (.name "LeftIntra")))))
        (.assign (.name "ctx") .is (.num 0))),
    .give (some (.call "read_symbol" [.at (.name "TileIsInterCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S use_filter_intra» : Function where
  name := "S use_filter_intra"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileFilterIntraCdf") (.name "MiSize")]))]

/-- Av1 8.3.2, from its words. -/
def «S filter_intra_mode» : Function where
  name := "S filter_intra_mode"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.name "TileFilterIntraModeCdf"]))]

/-- Av1 8.3.2, from its words. -/
def «S comp_mode» : Function where
  name := "S comp_mode"
  «section» := "8.3.2"
  parameters := []
  body := [
    .branch (.between .and (.name "AvailU") (.name "AvailL"))
      (.block [
        .branch (.between .and (.name "AboveSingle") (.name "LeftSingle"))
          (.assign (.name "ctx") .is (.between .bitXor (.call "check_backward" [.at (.name "AboveRefFrame") (.num 0)]) (.call "check_backward" [.at (.name "LeftRefFrame") (.num 0)])))
          (.branch (.name "AboveSingle")
            (.assign (.name "ctx") .is (.between .plus (.num 2) (.paren (.between .or (.call "check_backward" [.at (.name "AboveRefFrame") (.num 0)]) (.name "AboveIntra")))))
            (.branch (.name "LeftSingle")
              (.assign (.name "ctx") .is (.between .plus (.num 2) (.paren (.between .or (.call "check_backward" [.at (.name "LeftRefFrame") (.num 0)]) (.name "LeftIntra")))))
              (.assign (.name "ctx") .is (.num 4))))])
      (.branch (.name "AvailU")
        (.block [
          .branch (.name "AboveSingle")
            (.assign (.name "ctx") .is (.call "check_backward" [.at (.name "AboveRefFrame") (.num 0)]))
            (.assign (.name "ctx") .is (.num 3))])
        (.branch (.name "AvailL")
          (.block [
            .branch (.name "LeftSingle")
              (.assign (.name "ctx") .is (.call "check_backward" [.at (.name "LeftRefFrame") (.num 0)]))
              (.assign (.name "ctx") .is (.num 3))])
          (.block [
            .assign (.name "ctx") .is (.num 1)]))),
    .give (some (.call "read_symbol" [.at (.name "TileCompModeCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S skip_mode» : Function where
  name := "S skip_mode"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.num 0),
    .branch (.name "AvailU")
      (.assign (.name "ctx") .plus (.at (.at (.name "SkipModes") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol"))) .skip,
    .branch (.name "AvailL")
      (.assign (.name "ctx") .plus (.at (.at (.name "SkipModes") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1)))) .skip,
    .give (some (.call "read_symbol" [.at (.name "TileSkipModeCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S skip» : Function where
  name := "S skip"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.num 0),
    .branch (.name "AvailU")
      (.assign (.name "ctx") .plus (.at (.at (.name "Skips") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol"))) .skip,
    .branch (.name "AvailL")
      (.assign (.name "ctx") .plus (.at (.at (.name "Skips") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1)))) .skip,
    .give (some (.call "read_symbol" [.at (.name "TileSkipCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S comp_ref» : Function where
  name := "S comp_ref"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "last12Count") .is (.between .plus (.call "count_refs" [.name "LAST_FRAME"]) (.call "count_refs" [.name "LAST2_FRAME"])),
    .assign (.name "last3GoldCount") .is (.between .plus (.call "count_refs" [.name "LAST3_FRAME"]) (.call "count_refs" [.name "GOLDEN_FRAME"])),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "last12Count", .name "last3GoldCount"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileCompRefCdf") (.name "ctx")) (.num 0)]))]

/-- Av1 8.3.2, from its words. -/
def «S comp_ref_p1» : Function where
  name := "S comp_ref_p1"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "lastCount") .is (.call "count_refs" [.name "LAST_FRAME"]),
    .assign (.name "last2Count") .is (.call "count_refs" [.name "LAST2_FRAME"]),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "lastCount", .name "last2Count"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileCompRefCdf") (.name "ctx")) (.num 1)]))]

/-- Av1 8.3.2, from its words. -/
def «S comp_ref_p2» : Function where
  name := "S comp_ref_p2"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "last3Count") .is (.call "count_refs" [.name "LAST3_FRAME"]),
    .assign (.name "goldCount") .is (.call "count_refs" [.name "GOLDEN_FRAME"]),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "last3Count", .name "goldCount"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileCompRefCdf") (.name "ctx")) (.num 2)]))]

/-- Av1 8.3.2, from its words. -/
def «S comp_bwdref» : Function where
  name := "S comp_bwdref"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "brfarf2Count") .is (.between .plus (.call "count_refs" [.name "BWDREF_FRAME"]) (.call "count_refs" [.name "ALTREF2_FRAME"])),
    .assign (.name "arfCount") .is (.call "count_refs" [.name "ALTREF_FRAME"]),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "brfarf2Count", .name "arfCount"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileCompBwdRefCdf") (.name "ctx")) (.num 0)]))]

/-- Av1 8.3.2, from its words. -/
def «S comp_bwdref_p1» : Function where
  name := "S comp_bwdref_p1"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "brfCount") .is (.call "count_refs" [.name "BWDREF_FRAME"]),
    .assign (.name "arf2Count") .is (.call "count_refs" [.name "ALTREF2_FRAME"]),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "brfCount", .name "arf2Count"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileCompBwdRefCdf") (.name "ctx")) (.num 1)]))]

/-- Av1 8.3.2, from its words. -/
def «S single_ref_p1» : Function where
  name := "S single_ref_p1"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "fwdCount") .is (.call "count_refs" [.name "LAST_FRAME"]),
    .assign (.name "fwdCount") .plus (.call "count_refs" [.name "LAST2_FRAME"]),
    .assign (.name "fwdCount") .plus (.call "count_refs" [.name "LAST3_FRAME"]),
    .assign (.name "fwdCount") .plus (.call "count_refs" [.name "GOLDEN_FRAME"]),
    .assign (.name "bwdCount") .is (.call "count_refs" [.name "BWDREF_FRAME"]),
    .assign (.name "bwdCount") .plus (.call "count_refs" [.name "ALTREF2_FRAME"]),
    .assign (.name "bwdCount") .plus (.call "count_refs" [.name "ALTREF_FRAME"]),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "fwdCount", .name "bwdCount"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileSingleRefCdf") (.name "ctx")) (.num 0)]))]

/-- Av1 8.3.2, from its words. -/
def «S single_ref_p2» : Function where
  name := "S single_ref_p2"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "brfarf2Count") .is (.between .plus (.call "count_refs" [.name "BWDREF_FRAME"]) (.call "count_refs" [.name "ALTREF2_FRAME"])),
    .assign (.name "arfCount") .is (.call "count_refs" [.name "ALTREF_FRAME"]),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "brfarf2Count", .name "arfCount"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileSingleRefCdf") (.name "ctx")) (.num 1)]))]

/-- Av1 8.3.2, from its words. -/
def «S single_ref_p3» : Function where
  name := "S single_ref_p3"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "last12Count") .is (.between .plus (.call "count_refs" [.name "LAST_FRAME"]) (.call "count_refs" [.name "LAST2_FRAME"])),
    .assign (.name "last3GoldCount") .is (.between .plus (.call "count_refs" [.name "LAST3_FRAME"]) (.call "count_refs" [.name "GOLDEN_FRAME"])),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "last12Count", .name "last3GoldCount"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileSingleRefCdf") (.name "ctx")) (.num 2)]))]

/-- Av1 8.3.2, from its words. -/
def «S single_ref_p4» : Function where
  name := "S single_ref_p4"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "lastCount") .is (.call "count_refs" [.name "LAST_FRAME"]),
    .assign (.name "last2Count") .is (.call "count_refs" [.name "LAST2_FRAME"]),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "lastCount", .name "last2Count"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileSingleRefCdf") (.name "ctx")) (.num 3)]))]

/-- Av1 8.3.2, from its words. -/
def «S single_ref_p5» : Function where
  name := "S single_ref_p5"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "last3Count") .is (.call "count_refs" [.name "LAST3_FRAME"]),
    .assign (.name "goldCount") .is (.call "count_refs" [.name "GOLDEN_FRAME"]),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "last3Count", .name "goldCount"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileSingleRefCdf") (.name "ctx")) (.num 4)]))]

/-- Av1 8.3.2, from its words. -/
def «S single_ref_p6» : Function where
  name := "S single_ref_p6"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "brfCount") .is (.call "count_refs" [.name "BWDREF_FRAME"]),
    .assign (.name "arf2Count") .is (.call "count_refs" [.name "ALTREF2_FRAME"]),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "brfCount", .name "arf2Count"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileSingleRefCdf") (.name "ctx")) (.num 5)]))]

/-- Av1 8.3.2, from its words. -/
def «S compound_mode» : Function where
  name := "S compound_mode"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.at (.at (.name "Compound_Mode_Ctx_Map") (.between .right (.name "RefMvContext") (.num 1))) (.call "Min" [.name "NewMvContext", .between .minus (.name "COMP_NEWMV_CTXS") (.num 1)])),
    .give (some (.call "read_symbol" [.at (.name "TileCompoundModeCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S interp_filter» : Function where
  name := "S interp_filter"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.between .times (.paren (.between .plus (.between .times (.paren (.between .bitAnd (.name "dir") (.num 1))) (.num 2)) (.paren (.between .gt (.at (.name "RefFrame") (.num 1)) (.name "INTRA_FRAME"))))) (.num 4)),
    .assign (.name "leftType") .is (.num 3),
    .assign (.name "aboveType") .is (.num 3),
    .branch (.name "AvailL")
      (.block [
        .branch (.between .or (.between .eq (.at (.at (.at (.name "RefFrames") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.num 0)) (.at (.name "RefFrame") (.num 0))) (.between .eq (.at (.at (.at (.name "RefFrames") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.num 1)) (.at (.name "RefFrame") (.num 0))))
          (.assign (.name "leftType") .is (.at (.at (.at (.name "InterpFilters") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.name "dir"))) .skip]) .skip,
    .branch (.name "AvailU")
      (.block [
        .branch (.between .or (.between .eq (.at (.at (.at (.name "RefFrames") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.num 0)) (.at (.name "RefFrame") (.num 0))) (.between .eq (.at (.at (.at (.name "RefFrames") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.num 1)) (.at (.name "RefFrame") (.num 0))))
          (.assign (.name "aboveType") .is (.at (.at (.at (.name "InterpFilters") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.name "dir"))) .skip]) .skip,
    .branch (.between .eq (.name "leftType") (.name "aboveType"))
      (.assign (.name "ctx") .plus (.name "leftType"))
      (.branch (.between .eq (.name "leftType") (.num 3))
        (.assign (.name "ctx") .plus (.name "aboveType"))
        (.branch (.between .eq (.name "aboveType") (.num 3))
          (.assign (.name "ctx") .plus (.name "leftType"))
          (.assign (.name "ctx") .plus (.num 3)))),
    .give (some (.call "read_symbol" [.at (.name "TileInterpFilterCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S motion_mode» : Function where
  name := "S motion_mode"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileMotionModeCdf") (.name "MiSize")]))]

/-- Av1 8.3.2, from its words. -/
def «S mv_joint» : Function where
  name := "S mv_joint"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileMvJointCdf") (.name "MvCtx")]))]

/-- Av1 8.3.2, from its words. -/
def «S mv_sign» : Function where
  name := "S mv_sign"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.at (.name "TileMvSignCdf") (.name "MvCtx")) (.name "comp")]))]

/-- Av1 8.3.2, from its words. -/
def «S mv_class» : Function where
  name := "S mv_class"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.at (.name "TileMvClassCdf") (.name "MvCtx")) (.name "comp")]))]

/-- Av1 8.3.2, from its words. -/
def «S mv_class0_bit» : Function where
  name := "S mv_class0_bit"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.at (.name "TileMvClass0BitCdf") (.name "MvCtx")) (.name "comp")]))]

/-- Av1 8.3.2, from its words. -/
def «S mv_class0_fr» : Function where
  name := "S mv_class0_fr"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.at (.at (.name "TileMvClass0FrCdf") (.name "MvCtx")) (.name "comp")) (.name "mv_class0_bit")]))]

/-- Av1 8.3.2, from its words. -/
def «S mv_class0_hp» : Function where
  name := "S mv_class0_hp"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.at (.name "TileMvClass0HpCdf") (.name "MvCtx")) (.name "comp")]))]

/-- Av1 8.3.2, from its words. -/
def «S mv_fr» : Function where
  name := "S mv_fr"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.at (.name "TileMvFrCdf") (.name "MvCtx")) (.name "comp")]))]

/-- Av1 8.3.2, from its words. -/
def «S mv_hp» : Function where
  name := "S mv_hp"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.at (.name "TileMvHpCdf") (.name "MvCtx")) (.name "comp")]))]

/-- Av1 8.3.2, from its words. -/
def «S mv_bit» : Function where
  name := "S mv_bit"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.at (.at (.name "TileMvBitCdf") (.name "MvCtx")) (.name "comp")) (.name "i")]))]

/-- Av1 8.3.2, from its words. -/
def «S all_zero» : Function where
  name := "S all_zero"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "maxX4") .is (.name "MiCols"),
    .assign (.name "maxY4") .is (.name "MiRows"),
    .branch (.between .gt (.name "plane") (.num 0))
      (.block [
        .assign (.name "maxX4") .is (.between .right (.name "maxX4") (.name "subsampling_x")),
        .assign (.name "maxY4") .is (.between .right (.name "maxY4") (.name "subsampling_y"))]) .skip,
    .assign (.name "w") .is (.at (.name "Tx_Width") (.name "txSz")),
    .assign (.name "h") .is (.at (.name "Tx_Height") (.name "txSz")),
    .assign (.name "bsize") .is (.call "get_plane_residual_size" [.name "MiSize", .name "plane"]),
    .assign (.name "bw") .is (.at (.name "Block_Width") (.name "bsize")),
    .assign (.name "bh") .is (.at (.name "Block_Height") (.name "bsize")),
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "top") .is (.num 0),
        .assign (.name "left") .is (.num 0),
        .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "w4")) (.step (.after (.name "k") true))
          (.block [
            .branch (.between .lt (.between .plus (.name "x4") (.name "k")) (.name "maxX4"))
              (.assign (.name "top") .is (.call "Max" [.name "top", .at (.at (.name "AboveLevelContext") (.name "plane")) (.between .plus (.name "x4") (.name "k"))])) .skip]),
        .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "h4")) (.step (.after (.name "k") true))
          (.block [
            .branch (.between .lt (.between .plus (.name "y4") (.name "k")) (.name "maxY4"))
              (.assign (.name "left") .is (.call "Max" [.name "left", .at (.at (.name "LeftLevelContext") (.name "plane")) (.between .plus (.name "y4") (.name "k"))])) .skip]),
        .assign (.name "top") .is (.call "Min" [.name "top", .num 255]),
        .assign (.name "left") .is (.call "Min" [.name "left", .num 255]),
        .branch (.between .and (.between .eq (.name "bw") (.name "w")) (.between .eq (.name "bh") (.name "h")))
          (.block [
            .assign (.name "ctx") .is (.num 0)])
          (.branch (.between .and (.between .eq (.name "top") (.num 0)) (.between .eq (.name "left") (.num 0)))
            (.block [
              .assign (.name "ctx") .is (.num 1)])
            (.branch (.between .or (.between .eq (.name "top") (.num 0)) (.between .eq (.name "left") (.num 0)))
              (.block [
                .assign (.name "ctx") .is (.between .plus (.num 2) (.paren (.between .gt (.call "Max" [.name "top", .name "left"]) (.num 3))))])
              (.branch (.between .le (.call "Max" [.name "top", .name "left"]) (.num 3))
                (.block [
                  .assign (.name "ctx") .is (.num 4)])
                (.branch (.between .le (.call "Min" [.name "top", .name "left"]) (.num 3))
                  (.block [
                    .assign (.name "ctx") .is (.num 5)])
                  (.block [
                    .assign (.name "ctx") .is (.num 6)])))))])
      (.block [
        .assign (.name "above") .is (.num 0),
        .assign (.name "left") .is (.num 0),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "w4")) (.step (.after (.name "i") true))
          (.block [
            .branch (.between .lt (.between .plus (.name "x4") (.name "i")) (.name "maxX4"))
              (.block [
                .assign (.name "above") .bitOr (.at (.at (.name "AboveLevelContext") (.name "plane")) (.between .plus (.name "x4") (.name "i"))),
                .assign (.name "above") .bitOr (.at (.at (.name "AboveDcContext") (.name "plane")) (.between .plus (.name "x4") (.name "i")))]) .skip]),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h4")) (.step (.after (.name "i") true))
          (.block [
            .branch (.between .lt (.between .plus (.name "y4") (.name "i")) (.name "maxY4"))
              (.block [
                .assign (.name "left") .bitOr (.at (.at (.name "LeftLevelContext") (.name "plane")) (.between .plus (.name "y4") (.name "i"))),
                .assign (.name "left") .bitOr (.at (.at (.name "LeftDcContext") (.name "plane")) (.between .plus (.name "y4") (.name "i")))]) .skip]),
        .assign (.name "ctx") .is (.between .plus (.paren (.between .ne (.name "above") (.num 0))) (.paren (.between .ne (.name "left") (.num 0)))),
        .assign (.name "ctx") .plus (.num 7),
        .branch (.between .gt (.between .times (.name "bw") (.name "bh")) (.between .times (.name "w") (.name "h")))
          (.assign (.name "ctx") .plus (.num 3)) .skip]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileTxbSkipCdf") (.name "txSzCtx")) (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S eob_pt_16» : Function where
  name := "S eob_pt_16"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "txType") .is (.call "compute_tx_type" [.name "plane", .name "txSz", .name "x4", .name "y4"]),
    .assign (.name "ctx") .is (.choice (.paren (.between .eq (.call "get_tx_class" [.name "txType"]) (.name "TX_CLASS_2D"))) (.num 0) (.num 1)),
    .give (some (.call "read_symbol" [.at (.at (.name "TileEobPt16Cdf") (.name "ptype")) (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S eob_pt_32» : Function where
  name := "S eob_pt_32"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "txType") .is (.call "compute_tx_type" [.name "plane", .name "txSz", .name "x4", .name "y4"]),
    .assign (.name "ctx") .is (.choice (.paren (.between .eq (.call "get_tx_class" [.name "txType"]) (.name "TX_CLASS_2D"))) (.num 0) (.num 1)),
    .give (some (.call "read_symbol" [.at (.at (.name "TileEobPt32Cdf") (.name "ptype")) (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S eob_pt_64» : Function where
  name := "S eob_pt_64"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "txType") .is (.call "compute_tx_type" [.name "plane", .name "txSz", .name "x4", .name "y4"]),
    .assign (.name "ctx") .is (.choice (.paren (.between .eq (.call "get_tx_class" [.name "txType"]) (.name "TX_CLASS_2D"))) (.num 0) (.num 1)),
    .give (some (.call "read_symbol" [.at (.at (.name "TileEobPt64Cdf") (.name "ptype")) (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S eob_pt_128» : Function where
  name := "S eob_pt_128"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "txType") .is (.call "compute_tx_type" [.name "plane", .name "txSz", .name "x4", .name "y4"]),
    .assign (.name "ctx") .is (.choice (.paren (.between .eq (.call "get_tx_class" [.name "txType"]) (.name "TX_CLASS_2D"))) (.num 0) (.num 1)),
    .give (some (.call "read_symbol" [.at (.at (.name "TileEobPt128Cdf") (.name "ptype")) (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S eob_pt_256» : Function where
  name := "S eob_pt_256"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "txType") .is (.call "compute_tx_type" [.name "plane", .name "txSz", .name "x4", .name "y4"]),
    .assign (.name "ctx") .is (.choice (.paren (.between .eq (.call "get_tx_class" [.name "txType"]) (.name "TX_CLASS_2D"))) (.num 0) (.num 1)),
    .give (some (.call "read_symbol" [.at (.at (.name "TileEobPt256Cdf") (.name "ptype")) (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S eob_pt_512» : Function where
  name := "S eob_pt_512"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileEobPt512Cdf") (.name "ptype")]))]

/-- Av1 8.3.2, from its words. -/
def «S eob_pt_1024» : Function where
  name := "S eob_pt_1024"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileEobPt1024Cdf") (.name "ptype")]))]

/-- Av1 8.3.2, from its words. -/
def «S eob_extra» : Function where
  name := "S eob_extra"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.at (.at (.name "TileEobExtraCdf") (.name "txSzCtx")) (.name "ptype")) (.between .minus (.name "eobPt") (.num 3))]))]

/-- Av1 8.3.2, from its words. -/
def «S coeff_base» : Function where
  name := "S coeff_base"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.call "get_coeff_base_ctx" [.name "txSz", .name "plane", .name "x4", .name "y4", .at (.name "scan") (.name "c"), .name "c", .num 0]),
    .give (some (.call "read_symbol" [.at (.at (.at (.name "TileCoeffBaseCdf") (.name "txSzCtx")) (.name "ptype")) (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S coeff_base_eob» : Function where
  name := "S coeff_base_eob"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.between .plus (.between .minus (.call "get_coeff_base_ctx" [.name "txSz", .name "plane", .name "x4", .name "y4", .at (.name "scan") (.name "c"), .name "c", .num 1]) (.name "SIG_COEF_CONTEXTS")) (.name "SIG_COEF_CONTEXTS_EOB")),
    .give (some (.call "read_symbol" [.at (.at (.at (.name "TileCoeffBaseEobCdf") (.name "txSzCtx")) (.name "ptype")) (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S dc_sign» : Function where
  name := "S dc_sign"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "maxX4") .is (.name "MiCols"),
    .assign (.name "maxY4") .is (.name "MiRows"),
    .branch (.between .gt (.name "plane") (.num 0))
      (.block [
        .assign (.name "maxX4") .is (.between .right (.name "maxX4") (.name "subsampling_x")),
        .assign (.name "maxY4") .is (.between .right (.name "maxY4") (.name "subsampling_y"))]) .skip,
    .assign (.name "dcSign") .is (.num 0),
    .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "w4")) (.step (.after (.name "k") true))
      (.block [
        .branch (.between .lt (.between .plus (.name "x4") (.name "k")) (.name "maxX4"))
          (.block [
            .assign (.name "sign") .is (.at (.at (.name "AboveDcContext") (.name "plane")) (.between .plus (.name "x4") (.name "k"))),
            .branch (.between .eq (.name "sign") (.num 1))
              (.block [
                .step (.after (.name "dcSign") false)])
              (.branch (.between .eq (.name "sign") (.num 2))
                (.block [
                  .step (.after (.name "dcSign") true)]) .skip)]) .skip]),
    .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "h4")) (.step (.after (.name "k") true))
      (.block [
        .branch (.between .lt (.between .plus (.name "y4") (.name "k")) (.name "maxY4"))
          (.block [
            .assign (.name "sign") .is (.at (.at (.name "LeftDcContext") (.name "plane")) (.between .plus (.name "y4") (.name "k"))),
            .branch (.between .eq (.name "sign") (.num 1))
              (.block [
                .step (.after (.name "dcSign") false)])
              (.branch (.between .eq (.name "sign") (.num 2))
                (.block [
                  .step (.after (.name "dcSign") true)]) .skip)]) .skip]),
    .branch (.between .lt (.name "dcSign") (.num 0))
      (.block [
        .assign (.name "ctx") .is (.num 1)])
      (.branch (.between .gt (.name "dcSign") (.num 0))
        (.block [
          .assign (.name "ctx") .is (.num 2)])
        (.block [
          .assign (.name "ctx") .is (.num 0)])),
    .give (some (.call "read_symbol" [.at (.at (.name "TileDcSignCdf") (.name "ptype")) (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S coeff_br» : Function where
  name := "S coeff_br"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "adjTxSz") .is (.at (.name "Adjusted_Tx_Size") (.name "txSz")),
    .assign (.name "bwl") .is (.at (.name "Tx_Width_Log2") (.name "adjTxSz")),
    .assign (.name "txw") .is (.at (.name "Tx_Width") (.name "adjTxSz")),
    .assign (.name "txh") .is (.at (.name "Tx_Height") (.name "adjTxSz")),
    .assign (.name "row") .is (.between .right (.name "pos") (.name "bwl")),
    .assign (.name "col") .is (.between .minus (.name "pos") (.paren (.between .left (.name "row") (.name "bwl")))),
    .assign (.name "mag") .is (.num 0),
    .assign (.name "txType") .is (.call "compute_tx_type" [.name "plane", .name "txSz", .name "x4", .name "y4"]),
    .assign (.name "txClass") .is (.call "get_tx_class" [.name "txType"]),
    .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.num 3)) (.step (.after (.name "idx") true))
      (.block [
        .assign (.name "refRow") .is (.between .plus (.name "row") (.at (.at (.at (.name "Mag_Ref_Offset_With_Tx_Class") (.name "txClass")) (.name "idx")) (.num 0))),
        .assign (.name "refCol") .is (.between .plus (.name "col") (.at (.at (.at (.name "Mag_Ref_Offset_With_Tx_Class") (.name "txClass")) (.name "idx")) (.num 1))),
        .branch (.between .and (.between .and (.between .and (.between .ge (.name "refRow") (.num 0)) (.between .ge (.name "refCol") (.num 0))) (.between .lt (.name "refRow") (.name "txh"))) (.between .lt (.name "refCol") (.paren (.between .left (.num 1) (.name "bwl")))))
          (.block [
            .assign (.name "mag") .plus (.call "Min" [.at (.name "Quant") (.between .plus (.between .times (.name "refRow") (.name "txw")) (.name "refCol")), .between .plus (.between .plus (.name "COEFF_BASE_RANGE") (.name "NUM_BASE_LEVELS")) (.num 1)])]) .skip]),
    .assign (.name "mag") .is (.call "Min" [.between .right (.paren (.between .plus (.name "mag") (.num 1))) (.num 1), .num 6]),
    .branch (.between .eq (.name "pos") (.num 0))
      (.block [
        .assign (.name "ctx") .is (.name "mag")])
      (.branch (.between .eq (.name "txClass") (.num 0))
        (.block [
          .branch (.between .and (.paren (.between .lt (.name "row") (.num 2))) (.paren (.between .lt (.name "col") (.num 2))))
            (.block [
              .assign (.name "ctx") .is (.between .plus (.name "mag") (.num 7))])
            (.block [
              .assign (.name "ctx") .is (.between .plus (.name "mag") (.num 14))])])
        (.block [
          .branch (.between .eq (.name "txClass") (.num 1))
            (.block [
              .branch (.between .eq (.name "col") (.num 0))
                (.block [
                  .assign (.name "ctx") .is (.between .plus (.name "mag") (.num 7))])
                (.block [
                  .assign (.name "ctx") .is (.between .plus (.name "mag") (.num 14))])])
            (.block [
              .branch (.between .eq (.name "row") (.num 0))
                (.block [
                  .assign (.name "ctx") .is (.between .plus (.name "mag") (.num 7))])
                (.block [
                  .assign (.name "ctx") .is (.between .plus (.name "mag") (.num 14))])])])),
    .give (some (.call "read_symbol" [.at (.at (.at (.name "TileCoeffBrCdf") (.call "Min" [.name "txSzCtx", .name "TX_32X32"])) (.name "ptype")) (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S has_palette_y» : Function where
  name := "S has_palette_y"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.num 0),
    .branch (.between .and (.name "AvailU") (.between .gt (.at (.at (.at (.name "PaletteSizes") (.num 0)) (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.num 0)))
      (.assign (.name "ctx") .plus (.num 1)) .skip,
    .branch (.between .and (.name "AvailL") (.between .gt (.at (.at (.at (.name "PaletteSizes") (.num 0)) (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.num 0)))
      (.assign (.name "ctx") .plus (.num 1)) .skip,
    .give (some (.call "read_symbol" [.at (.at (.name "TilePaletteYModeCdf") (.name "bsizeCtx")) (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S has_palette_uv» : Function where
  name := "S has_palette_uv"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.choice (.paren (.between .gt (.name "PaletteSizeY") (.num 0))) (.num 1) (.num 0)),
    .give (some (.call "read_symbol" [.at (.name "TilePaletteUVModeCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S palette_size_y_minus_2» : Function where
  name := "S palette_size_y_minus_2"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TilePaletteYSizeCdf") (.name "bsizeCtx")]))]

/-- Av1 8.3.2, from its words. -/
def «S palette_size_uv_minus_2» : Function where
  name := "S palette_size_uv_minus_2"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TilePaletteUVSizeCdf") (.name "bsizeCtx")]))]

/-- Av1 8.3.2, from its words. -/
def «S palette_color_idx_y» : Function where
  name := "S palette_color_idx_y"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.at (.name "Palette_Color_Context") (.name "ColorContextHash")),
    .branch (.between .eq (.name "PaletteSizeY") (.num 2))
      (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize2YColorCdf") (.name "ctx")])))
      (.branch (.between .eq (.name "PaletteSizeY") (.num 3))
        (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize3YColorCdf") (.name "ctx")])))
        (.branch (.between .eq (.name "PaletteSizeY") (.num 4))
          (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize4YColorCdf") (.name "ctx")])))
          (.branch (.between .eq (.name "PaletteSizeY") (.num 5))
            (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize5YColorCdf") (.name "ctx")])))
            (.branch (.between .eq (.name "PaletteSizeY") (.num 6))
              (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize6YColorCdf") (.name "ctx")])))
              (.branch (.between .eq (.name "PaletteSizeY") (.num 7))
                (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize7YColorCdf") (.name "ctx")])))
                (.branch (.between .eq (.name "PaletteSizeY") (.num 8))
                  (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize8YColorCdf") (.name "ctx")]))) .skip))))))]

/-- Av1 8.3.2, from its words. -/
def «S palette_color_idx_uv» : Function where
  name := "S palette_color_idx_uv"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.at (.name "Palette_Color_Context") (.name "ColorContextHash")),
    .branch (.between .eq (.name "PaletteSizeUV") (.num 2))
      (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize2UVColorCdf") (.name "ctx")])))
      (.branch (.between .eq (.name "PaletteSizeUV") (.num 3))
        (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize3UVColorCdf") (.name "ctx")])))
        (.branch (.between .eq (.name "PaletteSizeUV") (.num 4))
          (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize4UVColorCdf") (.name "ctx")])))
          (.branch (.between .eq (.name "PaletteSizeUV") (.num 5))
            (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize5UVColorCdf") (.name "ctx")])))
            (.branch (.between .eq (.name "PaletteSizeUV") (.num 6))
              (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize6UVColorCdf") (.name "ctx")])))
              (.branch (.between .eq (.name "PaletteSizeUV") (.num 7))
                (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize7UVColorCdf") (.name "ctx")])))
                (.branch (.between .eq (.name "PaletteSizeUV") (.num 8))
                  (.give (some (.call "read_symbol" [.at (.name "TilePaletteSize8UVColorCdf") (.name "ctx")]))) .skip))))))]

/-- Av1 8.3.2, from its words. -/
def «S delta_q_abs» : Function where
  name := "S delta_q_abs"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.name "TileDeltaQCdf"]))]

/-- Av1 8.3.2, from its words. -/
def «S delta_lf_abs» : Function where
  name := "S delta_lf_abs"
  «section» := "8.3.2"
  parameters := []
  body := [
    .branch (.between .eq (.name "delta_lf_multi") (.num 0))
      (.block [
        .give (some (.call "read_symbol" [.name "TileDeltaLFCdf"]))])
      (.block [
        .give (some (.call "read_symbol" [.at (.name "TileDeltaLFMultiCdf") (.name "i")]))])]

/-- Av1 8.3.2, from its words. -/
def «S intra_tx_type» : Function where
  name := "S intra_tx_type"
  «section» := "8.3.2"
  parameters := []
  body := [
    .branch (.between .eq (.name "use_filter_intra") (.num 1))
      (.block [
        .assign (.name "intraDir") .is (.at (.name "Filter_Intra_Mode_To_Intra_Dir") (.name "filter_intra_mode"))])
      (.block [
        .assign (.name "intraDir") .is (.name "YMode")]),
    .branch (.between .eq (.name "set") (.name "TX_SET_INTRA_1"))
      (.give (some (.call "read_symbol" [.at (.at (.name "TileIntraTxTypeSet1Cdf") (.at (.name "Tx_Size_Sqr") (.name "txSz"))) (.name "intraDir")])))
      (.branch (.between .eq (.name "set") (.name "TX_SET_INTRA_2"))
        (.give (some (.call "read_symbol" [.at (.at (.name "TileIntraTxTypeSet2Cdf") (.at (.name "Tx_Size_Sqr") (.name "txSz"))) (.name "intraDir")]))) .skip)]

/-- Av1 8.3.2, from its words. -/
def «S inter_tx_type» : Function where
  name := "S inter_tx_type"
  «section» := "8.3.2"
  parameters := []
  body := [
    .branch (.between .eq (.name "set") (.name "TX_SET_INTER_1"))
      (.give (some (.call "read_symbol" [.at (.name "TileInterTxTypeSet1Cdf") (.at (.name "Tx_Size_Sqr") (.name "txSz"))])))
      (.branch (.between .eq (.name "set") (.name "TX_SET_INTER_2"))
        (.give (some (.call "read_symbol" [.name "TileInterTxTypeSet2Cdf"])))
        (.branch (.between .eq (.name "set") (.name "TX_SET_INTER_3"))
          (.give (some (.call "read_symbol" [.at (.name "TileInterTxTypeSet3Cdf") (.at (.name "Tx_Size_Sqr") (.name "txSz"))]))) .skip))]

/-- Av1 8.3.2, from its words. -/
def «S comp_ref_type» : Function where
  name := "S comp_ref_type"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "above0") .is (.at (.name "AboveRefFrame") (.num 0)),
    .assign (.name "above1") .is (.at (.name "AboveRefFrame") (.num 1)),
    .assign (.name "left0") .is (.at (.name "LeftRefFrame") (.num 0)),
    .assign (.name "left1") .is (.at (.name "LeftRefFrame") (.num 1)),
    .assign (.name "aboveCompInter") .is (.between .and (.between .and (.name "AvailU") (.before .not (.name "AboveIntra"))) (.before .not (.name "AboveSingle"))),
    .assign (.name "leftCompInter") .is (.between .and (.between .and (.name "AvailL") (.before .not (.name "LeftIntra"))) (.before .not (.name "LeftSingle"))),
    .assign (.name "aboveUniComp") .is (.between .and (.name "aboveCompInter") (.call "is_samedir_ref_pair" [.name "above0", .name "above1"])),
    .assign (.name "leftUniComp") .is (.between .and (.name "leftCompInter") (.call "is_samedir_ref_pair" [.name "left0", .name "left1"])),
    .branch (.between .and (.between .and (.between .and (.name "AvailU") (.before .not (.name "AboveIntra"))) (.name "AvailL")) (.before .not (.name "LeftIntra")))
      (.block [
        .assign (.name "samedir") .is (.call "is_samedir_ref_pair" [.name "above0", .name "left0"]),
        .branch (.between .and (.before .not (.name "aboveCompInter")) (.before .not (.name "leftCompInter")))
          (.block [
            .assign (.name "ctx") .is (.between .plus (.num 1) (.between .times (.num 2) (.name "samedir")))])
          (.branch (.before .not (.name "aboveCompInter"))
            (.block [
              .branch (.before .not (.name "leftUniComp"))
                (.assign (.name "ctx") .is (.num 1))
                (.assign (.name "ctx") .is (.between .plus (.num 3) (.name "samedir")))])
            (.branch (.before .not (.name "leftCompInter"))
              (.block [
                .branch (.before .not (.name "aboveUniComp"))
                  (.assign (.name "ctx") .is (.num 1))
                  (.assign (.name "ctx") .is (.between .plus (.num 3) (.name "samedir")))])
              (.block [
                .branch (.between .and (.before .not (.name "aboveUniComp")) (.before .not (.name "leftUniComp")))
                  (.assign (.name "ctx") .is (.num 0))
                  (.branch (.between .or (.before .not (.name "aboveUniComp")) (.before .not (.name "leftUniComp")))
                    (.assign (.name "ctx") .is (.num 2))
                    (.assign (.name "ctx") .is (.between .plus (.num 3) (.paren (.between .eq (.paren (.between .eq (.name "above0") (.name "BWDREF_FRAME"))) (.paren (.between .eq (.name "left0") (.name "BWDREF_FRAME"))))))))])))])
      (.branch (.between .and (.name "AvailU") (.name "AvailL"))
        (.block [
          .branch (.name "aboveCompInter")
            (.assign (.name "ctx") .is (.between .plus (.num 1) (.between .times (.num 2) (.name "aboveUniComp"))))
            (.branch (.name "leftCompInter")
              (.assign (.name "ctx") .is (.between .plus (.num 1) (.between .times (.num 2) (.name "leftUniComp"))))
              (.assign (.name "ctx") .is (.num 2)))])
        (.branch (.name "aboveCompInter")
          (.block [
            .assign (.name "ctx") .is (.between .times (.num 4) (.name "aboveUniComp"))])
          (.branch (.name "leftCompInter")
            (.block [
              .assign (.name "ctx") .is (.between .times (.num 4) (.name "leftUniComp"))])
            (.block [
              .assign (.name "ctx") .is (.num 2)])))),
    .give (some (.call "read_symbol" [.at (.name "TileCompRefTypeCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S uni_comp_ref» : Function where
  name := "S uni_comp_ref"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "fwdCount") .is (.call "count_refs" [.name "LAST_FRAME"]),
    .assign (.name "fwdCount") .plus (.call "count_refs" [.name "LAST2_FRAME"]),
    .assign (.name "fwdCount") .plus (.call "count_refs" [.name "LAST3_FRAME"]),
    .assign (.name "fwdCount") .plus (.call "count_refs" [.name "GOLDEN_FRAME"]),
    .assign (.name "bwdCount") .is (.call "count_refs" [.name "BWDREF_FRAME"]),
    .assign (.name "bwdCount") .plus (.call "count_refs" [.name "ALTREF2_FRAME"]),
    .assign (.name "bwdCount") .plus (.call "count_refs" [.name "ALTREF_FRAME"]),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "fwdCount", .name "bwdCount"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileUniCompRefCdf") (.name "ctx")) (.num 0)]))]

/-- Av1 8.3.2, from its words. -/
def «S uni_comp_ref_p1» : Function where
  name := "S uni_comp_ref_p1"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "last2Count") .is (.call "count_refs" [.name "LAST2_FRAME"]),
    .assign (.name "last3GoldCount") .is (.between .plus (.call "count_refs" [.name "LAST3_FRAME"]) (.call "count_refs" [.name "GOLDEN_FRAME"])),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "last2Count", .name "last3GoldCount"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileUniCompRefCdf") (.name "ctx")) (.num 1)]))]

/-- Av1 8.3.2, from its words. -/
def «S uni_comp_ref_p2» : Function where
  name := "S uni_comp_ref_p2"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "last3Count") .is (.call "count_refs" [.name "LAST3_FRAME"]),
    .assign (.name "goldCount") .is (.call "count_refs" [.name "GOLDEN_FRAME"]),
    .assign (.name "ctx") .is (.call "ref_count_ctx" [.name "last3Count", .name "goldCount"]),
    .give (some (.call "read_symbol" [.at (.at (.name "TileUniCompRefCdf") (.name "ctx")) (.num 2)]))]

/-- Av1 8.3.2, from its words. -/
def «S comp_group_idx» : Function where
  name := "S comp_group_idx"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.num 0),
    .branch (.name "AvailU")
      (.block [
        .branch (.before .not (.name "AboveSingle"))
          (.assign (.name "ctx") .plus (.at (.at (.name "CompGroupIdxs") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")))
          (.branch (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "ALTREF_FRAME"))
            (.assign (.name "ctx") .plus (.num 3)) .skip)]) .skip,
    .branch (.name "AvailL")
      (.block [
        .branch (.before .not (.name "LeftSingle"))
          (.assign (.name "ctx") .plus (.at (.at (.name "CompGroupIdxs") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))))
          (.branch (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "ALTREF_FRAME"))
            (.assign (.name "ctx") .plus (.num 3)) .skip)]) .skip,
    .assign (.name "ctx") .is (.call "Min" [.num 5, .name "ctx"]),
    .give (some (.call "read_symbol" [.at (.name "TileCompGroupIdxCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S compound_idx» : Function where
  name := "S compound_idx"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "fwd") .is (.call "Abs" [.call "get_relative_dist" [.at (.name "OrderHints") (.at (.name "RefFrame") (.num 0)), .name "OrderHint"]]),
    .assign (.name "bck") .is (.call "Abs" [.call "get_relative_dist" [.at (.name "OrderHints") (.at (.name "RefFrame") (.num 1)), .name "OrderHint"]]),
    .assign (.name "ctx") .is (.choice (.paren (.between .eq (.name "fwd") (.name "bck"))) (.num 3) (.num 0)),
    .branch (.name "AvailU")
      (.block [
        .branch (.before .not (.name "AboveSingle"))
          (.assign (.name "ctx") .plus (.at (.at (.name "CompoundIdxs") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")))
          (.branch (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "ALTREF_FRAME"))
            (.step (.after (.name "ctx") true)) .skip)]) .skip,
    .branch (.name "AvailL")
      (.block [
        .branch (.before .not (.name "LeftSingle"))
          (.assign (.name "ctx") .plus (.at (.at (.name "CompoundIdxs") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))))
          (.branch (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "ALTREF_FRAME"))
            (.step (.after (.name "ctx") true)) .skip)]) .skip,
    .give (some (.call "read_symbol" [.at (.name "TileCompoundIdxCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S compound_type» : Function where
  name := "S compound_type"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileCompoundTypeCdf") (.name "MiSize")]))]

/-- Av1 8.3.2, from its words. -/
def «S interintra» : Function where
  name := "S interintra"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.between .minus (.at (.name "Size_Group") (.name "MiSize")) (.num 1)),
    .give (some (.call "read_symbol" [.at (.name "TileInterIntraCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S interintra_mode» : Function where
  name := "S interintra_mode"
  «section» := "8.3.2"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.between .minus (.at (.name "Size_Group") (.name "MiSize")) (.num 1)),
    .give (some (.call "read_symbol" [.at (.name "TileInterIntraModeCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S wedge_index» : Function where
  name := "S wedge_index"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileWedgeIndexCdf") (.name "MiSize")]))]

/-- Av1 8.3.2, from its words. -/
def «S wedge_interintra» : Function where
  name := "S wedge_interintra"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileWedgeInterIntraCdf") (.name "MiSize")]))]

/-- Av1 8.3.2, from its words. -/
def «S use_obmc» : Function where
  name := "S use_obmc"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.at (.name "TileUseObmcCdf") (.name "MiSize")]))]

/-- Av1 8.3.2, from its words. -/
def «S cfl_alpha_signs» : Function where
  name := "S cfl_alpha_signs"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.name "TileCflSignCdf"]))]

/-- Av1 8.3.2, from its words. -/
def «S cfl_alpha_u» : Function where
  name := "S cfl_alpha_u"
  «section» := "8.3.2"
  parameters := []
  body := [
    .branch (.between .eq (.name "cfl_alpha_signs") (.num 2))
      (.assign (.name "ctx") .is (.num 0))
      (.branch (.between .eq (.name "cfl_alpha_signs") (.num 3))
        (.assign (.name "ctx") .is (.num 1))
        (.branch (.between .eq (.name "cfl_alpha_signs") (.num 4))
          (.assign (.name "ctx") .is (.num 2))
          (.branch (.between .eq (.name "cfl_alpha_signs") (.num 5))
            (.assign (.name "ctx") .is (.num 3))
            (.branch (.between .eq (.name "cfl_alpha_signs") (.num 6))
              (.assign (.name "ctx") .is (.num 4))
              (.branch (.between .eq (.name "cfl_alpha_signs") (.num 7))
                (.assign (.name "ctx") .is (.num 5)) .skip))))),
    .assign (.name "ctx") .is (.between .plus (.between .times (.paren (.between .minus (.name "signU") (.num 1))) (.num 3)) (.name "signV")),
    .give (some (.call "read_symbol" [.at (.name "TileCflAlphaCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S cfl_alpha_v» : Function where
  name := "S cfl_alpha_v"
  «section» := "8.3.2"
  parameters := []
  body := [
    .branch (.between .eq (.name "cfl_alpha_signs") (.num 0))
      (.assign (.name "ctx") .is (.num 0))
      (.branch (.between .eq (.name "cfl_alpha_signs") (.num 1))
        (.assign (.name "ctx") .is (.num 3))
        (.branch (.between .eq (.name "cfl_alpha_signs") (.num 3))
          (.assign (.name "ctx") .is (.num 1))
          (.branch (.between .eq (.name "cfl_alpha_signs") (.num 4))
            (.assign (.name "ctx") .is (.num 4))
            (.branch (.between .eq (.name "cfl_alpha_signs") (.num 6))
              (.assign (.name "ctx") .is (.num 2))
              (.branch (.between .eq (.name "cfl_alpha_signs") (.num 7))
                (.assign (.name "ctx") .is (.num 5)) .skip))))),
    .assign (.name "ctx") .is (.between .plus (.between .times (.paren (.between .minus (.name "signV") (.num 1))) (.num 3)) (.name "signU")),
    .give (some (.call "read_symbol" [.at (.name "TileCflAlphaCdf") (.name "ctx")]))]

/-- Av1 8.3.2, from its words. -/
def «S use_wiener» : Function where
  name := "S use_wiener"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.name "TileUseWienerCdf"]))]

/-- Av1 8.3.2, from its words. -/
def «S use_sgrproj» : Function where
  name := "S use_sgrproj"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.name "TileUseSgrprojCdf"]))]

/-- Av1 8.3.2, from its words. -/
def «S restoration_type» : Function where
  name := "S restoration_type"
  «section» := "8.3.2"
  parameters := []
  body := [
    .give (some (.call "read_symbol" [.name "TileRestorationTypeCdf"]))]

end Codecs.Av1
