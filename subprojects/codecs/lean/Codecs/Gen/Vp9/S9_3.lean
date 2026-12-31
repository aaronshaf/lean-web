-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 9.3 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 9.3.1. -/
def partition_tree : Table where
  name := "partition_tree"
  «section» := "9.3.1"
  sizes := [.num 6]
  values := .written (.list [.before .minus (.name "PARTITION_NONE"), .num 2, .before .minus (.name "PARTITION_HORZ"), .num 4, .before .minus (.name "PARTITION_VERT"), .before .minus (.name "PARTITION_SPLIT")])

/-- Vp9 9.3.1. -/
def cols_partition_tree : Table where
  name := "cols_partition_tree"
  «section» := "9.3.1"
  sizes := [.num 2]
  values := .written (.list [.before .minus (.name "PARTITION_HORZ"), .before .minus (.name "PARTITION_SPLIT")])

/-- Vp9 9.3.1. -/
def rows_partition_tree : Table where
  name := "rows_partition_tree"
  «section» := "9.3.1"
  sizes := [.num 2]
  values := .written (.list [.before .minus (.name "PARTITION_VERT"), .before .minus (.name "PARTITION_SPLIT")])

/-- Vp9 9.3.1. -/
def intra_mode_tree : Table where
  name := "intra_mode_tree"
  «section» := "9.3.1"
  sizes := [.num 18]
  values := .written (.list [.before .minus (.name "DC_PRED"), .num 2, .before .minus (.name "TM_PRED"), .num 4, .before .minus (.name "V_PRED"), .num 6, .num 8, .num 12, .before .minus (.name "H_PRED"), .num 10, .before .minus (.name "D135_PRED"), .before .minus (.name "D117_PRED"), .before .minus (.name "D45_PRED"), .num 14, .before .minus (.name "D63_PRED"), .num 16, .before .minus (.name "D153_PRED"), .before .minus (.name "D207_PRED")])

/-- Vp9 9.3.1. -/
def segment_tree : Table where
  name := "segment_tree"
  «section» := "9.3.1"
  sizes := [.num 14]
  values := .numbers [14] 5 (-7) [
    0x110c8531e717b569]

/-- Vp9 9.3.1. -/
def binary_tree : Table where
  name := "binary_tree"
  «section» := "9.3.1"
  sizes := [.num 2]
  values := .numbers [2] 1 (-1) [
    0x1]

/-- Vp9 9.3.1. -/
def tx_size_32_tree : Table where
  name := "tx_size_32_tree"
  «section» := "9.3.1"
  sizes := [.num 6]
  values := .written (.list [.before .minus (.name "TX_4X4"), .num 2, .before .minus (.name "TX_8X8"), .num 4, .before .minus (.name "TX_16X16"), .before .minus (.name "TX_32X32")])

/-- Vp9 9.3.1. -/
def tx_size_16_tree : Table where
  name := "tx_size_16_tree"
  «section» := "9.3.1"
  sizes := [.num 4]
  values := .written (.list [.before .minus (.name "TX_4X4"), .num 2, .before .minus (.name "TX_8X8"), .before .minus (.name "TX_16X16")])

/-- Vp9 9.3.1. -/
def tx_size_8_tree : Table where
  name := "tx_size_8_tree"
  «section» := "9.3.1"
  sizes := [.num 2]
  values := .written (.list [.before .minus (.name "TX_4X4"), .before .minus (.name "TX_8X8")])

/-- Vp9 9.3.1. -/
def inter_mode_tree : Table where
  name := "inter_mode_tree"
  «section» := "9.3.1"
  sizes := [.num 6]
  values := .written (.list [.before .minus (.paren (.between .minus (.name "ZEROMV") (.name "NEARESTMV"))), .num 2, .before .minus (.paren (.between .minus (.name "NEARESTMV") (.name "NEARESTMV"))), .num 4, .before .minus (.paren (.between .minus (.name "NEARMV") (.name "NEARESTMV"))), .before .minus (.paren (.between .minus (.name "NEWMV") (.name "NEARESTMV")))])

/-- Vp9 9.3.1. -/
def interp_filter_tree : Table where
  name := "interp_filter_tree"
  «section» := "9.3.1"
  sizes := [.num 4]
  values := .written (.list [.before .minus (.name "EIGHTTAP"), .num 2, .before .minus (.name "EIGHTTAP_SMOOTH"), .before .minus (.name "EIGHTTAP_SHARP")])

/-- Vp9 9.3.1. -/
def mv_joint_tree : Table where
  name := "mv_joint_tree"
  «section» := "9.3.1"
  sizes := [.num 6]
  values := .written (.list [.before .minus (.name "MV_JOINT_ZERO"), .num 2, .before .minus (.name "MV_JOINT_HNZVZ"), .num 4, .before .minus (.name "MV_JOINT_HZVNZ"), .before .minus (.name "MV_JOINT_HNZVNZ")])

/-- Vp9 9.3.1. -/
def mv_class_tree : Table where
  name := "mv_class_tree"
  «section» := "9.3.1"
  sizes := [.num 20]
  values := .written (.list [.before .minus (.name "MV_CLASS_0"), .num 2, .before .minus (.name "MV_CLASS_1"), .num 4, .num 6, .num 8, .before .minus (.name "MV_CLASS_2"), .before .minus (.name "MV_CLASS_3"), .num 10, .num 12, .before .minus (.name "MV_CLASS_4"), .before .minus (.name "MV_CLASS_5"), .before .minus (.name "MV_CLASS_6"), .num 14, .num 16, .num 18, .before .minus (.name "MV_CLASS_7"), .before .minus (.name "MV_CLASS_8"), .before .minus (.name "MV_CLASS_9"), .before .minus (.name "MV_CLASS_10")])

/-- Vp9 9.3.1. -/
def mv_fr_tree : Table where
  name := "mv_fr_tree"
  «section» := "9.3.1"
  sizes := [.num 6]
  values := .written (.list [.before .minus (.num 0), .num 2, .before .minus (.num 1), .num 4, .before .minus (.num 2), .before .minus (.num 3)])

/-- Vp9 9.3.1. -/
def token_tree : Table where
  name := "token_tree"
  «section» := "9.3.1"
  sizes := [.num 20]
  values := .written (.list [.before .minus (.name "ZERO_TOKEN"), .num 2, .before .minus (.name "ONE_TOKEN"), .num 4, .num 6, .num 10, .before .minus (.name "TWO_TOKEN"), .num 8, .before .minus (.name "THREE_TOKEN"), .before .minus (.name "FOUR_TOKEN"), .num 12, .num 14, .before .minus (.name "DCT_VAL_CATEGORY1"), .before .minus (.name "DCT_VAL_CATEGORY2"), .num 16, .num 18, .before .minus (.name "DCT_VAL_CATEGORY3"), .before .minus (.name "DCT_VAL_CATEGORY4"), .before .minus (.name "DCT_VAL_CATEGORY5"), .before .minus (.name "DCT_VAL_CATEGORY6")])

/-- Vp9 9.3.2. -/
def pareto : Function where
  name := "pareto"
  «section» := "9.3.2"
  parameters := ["node", "prob"]
  body := [
    .branch (.between .lt (.name "node") (.num 2))
      (.block [
        .give (some (.name "prob"))]) .skip,
    .assign (.name "x") .is (.between .over (.paren (.between .minus (.name "prob") (.num 1))) (.num 2)),
    .branch (.between .bitAnd (.name "prob") (.num 1))
      (.give (some (.at (.at (.name "pareto_table") (.name "x")) (.between .minus (.name "node") (.num 2)))))
      (.give (some (.between .right (.paren (.between .plus (.at (.at (.name "pareto_table") (.name "x")) (.between .minus (.name "node") (.num 2))) (.at (.at (.name "pareto_table") (.between .plus (.name "x") (.num 1))) (.between .minus (.name "node") (.num 2))))) (.num 1))))]

/-- Vp9 9.3.3, from its words. -/
def «S partition» : Function where
  name := "S partition"
  «section» := "9.3.3"
  parameters := []
  body := [
    .assign (.name "above") .is (.num 0),
    .assign (.name "left") .is (.num 0),
    .assign (.name "bsl") .is (.at (.name "mi_width_log2_lookup") (.name "bsize")),
    .assign (.name "boffset") .is (.between .minus (.at (.name "mi_width_log2_lookup") (.name "BLOCK_64X64")) (.name "bsl")),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "num8x8")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "above") .bitOr (.at (.name "AbovePartitionContext") (.between .plus (.name "c") (.name "i"))),
        .assign (.name "left") .bitOr (.at (.name "LeftPartitionContext") (.between .plus (.name "r") (.name "i")))]),
    .assign (.name "above") .is (.between .gt (.paren (.between .bitAnd (.name "above") (.paren (.between .left (.num 1) (.name "boffset"))))) (.num 0)),
    .assign (.name "left") .is (.between .gt (.paren (.between .bitAnd (.name "left") (.paren (.between .left (.num 1) (.name "boffset"))))) (.num 0)),
    .assign (.name "ctx") .is (.between .plus (.between .plus (.between .times (.name "bsl") (.num 4)) (.between .times (.name "left") (.num 2))) (.name "above")),
    .branch (.between .and (.between .eq (.name "hasRows") (.num 1)) (.between .eq (.name "hasCols") (.num 1)))
      (.block [
        .block [
          .assign (.name "n") .is (.num 0),
          .doLoop
            (.block [
              .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
              .branch (.between .and (.between .eq (.name "hasRows") (.num 1)) (.between .eq (.name "hasCols") (.num 1)))
                (.block [
                  .assign (.name "node2") .is (.name "node")])
                (.branch (.between .eq (.name "hasCols") (.num 1))
                  (.block [
                    .assign (.name "node2") .is (.num 1)])
                  (.block [
                    .assign (.name "node2") .is (.num 2)])),
              .branch (.between .eq (.name "FrameIsIntra") (.num 1))
                (.block [
                  .assign (.name "n") .is (.at (.name "partition_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "kf_partition_probs") (.name "ctx")) (.name "node2")])))])
                (.block [
                  .assign (.name "n") .is (.at (.name "partition_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "partition_probs") (.name "ctx")) (.name "node2")])))])])
            (.between .gt (.name "n") (.num 0)),
          .assign (.name "syntax") .is (.before .minus (.name "n"))]])
      (.branch (.between .eq (.name "hasCols") (.num 1))
        (.block [
          .block [
            .assign (.name "n") .is (.num 0),
            .doLoop
              (.block [
                .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
                .branch (.between .and (.between .eq (.name "hasRows") (.num 1)) (.between .eq (.name "hasCols") (.num 1)))
                  (.block [
                    .assign (.name "node2") .is (.name "node")])
                  (.branch (.between .eq (.name "hasCols") (.num 1))
                    (.block [
                      .assign (.name "node2") .is (.num 1)])
                    (.block [
                      .assign (.name "node2") .is (.num 2)])),
                .branch (.between .eq (.name "FrameIsIntra") (.num 1))
                  (.block [
                    .assign (.name "n") .is (.at (.name "cols_partition_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "kf_partition_probs") (.name "ctx")) (.name "node2")])))])
                  (.block [
                    .assign (.name "n") .is (.at (.name "cols_partition_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "partition_probs") (.name "ctx")) (.name "node2")])))])])
              (.between .gt (.name "n") (.num 0)),
            .assign (.name "syntax") .is (.before .minus (.name "n"))]])
        (.branch (.between .eq (.name "hasRows") (.num 1))
          (.block [
            .block [
              .assign (.name "n") .is (.num 0),
              .doLoop
                (.block [
                  .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
                  .branch (.between .and (.between .eq (.name "hasRows") (.num 1)) (.between .eq (.name "hasCols") (.num 1)))
                    (.block [
                      .assign (.name "node2") .is (.name "node")])
                    (.branch (.between .eq (.name "hasCols") (.num 1))
                      (.block [
                        .assign (.name "node2") .is (.num 1)])
                      (.block [
                        .assign (.name "node2") .is (.num 2)])),
                  .branch (.between .eq (.name "FrameIsIntra") (.num 1))
                    (.block [
                      .assign (.name "n") .is (.at (.name "rows_partition_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "kf_partition_probs") (.name "ctx")) (.name "node2")])))])
                    (.block [
                      .assign (.name "n") .is (.at (.name "rows_partition_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "partition_probs") (.name "ctx")) (.name "node2")])))])])
                (.between .gt (.name "n") (.num 0)),
              .assign (.name "syntax") .is (.before .minus (.name "n"))]])
          (.block [
            .assign (.name "syntax") .is (.name "PARTITION_SPLIT")]))),
    .assign (.at (.at (.name "counts_partition") (.name "ctx")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S default_intra_mode» : Function where
  name := "S default_intra_mode"
  «section» := "9.3.3"
  parameters := []
  body := [
    .branch (.between .ge (.name "MiSize") (.name "BLOCK_8X8"))
      (.block [
        .assign (.name "abovemode") .is (.choice (.name "AvailU") (.at (.at (.at (.name "SubModes") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.num 2)) (.name "DC_PRED")),
        .assign (.name "leftmode") .is (.choice (.name "AvailL") (.at (.at (.at (.name "SubModes") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.num 1)) (.name "DC_PRED"))])
      (.block [
        .branch (.name "idy")
          (.assign (.name "abovemode") .is (.at (.name "sub_modes") (.name "idx")))
          (.assign (.name "abovemode") .is (.choice (.name "AvailU") (.at (.at (.at (.name "SubModes") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.between .plus (.num 2) (.name "idx"))) (.name "DC_PRED"))),
        .branch (.name "idx")
          (.assign (.name "leftmode") .is (.at (.name "sub_modes") (.between .times (.name "idy") (.num 2))))
          (.assign (.name "leftmode") .is (.choice (.name "AvailL") (.at (.at (.at (.name "SubModes") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.between .plus (.num 1) (.between .times (.name "idy") (.num 2)))) (.name "DC_PRED")))]),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "intra_mode_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.at (.name "kf_y_mode_probs") (.name "abovemode")) (.name "leftmode")) (.name "node")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S default_uv_mode» : Function where
  name := "S default_uv_mode"
  «section» := "9.3.3"
  parameters := []
  body := [
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "intra_mode_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "kf_uv_mode_probs") (.name "y_mode")) (.name "node")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S intra_mode» : Function where
  name := "S intra_mode"
  «section» := "9.3.3"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.at (.name "size_group_lookup") (.name "MiSize")),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "intra_mode_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "y_mode_probs") (.name "ctx")) (.name "node")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.name "counts_intra_mode") (.name "ctx")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S sub_intra_mode» : Function where
  name := "S sub_intra_mode"
  «section» := "9.3.3"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.num 0),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "intra_mode_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "y_mode_probs") (.name "ctx")) (.name "node")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.name "counts_intra_mode") (.name "ctx")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S uv_mode» : Function where
  name := "S uv_mode"
  «section» := "9.3.3"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.name "y_mode"),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "intra_mode_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "uv_mode_probs") (.name "ctx")) (.name "node")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.name "counts_uv_mode") (.name "ctx")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S segment_id» : Function where
  name := "S segment_id"
  «section» := "9.3.3"
  parameters := []
  body := [
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "segment_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.name "segmentation_tree_probs") (.name "node")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S skip» : Function where
  name := "S skip"
  «section» := "9.3.3"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.num 0),
    .branch (.name "AvailU")
      (.assign (.name "ctx") .plus (.at (.at (.name "Skips") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol"))) .skip,
    .branch (.name "AvailL")
      (.assign (.name "ctx") .plus (.at (.at (.name "Skips") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1)))) .skip,
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "binary_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.name "skip_prob") (.name "ctx")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.name "counts_skip") (.name "ctx")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S seg_id_predicted» : Function where
  name := "S seg_id_predicted"
  «section» := "9.3.3"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.between .plus (.at (.name "LeftSegPredContext") (.name "MiRow")) (.at (.name "AboveSegPredContext") (.name "MiCol"))),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "binary_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.name "segmentation_pred_prob") (.name "ctx")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S is_inter» : Function where
  name := "S is_inter"
  «section» := "9.3.3"
  parameters := []
  body := [
    .branch (.between .and (.name "AvailU") (.name "AvailL"))
      (.assign (.name "ctx") .is (.choice (.paren (.between .and (.name "LeftIntra") (.name "AboveIntra"))) (.num 3) (.between .or (.name "LeftIntra") (.name "AboveIntra"))))
      (.branch (.between .or (.name "AvailU") (.name "AvailL"))
        (.assign (.name "ctx") .is (.between .times (.num 2) (.paren (.choice (.name "AvailU") (.name "AboveIntra") (.name "LeftIntra")))))
        (.assign (.name "ctx") .is (.num 0))),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "binary_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.name "is_inter_prob") (.name "ctx")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.name "counts_is_inter") (.name "ctx")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S comp_mode» : Function where
  name := "S comp_mode"
  «section» := "9.3.3"
  parameters := []
  body := [
    .branch (.between .and (.name "AvailU") (.name "AvailL"))
      (.block [
        .branch (.between .and (.name "AboveSingle") (.name "LeftSingle"))
          (.assign (.name "ctx") .is (.between .bitXor (.paren (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "CompFixedRef"))) (.paren (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "CompFixedRef")))))
          (.branch (.name "AboveSingle")
            (.assign (.name "ctx") .is (.between .plus (.num 2) (.paren (.between .or (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "CompFixedRef")) (.name "AboveIntra")))))
            (.branch (.name "LeftSingle")
              (.assign (.name "ctx") .is (.between .plus (.num 2) (.paren (.between .or (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "CompFixedRef")) (.name "LeftIntra")))))
              (.assign (.name "ctx") .is (.num 4))))])
      (.branch (.name "AvailU")
        (.block [
          .branch (.name "AboveSingle")
            (.assign (.name "ctx") .is (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "CompFixedRef")))
            (.assign (.name "ctx") .is (.num 3))])
        (.branch (.name "AvailL")
          (.block [
            .branch (.name "LeftSingle")
              (.assign (.name "ctx") .is (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "CompFixedRef")))
              (.assign (.name "ctx") .is (.num 3))])
          (.block [
            .assign (.name "ctx") .is (.num 1)]))),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "binary_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.name "comp_mode_prob") (.name "ctx")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.name "counts_comp_mode") (.name "ctx")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S comp_ref» : Function where
  name := "S comp_ref"
  «section» := "9.3.3"
  parameters := []
  body := [
    .assign (.name "FixRefIdx") .is (.at (.name "ref_frame_sign_bias") (.name "CompFixedRef")),
    .assign (.name "VarRefIdx") .is (.before .not (.name "FixRefIdx")),
    .branch (.between .and (.name "AvailU") (.name "AvailL"))
      (.block [
        .branch (.between .and (.name "AboveIntra") (.name "LeftIntra"))
          (.block [
            .assign (.name "ctx") .is (.num 2)])
          (.branch (.name "LeftIntra")
            (.block [
              .branch (.name "AboveSingle")
                (.assign (.name "ctx") .is (.between .plus (.num 1) (.between .times (.num 2) (.paren (.between .ne (.at (.name "AboveRefFrame") (.num 0)) (.at (.name "CompVarRef") (.num 1)))))))
                (.assign (.name "ctx") .is (.between .plus (.num 1) (.between .times (.num 2) (.paren (.between .ne (.at (.name "AboveRefFrame") (.name "VarRefIdx")) (.at (.name "CompVarRef") (.num 1)))))))])
            (.branch (.name "AboveIntra")
              (.block [
                .branch (.name "LeftSingle")
                  (.assign (.name "ctx") .is (.between .plus (.num 1) (.between .times (.num 2) (.paren (.between .ne (.at (.name "LeftRefFrame") (.num 0)) (.at (.name "CompVarRef") (.num 1)))))))
                  (.assign (.name "ctx") .is (.between .plus (.num 1) (.between .times (.num 2) (.paren (.between .ne (.at (.name "LeftRefFrame") (.name "VarRefIdx")) (.at (.name "CompVarRef") (.num 1)))))))])
              (.block [
                .assign (.name "vrfa") .is (.choice (.name "AboveSingle") (.at (.name "AboveRefFrame") (.num 0)) (.at (.name "AboveRefFrame") (.name "VarRefIdx"))),
                .assign (.name "vrfl") .is (.choice (.name "LeftSingle") (.at (.name "LeftRefFrame") (.num 0)) (.at (.name "LeftRefFrame") (.name "VarRefIdx"))),
                .branch (.between .and (.between .eq (.name "vrfa") (.name "vrfl")) (.between .eq (.at (.name "CompVarRef") (.num 1)) (.name "vrfa")))
                  (.block [
                    .assign (.name "ctx") .is (.num 0)])
                  (.branch (.between .and (.name "LeftSingle") (.name "AboveSingle"))
                    (.block [
                      .branch (.between .or (.paren (.between .and (.between .eq (.name "vrfa") (.name "CompFixedRef")) (.between .eq (.name "vrfl") (.at (.name "CompVarRef") (.num 0))))) (.paren (.between .and (.between .eq (.name "vrfl") (.name "CompFixedRef")) (.between .eq (.name "vrfa") (.at (.name "CompVarRef") (.num 0))))))
                        (.assign (.name "ctx") .is (.num 4))
                        (.branch (.between .eq (.name "vrfa") (.name "vrfl"))
                          (.assign (.name "ctx") .is (.num 3))
                          (.assign (.name "ctx") .is (.num 1)))])
                    (.branch (.between .or (.name "LeftSingle") (.name "AboveSingle"))
                      (.block [
                        .assign (.name "vrfc") .is (.choice (.name "LeftSingle") (.name "vrfa") (.name "vrfl")),
                        .assign (.name "rfs") .is (.choice (.name "AboveSingle") (.name "vrfa") (.name "vrfl")),
                        .branch (.between .and (.between .eq (.name "vrfc") (.at (.name "CompVarRef") (.num 1))) (.between .ne (.name "rfs") (.at (.name "CompVarRef") (.num 1))))
                          (.assign (.name "ctx") .is (.num 1))
                          (.branch (.between .and (.between .eq (.name "rfs") (.at (.name "CompVarRef") (.num 1))) (.between .ne (.name "vrfc") (.at (.name "CompVarRef") (.num 1))))
                            (.assign (.name "ctx") .is (.num 2))
                            (.assign (.name "ctx") .is (.num 4)))])
                      (.branch (.between .eq (.name "vrfa") (.name "vrfl"))
                        (.block [
                          .assign (.name "ctx") .is (.num 4)])
                        (.block [
                          .assign (.name "ctx") .is (.num 2)]))))])))])
      (.branch (.name "AvailU")
        (.block [
          .branch (.name "AboveIntra")
            (.block [
              .assign (.name "ctx") .is (.num 2)])
            (.block [
              .branch (.name "AboveSingle")
                (.assign (.name "ctx") .is (.between .times (.num 3) (.paren (.between .ne (.at (.name "AboveRefFrame") (.num 0)) (.at (.name "CompVarRef") (.num 1))))))
                (.assign (.name "ctx") .is (.between .times (.num 4) (.paren (.between .ne (.at (.name "AboveRefFrame") (.name "VarRefIdx")) (.at (.name "CompVarRef") (.num 1))))))])])
        (.branch (.name "AvailL")
          (.block [
            .branch (.name "LeftIntra")
              (.block [
                .assign (.name "ctx") .is (.num 2)])
              (.block [
                .branch (.name "LeftSingle")
                  (.assign (.name "ctx") .is (.between .times (.num 3) (.paren (.between .ne (.at (.name "LeftRefFrame") (.num 0)) (.at (.name "CompVarRef") (.num 1))))))
                  (.assign (.name "ctx") .is (.between .times (.num 4) (.paren (.between .ne (.at (.name "LeftRefFrame") (.name "VarRefIdx")) (.at (.name "CompVarRef") (.num 1))))))])])
          (.block [
            .assign (.name "ctx") .is (.num 2)]))),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "binary_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.name "comp_ref_prob") (.name "ctx")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.name "counts_comp_ref") (.name "ctx")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S single_ref_p1» : Function where
  name := "S single_ref_p1"
  «section» := "9.3.3"
  parameters := []
  body := [
    .branch (.between .and (.name "AvailU") (.name "AvailL"))
      (.block [
        .branch (.between .and (.name "AboveIntra") (.name "LeftIntra"))
          (.block [
            .assign (.name "ctx") .is (.num 2)])
          (.branch (.name "LeftIntra")
            (.block [
              .branch (.name "AboveSingle")
                (.assign (.name "ctx") .is (.between .times (.num 4) (.paren (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "LAST_FRAME")))))
                (.assign (.name "ctx") .is (.between .plus (.num 1) (.paren (.between .or (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "LAST_FRAME")) (.between .eq (.at (.name "AboveRefFrame") (.num 1)) (.name "LAST_FRAME"))))))])
            (.branch (.name "AboveIntra")
              (.block [
                .branch (.name "LeftSingle")
                  (.assign (.name "ctx") .is (.between .times (.num 4) (.paren (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "LAST_FRAME")))))
                  (.assign (.name "ctx") .is (.between .plus (.num 1) (.paren (.between .or (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "LAST_FRAME")) (.between .eq (.at (.name "LeftRefFrame") (.num 1)) (.name "LAST_FRAME"))))))])
              (.block [
                .branch (.between .and (.name "AboveSingle") (.name "LeftSingle"))
                  (.block [
                    .assign (.name "ctx") .is (.between .plus (.between .times (.num 2) (.paren (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "LAST_FRAME")))) (.between .times (.num 2) (.paren (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "LAST_FRAME")))))])
                  (.branch (.between .and (.before .not (.name "AboveSingle")) (.before .not (.name "LeftSingle")))
                    (.block [
                      .assign (.name "ctx") .is (.between .plus (.num 1) (.paren (.between .or (.between .or (.between .or (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "LAST_FRAME")) (.between .eq (.at (.name "AboveRefFrame") (.num 1)) (.name "LAST_FRAME"))) (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "LAST_FRAME"))) (.between .eq (.at (.name "LeftRefFrame") (.num 1)) (.name "LAST_FRAME")))))])
                    (.block [
                      .assign (.name "rfs") .is (.choice (.name "AboveSingle") (.at (.name "AboveRefFrame") (.num 0)) (.at (.name "LeftRefFrame") (.num 0))),
                      .assign (.name "crf1") .is (.choice (.name "AboveSingle") (.at (.name "LeftRefFrame") (.num 0)) (.at (.name "AboveRefFrame") (.num 0))),
                      .assign (.name "crf2") .is (.choice (.name "AboveSingle") (.at (.name "LeftRefFrame") (.num 1)) (.at (.name "AboveRefFrame") (.num 1))),
                      .branch (.between .eq (.name "rfs") (.name "LAST_FRAME"))
                        (.assign (.name "ctx") .is (.between .plus (.num 3) (.paren (.between .or (.between .eq (.name "crf1") (.name "LAST_FRAME")) (.between .eq (.name "crf2") (.name "LAST_FRAME"))))))
                        (.assign (.name "ctx") .is (.between .or (.between .eq (.name "crf1") (.name "LAST_FRAME")) (.between .eq (.name "crf2") (.name "LAST_FRAME"))))]))])))])
      (.branch (.name "AvailU")
        (.block [
          .branch (.name "AboveIntra")
            (.block [
              .assign (.name "ctx") .is (.num 2)])
            (.block [
              .branch (.name "AboveSingle")
                (.assign (.name "ctx") .is (.between .times (.num 4) (.paren (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "LAST_FRAME")))))
                (.assign (.name "ctx") .is (.between .plus (.num 1) (.paren (.between .or (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "LAST_FRAME")) (.between .eq (.at (.name "AboveRefFrame") (.num 1)) (.name "LAST_FRAME"))))))])])
        (.branch (.name "AvailL")
          (.block [
            .branch (.name "LeftIntra")
              (.block [
                .assign (.name "ctx") .is (.num 2)])
              (.block [
                .branch (.name "LeftSingle")
                  (.assign (.name "ctx") .is (.between .times (.num 4) (.paren (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "LAST_FRAME")))))
                  (.assign (.name "ctx") .is (.between .plus (.num 1) (.paren (.between .or (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "LAST_FRAME")) (.between .eq (.at (.name "LeftRefFrame") (.num 1)) (.name "LAST_FRAME"))))))])])
          (.block [
            .assign (.name "ctx") .is (.num 2)]))),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "binary_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "single_ref_prob") (.name "ctx")) (.num 0)])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.at (.name "counts_single_ref") (.name "ctx")) (.num 0)) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S single_ref_p2» : Function where
  name := "S single_ref_p2"
  «section» := "9.3.3"
  parameters := []
  body := [
    .branch (.between .and (.name "AvailU") (.name "AvailL"))
      (.block [
        .branch (.between .and (.name "AboveIntra") (.name "LeftIntra"))
          (.block [
            .assign (.name "ctx") .is (.num 2)])
          (.branch (.name "LeftIntra")
            (.block [
              .branch (.name "AboveSingle")
                (.block [
                  .branch (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "LAST_FRAME"))
                    (.assign (.name "ctx") .is (.num 3))
                    (.assign (.name "ctx") .is (.between .times (.num 4) (.paren (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "GOLDEN_FRAME")))))])
                (.block [
                  .assign (.name "ctx") .is (.between .plus (.num 1) (.between .times (.num 2) (.paren (.between .or (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "GOLDEN_FRAME")) (.between .eq (.at (.name "AboveRefFrame") (.num 1)) (.name "GOLDEN_FRAME"))))))])])
            (.branch (.name "AboveIntra")
              (.block [
                .branch (.name "LeftSingle")
                  (.block [
                    .branch (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "LAST_FRAME"))
                      (.assign (.name "ctx") .is (.num 3))
                      (.assign (.name "ctx") .is (.between .times (.num 4) (.paren (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "GOLDEN_FRAME")))))])
                  (.block [
                    .assign (.name "ctx") .is (.between .plus (.num 1) (.between .times (.num 2) (.paren (.between .or (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "GOLDEN_FRAME")) (.between .eq (.at (.name "LeftRefFrame") (.num 1)) (.name "GOLDEN_FRAME"))))))])])
              (.block [
                .branch (.between .and (.name "AboveSingle") (.name "LeftSingle"))
                  (.block [
                    .branch (.between .and (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "LAST_FRAME")) (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "LAST_FRAME")))
                      (.block [
                        .assign (.name "ctx") .is (.num 3)])
                      (.branch (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "LAST_FRAME"))
                        (.block [
                          .assign (.name "ctx") .is (.between .times (.num 4) (.paren (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "GOLDEN_FRAME"))))])
                        (.branch (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "LAST_FRAME"))
                          (.block [
                            .assign (.name "ctx") .is (.between .times (.num 4) (.paren (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "GOLDEN_FRAME"))))])
                          (.block [
                            .assign (.name "ctx") .is (.between .plus (.between .times (.num 2) (.paren (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "GOLDEN_FRAME")))) (.between .times (.num 2) (.paren (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "GOLDEN_FRAME")))))])))])
                  (.branch (.between .and (.before .not (.name "AboveSingle")) (.before .not (.name "LeftSingle")))
                    (.block [
                      .branch (.between .and (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.at (.name "LeftRefFrame") (.num 0))) (.between .eq (.at (.name "AboveRefFrame") (.num 1)) (.at (.name "LeftRefFrame") (.num 1))))
                        (.assign (.name "ctx") .is (.between .times (.num 3) (.paren (.between .or (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "GOLDEN_FRAME")) (.between .eq (.at (.name "AboveRefFrame") (.num 1)) (.name "GOLDEN_FRAME"))))))
                        (.assign (.name "ctx") .is (.num 2))])
                    (.block [
                      .assign (.name "rfs") .is (.choice (.name "AboveSingle") (.at (.name "AboveRefFrame") (.num 0)) (.at (.name "LeftRefFrame") (.num 0))),
                      .assign (.name "crf1") .is (.choice (.name "AboveSingle") (.at (.name "LeftRefFrame") (.num 0)) (.at (.name "AboveRefFrame") (.num 0))),
                      .assign (.name "crf2") .is (.choice (.name "AboveSingle") (.at (.name "LeftRefFrame") (.num 1)) (.at (.name "AboveRefFrame") (.num 1))),
                      .branch (.between .eq (.name "rfs") (.name "GOLDEN_FRAME"))
                        (.assign (.name "ctx") .is (.between .plus (.num 3) (.paren (.between .or (.between .eq (.name "crf1") (.name "GOLDEN_FRAME")) (.between .eq (.name "crf2") (.name "GOLDEN_FRAME"))))))
                        (.branch (.between .eq (.name "rfs") (.name "ALTREF_FRAME"))
                          (.assign (.name "ctx") .is (.between .or (.between .eq (.name "crf1") (.name "GOLDEN_FRAME")) (.between .eq (.name "crf2") (.name "GOLDEN_FRAME"))))
                          (.assign (.name "ctx") .is (.between .plus (.num 1) (.between .times (.num 2) (.paren (.between .or (.between .eq (.name "crf1") (.name "GOLDEN_FRAME")) (.between .eq (.name "crf2") (.name "GOLDEN_FRAME"))))))))]))])))])
      (.branch (.name "AvailU")
        (.block [
          .branch (.between .or (.name "AboveIntra") (.paren (.between .and (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "LAST_FRAME")) (.name "AboveSingle"))))
            (.assign (.name "ctx") .is (.num 2))
            (.branch (.name "AboveSingle")
              (.assign (.name "ctx") .is (.between .times (.num 4) (.paren (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "GOLDEN_FRAME")))))
              (.assign (.name "ctx") .is (.between .times (.num 3) (.paren (.between .or (.between .eq (.at (.name "AboveRefFrame") (.num 0)) (.name "GOLDEN_FRAME")) (.between .eq (.at (.name "AboveRefFrame") (.num 1)) (.name "GOLDEN_FRAME")))))))])
        (.branch (.name "AvailL")
          (.block [
            .branch (.between .or (.name "LeftIntra") (.paren (.between .and (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "LAST_FRAME")) (.name "LeftSingle"))))
              (.assign (.name "ctx") .is (.num 2))
              (.branch (.name "LeftSingle")
                (.assign (.name "ctx") .is (.between .times (.num 4) (.paren (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "GOLDEN_FRAME")))))
                (.assign (.name "ctx") .is (.between .times (.num 3) (.paren (.between .or (.between .eq (.at (.name "LeftRefFrame") (.num 0)) (.name "GOLDEN_FRAME")) (.between .eq (.at (.name "LeftRefFrame") (.num 1)) (.name "GOLDEN_FRAME")))))))])
          (.block [
            .assign (.name "ctx") .is (.num 2)]))),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "binary_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "single_ref_prob") (.name "ctx")) (.num 1)])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.at (.name "counts_single_ref") (.name "ctx")) (.num 1)) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S mv_sign» : Function where
  name := "S mv_sign"
  «section» := "9.3.3"
  parameters := []
  body := [
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "binary_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.name "mv_sign_prob") (.name "comp")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.name "counts_mv_sign") (.name "comp")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S mv_bit» : Function where
  name := "S mv_bit"
  «section» := "9.3.3"
  parameters := []
  body := [
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "binary_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "mv_bits_prob") (.name "comp")) (.name "i")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.at (.name "counts_mv_bits") (.name "comp")) (.name "i")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S mv_class0_bit» : Function where
  name := "S mv_class0_bit"
  «section» := "9.3.3"
  parameters := []
  body := [
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "binary_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.name "mv_class0_bit_prob") (.name "comp")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.name "counts_mv_class0_bit") (.name "comp")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S more_coefs» : Function where
  name := "S more_coefs"
  «section» := "9.3.3"
  parameters := []
  body := [
    .branch (.between .eq (.name "c") (.num 0))
      (.block [
        .assign (.at (.name "nb") (.num 0)) .is (.num 0),
        .assign (.at (.name "nb") (.num 1)) .is (.num 0)])
      (.block [
        .assign (.name "n") .is (.between .left (.num 4) (.name "txSz")),
        .assign (.name "i") .is (.between .over (.name "pos") (.name "n")),
        .assign (.name "j") .is (.between .mod (.name "pos") (.name "n")),
        .branch (.between .and (.between .gt (.name "i") (.num 0)) (.between .gt (.name "j") (.num 0)))
          (.block [
            .assign (.name "a") .is (.between .plus (.between .times (.paren (.between .minus (.name "i") (.num 1))) (.name "n")) (.name "j")),
            .assign (.name "a2") .is (.between .minus (.between .plus (.between .times (.name "i") (.name "n")) (.name "j")) (.num 1)),
            .branch (.between .eq (.name "TxType") (.name "DCT_ADST"))
              (.block [
                .assign (.at (.name "nb") (.num 0)) .is (.name "a"),
                .assign (.at (.name "nb") (.num 1)) .is (.name "a")])
              (.branch (.between .eq (.name "TxType") (.name "ADST_DCT"))
                (.block [
                  .assign (.at (.name "nb") (.num 0)) .is (.name "a2"),
                  .assign (.at (.name "nb") (.num 1)) .is (.name "a2")])
                (.block [
                  .assign (.at (.name "nb") (.num 0)) .is (.name "a"),
                  .assign (.at (.name "nb") (.num 1)) .is (.name "a2")]))])
          (.branch (.between .gt (.name "i") (.num 0))
            (.block [
              .assign (.at (.name "nb") (.num 0)) .is (.between .plus (.between .times (.paren (.between .minus (.name "i") (.num 1))) (.name "n")) (.name "j")),
              .assign (.at (.name "nb") (.num 1)) .is (.between .plus (.between .times (.paren (.between .minus (.name "i") (.num 1))) (.name "n")) (.name "j"))])
            (.block [
              .assign (.at (.name "nb") (.num 0)) .is (.between .minus (.between .plus (.between .times (.name "i") (.name "n")) (.name "j")) (.num 1)),
              .assign (.at (.name "nb") (.num 1)) .is (.between .minus (.between .plus (.between .times (.name "i") (.name "n")) (.name "j")) (.num 1))]))]),
    .branch (.between .eq (.name "c") (.num 0))
      (.block [
        .assign (.name "sx") .is (.choice (.between .gt (.name "plane") (.num 0)) (.name "subsampling_x") (.num 0)),
        .assign (.name "sy") .is (.choice (.between .gt (.name "plane") (.num 0)) (.name "subsampling_y") (.num 0)),
        .assign (.name "maxX") .is (.between .right (.paren (.between .times (.num 2) (.name "MiCols"))) (.name "sx")),
        .assign (.name "maxY") .is (.between .right (.paren (.between .times (.num 2) (.name "MiRows"))) (.name "sy")),
        .assign (.name "numpts") .is (.between .left (.num 1) (.name "txSz")),
        .assign (.name "x4") .is (.between .right (.name "startX") (.num 2)),
        .assign (.name "y4") .is (.between .right (.name "startY") (.num 2)),
        .assign (.name "above") .is (.num 0),
        .assign (.name "left") .is (.num 0),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "numpts")) (.step (.after (.name "i") true))
          (.block [
            .branch (.between .lt (.between .plus (.name "x4") (.name "i")) (.name "maxX"))
              (.assign (.name "above") .bitOr (.at (.at (.name "AboveNonzeroContext") (.name "plane")) (.between .plus (.name "x4") (.name "i")))) .skip,
            .branch (.between .lt (.between .plus (.name "y4") (.name "i")) (.name "maxY"))
              (.assign (.name "left") .bitOr (.at (.at (.name "LeftNonzeroContext") (.name "plane")) (.between .plus (.name "y4") (.name "i")))) .skip]),
        .assign (.name "ctx") .is (.between .plus (.name "above") (.name "left"))])
      (.block [
        .assign (.name "ctx") .is (.between .right (.paren (.between .plus (.between .plus (.num 1) (.at (.name "TokenCache") (.at (.name "nb") (.num 0)))) (.at (.name "TokenCache") (.at (.name "nb") (.num 1))))) (.num 1))]),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "binary_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.at (.at (.at (.at (.name "coef_probs") (.name "txSz")) (.between .gt (.name "plane") (.num 0))) (.name "is_inter")) (.name "band")) (.name "ctx")) (.num 0)])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.at (.at (.at (.at (.name "counts_more_coefs") (.name "txSz")) (.between .gt (.name "plane") (.num 0))) (.name "is_inter")) (.name "band")) (.name "ctx")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S tx_size» : Function where
  name := "S tx_size"
  «section» := "9.3.3"
  parameters := []
  body := [
    .assign (.name "above") .is (.name "maxTxSize"),
    .assign (.name "left") .is (.name "maxTxSize"),
    .branch (.between .and (.name "AvailU") (.before .not (.at (.at (.name "Skips") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol"))))
      (.assign (.name "above") .is (.at (.at (.name "TxSizes") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol"))) .skip,
    .branch (.between .and (.name "AvailL") (.before .not (.at (.at (.name "Skips") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1)))))
      (.assign (.name "left") .is (.at (.at (.name "TxSizes") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1)))) .skip,
    .branch (.before .not (.name "AvailU"))
      (.assign (.name "above") .is (.name "left")) .skip,
    .branch (.before .not (.name "AvailL"))
      (.assign (.name "left") .is (.name "above")) .skip,
    .assign (.name "ctx") .is (.between .gt (.paren (.between .plus (.name "above") (.name "left"))) (.name "maxTxSize")),
    .branch (.between .eq (.name "maxTxSize") (.name "TX_32X32"))
      (.block [
        .block [
          .assign (.name "n") .is (.num 0),
          .doLoop
            (.block [
              .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
              .assign (.name "n") .is (.at (.name "tx_size_32_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.at (.name "tx_probs") (.name "maxTxSize")) (.name "ctx")) (.name "node")])))])
            (.between .gt (.name "n") (.num 0)),
          .assign (.name "syntax") .is (.before .minus (.name "n"))]])
      (.branch (.between .eq (.name "maxTxSize") (.name "TX_16X16"))
        (.block [
          .block [
            .assign (.name "n") .is (.num 0),
            .doLoop
              (.block [
                .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
                .assign (.name "n") .is (.at (.name "tx_size_16_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.at (.name "tx_probs") (.name "maxTxSize")) (.name "ctx")) (.name "node")])))])
              (.between .gt (.name "n") (.num 0)),
            .assign (.name "syntax") .is (.before .minus (.name "n"))]])
        (.block [
          .block [
            .assign (.name "n") .is (.num 0),
            .doLoop
              (.block [
                .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
                .assign (.name "n") .is (.at (.name "tx_size_8_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.at (.name "tx_probs") (.name "maxTxSize")) (.name "ctx")) (.name "node")])))])
              (.between .gt (.name "n") (.num 0)),
            .assign (.name "syntax") .is (.before .minus (.name "n"))]])),
    .assign (.at (.at (.at (.name "counts_tx_size") (.name "maxTxSize")) (.name "ctx")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S inter_mode» : Function where
  name := "S inter_mode"
  «section» := "9.3.3"
  parameters := []
  body := [
    .assign (.name "ctx") .is (.at (.name "ModeContext") (.at (.name "ref_frame") (.num 0))),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "inter_mode_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "inter_mode_probs") (.name "ctx")) (.name "node")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.name "counts_inter_mode") (.name "ctx")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S interp_filter» : Function where
  name := "S interp_filter"
  «section» := "9.3.3"
  parameters := []
  body := [
    .assign (.name "leftInterp") .is (.choice (.paren (.between .and (.name "AvailL") (.between .gt (.at (.name "LeftRefFrame") (.num 0)) (.name "INTRA_FRAME")))) (.at (.at (.name "InterpFilters") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.num 3)),
    .assign (.name "aboveInterp") .is (.choice (.paren (.between .and (.name "AvailU") (.between .gt (.at (.name "AboveRefFrame") (.num 0)) (.name "INTRA_FRAME")))) (.at (.at (.name "InterpFilters") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.num 3)),
    .branch (.between .eq (.name "leftInterp") (.name "aboveInterp"))
      (.assign (.name "ctx") .is (.name "leftInterp"))
      (.branch (.between .and (.between .eq (.name "leftInterp") (.num 3)) (.between .ne (.name "aboveInterp") (.num 3)))
        (.assign (.name "ctx") .is (.name "aboveInterp"))
        (.branch (.between .and (.between .ne (.name "leftInterp") (.num 3)) (.between .eq (.name "aboveInterp") (.num 3)))
          (.assign (.name "ctx") .is (.name "leftInterp"))
          (.assign (.name "ctx") .is (.num 3)))),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "interp_filter_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "interp_filter_probs") (.name "ctx")) (.name "node")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.name "counts_interp_filter") (.name "ctx")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S mv_joint» : Function where
  name := "S mv_joint"
  «section» := "9.3.3"
  parameters := []
  body := [
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "mv_joint_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.name "mv_joint_probs") (.name "node")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.name "counts_mv_joint") (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S mv_class» : Function where
  name := "S mv_class"
  «section» := "9.3.3"
  parameters := []
  body := [
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "mv_class_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "mv_class_probs") (.name "comp")) (.name "node")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.name "counts_mv_class") (.name "comp")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S mv_class0_fr» : Function where
  name := "S mv_class0_fr"
  «section» := "9.3.3"
  parameters := []
  body := [
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "mv_fr_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.at (.name "mv_class0_fr_probs") (.name "comp")) (.name "mv_class0_bit")) (.name "node")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.at (.name "counts_mv_class0_fr") (.name "comp")) (.name "mv_class0_bit")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S mv_fr» : Function where
  name := "S mv_fr"
  «section» := "9.3.3"
  parameters := []
  body := [
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "mv_fr_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.at (.name "mv_fr_probs") (.name "comp")) (.name "node")])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.name "counts_mv_fr") (.name "comp")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S mv_class0_hp» : Function where
  name := "S mv_class0_hp"
  «section» := "9.3.3"
  parameters := []
  body := [
    .branch (.between .eq (.name "UseHp") (.num 1))
      (.block [
        .block [
          .assign (.name "n") .is (.num 0),
          .doLoop
            (.block [
              .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
              .assign (.name "n") .is (.at (.name "binary_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.name "mv_class0_hp_prob") (.name "comp")])))])
            (.between .gt (.name "n") (.num 0)),
          .assign (.name "syntax") .is (.before .minus (.name "n"))]])
      (.block [
        .assign (.name "syntax") .is (.num 1)]),
    .assign (.at (.at (.name "counts_mv_class0_hp") (.name "comp")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S mv_hp» : Function where
  name := "S mv_hp"
  «section» := "9.3.3"
  parameters := []
  body := [
    .branch (.between .eq (.name "UseHp") (.num 1))
      (.block [
        .block [
          .assign (.name "n") .is (.num 0),
          .doLoop
            (.block [
              .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
              .assign (.name "n") .is (.at (.name "binary_tree") (.between .plus (.name "n") (.call "read_bool" [.at (.name "mv_hp_prob") (.name "comp")])))])
            (.between .gt (.name "n") (.num 0)),
          .assign (.name "syntax") .is (.before .minus (.name "n"))]])
      (.block [
        .assign (.name "syntax") .is (.num 1)]),
    .assign (.at (.at (.name "counts_mv_hp") (.name "comp")) (.name "syntax")) .plus (.num 1),
    .give (some (.name "syntax"))]

/-- Vp9 9.3.3, from its words. -/
def «S token» : Function where
  name := "S token"
  «section» := "9.3.3"
  parameters := []
  body := [
    .branch (.between .eq (.name "c") (.num 0))
      (.block [
        .assign (.at (.name "nb") (.num 0)) .is (.num 0),
        .assign (.at (.name "nb") (.num 1)) .is (.num 0)])
      (.block [
        .assign (.name "n") .is (.between .left (.num 4) (.name "txSz")),
        .assign (.name "i") .is (.between .over (.name "pos") (.name "n")),
        .assign (.name "j") .is (.between .mod (.name "pos") (.name "n")),
        .branch (.between .and (.between .gt (.name "i") (.num 0)) (.between .gt (.name "j") (.num 0)))
          (.block [
            .assign (.name "a") .is (.between .plus (.between .times (.paren (.between .minus (.name "i") (.num 1))) (.name "n")) (.name "j")),
            .assign (.name "a2") .is (.between .minus (.between .plus (.between .times (.name "i") (.name "n")) (.name "j")) (.num 1)),
            .branch (.between .eq (.name "TxType") (.name "DCT_ADST"))
              (.block [
                .assign (.at (.name "nb") (.num 0)) .is (.name "a"),
                .assign (.at (.name "nb") (.num 1)) .is (.name "a")])
              (.branch (.between .eq (.name "TxType") (.name "ADST_DCT"))
                (.block [
                  .assign (.at (.name "nb") (.num 0)) .is (.name "a2"),
                  .assign (.at (.name "nb") (.num 1)) .is (.name "a2")])
                (.block [
                  .assign (.at (.name "nb") (.num 0)) .is (.name "a"),
                  .assign (.at (.name "nb") (.num 1)) .is (.name "a2")]))])
          (.branch (.between .gt (.name "i") (.num 0))
            (.block [
              .assign (.at (.name "nb") (.num 0)) .is (.between .plus (.between .times (.paren (.between .minus (.name "i") (.num 1))) (.name "n")) (.name "j")),
              .assign (.at (.name "nb") (.num 1)) .is (.between .plus (.between .times (.paren (.between .minus (.name "i") (.num 1))) (.name "n")) (.name "j"))])
            (.block [
              .assign (.at (.name "nb") (.num 0)) .is (.between .minus (.between .plus (.between .times (.name "i") (.name "n")) (.name "j")) (.num 1)),
              .assign (.at (.name "nb") (.num 1)) .is (.between .minus (.between .plus (.between .times (.name "i") (.name "n")) (.name "j")) (.num 1))]))]),
    .branch (.between .eq (.name "c") (.num 0))
      (.block [
        .assign (.name "sx") .is (.choice (.between .gt (.name "plane") (.num 0)) (.name "subsampling_x") (.num 0)),
        .assign (.name "sy") .is (.choice (.between .gt (.name "plane") (.num 0)) (.name "subsampling_y") (.num 0)),
        .assign (.name "maxX") .is (.between .right (.paren (.between .times (.num 2) (.name "MiCols"))) (.name "sx")),
        .assign (.name "maxY") .is (.between .right (.paren (.between .times (.num 2) (.name "MiRows"))) (.name "sy")),
        .assign (.name "numpts") .is (.between .left (.num 1) (.name "txSz")),
        .assign (.name "x4") .is (.between .right (.name "startX") (.num 2)),
        .assign (.name "y4") .is (.between .right (.name "startY") (.num 2)),
        .assign (.name "above") .is (.num 0),
        .assign (.name "left") .is (.num 0),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "numpts")) (.step (.after (.name "i") true))
          (.block [
            .branch (.between .lt (.between .plus (.name "x4") (.name "i")) (.name "maxX"))
              (.assign (.name "above") .bitOr (.at (.at (.name "AboveNonzeroContext") (.name "plane")) (.between .plus (.name "x4") (.name "i")))) .skip,
            .branch (.between .lt (.between .plus (.name "y4") (.name "i")) (.name "maxY"))
              (.assign (.name "left") .bitOr (.at (.at (.name "LeftNonzeroContext") (.name "plane")) (.between .plus (.name "y4") (.name "i")))) .skip]),
        .assign (.name "ctx") .is (.between .plus (.name "above") (.name "left"))])
      (.block [
        .assign (.name "ctx") .is (.between .right (.paren (.between .plus (.between .plus (.num 1) (.at (.name "TokenCache") (.at (.name "nb") (.num 0)))) (.at (.name "TokenCache") (.at (.name "nb") (.num 1))))) (.num 1))]),
    .block [
      .assign (.name "n") .is (.num 0),
      .doLoop
        (.block [
          .assign (.name "node") .is (.between .right (.name "n") (.num 1)),
          .assign (.name "n") .is (.at (.name "token_tree") (.between .plus (.name "n") (.call "read_bool" [.call "pareto" [.name "node", .at (.at (.at (.at (.at (.at (.name "coef_probs") (.name "txSz")) (.between .gt (.name "plane") (.num 0))) (.name "is_inter")) (.name "band")) (.name "ctx")) (.call "Min" [.num 2, .between .plus (.num 1) (.name "node")])]])))])
        (.between .gt (.name "n") (.num 0)),
      .assign (.name "syntax") .is (.before .minus (.name "n"))],
    .assign (.at (.at (.at (.at (.at (.at (.name "counts_token") (.name "txSz")) (.between .gt (.name "plane") (.num 0))) (.name "is_inter")) (.name "band")) (.name "ctx")) (.call "Min" [.num 2, .name "syntax"])) .plus (.num 1),
    .give (some (.name "syntax"))]

end Codecs.Vp9
