-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 8.4 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 8.4.2. -/
def merge_probs : Function where
  name := "merge_probs"
  «section» := "8.4.2"
  parameters := ["tree", "i", "probs", "counts", "countSat", "maxUpdateFactor"]
  body := [
    .assign (.name "s") .is (.at (.name "tree") (.name "i")),
    .assign (.name "leftCount") .is (.choice (.paren (.between .le (.name "s") (.num 0))) (.at (.name "counts") (.before .minus (.name "s"))) (.call "merge_probs" [.name "tree", .name "s", .name "probs", .name "counts", .name "countSat", .name "maxUpdateFactor"])),
    .assign (.name "r") .is (.at (.name "tree") (.between .plus (.name "i") (.num 1))),
    .assign (.name "rightCount") .is (.choice (.paren (.between .le (.name "r") (.num 0))) (.at (.name "counts") (.before .minus (.name "r"))) (.call "merge_probs" [.name "tree", .name "r", .name "probs", .name "counts", .name "countSat", .name "maxUpdateFactor"])),
    .assign (.at (.name "probs") (.between .right (.name "i") (.num 1))) .is (.call "merge_prob" [.at (.name "probs") (.between .right (.name "i") (.num 1)), .name "leftCount", .name "rightCount", .name "countSat", .name "maxUpdateFactor"]),
    .give (some (.between .plus (.name "leftCount") (.name "rightCount")))]

/-- Vp9 8.4.3. -/
def small_token_tree : Table where
  name := "small_token_tree"
  «section» := "8.4.3"
  sizes := [.num 6]
  values := .written (.list [.num 0, .num 0, .before .minus (.name "ZERO_TOKEN"), .num 4, .before .minus (.name "ONE_TOKEN"), .before .minus (.name "TWO_TOKEN")])

/-- Vp9 8.4.4. -/
def adapt_probs : Function where
  name := "adapt_probs"
  «section» := "8.4.4"
  parameters := ["tree", "probs", "counts"]
  body := [
    .step (.call "merge_probs" [.name "tree", .num 0, .name "probs", .name "counts", .name "COUNT_SAT", .name "MAX_UPDATE_FACTOR"])]

/-- Vp9 8.4.4. -/
def adapt_prob : Function where
  name := "adapt_prob"
  «section» := "8.4.4"
  parameters := ["prob", "counts"]
  body := [
    .give (some (.call "merge_prob" [.name "prob", .at (.name "counts") (.num 0), .at (.name "counts") (.num 1), .name "COUNT_SAT", .name "MAX_UPDATE_FACTOR"]))]

/-- Vp9 8.4, from its words. -/
def merge_prob : Function where
  name := "merge_prob"
  «section» := "8.4"
  parameters := ["preProb", "ct0", "ct1", "countSat", "maxUpdateFactor"]
  body := [
    .give (some (.call "process_8_4_1" [.name "preProb", .name "ct0", .name "ct1", .name "countSat", .name "maxUpdateFactor"]))]

/-- Vp9 8.4, from its words. -/
def process_8_4 : Function where
  name := "process_8_4"
  «section» := "8.4"
  parameters := []
  body := []

/-- Vp9 8.4.1, from its words. -/
def process_8_4_1 : Function where
  name := "process_8_4_1"
  «section» := "8.4.1"
  parameters := ["preProb", "ct0", "ct1", "countSat", "maxUpdateFactor"]
  body := [
    .assign (.name "den") .is (.between .plus (.name "ct0") (.name "ct1")),
    .assign (.name "prob") .is (.choice (.paren (.between .eq (.name "den") (.num 0))) (.num 128) (.call "Clip3" [.num 1, .num 255, .between .over (.paren (.between .plus (.between .times (.name "ct0") (.num 256)) (.paren (.between .right (.name "den") (.num 1))))) (.name "den")])),
    .assign (.name "count") .is (.call "Min" [.between .plus (.name "ct0") (.name "ct1"), .name "countSat"]),
    .assign (.name "factor") .is (.between .over (.between .times (.name "maxUpdateFactor") (.name "count")) (.name "countSat")),
    .assign (.name "outProb") .is (.call "Round2" [.between .plus (.between .times (.name "preProb") (.paren (.between .minus (.num 256) (.name "factor")))) (.between .times (.name "prob") (.name "factor")), .num 8])]

/-- Vp9 8.4.2, from its words. -/
def process_8_4_2 : Function where
  name := "process_8_4_2"
  «section» := "8.4.2"
  parameters := ["tree", "i", "probs", "counts", "countSat", "maxUpdateFactor"]
  body := [
    .give (some (.call "merge_probs" [.name "tree", .name "i", .name "probs", .name "counts", .name "countSat", .name "maxUpdateFactor"]))]

/-- Vp9 8.4.3, from its words. -/
def process_8_4_3 : Function where
  name := "process_8_4_3"
  «section» := "8.4.3"
  parameters := []
  body := [
    .branch (.between .eq (.name "FrameIsIntra") (.num 1))
      (.block [
        .assign (.name "updateFactor") .is (.num 112)])
      (.branch (.between .eq (.name "LastFrameType") (.name "KEY_FRAME"))
        (.block [
          .assign (.name "updateFactor") .is (.num 128)])
        (.block [
          .assign (.name "updateFactor") .is (.num 112)])),
    .forLoop (.assign (.name "t") .is (.num 0)) (.between .lt (.name "t") (.num 4)) (.step (.after (.name "t") true))
      (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
        (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
          (.forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.num 6)) (.step (.after (.name "k") true))
            (.block [
              .assign (.name "maxL") .is (.choice (.paren (.between .eq (.name "k") (.num 0))) (.num 3) (.num 6)),
              .forLoop (.assign (.name "l") .is (.num 0)) (.between .lt (.name "l") (.name "maxL")) (.step (.after (.name "l") true))
                (.block [
                  .step (.call "merge_probs" [.name "small_token_tree", .num 2, .at (.at (.at (.at (.at (.name "coef_probs") (.name "t")) (.name "i")) (.name "j")) (.name "k")) (.name "l"), .at (.at (.at (.at (.at (.name "counts_token") (.name "t")) (.name "i")) (.name "j")) (.name "k")) (.name "l"), .num 24, .name "updateFactor"]),
                  .step (.call "merge_probs" [.name "binary_tree", .num 0, .at (.at (.at (.at (.at (.name "coef_probs") (.name "t")) (.name "i")) (.name "j")) (.name "k")) (.name "l"), .at (.at (.at (.at (.at (.name "counts_more_coefs") (.name "t")) (.name "i")) (.name "j")) (.name "k")) (.name "l"), .num 24, .name "updateFactor"])])]))))]

/-- Vp9 8.4.4, from its words. -/
def process_8_4_4 : Function where
  name := "process_8_4_4"
  «section» := "8.4.4"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "IS_INTER_CONTEXTS")) (.step (.after (.name "i") true))
      (.assign (.at (.name "is_inter_prob") (.name "i")) .is (.call "adapt_prob" [.at (.name "is_inter_prob") (.name "i"), .at (.name "counts_is_inter") (.name "i")])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "COMP_MODE_CONTEXTS")) (.step (.after (.name "i") true))
      (.assign (.at (.name "comp_mode_prob") (.name "i")) .is (.call "adapt_prob" [.at (.name "comp_mode_prob") (.name "i"), .at (.name "counts_comp_mode") (.name "i")])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REF_CONTEXTS")) (.step (.after (.name "i") true))
      (.assign (.at (.name "comp_ref_prob") (.name "i")) .is (.call "adapt_prob" [.at (.name "comp_ref_prob") (.name "i"), .at (.name "counts_comp_ref") (.name "i")])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REF_CONTEXTS")) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
        (.assign (.at (.at (.name "single_ref_prob") (.name "i")) (.name "j")) .is (.call "adapt_prob" [.at (.at (.name "single_ref_prob") (.name "i")) (.name "j"), .at (.at (.name "counts_single_ref") (.name "i")) (.name "j")]))),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "INTER_MODE_CONTEXTS")) (.step (.after (.name "i") true))
      (.step (.call "adapt_probs" [.name "inter_mode_tree", .at (.name "inter_mode_probs") (.name "i"), .at (.name "counts_inter_mode") (.name "i")])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "BLOCK_SIZE_GROUPS")) (.step (.after (.name "i") true))
      (.step (.call "adapt_probs" [.name "intra_mode_tree", .at (.name "y_mode_probs") (.name "i"), .at (.name "counts_intra_mode") (.name "i")])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "INTRA_MODES")) (.step (.after (.name "i") true))
      (.step (.call "adapt_probs" [.name "intra_mode_tree", .at (.name "uv_mode_probs") (.name "i"), .at (.name "counts_uv_mode") (.name "i")])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PARTITION_CONTEXTS")) (.step (.after (.name "i") true))
      (.step (.call "adapt_probs" [.name "partition_tree", .at (.name "partition_probs") (.name "i"), .at (.name "counts_partition") (.name "i")])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "SKIP_CONTEXTS")) (.step (.after (.name "i") true))
      (.assign (.at (.name "skip_prob") (.name "i")) .is (.call "adapt_prob" [.at (.name "skip_prob") (.name "i"), .at (.name "counts_skip") (.name "i")])),
    .branch (.between .eq (.name "interpolation_filter") (.name "SWITCHABLE"))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "INTERP_FILTER_CONTEXTS")) (.step (.after (.name "i") true))
          (.step (.call "adapt_probs" [.name "interp_filter_tree", .at (.name "interp_filter_probs") (.name "i"), .at (.name "counts_interp_filter") (.name "i")]))]) .skip,
    .branch (.between .eq (.name "tx_mode") (.name "TX_MODE_SELECT"))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "TX_SIZE_CONTEXTS")) (.step (.after (.name "i") true))
          (.block [
            .step (.call "adapt_probs" [.name "tx_size_8_tree", .at (.at (.name "tx_probs") (.name "TX_8X8")) (.name "i"), .at (.at (.name "counts_tx_size") (.name "TX_8X8")) (.name "i")]),
            .step (.call "adapt_probs" [.name "tx_size_16_tree", .at (.at (.name "tx_probs") (.name "TX_16X16")) (.name "i"), .at (.at (.name "counts_tx_size") (.name "TX_16X16")) (.name "i")]),
            .step (.call "adapt_probs" [.name "tx_size_32_tree", .at (.at (.name "tx_probs") (.name "TX_32X32")) (.name "i"), .at (.at (.name "counts_tx_size") (.name "TX_32X32")) (.name "i")])])]) .skip,
    .step (.call "adapt_probs" [.name "mv_joint_tree", .name "mv_joint_probs", .name "counts_mv_joint"]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "mv_sign_prob") (.name "i")) .is (.call "adapt_prob" [.at (.name "mv_sign_prob") (.name "i"), .at (.name "counts_mv_sign") (.name "i")]),
        .step (.call "adapt_probs" [.name "mv_class_tree", .at (.name "mv_class_probs") (.name "i"), .at (.name "counts_mv_class") (.name "i")]),
        .assign (.at (.name "mv_class0_bit_prob") (.name "i")) .is (.call "adapt_prob" [.at (.name "mv_class0_bit_prob") (.name "i"), .at (.name "counts_mv_class0_bit") (.name "i")]),
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "MV_OFFSET_BITS")) (.step (.after (.name "j") true))
          (.assign (.at (.at (.name "mv_bits_prob") (.name "i")) (.name "j")) .is (.call "adapt_prob" [.at (.at (.name "mv_bits_prob") (.name "i")) (.name "j"), .at (.at (.name "counts_mv_bits") (.name "i")) (.name "j")])),
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "CLASS0_SIZE")) (.step (.after (.name "j") true))
          (.step (.call "adapt_probs" [.name "mv_fr_tree", .at (.at (.name "mv_class0_fr_probs") (.name "i")) (.name "j"), .at (.at (.name "counts_mv_class0_fr") (.name "i")) (.name "j")])),
        .step (.call "adapt_probs" [.name "mv_fr_tree", .at (.name "mv_fr_probs") (.name "i"), .at (.name "counts_mv_fr") (.name "i")]),
        .branch (.name "allow_high_precision_mv")
          (.block [
            .assign (.at (.name "mv_class0_hp_prob") (.name "i")) .is (.call "adapt_prob" [.at (.name "mv_class0_hp_prob") (.name "i"), .at (.name "counts_mv_class0_hp") (.name "i")]),
            .assign (.at (.name "mv_hp_prob") (.name "i")) .is (.call "adapt_prob" [.at (.name "mv_hp_prob") (.name "i"), .at (.name "counts_mv_hp") (.name "i")])]) .skip])]

end Codecs.Vp9
