-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 7.2 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 7.2, from its words. -/
def setup_past_independence : Function where
  name := "setup_past_independence"
  «section» := "7.2"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "FeatureData") (.name "i")) (.name "j")) .is (.num 0),
            .assign (.at (.at (.name "FeatureEnabled") (.name "i")) (.name "j")) .is (.num 0)])]),
    .assign (.name "segmentation_abs_or_delta_update") .is (.num 0),
    .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
      (.forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
        (.assign (.at (.at (.name "PrevSegmentIds") (.name "row")) (.name "col")) .is (.num 0))),
    .assign (.name "loop_filter_delta_enabled") .is (.num 1),
    .assign (.at (.name "loop_filter_ref_deltas") (.name "INTRA_FRAME")) .is (.num 1),
    .assign (.at (.name "loop_filter_ref_deltas") (.name "LAST_FRAME")) .is (.num 0),
    .assign (.at (.name "loop_filter_ref_deltas") (.name "GOLDEN_FRAME")) .is (.before .minus (.num 1)),
    .assign (.at (.name "loop_filter_ref_deltas") (.name "ALTREF_FRAME")) .is (.before .minus (.num 1)),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.assign (.at (.name "loop_filter_mode_deltas") (.name "i")) .is (.num 0)),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.assign (.at (.name "ref_frame_sign_bias") (.name "i")) .is (.num 0)),
    .assign (.name "partition_probs") .is (.name "default_partition_probs"),
    .assign (.name "y_mode_probs") .is (.name "default_y_mode_probs"),
    .assign (.name "uv_mode_probs") .is (.name "default_uv_mode_probs"),
    .assign (.name "skip_prob") .is (.name "default_skip_prob"),
    .assign (.name "is_inter_prob") .is (.name "default_is_inter_prob"),
    .assign (.name "comp_mode_prob") .is (.name "default_comp_mode_prob"),
    .assign (.name "comp_ref_prob") .is (.name "default_comp_ref_prob"),
    .assign (.name "single_ref_prob") .is (.name "default_single_ref_prob"),
    .assign (.name "mv_sign_prob") .is (.name "default_mv_sign_prob"),
    .assign (.name "mv_bits_prob") .is (.name "default_mv_bits_prob"),
    .assign (.name "mv_class0_bit_prob") .is (.name "default_mv_class0_bit_prob"),
    .assign (.name "tx_probs") .is (.name "default_tx_probs"),
    .assign (.name "inter_mode_probs") .is (.name "default_inter_mode_probs"),
    .assign (.name "interp_filter_probs") .is (.name "default_interp_filter_probs"),
    .assign (.name "mv_joint_probs") .is (.name "default_mv_joint_probs"),
    .assign (.name "mv_class_probs") .is (.name "default_mv_class_probs"),
    .assign (.name "mv_class0_fr_probs") .is (.name "default_mv_class0_fr_probs"),
    .assign (.name "mv_class0_hp_prob") .is (.name "default_mv_class0_hp_prob"),
    .assign (.name "mv_fr_probs") .is (.name "default_mv_fr_probs"),
    .assign (.name "mv_hp_prob") .is (.name "default_mv_hp_prob"),
    .assign (.name "coef_probs") .is (.name "default_coef_probs")]

/-- Vp9 7.2, from its words. -/
def save_probs : Function where
  name := "save_probs"
  «section» := "7.2"
  parameters := ["ctx"]
  body := [
    .assign (.at (.name "Area_partition_probs") (.name "ctx")) .is (.name "partition_probs"),
    .assign (.at (.name "Area_y_mode_probs") (.name "ctx")) .is (.name "y_mode_probs"),
    .assign (.at (.name "Area_uv_mode_probs") (.name "ctx")) .is (.name "uv_mode_probs"),
    .assign (.at (.name "Area_skip_prob") (.name "ctx")) .is (.name "skip_prob"),
    .assign (.at (.name "Area_is_inter_prob") (.name "ctx")) .is (.name "is_inter_prob"),
    .assign (.at (.name "Area_comp_mode_prob") (.name "ctx")) .is (.name "comp_mode_prob"),
    .assign (.at (.name "Area_comp_ref_prob") (.name "ctx")) .is (.name "comp_ref_prob"),
    .assign (.at (.name "Area_single_ref_prob") (.name "ctx")) .is (.name "single_ref_prob"),
    .assign (.at (.name "Area_mv_sign_prob") (.name "ctx")) .is (.name "mv_sign_prob"),
    .assign (.at (.name "Area_mv_bits_prob") (.name "ctx")) .is (.name "mv_bits_prob"),
    .assign (.at (.name "Area_mv_class0_bit_prob") (.name "ctx")) .is (.name "mv_class0_bit_prob"),
    .assign (.at (.name "Area_tx_probs") (.name "ctx")) .is (.name "tx_probs"),
    .assign (.at (.name "Area_inter_mode_probs") (.name "ctx")) .is (.name "inter_mode_probs"),
    .assign (.at (.name "Area_interp_filter_probs") (.name "ctx")) .is (.name "interp_filter_probs"),
    .assign (.at (.name "Area_mv_joint_probs") (.name "ctx")) .is (.name "mv_joint_probs"),
    .assign (.at (.name "Area_mv_class_probs") (.name "ctx")) .is (.name "mv_class_probs"),
    .assign (.at (.name "Area_mv_class0_fr_probs") (.name "ctx")) .is (.name "mv_class0_fr_probs"),
    .assign (.at (.name "Area_mv_class0_hp_prob") (.name "ctx")) .is (.name "mv_class0_hp_prob"),
    .assign (.at (.name "Area_mv_fr_probs") (.name "ctx")) .is (.name "mv_fr_probs"),
    .assign (.at (.name "Area_mv_hp_prob") (.name "ctx")) .is (.name "mv_hp_prob"),
    .assign (.at (.name "Area_coef_probs") (.name "ctx")) .is (.name "coef_probs")]

end Codecs.Vp9
