-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 7.1 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 7.1.2, from its words. -/
def load_probs : Function where
  name := "load_probs"
  «section» := "7.1.2"
  parameters := ["ctx"]
  body := [
    .assign (.name "keptTx") .is (.name "tx_probs"),
    .assign (.name "keptSkip") .is (.name "skip_prob"),
    .assign (.name "partition_probs") .is (.at (.name "Area_partition_probs") (.name "ctx")),
    .assign (.name "y_mode_probs") .is (.at (.name "Area_y_mode_probs") (.name "ctx")),
    .assign (.name "uv_mode_probs") .is (.at (.name "Area_uv_mode_probs") (.name "ctx")),
    .assign (.name "skip_prob") .is (.at (.name "Area_skip_prob") (.name "ctx")),
    .assign (.name "is_inter_prob") .is (.at (.name "Area_is_inter_prob") (.name "ctx")),
    .assign (.name "comp_mode_prob") .is (.at (.name "Area_comp_mode_prob") (.name "ctx")),
    .assign (.name "comp_ref_prob") .is (.at (.name "Area_comp_ref_prob") (.name "ctx")),
    .assign (.name "single_ref_prob") .is (.at (.name "Area_single_ref_prob") (.name "ctx")),
    .assign (.name "mv_sign_prob") .is (.at (.name "Area_mv_sign_prob") (.name "ctx")),
    .assign (.name "mv_bits_prob") .is (.at (.name "Area_mv_bits_prob") (.name "ctx")),
    .assign (.name "mv_class0_bit_prob") .is (.at (.name "Area_mv_class0_bit_prob") (.name "ctx")),
    .assign (.name "tx_probs") .is (.at (.name "Area_tx_probs") (.name "ctx")),
    .assign (.name "inter_mode_probs") .is (.at (.name "Area_inter_mode_probs") (.name "ctx")),
    .assign (.name "interp_filter_probs") .is (.at (.name "Area_interp_filter_probs") (.name "ctx")),
    .assign (.name "mv_joint_probs") .is (.at (.name "Area_mv_joint_probs") (.name "ctx")),
    .assign (.name "mv_class_probs") .is (.at (.name "Area_mv_class_probs") (.name "ctx")),
    .assign (.name "mv_class0_fr_probs") .is (.at (.name "Area_mv_class0_fr_probs") (.name "ctx")),
    .assign (.name "mv_class0_hp_prob") .is (.at (.name "Area_mv_class0_hp_prob") (.name "ctx")),
    .assign (.name "mv_fr_probs") .is (.at (.name "Area_mv_fr_probs") (.name "ctx")),
    .assign (.name "mv_hp_prob") .is (.at (.name "Area_mv_hp_prob") (.name "ctx")),
    .assign (.name "coef_probs") .is (.at (.name "Area_coef_probs") (.name "ctx")),
    .assign (.name "tx_probs") .is (.name "keptTx"),
    .assign (.name "skip_prob") .is (.name "keptSkip")]

/-- Vp9 7.1.2, from its words. -/
def load_probs2 : Function where
  name := "load_probs2"
  «section» := "7.1.2"
  parameters := ["ctx"]
  body := [
    .assign (.name "tx_probs") .is (.at (.name "Area_tx_probs") (.name "ctx")),
    .assign (.name "skip_prob") .is (.at (.name "Area_skip_prob") (.name "ctx"))]

end Codecs.Vp9
