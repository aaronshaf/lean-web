-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 8.3 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 8.3, from its words. -/
def process_8_3 : Function where
  name := "process_8_3"
  «section» := "8.3"
  parameters := []
  body := [
    .assign (.name "counts_intra_mode") .is (.every (.num 0)),
    .assign (.name "counts_uv_mode") .is (.every (.num 0)),
    .assign (.name "counts_partition") .is (.every (.num 0)),
    .assign (.name "counts_interp_filter") .is (.every (.num 0)),
    .assign (.name "counts_inter_mode") .is (.every (.num 0)),
    .assign (.name "counts_tx_size") .is (.every (.num 0)),
    .assign (.name "counts_is_inter") .is (.every (.num 0)),
    .assign (.name "counts_comp_mode") .is (.every (.num 0)),
    .assign (.name "counts_single_ref") .is (.every (.num 0)),
    .assign (.name "counts_comp_ref") .is (.every (.num 0)),
    .assign (.name "counts_skip") .is (.every (.num 0)),
    .assign (.name "counts_mv_joint") .is (.every (.num 0)),
    .assign (.name "counts_mv_sign") .is (.every (.num 0)),
    .assign (.name "counts_mv_class") .is (.every (.num 0)),
    .assign (.name "counts_mv_class0_bit") .is (.every (.num 0)),
    .assign (.name "counts_mv_class0_fr") .is (.every (.num 0)),
    .assign (.name "counts_mv_class0_hp") .is (.every (.num 0)),
    .assign (.name "counts_mv_bits") .is (.every (.num 0)),
    .assign (.name "counts_mv_fr") .is (.every (.num 0)),
    .assign (.name "counts_mv_hp") .is (.every (.num 0)),
    .assign (.name "counts_token") .is (.every (.num 0)),
    .assign (.name "counts_more_coefs") .is (.every (.num 0))]

end Codecs.Vp9
