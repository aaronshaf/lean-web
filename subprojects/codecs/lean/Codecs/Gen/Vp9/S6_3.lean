-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 6.3 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 6.3. -/
def compressed_header : Function where
  name := "compressed_header"
  «section» := "6.3"
  parameters := []
  body := [
    .step (.call "read_tx_mode" []),
    .branch (.between .eq (.name "tx_mode") (.name "TX_MODE_SELECT"))
      (.block [
        .step (.call "tx_mode_probs" [])]) .skip,
    .step (.call "read_coef_probs" []),
    .step (.call "read_skip_prob" []),
    .branch (.between .eq (.name "FrameIsIntra") (.num 0))
      (.block [
        .step (.call "read_inter_mode_probs" []),
        .branch (.between .eq (.name "interpolation_filter") (.name "SWITCHABLE"))
          (.step (.call "read_interp_filter_probs" [])) .skip,
        .step (.call "read_is_inter_probs" []),
        .step (.call "frame_reference_mode" []),
        .step (.call "frame_reference_mode_probs" []),
        .step (.call "read_y_mode_probs" []),
        .step (.call "read_partition_probs" []),
        .step (.call "mv_probs" [])]) .skip]

/-- Vp9 6.3.1. -/
def read_tx_mode : Function where
  name := "read_tx_mode"
  «section» := "6.3.1"
  parameters := []
  body := [
    .branch (.between .eq (.name "Lossless") (.num 1))
      (.block [
        .assign (.name "tx_mode") .is (.name "ONLY_4X4")])
      (.block [
        .read (.name "tx_mode") (some (.call "read_literal" [.num 2])),
        .branch (.between .eq (.name "tx_mode") (.name "ALLOW_32X32"))
          (.block [
            .read (.name "tx_mode_select") (some (.call "read_literal" [.num 1])),
            .assign (.name "tx_mode") .plus (.name "tx_mode_select")]) .skip])]

/-- Vp9 6.3.2. -/
def tx_mode_probs : Function where
  name := "tx_mode_probs"
  «section» := "6.3.2"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "TX_SIZE_CONTEXTS")) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.between .minus (.name "TX_SIZES") (.num 3))) (.step (.after (.name "j") true))
        (.assign (.at (.at (.at (.name "tx_probs") (.name "TX_8X8")) (.name "i")) (.name "j")) .is (.call "diff_update_prob" [.at (.at (.at (.name "tx_probs") (.name "TX_8X8")) (.name "i")) (.name "j")]))),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "TX_SIZE_CONTEXTS")) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.between .minus (.name "TX_SIZES") (.num 2))) (.step (.after (.name "j") true))
        (.assign (.at (.at (.at (.name "tx_probs") (.name "TX_16X16")) (.name "i")) (.name "j")) .is (.call "diff_update_prob" [.at (.at (.at (.name "tx_probs") (.name "TX_16X16")) (.name "i")) (.name "j")]))),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "TX_SIZE_CONTEXTS")) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.between .minus (.name "TX_SIZES") (.num 1))) (.step (.after (.name "j") true))
        (.assign (.at (.at (.at (.name "tx_probs") (.name "TX_32X32")) (.name "i")) (.name "j")) .is (.call "diff_update_prob" [.at (.at (.at (.name "tx_probs") (.name "TX_32X32")) (.name "i")) (.name "j")])))]

/-- Vp9 6.3.3. -/
def diff_update_prob : Function where
  name := "diff_update_prob"
  «section» := "6.3.3"
  parameters := ["prob"]
  body := [
    .read (.name "update_prob") (some (.call "read_bool" [.num 252])),
    .branch (.between .eq (.name "update_prob") (.num 1))
      (.block [
        .assign (.name "deltaProb") .is (.call "decode_term_subexp" []),
        .assign (.name "prob") .is (.call "inv_remap_prob" [.name "deltaProb", .name "prob"])]) .skip,
    .give (some (.name "prob"))]

/-- Vp9 6.3.4. -/
def decode_term_subexp : Function where
  name := "decode_term_subexp"
  «section» := "6.3.4"
  parameters := []
  body := [
    .read (.name "bit") (some (.call "read_literal" [.num 1])),
    .branch (.between .eq (.name "bit") (.num 0))
      (.block [
        .read (.name "sub_exp_val") (some (.call "read_literal" [.num 4])),
        .give (some (.name "sub_exp_val"))]) .skip,
    .read (.name "bit") (some (.call "read_literal" [.num 1])),
    .branch (.between .eq (.name "bit") (.num 0))
      (.block [
        .read (.name "sub_exp_val_minus_16") (some (.call "read_literal" [.num 4])),
        .give (some (.between .plus (.name "sub_exp_val_minus_16") (.num 16)))]) .skip,
    .read (.name "bit") (some (.call "read_literal" [.num 1])),
    .branch (.between .eq (.name "bit") (.num 0))
      (.block [
        .read (.name "sub_exp_val_minus_32") (some (.call "read_literal" [.num 5])),
        .give (some (.between .plus (.name "sub_exp_val_minus_32") (.num 32)))]) .skip,
    .read (.name "v") (some (.call "read_literal" [.num 7])),
    .branch (.between .lt (.name "v") (.num 65))
      (.give (some (.between .plus (.name "v") (.num 64)))) .skip,
    .read (.name "bit") (some (.call "read_literal" [.num 1])),
    .give (some (.between .plus (.between .minus (.paren (.between .left (.name "v") (.num 1))) (.num 1)) (.name "bit")))]

/-- Vp9 6.3.5. -/
def inv_remap_prob : Function where
  name := "inv_remap_prob"
  «section» := "6.3.5"
  parameters := ["deltaProb", "prob"]
  body := [
    .assign (.name "m") .is (.name "prob"),
    .assign (.name "v") .is (.name "deltaProb"),
    .assign (.name "v") .is (.at (.name "inv_map_table") (.name "v")),
    .step (.after (.name "m") false),
    .branch (.between .le (.paren (.between .left (.name "m") (.num 1))) (.num 255))
      (.assign (.name "m") .is (.between .plus (.num 1) (.call "inv_recenter_nonneg" [.name "v", .name "m"])))
      (.assign (.name "m") .is (.between .minus (.num 255) (.call "inv_recenter_nonneg" [.name "v", .between .minus (.between .minus (.num 255) (.num 1)) (.name "m")]))),
    .give (some (.name "m"))]

/-- Vp9 6.3.5. -/
def inv_map_table : Table where
  name := "inv_map_table"
  «section» := "6.3.5"
  sizes := [.name "MAX_PROB"]
  values := .numbers [255] 8 (1) [
    0x2f2e2c2b2a2928272625242322211f1e1d1c1b1a1918171615141211100f0e0d0c0b0a090807050403020100fdf0e3d6c9bcafa295887b6e6154473a2d201306,
    0x74737271706f6d6c6b6a6968676665646362605f5e5d5c5b5a5958575655535251504f4e4d4c4b4a4948464544434241403f3e3d3c3b39383736353433323130,
    0xb9b8b7b6b5b4b3b2b1b0aeadacabaaa9a8a7a6a5a4a3a1a09f9e9d9c9b9a9998979694939291908f8e8d8c8b8a8987868584838281807f7e7d7c7a7978777675,
    0xfcfcfbfaf9f8f7f6f5f4f3f2f1efeeedecebeae9e8e7e6e5e4e2e1e0dfdedddcdbdad9d8d7d5d4d3d2d1d0cfcecdcccbcac8c7c6c5c4c3c2c1c0bfbebdbbba]

/-- Vp9 6.3.6. -/
def inv_recenter_nonneg : Function where
  name := "inv_recenter_nonneg"
  «section» := "6.3.6"
  parameters := ["v", "m"]
  body := [
    .branch (.between .gt (.name "v") (.between .times (.num 2) (.name "m")))
      (.give (some (.name "v"))) .skip,
    .branch (.between .bitAnd (.name "v") (.num 1))
      (.give (some (.between .minus (.name "m") (.paren (.between .right (.paren (.between .plus (.name "v") (.num 1))) (.num 1)))))) .skip,
    .give (some (.between .plus (.name "m") (.paren (.between .right (.name "v") (.num 1)))))]

/-- Vp9 6.3.7. -/
def read_coef_probs : Function where
  name := "read_coef_probs"
  «section» := "6.3.7"
  parameters := []
  body := [
    .assign (.name "maxTxSize") .is (.at (.name "tx_mode_to_biggest_tx_size") (.name "tx_mode")),
    .forLoop (.assign (.name "txSz") .is (.name "TX_4X4")) (.between .le (.name "txSz") (.name "maxTxSize")) (.step (.after (.name "txSz") true))
      (.block [
        .read (.name "update_probs") (some (.call "read_literal" [.num 1])),
        .branch (.between .eq (.name "update_probs") (.num 1))
          (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
            (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
              (.forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.num 6)) (.step (.after (.name "k") true))
                (.block [
                  .assign (.name "maxL") .is (.choice (.paren (.between .eq (.name "k") (.num 0))) (.num 3) (.num 6)),
                  .forLoop (.assign (.name "l") .is (.num 0)) (.between .lt (.name "l") (.name "maxL")) (.step (.after (.name "l") true))
                    (.forLoop (.assign (.name "m") .is (.num 0)) (.between .lt (.name "m") (.num 3)) (.step (.after (.name "m") true))
                      (.assign (.at (.at (.at (.at (.at (.at (.name "coef_probs") (.name "txSz")) (.name "i")) (.name "j")) (.name "k")) (.name "l")) (.name "m")) .is (.call "diff_update_prob" [.at (.at (.at (.at (.at (.at (.name "coef_probs") (.name "txSz")) (.name "i")) (.name "j")) (.name "k")) (.name "l")) (.name "m")])))])))) .skip])]

/-- Vp9 6.3.8. -/
def read_skip_prob : Function where
  name := "read_skip_prob"
  «section» := "6.3.8"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "SKIP_CONTEXTS")) (.step (.after (.name "i") true))
      (.assign (.at (.name "skip_prob") (.name "i")) .is (.call "diff_update_prob" [.at (.name "skip_prob") (.name "i")]))]

/-- Vp9 6.3.9. -/
def read_inter_mode_probs : Function where
  name := "read_inter_mode_probs"
  «section» := "6.3.9"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "INTER_MODE_CONTEXTS")) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.between .minus (.name "INTER_MODES") (.num 1))) (.step (.after (.name "j") true))
        (.assign (.at (.at (.name "inter_mode_probs") (.name "i")) (.name "j")) .is (.call "diff_update_prob" [.at (.at (.name "inter_mode_probs") (.name "i")) (.name "j")])))]

/-- Vp9 6.3.10. -/
def read_interp_filter_probs : Function where
  name := "read_interp_filter_probs"
  «section» := "6.3.10"
  parameters := []
  body := [
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "INTERP_FILTER_CONTEXTS")) (.step (.after (.name "j") true))
      (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .minus (.name "SWITCHABLE_FILTERS") (.num 1))) (.step (.after (.name "i") true))
        (.assign (.at (.at (.name "interp_filter_probs") (.name "j")) (.name "i")) .is (.call "diff_update_prob" [.at (.at (.name "interp_filter_probs") (.name "j")) (.name "i")])))]

/-- Vp9 6.3.11. -/
def read_is_inter_probs : Function where
  name := "read_is_inter_probs"
  «section» := "6.3.11"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "IS_INTER_CONTEXTS")) (.step (.after (.name "i") true))
      (.assign (.at (.name "is_inter_prob") (.name "i")) .is (.call "diff_update_prob" [.at (.name "is_inter_prob") (.name "i")]))]

/-- Vp9 6.3.12. -/
def frame_reference_mode : Function where
  name := "frame_reference_mode"
  «section» := "6.3.12"
  parameters := []
  body := [
    .assign (.name "compoundReferenceAllowed") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 1)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
      (.branch (.between .ne (.at (.name "ref_frame_sign_bias") (.between .plus (.name "i") (.num 1))) (.at (.name "ref_frame_sign_bias") (.num 1)))
        (.assign (.name "compoundReferenceAllowed") .is (.num 1)) .skip),
    .branch (.between .eq (.name "compoundReferenceAllowed") (.num 1))
      (.block [
        .read (.name "non_single_reference") (some (.call "read_literal" [.num 1])),
        .branch (.between .eq (.name "non_single_reference") (.num 0))
          (.block [
            .assign (.name "reference_mode") .is (.name "SINGLE_REFERENCE")])
          (.block [
            .read (.name "reference_select") (some (.call "read_literal" [.num 1])),
            .branch (.between .eq (.name "reference_select") (.num 0))
              (.assign (.name "reference_mode") .is (.name "COMPOUND_REFERENCE"))
              (.assign (.name "reference_mode") .is (.name "REFERENCE_MODE_SELECT")),
            .step (.call "setup_compound_reference_mode" [])])])
      (.block [
        .assign (.name "reference_mode") .is (.name "SINGLE_REFERENCE")])]

/-- Vp9 6.3.13. -/
def frame_reference_mode_probs : Function where
  name := "frame_reference_mode_probs"
  «section» := "6.3.13"
  parameters := []
  body := [
    .branch (.between .eq (.name "reference_mode") (.name "REFERENCE_MODE_SELECT"))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "COMP_MODE_CONTEXTS")) (.step (.after (.name "i") true))
          (.assign (.at (.name "comp_mode_prob") (.name "i")) .is (.call "diff_update_prob" [.at (.name "comp_mode_prob") (.name "i")]))]) .skip,
    .branch (.between .ne (.name "reference_mode") (.name "COMPOUND_REFERENCE"))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REF_CONTEXTS")) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.at (.name "single_ref_prob") (.name "i")) (.num 0)) .is (.call "diff_update_prob" [.at (.at (.name "single_ref_prob") (.name "i")) (.num 0)]),
            .assign (.at (.at (.name "single_ref_prob") (.name "i")) (.num 1)) .is (.call "diff_update_prob" [.at (.at (.name "single_ref_prob") (.name "i")) (.num 1)])])]) .skip,
    .branch (.between .ne (.name "reference_mode") (.name "SINGLE_REFERENCE"))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REF_CONTEXTS")) (.step (.after (.name "i") true))
          (.assign (.at (.name "comp_ref_prob") (.name "i")) .is (.call "diff_update_prob" [.at (.name "comp_ref_prob") (.name "i")]))]) .skip]

/-- Vp9 6.3.14. -/
def read_y_mode_probs : Function where
  name := "read_y_mode_probs"
  «section» := "6.3.14"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "BLOCK_SIZE_GROUPS")) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.between .minus (.name "INTRA_MODES") (.num 1))) (.step (.after (.name "j") true))
        (.assign (.at (.at (.name "y_mode_probs") (.name "i")) (.name "j")) .is (.call "diff_update_prob" [.at (.at (.name "y_mode_probs") (.name "i")) (.name "j")])))]

/-- Vp9 6.3.15. -/
def read_partition_probs : Function where
  name := "read_partition_probs"
  «section» := "6.3.15"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PARTITION_CONTEXTS")) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.between .minus (.name "PARTITION_TYPES") (.num 1))) (.step (.after (.name "j") true))
        (.assign (.at (.at (.name "partition_probs") (.name "i")) (.name "j")) .is (.call "diff_update_prob" [.at (.at (.name "partition_probs") (.name "i")) (.name "j")])))]

/-- Vp9 6.3.16. -/
def mv_probs : Function where
  name := "mv_probs"
  «section» := "6.3.16"
  parameters := []
  body := [
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.between .minus (.name "MV_JOINTS") (.num 1))) (.step (.after (.name "j") true))
      (.assign (.at (.name "mv_joint_probs") (.name "j")) .is (.call "update_mv_prob" [.at (.name "mv_joint_probs") (.name "j")])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "mv_sign_prob") (.name "i")) .is (.call "update_mv_prob" [.at (.name "mv_sign_prob") (.name "i")]),
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.between .minus (.name "MV_CLASSES") (.num 1))) (.step (.after (.name "j") true))
          (.assign (.at (.at (.name "mv_class_probs") (.name "i")) (.name "j")) .is (.call "update_mv_prob" [.at (.at (.name "mv_class_probs") (.name "i")) (.name "j")])),
        .assign (.at (.name "mv_class0_bit_prob") (.name "i")) .is (.call "update_mv_prob" [.at (.name "mv_class0_bit_prob") (.name "i")]),
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "MV_OFFSET_BITS")) (.step (.after (.name "j") true))
          (.assign (.at (.at (.name "mv_bits_prob") (.name "i")) (.name "j")) .is (.call "update_mv_prob" [.at (.at (.name "mv_bits_prob") (.name "i")) (.name "j")]))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "CLASS0_SIZE")) (.step (.after (.name "j") true))
          (.forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.between .minus (.name "MV_FR_SIZE") (.num 1))) (.step (.after (.name "k") true))
            (.assign (.at (.at (.at (.name "mv_class0_fr_probs") (.name "i")) (.name "j")) (.name "k")) .is (.call "update_mv_prob" [.at (.at (.at (.name "mv_class0_fr_probs") (.name "i")) (.name "j")) (.name "k")]))),
        .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.between .minus (.name "MV_FR_SIZE") (.num 1))) (.step (.after (.name "k") true))
          (.assign (.at (.at (.name "mv_fr_probs") (.name "i")) (.name "k")) .is (.call "update_mv_prob" [.at (.at (.name "mv_fr_probs") (.name "i")) (.name "k")]))]),
    .branch (.name "allow_high_precision_mv")
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.name "mv_class0_hp_prob") (.name "i")) .is (.call "update_mv_prob" [.at (.name "mv_class0_hp_prob") (.name "i")]),
            .assign (.at (.name "mv_hp_prob") (.name "i")) .is (.call "update_mv_prob" [.at (.name "mv_hp_prob") (.name "i")])])]) .skip]

/-- Vp9 6.3.17. -/
def update_mv_prob : Function where
  name := "update_mv_prob"
  «section» := "6.3.17"
  parameters := ["prob"]
  body := [
    .read (.name "update_mv_prob") (some (.call "read_bool" [.num 252])),
    .branch (.between .eq (.name "update_mv_prob") (.num 1))
      (.block [
        .read (.name "mv_prob") (some (.call "read_literal" [.num 7])),
        .assign (.name "prob") .is (.between .bitOr (.paren (.between .left (.name "mv_prob") (.num 1))) (.num 1))]) .skip,
    .give (some (.name "prob"))]

/-- Vp9 6.3.18. -/
def setup_compound_reference_mode : Function where
  name := "setup_compound_reference_mode"
  «section» := "6.3.18"
  parameters := []
  body := [
    .branch (.between .eq (.at (.name "ref_frame_sign_bias") (.name "LAST_FRAME")) (.at (.name "ref_frame_sign_bias") (.name "GOLDEN_FRAME")))
      (.block [
        .assign (.name "CompFixedRef") .is (.name "ALTREF_FRAME"),
        .assign (.at (.name "CompVarRef") (.num 0)) .is (.name "LAST_FRAME"),
        .assign (.at (.name "CompVarRef") (.num 1)) .is (.name "GOLDEN_FRAME")])
      (.branch (.between .eq (.at (.name "ref_frame_sign_bias") (.name "LAST_FRAME")) (.at (.name "ref_frame_sign_bias") (.name "ALTREF_FRAME")))
        (.block [
          .assign (.name "CompFixedRef") .is (.name "GOLDEN_FRAME"),
          .assign (.at (.name "CompVarRef") (.num 0)) .is (.name "LAST_FRAME"),
          .assign (.at (.name "CompVarRef") (.num 1)) .is (.name "ALTREF_FRAME")])
        (.block [
          .assign (.name "CompFixedRef") .is (.name "LAST_FRAME"),
          .assign (.at (.name "CompVarRef") (.num 0)) .is (.name "GOLDEN_FRAME"),
          .assign (.at (.name "CompVarRef") (.num 1)) .is (.name "ALTREF_FRAME")]))]

end Codecs.Vp9
