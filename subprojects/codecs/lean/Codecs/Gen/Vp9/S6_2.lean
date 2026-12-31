-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 6.2 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 6.2. -/
def uncompressed_header : Function where
  name := "uncompressed_header"
  «section» := "6.2"
  parameters := []
  body := [
    .read (.name "frame_marker") (some (.call "f" [.num 2])),
    .read (.name "profile_low_bit") (some (.call "f" [.num 1])),
    .read (.name "profile_high_bit") (some (.call "f" [.num 1])),
    .assign (.name "Profile") .is (.between .plus (.paren (.between .left (.name "profile_high_bit") (.num 1))) (.name "profile_low_bit")),
    .branch (.between .eq (.name "Profile") (.num 3))
      (.read (.name "reserved_zero") (some (.call "f" [.num 1]))) .skip,
    .read (.name "show_existing_frame") (some (.call "f" [.num 1])),
    .branch (.between .eq (.name "show_existing_frame") (.num 1))
      (.block [
        .read (.name "frame_to_show_map_idx") (some (.call "f" [.num 3])),
        .assign (.name "header_size_in_bytes") .is (.num 0),
        .assign (.name "refresh_frame_flags") .is (.num 0),
        .assign (.name "loop_filter_level") .is (.num 0),
        .give none]) .skip,
    .assign (.name "LastFrameType") .is (.name "frame_type"),
    .read (.name "frame_type") (some (.call "f" [.num 1])),
    .read (.name "show_frame") (some (.call "f" [.num 1])),
    .read (.name "error_resilient_mode") (some (.call "f" [.num 1])),
    .branch (.between .eq (.name "frame_type") (.name "KEY_FRAME"))
      (.block [
        .step (.call "frame_sync_code" []),
        .step (.call "color_config" []),
        .step (.call "frame_size" []),
        .step (.call "render_size" []),
        .assign (.name "refresh_frame_flags") .is (.num 255),
        .assign (.name "FrameIsIntra") .is (.num 1)])
      (.block [
        .branch (.between .eq (.name "show_frame") (.num 0))
          (.block [
            .read (.name "intra_only") (some (.call "f" [.num 1]))])
          (.block [
            .assign (.name "intra_only") .is (.num 0)]),
        .assign (.name "FrameIsIntra") .is (.name "intra_only"),
        .branch (.between .eq (.name "error_resilient_mode") (.num 0))
          (.block [
            .read (.name "reset_frame_context") (some (.call "f" [.num 2]))])
          (.block [
            .assign (.name "reset_frame_context") .is (.num 0)]),
        .branch (.between .eq (.name "intra_only") (.num 1))
          (.block [
            .step (.call "frame_sync_code" []),
            .branch (.between .gt (.name "Profile") (.num 0))
              (.block [
                .step (.call "color_config" [])])
              (.block [
                .assign (.name "color_space") .is (.name "CS_BT_601"),
                .assign (.name "subsampling_x") .is (.num 1),
                .assign (.name "subsampling_y") .is (.num 1),
                .assign (.name "BitDepth") .is (.num 8)]),
            .read (.name "refresh_frame_flags") (some (.call "f" [.num 8])),
            .step (.call "frame_size" []),
            .step (.call "render_size" [])])
          (.block [
            .read (.name "refresh_frame_flags") (some (.call "f" [.num 8])),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 3)) (.step (.after (.name "i") true))
              (.block [
                .read (.at (.name "ref_frame_idx") (.name "i")) (some (.call "f" [.num 3])),
                .read (.at (.name "ref_frame_sign_bias") (.between .plus (.name "LAST_FRAME") (.name "i"))) (some (.call "f" [.num 1]))]),
            .step (.call "frame_size_with_refs" []),
            .read (.name "allow_high_precision_mv") (some (.call "f" [.num 1])),
            .step (.call "read_interpolation_filter" [])])]),
    .branch (.between .eq (.name "error_resilient_mode") (.num 0))
      (.block [
        .read (.name "refresh_frame_context") (some (.call "f" [.num 1])),
        .read (.name "frame_parallel_decoding_mode") (some (.call "f" [.num 1]))])
      (.block [
        .assign (.name "refresh_frame_context") .is (.num 0),
        .assign (.name "frame_parallel_decoding_mode") .is (.num 1)]),
    .read (.name "frame_context_idx") (some (.call "f" [.num 2])),
    .branch (.between .or (.name "FrameIsIntra") (.name "error_resilient_mode"))
      (.block [
        .step (.call "setup_past_independence" []),
        .branch (.between .or (.between .or (.between .eq (.name "frame_type") (.name "KEY_FRAME")) (.between .eq (.name "error_resilient_mode") (.num 1))) (.between .eq (.name "reset_frame_context") (.num 3)))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 4)) (.step (.after (.name "i") true))
              (.block [
                .step (.call "save_probs" [.name "i"])])])
          (.branch (.between .eq (.name "reset_frame_context") (.num 2))
            (.block [
              .step (.call "save_probs" [.name "frame_context_idx"])]) .skip),
        .assign (.name "frame_context_idx") .is (.num 0)]) .skip,
    .step (.call "loop_filter_params" []),
    .step (.call "quantization_params" []),
    .step (.call "segmentation_params" []),
    .step (.call "tile_info" []),
    .read (.name "header_size_in_bytes") (some (.call "f" [.num 16]))]

/-- Vp9 6.2.1. -/
def frame_sync_code : Function where
  name := "frame_sync_code"
  «section» := "6.2.1"
  parameters := []
  body := [
    .read (.name "frame_sync_byte_0") (some (.call "f" [.num 8])),
    .read (.name "frame_sync_byte_1") (some (.call "f" [.num 8])),
    .read (.name "frame_sync_byte_2") (some (.call "f" [.num 8]))]

/-- Vp9 6.2.2. -/
def color_config : Function where
  name := "color_config"
  «section» := "6.2.2"
  parameters := []
  body := [
    .branch (.between .ge (.name "Profile") (.num 2))
      (.block [
        .read (.name "ten_or_twelve_bit") (some (.call "f" [.num 1])),
        .assign (.name "BitDepth") .is (.choice (.name "ten_or_twelve_bit") (.num 12) (.num 10))])
      (.block [
        .assign (.name "BitDepth") .is (.num 8)]),
    .read (.name "color_space") (some (.call "f" [.num 3])),
    .branch (.between .ne (.name "color_space") (.name "CS_RGB"))
      (.block [
        .read (.name "color_range") (some (.call "f" [.num 1])),
        .branch (.between .or (.between .eq (.name "Profile") (.num 1)) (.between .eq (.name "Profile") (.num 3)))
          (.block [
            .read (.name "subsampling_x") (some (.call "f" [.num 1])),
            .read (.name "subsampling_y") (some (.call "f" [.num 1])),
            .read (.name "reserved_zero") (some (.call "f" [.num 1]))])
          (.block [
            .assign (.name "subsampling_x") .is (.num 1),
            .assign (.name "subsampling_y") .is (.num 1)])])
      (.block [
        .assign (.name "color_range") .is (.num 1),
        .branch (.between .or (.between .eq (.name "Profile") (.num 1)) (.between .eq (.name "Profile") (.num 3)))
          (.block [
            .assign (.name "subsampling_x") .is (.num 0),
            .assign (.name "subsampling_y") .is (.num 0),
            .read (.name "reserved_zero") (some (.call "f" [.num 1]))]) .skip])]

/-- Vp9 6.2.3. -/
def frame_size : Function where
  name := "frame_size"
  «section» := "6.2.3"
  parameters := []
  body := [
    .read (.name "frame_width_minus_1") (some (.call "f" [.num 16])),
    .read (.name "frame_height_minus_1") (some (.call "f" [.num 16])),
    .assign (.name "FrameWidth") .is (.between .plus (.name "frame_width_minus_1") (.num 1)),
    .assign (.name "FrameHeight") .is (.between .plus (.name "frame_height_minus_1") (.num 1)),
    .step (.call "compute_image_size" [])]

/-- Vp9 6.2.4. -/
def render_size : Function where
  name := "render_size"
  «section» := "6.2.4"
  parameters := []
  body := [
    .read (.name "render_and_frame_size_different") (some (.call "f" [.num 1])),
    .branch (.between .eq (.name "render_and_frame_size_different") (.num 1))
      (.block [
        .read (.name "render_width_minus_1") (some (.call "f" [.num 16])),
        .read (.name "render_height_minus_1") (some (.call "f" [.num 16])),
        .assign (.name "renderWidth") .is (.between .plus (.name "render_width_minus_1") (.num 1)),
        .assign (.name "renderHeight") .is (.between .plus (.name "render_height_minus_1") (.num 1))])
      (.block [
        .assign (.name "renderWidth") .is (.name "FrameWidth"),
        .assign (.name "renderHeight") .is (.name "FrameHeight")])]

/-- Vp9 6.2.5. -/
def frame_size_with_refs : Function where
  name := "frame_size_with_refs"
  «section» := "6.2.5"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .read (.name "found_ref") (some (.call "f" [.num 1])),
        .branch (.between .eq (.name "found_ref") (.num 1))
          (.block [
            .assign (.name "FrameWidth") .is (.at (.name "RefFrameWidth") (.at (.name "ref_frame_idx") (.name "i"))),
            .assign (.name "FrameHeight") .is (.at (.name "RefFrameHeight") (.at (.name "ref_frame_idx") (.name "i"))),
            .leave]) .skip]),
    .branch (.between .eq (.name "found_ref") (.num 0))
      (.step (.call "frame_size" []))
      (.step (.call "compute_image_size" [])),
    .step (.call "render_size" [])]

/-- Vp9 6.2.6. -/
def compute_image_size : Function where
  name := "compute_image_size"
  «section» := "6.2.6"
  parameters := []
  body := [
    .assign (.name "MiCols") .is (.between .right (.paren (.between .plus (.name "FrameWidth") (.num 7))) (.num 3)),
    .assign (.name "MiRows") .is (.between .right (.paren (.between .plus (.name "FrameHeight") (.num 7))) (.num 3)),
    .assign (.name "Sb64Cols") .is (.between .right (.paren (.between .plus (.name "MiCols") (.num 7))) (.num 3)),
    .assign (.name "Sb64Rows") .is (.between .right (.paren (.between .plus (.name "MiRows") (.num 7))) (.num 3))]

/-- Vp9 6.2.7. -/
def read_interpolation_filter : Function where
  name := "read_interpolation_filter"
  «section» := "6.2.7"
  parameters := []
  body := [
    .read (.name "is_filter_switchable") (some (.call "f" [.num 1])),
    .branch (.between .eq (.name "is_filter_switchable") (.num 1))
      (.block [
        .assign (.name "interpolation_filter") .is (.name "SWITCHABLE")])
      (.block [
        .read (.name "raw_interpolation_filter") (some (.call "f" [.num 2])),
        .assign (.name "interpolation_filter") .is (.at (.name "literal_to_type") (.name "raw_interpolation_filter"))])]

/-- Vp9 6.2.7. -/
def literal_to_type : Table where
  name := "literal_to_type"
  «section» := "6.2.7"
  sizes := [.num 4]
  values := .written (.list [.name "EIGHTTAP_SMOOTH", .name "EIGHTTAP", .name "EIGHTTAP_SHARP", .name "BILINEAR"])

/-- Vp9 6.2.8. -/
def loop_filter_params : Function where
  name := "loop_filter_params"
  «section» := "6.2.8"
  parameters := []
  body := [
    .read (.name "loop_filter_level") (some (.call "f" [.num 6])),
    .read (.name "loop_filter_sharpness") (some (.call "f" [.num 3])),
    .read (.name "loop_filter_delta_enabled") (some (.call "f" [.num 1])),
    .branch (.between .eq (.name "loop_filter_delta_enabled") (.num 1))
      (.block [
        .read (.name "loop_filter_delta_update") (some (.call "f" [.num 1])),
        .branch (.between .eq (.name "loop_filter_delta_update") (.num 1))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 4)) (.step (.after (.name "i") true))
              (.block [
                .read (.name "update_ref_delta") (some (.call "f" [.num 1])),
                .branch (.between .eq (.name "update_ref_delta") (.num 1))
                  (.read (.at (.name "loop_filter_ref_deltas") (.name "i")) (some (.call "s" [.num 6]))) .skip]),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
              (.block [
                .read (.name "update_mode_delta") (some (.call "f" [.num 1])),
                .branch (.between .eq (.name "update_mode_delta") (.num 1))
                  (.read (.at (.name "loop_filter_mode_deltas") (.name "i")) (some (.call "s" [.num 6]))) .skip])]) .skip]) .skip]

/-- Vp9 6.2.9. -/
def quantization_params : Function where
  name := "quantization_params"
  «section» := "6.2.9"
  parameters := []
  body := [
    .read (.name "base_q_idx") (some (.call "f" [.num 8])),
    .assign (.name "delta_q_y_dc") .is (.call "read_delta_q" []),
    .assign (.name "delta_q_uv_dc") .is (.call "read_delta_q" []),
    .assign (.name "delta_q_uv_ac") .is (.call "read_delta_q" []),
    .assign (.name "Lossless") .is (.between .and (.between .and (.between .and (.between .eq (.name "base_q_idx") (.num 0)) (.between .eq (.name "delta_q_y_dc") (.num 0))) (.between .eq (.name "delta_q_uv_dc") (.num 0))) (.between .eq (.name "delta_q_uv_ac") (.num 0)))]

/-- Vp9 6.2.10. -/
def read_delta_q : Function where
  name := "read_delta_q"
  «section» := "6.2.10"
  parameters := []
  body := [
    .read (.name "delta_coded") (some (.call "f" [.num 1])),
    .branch (.name "delta_coded")
      (.block [
        .read (.name "delta_q") (some (.call "s" [.num 4]))])
      (.block [
        .assign (.name "delta_q") .is (.num 0)]),
    .give (some (.name "delta_q"))]

/-- Vp9 6.2.11. -/
def segmentation_params : Function where
  name := "segmentation_params"
  «section» := "6.2.11"
  parameters := []
  body := [
    .read (.name "segmentation_enabled") (some (.call "f" [.num 1])),
    .branch (.between .eq (.name "segmentation_enabled") (.num 1))
      (.block [
        .read (.name "segmentation_update_map") (some (.call "f" [.num 1])),
        .branch (.between .eq (.name "segmentation_update_map") (.num 1))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 7)) (.step (.after (.name "i") true))
              (.assign (.at (.name "segmentation_tree_probs") (.name "i")) .is (.call "read_prob" [])),
            .read (.name "segmentation_temporal_update") (some (.call "f" [.num 1])),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 3)) (.step (.after (.name "i") true))
              (.assign (.at (.name "segmentation_pred_prob") (.name "i")) .is (.choice (.name "segmentation_temporal_update") (.call "read_prob" []) (.num 255)))]) .skip,
        .read (.name "segmentation_update_data") (some (.call "f" [.num 1])),
        .branch (.between .eq (.name "segmentation_update_data") (.num 1))
          (.block [
            .read (.name "segmentation_abs_or_delta_update") (some (.call "f" [.num 1])),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "MAX_SEGMENTS")) (.step (.after (.name "i") true))
              (.block [
                .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "SEG_LVL_MAX")) (.step (.after (.name "j") true))
                  (.block [
                    .assign (.name "feature_value") .is (.num 0),
                    .read (.name "feature_enabled") (some (.call "f" [.num 1])),
                    .assign (.at (.at (.name "FeatureEnabled") (.name "i")) (.name "j")) .is (.name "feature_enabled"),
                    .branch (.between .eq (.name "feature_enabled") (.num 1))
                      (.block [
                        .assign (.name "bits_to_read") .is (.at (.name "segmentation_feature_bits") (.name "j")),
                        .read (.name "feature_value") (some (.call "f" [.name "bits_to_read"])),
                        .branch (.between .eq (.at (.name "segmentation_feature_signed") (.name "j")) (.num 1))
                          (.block [
                            .read (.name "feature_sign") (some (.call "f" [.num 1])),
                            .branch (.between .eq (.name "feature_sign") (.num 1))
                              (.assign (.name "feature_value") .times (.before .minus (.num 1))) .skip]) .skip]) .skip,
                    .assign (.at (.at (.name "FeatureData") (.name "i")) (.name "j")) .is (.name "feature_value")])])]) .skip]) .skip]

/-- Vp9 6.2.11. -/
def segmentation_feature_bits : Table where
  name := "segmentation_feature_bits"
  «section» := "6.2.11"
  sizes := [.name "SEG_LVL_MAX"]
  values := .numbers [4] 4 (0) [
    0x268]

/-- Vp9 6.2.11. -/
def segmentation_feature_signed : Table where
  name := "segmentation_feature_signed"
  «section» := "6.2.11"
  sizes := [.name "SEG_LVL_MAX"]
  values := .numbers [4] 1 (0) [
    0x3]

/-- Vp9 6.2.12. -/
def read_prob : Function where
  name := "read_prob"
  «section» := "6.2.12"
  parameters := []
  body := [
    .read (.name "prob_coded") (some (.call "f" [.num 1])),
    .branch (.name "prob_coded")
      (.block [
        .read (.name "prob") (some (.call "f" [.num 8]))])
      (.block [
        .assign (.name "prob") .is (.num 255)]),
    .give (some (.name "prob"))]

/-- Vp9 6.2.13. -/
def tile_info : Function where
  name := "tile_info"
  «section» := "6.2.13"
  parameters := []
  body := [
    .assign (.name "minLog2TileCols") .is (.call "calc_min_log2_tile_cols" []),
    .assign (.name "maxLog2TileCols") .is (.call "calc_max_log2_tile_cols" []),
    .assign (.name "tile_cols_log2") .is (.name "minLog2TileCols"),
    .whileLoop (.between .lt (.name "tile_cols_log2") (.name "maxLog2TileCols"))
      (.block [
        .read (.name "increment_tile_cols_log2") (some (.call "f" [.num 1])),
        .branch (.between .eq (.name "increment_tile_cols_log2") (.num 1))
          (.step (.after (.name "tile_cols_log2") true))
          (.leave)]),
    .read (.name "tile_rows_log2") (some (.call "f" [.num 1])),
    .branch (.between .eq (.name "tile_rows_log2") (.num 1))
      (.block [
        .read (.name "increment_tile_rows_log2") (some (.call "f" [.num 1])),
        .assign (.name "tile_rows_log2") .plus (.name "increment_tile_rows_log2")]) .skip]

/-- Vp9 6.2.14. -/
def calc_min_log2_tile_cols : Function where
  name := "calc_min_log2_tile_cols"
  «section» := "6.2.14"
  parameters := []
  body := [
    .assign (.name "minLog2") .is (.num 0),
    .whileLoop (.between .lt (.paren (.between .left (.name "MAX_TILE_WIDTH_B64") (.name "minLog2"))) (.name "Sb64Cols"))
      (.step (.after (.name "minLog2") true)),
    .give (some (.name "minLog2"))]

/-- Vp9 6.2.14. -/
def calc_max_log2_tile_cols : Function where
  name := "calc_max_log2_tile_cols"
  «section» := "6.2.14"
  parameters := []
  body := [
    .assign (.name "maxLog2") .is (.num 1),
    .whileLoop (.between .ge (.paren (.between .right (.name "Sb64Cols") (.name "maxLog2"))) (.name "MIN_TILE_WIDTH_B64"))
      (.step (.after (.name "maxLog2") true)),
    .give (some (.between .minus (.name "maxLog2") (.num 1)))]

end Codecs.Vp9
