-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Gen.Vp9.Program

/-! # VP9, with what it asks of streams -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 6.1, with what it asks of streams. -/
def Checked.frame : Function where
  name := "frame"
  «section» := "6.1"
  parameters := ["sz"]
  body := [
    .said "9.2.3/4" [
      .assign (.name "lastByte") .is (.num 0),
      .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
        (.assign (.name "lastByte") .is (.between .plus (.between .times (.num 2) (.name "lastByte")) (.call "bit_at" [.between .plus (.between .plus (.call "get_position" []) (.between .times (.num 8) (.paren (.between .minus (.name "sz") (.num 1))))) (.name "i")]))),
      .require (.between .ne (.paren (.between .bitAnd (.name "lastByte") (.num 224))) (.num 192))],
    .assign (.at (.name "ZeroMv") (.num 0)) .is (.num 0),
    .assign (.at (.name "ZeroMv") (.num 1)) .is (.num 0),
    .assign (.name "startBitPos") .is (.call "get_position" []),
    .step (.call "uncompressed_header" []),
    .step (.call "trailing_bits" []),
    .branch (.between .eq (.name "header_size_in_bytes") (.num 0))
      (.block [
        .whileLoop (.between .lt (.call "get_position" []) (.between .plus (.name "startBitPos") (.between .times (.num 8) (.name "sz"))))
          (.block [
            .read (.name "padding_bit") (some (.call "f" [.num 1])),
            .said "7.1/4" [
              .require (.between .eq (.name "padding_bit") (.num 0))]]),
        .give none]) .skip,
    .step (.call "load_probs" [.name "frame_context_idx"]),
    .step (.call "load_probs2" [.name "frame_context_idx"]),
    .step (.call "clear_counts" []),
    .step (.call "init_bool" [.name "header_size_in_bytes"]),
    .step (.call "compressed_header" []),
    .step (.call "exit_bool" []),
    .assign (.name "endBitPos") .is (.call "get_position" []),
    .assign (.name "headerBytes") .is (.between .over (.paren (.between .minus (.name "endBitPos") (.name "startBitPos"))) (.num 8)),
    .step (.call "decode_tiles" [.between .minus (.name "sz") (.name "headerBytes")]),
    .step (.call "refresh_probs" [])]

/-- Vp9 6.1.1, with what it asks of streams. -/
def Checked.trailing_bits : Function where
  name := "trailing_bits"
  «section» := "6.1.1"
  parameters := []
  body := [
    .whileLoop (.between .bitAnd (.call "get_position" []) (.num 7))
      (.block [
        .read (.name "zero_bit") (some (.call "f" [.num 1])),
        .said "7.1.1/1" [
          .require (.between .eq (.name "zero_bit") (.num 0))]])]

/-- Vp9 6.2, with what it asks of streams. -/
def Checked.uncompressed_header : Function where
  name := "uncompressed_header"
  «section» := "6.2"
  parameters := []
  body := [
    .read (.name "frame_marker") (some (.call "f" [.num 2])),
    .said "7.2/1" [
      .require (.between .eq (.name "frame_marker") (.num 2))],
    .read (.name "profile_low_bit") (some (.call "f" [.num 1])),
    .read (.name "profile_high_bit") (some (.call "f" [.num 1])),
    .assign (.name "Profile") .is (.between .plus (.paren (.between .left (.name "profile_high_bit") (.num 1))) (.name "profile_low_bit")),
    .branch (.between .eq (.name "Profile") (.num 3))
      (.block [
        .read (.name "reserved_zero") (some (.call "f" [.num 1])),
        .said "7.2/3" [
          .require (.between .eq (.name "reserved_zero") (.num 0))]]) .skip,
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
                .said "7.2/17" [
                  .branch (.there (.at (.name "RefFrameWidth") (.at (.name "ref_frame_idx") (.name "i"))))
                    (.block [
                      .require (.between .and (.between .eq (.at (.name "RefBitDepth") (.at (.name "ref_frame_idx") (.name "i"))) (.name "BitDepth")) (.between .eq (.at (.name "Ref_Profile") (.at (.name "ref_frame_idx") (.name "i"))) (.name "Profile"))),
                      .require (.between .and (.between .eq (.at (.name "RefSubsamplingX") (.at (.name "ref_frame_idx") (.name "i"))) (.name "subsampling_x")) (.between .eq (.at (.name "RefSubsamplingY") (.at (.name "ref_frame_idx") (.name "i"))) (.name "subsampling_y"))),
                      .require (.between .eq (.at (.name "Ref_Color_Space") (.at (.name "ref_frame_idx") (.name "i"))) (.name "color_space"))]) .skip],
                .said "8.2/5" [
                  .require (.there (.at (.name "RefFrameWidth") (.at (.name "ref_frame_idx") (.name "i"))))],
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

/-- Vp9 6.2.1, with what it asks of streams. -/
def Checked.frame_sync_code : Function where
  name := "frame_sync_code"
  «section» := "6.2.1"
  parameters := []
  body := [
    .read (.name "frame_sync_byte_0") (some (.call "f" [.num 8])),
    .said "7.2.1/1" [
      .require (.between .eq (.name "frame_sync_byte_0") (.num 73))],
    .read (.name "frame_sync_byte_1") (some (.call "f" [.num 8])),
    .said "7.2.1/2" [
      .require (.between .eq (.name "frame_sync_byte_1") (.num 131))],
    .read (.name "frame_sync_byte_2") (some (.call "f" [.num 8])),
    .said "7.2.1/3" [
      .require (.between .eq (.name "frame_sync_byte_2") (.num 66))]]

/-- Vp9 6.2.2, with what it asks of streams. -/
def Checked.color_config : Function where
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
    .said "7.2.2/3" [
      .require (.between .or (.between .ne (.name "color_space") (.name "CS_RGB")) (.between .eq (.name "profile_low_bit") (.num 1)))],
    .branch (.between .ne (.name "color_space") (.name "CS_RGB"))
      (.block [
        .read (.name "color_range") (some (.call "f" [.num 1])),
        .branch (.between .or (.between .eq (.name "Profile") (.num 1)) (.between .eq (.name "Profile") (.num 3)))
          (.block [
            .read (.name "subsampling_x") (some (.call "f" [.num 1])),
            .read (.name "subsampling_y") (some (.call "f" [.num 1])),
            .read (.name "reserved_zero") (some (.call "f" [.num 1])),
            .said "7.2.2/7" [
              .require (.between .eq (.name "reserved_zero") (.num 0))]])
          (.block [
            .assign (.name "subsampling_x") .is (.num 1),
            .assign (.name "subsampling_y") .is (.num 1)])])
      (.block [
        .assign (.name "color_range") .is (.num 1),
        .branch (.between .or (.between .eq (.name "Profile") (.num 1)) (.between .eq (.name "Profile") (.num 3)))
          (.block [
            .assign (.name "subsampling_x") .is (.num 0),
            .assign (.name "subsampling_y") .is (.num 0),
            .read (.name "reserved_zero") (some (.call "f" [.num 1])),
            .said "7.2.2/7" [
              .require (.between .eq (.name "reserved_zero") (.num 0))]]) .skip]),
    .said "7.2.2/6" [
      .require (.between .or (.between .or (.between .eq (.name "profile_low_bit") (.num 0)) (.between .eq (.name "subsampling_x") (.num 0))) (.between .eq (.name "subsampling_y") (.num 0)))]]

/-- Vp9 6.2.5, with what it asks of streams. -/
def Checked.frame_size_with_refs : Function where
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
    .step (.call "render_size" []),
    .said "7.2.5/3,4,5,6,7" [
      .assign (.name "isNear") .is (.num 0),
      .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 2)) (.step (.after (.name "i") true))
        (.block [
          .assign (.name "w") .is (.at (.name "RefFrameWidth") (.at (.name "ref_frame_idx") (.name "i"))),
          .assign (.name "h") .is (.at (.name "RefFrameHeight") (.at (.name "ref_frame_idx") (.name "i"))),
          .assign (.name "isNear") .is (.between .or (.name "isNear") (.paren (.between .and (.between .and (.between .and (.between .le (.name "w") (.between .times (.num 2) (.name "FrameWidth"))) (.between .le (.name "h") (.between .times (.num 2) (.name "FrameHeight")))) (.between .le (.name "FrameWidth") (.between .times (.num 16) (.name "w")))) (.between .le (.name "FrameHeight") (.between .times (.num 16) (.name "h"))))))]),
      .require (.name "isNear")]]

/-- Vp9 6.2.11, with what it asks of streams. -/
def Checked.segmentation_params : Function where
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
                            .said "7.2.10/18" [
                              .require (.between .or (.between .eq (.name "feature_sign") (.num 0)) (.between .eq (.name "segmentation_abs_or_delta_update") (.num 0)))],
                            .branch (.between .eq (.name "feature_sign") (.num 1))
                              (.assign (.name "feature_value") .times (.before .minus (.num 1))) .skip]) .skip]) .skip,
                    .assign (.at (.at (.name "FeatureData") (.name "i")) (.name "j")) .is (.name "feature_value")])])]) .skip]) .skip]

/-- Vp9 6.2.13, with what it asks of streams. -/
def Checked.tile_info : Function where
  name := "tile_info"
  «section» := "6.2.13"
  parameters := []
  body := [
    .assign (.name "minLog2TileCols") .is (.call "calc_min_log2_tile_cols" []),
    .assign (.name "maxLog2TileCols") .is (.call "calc_max_log2_tile_cols" []),
    .assign (.name "tile_cols_log2") .is (.name "minLog2TileCols"),
    .said "7.2.11/3" [
      .require (.between .le (.name "tile_cols_log2") (.num 6))],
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

/-- Vp9 6.3.5, with what it asks of streams. -/
def Checked.inv_remap_prob : Function where
  name := "inv_remap_prob"
  «section» := "6.3.5"
  parameters := ["deltaProb", "prob"]
  body := [
    .said "7.3.4/1" [
      .require (.between .lt (.name "deltaProb") (.name "MAX_PROB"))],
    .assign (.name "m") .is (.name "prob"),
    .assign (.name "v") .is (.name "deltaProb"),
    .assign (.name "v") .is (.at (.name "inv_map_table") (.name "v")),
    .step (.after (.name "m") false),
    .branch (.between .le (.paren (.between .left (.name "m") (.num 1))) (.num 255))
      (.assign (.name "m") .is (.between .plus (.num 1) (.call "inv_recenter_nonneg" [.name "v", .name "m"])))
      (.assign (.name "m") .is (.between .minus (.num 255) (.call "inv_recenter_nonneg" [.name "v", .between .minus (.between .minus (.num 255) (.num 1)) (.name "m")]))),
    .give (some (.name "m"))]

/-- Vp9 6.4.3, with what it asks of streams. -/
def Checked.decode_partition : Function where
  name := "decode_partition"
  «section» := "6.4.3"
  parameters := ["r", "c", "bsize"]
  body := [
    .branch (.between .or (.between .ge (.name "r") (.name "MiRows")) (.between .ge (.name "c") (.name "MiCols")))
      (.give (some (.num 0))) .skip,
    .assign (.name "num8x8") .is (.at (.name "num_8x8_blocks_wide_lookup") (.name "bsize")),
    .assign (.name "halfBlock8x8") .is (.between .right (.name "num8x8") (.num 1)),
    .assign (.name "hasRows") .is (.between .lt (.paren (.between .plus (.name "r") (.name "halfBlock8x8"))) (.name "MiRows")),
    .assign (.name "hasCols") .is (.between .lt (.paren (.between .plus (.name "c") (.name "halfBlock8x8"))) (.name "MiCols")),
    .read (.name "partition") (some (.call "S" [])),
    .assign (.name "subsize") .is (.at (.at (.name "subsize_lookup") (.name "partition")) (.name "bsize")),
    .said "7.4.3/4,5,6" [
      .require (.between .or (.between .lt (.name "subsize") (.name "BLOCK_8X8")) (.between .ne (.call "get_plane_block_size" [.name "subsize", .num 1]) (.name "BLOCK_INVALID")))],
    .branch (.between .or (.between .lt (.name "subsize") (.name "BLOCK_8X8")) (.between .eq (.name "partition") (.name "PARTITION_NONE")))
      (.block [
        .step (.call "decode_block" [.name "r", .name "c", .name "subsize"])])
      (.branch (.between .eq (.name "partition") (.name "PARTITION_HORZ"))
        (.block [
          .step (.call "decode_block" [.name "r", .name "c", .name "subsize"]),
          .branch (.name "hasRows")
            (.step (.call "decode_block" [.between .plus (.name "r") (.name "halfBlock8x8"), .name "c", .name "subsize"])) .skip])
        (.branch (.between .eq (.name "partition") (.name "PARTITION_VERT"))
          (.block [
            .step (.call "decode_block" [.name "r", .name "c", .name "subsize"]),
            .branch (.name "hasCols")
              (.step (.call "decode_block" [.name "r", .between .plus (.name "c") (.name "halfBlock8x8"), .name "subsize"])) .skip])
          (.block [
            .step (.call "decode_partition" [.name "r", .name "c", .name "subsize"]),
            .step (.call "decode_partition" [.name "r", .between .plus (.name "c") (.name "halfBlock8x8"), .name "subsize"]),
            .step (.call "decode_partition" [.between .plus (.name "r") (.name "halfBlock8x8"), .name "c", .name "subsize"]),
            .step (.call "decode_partition" [.between .plus (.name "r") (.name "halfBlock8x8"), .between .plus (.name "c") (.name "halfBlock8x8"), .name "subsize"])]))),
    .branch (.between .or (.between .eq (.name "bsize") (.name "BLOCK_8X8")) (.between .ne (.name "subsize") (.at (.at (.name "subsize_lookup") (.name "PARTITION_SPLIT")) (.name "bsize"))))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "num8x8")) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.name "AbovePartitionContext") (.between .plus (.name "c") (.name "i"))) .is (.between .right (.num 15) (.at (.name "b_width_log2_lookup") (.name "subsize"))),
            .assign (.at (.name "LeftPartitionContext") (.between .plus (.name "r") (.name "i"))) .is (.between .right (.num 15) (.at (.name "b_height_log2_lookup") (.name "subsize")))])]) .skip]

/-- Vp9 6.4.16, with what it asks of streams. -/
def Checked.inter_block_mode_info : Function where
  name := "inter_block_mode_info"
  «section» := "6.4.16"
  parameters := []
  body := [
    .said "7.4.11/3" [
      .require (.between .or (.before .not (.call "seg_feature_active" [.name "SEG_LVL_SKIP"])) (.between .ge (.name "MiSize") (.name "BLOCK_8X8")))],
    .step (.call "read_ref_frames" []),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
      (.block [
        .branch (.between .gt (.at (.name "ref_frame") (.name "j")) (.name "INTRA_FRAME"))
          (.block [
            .step (.call "find_mv_refs" [.at (.name "ref_frame") (.name "j"), .before .minus (.num 1)]),
            .step (.call "find_best_ref_mvs" [.name "j"])]) .skip]),
    .assign (.name "isCompound") .is (.between .gt (.at (.name "ref_frame") (.num 1)) (.name "INTRA_FRAME")),
    .branch (.call "seg_feature_active" [.name "SEG_LVL_SKIP"])
      (.block [
        .assign (.name "y_mode") .is (.name "ZEROMV")])
      (.branch (.between .ge (.name "MiSize") (.name "BLOCK_8X8"))
        (.block [
          .read (.name "inter_mode") (some (.call "S" [])),
          .assign (.name "y_mode") .is (.between .plus (.name "NEARESTMV") (.name "inter_mode"))]) .skip),
    .branch (.between .eq (.name "interpolation_filter") (.name "SWITCHABLE"))
      (.read (.name "interp_filter") (some (.call "S" [])))
      (.assign (.name "interp_filter") .is (.name "interpolation_filter")),
    .branch (.between .lt (.name "MiSize") (.name "BLOCK_8X8"))
      (.block [
        .assign (.name "num4x4w") .is (.at (.name "num_4x4_blocks_wide_lookup") (.name "MiSize")),
        .assign (.name "num4x4h") .is (.at (.name "num_4x4_blocks_high_lookup") (.name "MiSize")),
        .forLoop (.assign (.name "idy") .is (.num 0)) (.between .lt (.name "idy") (.num 2)) (.assign (.name "idy") .plus (.name "num4x4h"))
          (.block [
            .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.num 2)) (.assign (.name "idx") .plus (.name "num4x4w"))
              (.block [
                .read (.name "inter_mode") (some (.call "S" [])),
                .assign (.name "y_mode") .is (.between .plus (.name "NEARESTMV") (.name "inter_mode")),
                .branch (.between .or (.between .eq (.name "y_mode") (.name "NEARESTMV")) (.between .eq (.name "y_mode") (.name "NEARMV")))
                  (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.between .plus (.num 1) (.name "isCompound"))) (.step (.after (.name "j") true))
                    (.step (.call "append_sub8x8_mvs" [.between .plus (.between .times (.name "idy") (.num 2)) (.name "idx"), .name "j"]))) .skip,
                .step (.call "assign_mv" [.name "isCompound"]),
                .forLoop (.assign (.name "y2") .is (.num 0)) (.between .lt (.name "y2") (.name "num4x4h")) (.step (.after (.name "y2") true))
                  (.block [
                    .forLoop (.assign (.name "x2") .is (.num 0)) (.between .lt (.name "x2") (.name "num4x4w")) (.step (.after (.name "x2") true))
                      (.block [
                        .assign (.name "block") .is (.between .plus (.between .plus (.between .times (.paren (.between .plus (.name "idy") (.name "y2"))) (.num 2)) (.name "idx")) (.name "x2")),
                        .forLoop (.assign (.name "refList") .is (.num 0)) (.between .lt (.name "refList") (.between .plus (.num 1) (.name "isCompound"))) (.step (.after (.name "refList") true))
                          (.assign (.at (.at (.name "BlockMvs") (.name "refList")) (.name "block")) .is (.at (.name "Mv") (.name "refList")))])])])])])
      (.block [
        .step (.call "assign_mv" [.name "isCompound"]),
        .forLoop (.assign (.name "refList") .is (.num 0)) (.between .lt (.name "refList") (.between .plus (.num 1) (.name "isCompound"))) (.step (.after (.name "refList") true))
          (.forLoop (.assign (.name "block") .is (.num 0)) (.between .lt (.name "block") (.num 4)) (.step (.after (.name "block") true))
            (.assign (.at (.at (.name "BlockMvs") (.name "refList")) (.name "block")) .is (.at (.name "Mv") (.name "refList"))))])]

/-- Vp9 6.4.19, with what it asks of streams. -/
def Checked.read_mv : Function where
  name := "read_mv"
  «section» := "6.4.19"
  parameters := ["ref"]
  body := [
    .assign (.name "UseHp") .is (.between .and (.name "allow_high_precision_mv") (.call "use_mv_hp" [.at (.name "BestMv") (.name "ref")])),
    .assign (.name "diffMv") .is (.name "ZeroMv"),
    .read (.name "mv_joint") (some (.call "S" [])),
    .branch (.between .or (.between .eq (.name "mv_joint") (.name "MV_JOINT_HZVNZ")) (.between .eq (.name "mv_joint") (.name "MV_JOINT_HNZVNZ")))
      (.assign (.at (.name "diffMv") (.num 0)) .is (.call "read_mv_component" [.num 0])) .skip,
    .branch (.between .or (.between .eq (.name "mv_joint") (.name "MV_JOINT_HNZVZ")) (.between .eq (.name "mv_joint") (.name "MV_JOINT_HNZVNZ")))
      (.assign (.at (.name "diffMv") (.num 1)) .is (.call "read_mv_component" [.num 1])) .skip,
    .assign (.at (.at (.name "Mv") (.name "ref")) (.num 0)) .is (.between .plus (.at (.at (.name "BestMv") (.name "ref")) (.num 0)) (.at (.name "diffMv") (.num 0))),
    .assign (.at (.at (.name "Mv") (.name "ref")) (.num 1)) .is (.between .plus (.at (.at (.name "BestMv") (.name "ref")) (.num 1)) (.at (.name "diffMv") (.num 1))),
    .said "7.4.13/3" [
      .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
        (.require (.between .and (.between .lt (.before .minus (.paren (.between .left (.num 1) (.num 14)))) (.at (.at (.name "Mv") (.name "ref")) (.name "comp"))) (.between .lt (.at (.at (.name "Mv") (.name "ref")) (.name "comp")) (.between .minus (.paren (.between .left (.num 1) (.num 14))) (.num 1)))))]]

/-- Vp9 8.7.1.1, with what it asks of streams. -/
def Checked.B : Function where
  name := "B"
  «section» := "8.7.1.1"
  parameters := ["a", "b", "angle", "case3"]
  body := [
    .said "8.7.1.1/19,20,25" [
      .branch (.between .and (.between .eq (.name "case3") (.num 0)) (.between .eq (.paren (.between .bitAnd (.name "angle") (.num 31))) (.num 16)))
        (.block [
          .assign (.name "v") .is (.choice (.paren (.between .bitAnd (.name "angle") (.num 32))) (.between .plus (.at (.name "T") (.name "a")) (.at (.name "T") (.name "b"))) (.between .minus (.at (.name "T") (.name "a")) (.at (.name "T") (.name "b")))),
          .assign (.name "w") .is (.choice (.paren (.between .bitAnd (.name "angle") (.num 32))) (.between .plus (.before .minus (.at (.name "T") (.name "a"))) (.at (.name "T") (.name "b"))) (.between .plus (.at (.name "T") (.name "a")) (.at (.name "T") (.name "b")))),
          .require (.call "is_signed" [.name "v", .between .plus (.num 8) (.name "BitDepth")]),
          .require (.call "is_signed" [.name "w", .between .plus (.num 8) (.name "BitDepth")])]) .skip],
    .branch (.between .eq (.name "case3") (.num 0))
      (.block [
        .assign (.name "x") .is (.between .minus (.between .times (.at (.name "T") (.name "a")) (.call "cos64" [.name "angle"])) (.between .times (.at (.name "T") (.name "b")) (.call "sin64" [.name "angle"]))),
        .assign (.name "y") .is (.between .plus (.between .times (.at (.name "T") (.name "a")) (.call "sin64" [.name "angle"])) (.between .times (.at (.name "T") (.name "b")) (.call "cos64" [.name "angle"]))),
        .assign (.at (.name "T") (.name "a")) .is (.call "Round2" [.name "x", .num 14]),
        .assign (.at (.name "T") (.name "b")) .is (.call "Round2" [.name "y", .num 14])]) .skip,
    .branch (.between .eq (.name "case3") (.num 1))
      (.block [
        .step (.call "B" [.name "a", .name "b", .name "angle", .num 0]),
        .assign (.name "exchanged") .is (.at (.name "T") (.name "a")),
        .assign (.at (.name "T") (.name "a")) .is (.at (.name "T") (.name "b")),
        .assign (.at (.name "T") (.name "b")) .is (.name "exchanged")]) .skip,
    .said "8.7.1.1/2,9" [
      .require (.call "is_signed" [.at (.name "T") (.name "a"), .between .plus (.num 8) (.name "BitDepth")]),
      .require (.call "is_signed" [.at (.name "T") (.name "b"), .between .plus (.num 8) (.name "BitDepth")])]]

/-- Vp9 8.7.1.1, with what it asks of streams. -/
def Checked.H : Function where
  name := "H"
  «section» := "8.7.1.1"
  parameters := ["a", "b", "case2"]
  body := [
    .branch (.between .eq (.name "case2") (.num 0))
      (.block [
        .assign (.name "x") .is (.at (.name "T") (.name "a")),
        .assign (.name "y") .is (.at (.name "T") (.name "b")),
        .assign (.at (.name "T") (.name "a")) .is (.between .plus (.name "x") (.name "y")),
        .assign (.at (.name "T") (.name "b")) .is (.between .minus (.name "x") (.name "y"))]) .skip,
    .branch (.between .eq (.name "case2") (.num 1))
      (.block [
        .step (.call "H" [.name "b", .name "a", .num 0])]) .skip,
    .said "8.7.1.1/2,34" [
      .require (.call "is_signed" [.at (.name "T") (.name "a"), .between .plus (.num 8) (.name "BitDepth")]),
      .require (.call "is_signed" [.at (.name "T") (.name "b"), .between .plus (.num 8) (.name "BitDepth")])]]

/-- Vp9 8.7.1.1, with what it asks of streams. -/
def Checked.SH : Function where
  name := "SH"
  «section» := "8.7.1.1"
  parameters := ["a", "b"]
  body := [
    .assign (.at (.name "T") (.name "a")) .is (.call "Round2" [.between .plus (.at (.name "S") (.name "a")) (.at (.name "S") (.name "b")), .num 14]),
    .assign (.at (.name "T") (.name "b")) .is (.call "Round2" [.between .minus (.at (.name "S") (.name "a")) (.at (.name "S") (.name "b")), .num 14]),
    .said "8.7.1.1/2" [
      .require (.call "is_signed" [.at (.name "T") (.name "a"), .between .plus (.num 8) (.name "BitDepth")]),
      .require (.call "is_signed" [.at (.name "T") (.name "b"), .between .plus (.num 8) (.name "BitDepth")])]]

/-- Vp9 7.1.2, with what it asks of streams. -/
def Checked.load_probs : Function where
  name := "load_probs"
  «section» := "7.1.2"
  parameters := ["ctx"]
  body := [
    .said "8.2/4" [
      .require (.there (.at (.at (.name "Area_skip_prob") (.name "ctx")) (.num 0)))],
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

/-- Vp9 8.5.2.3, with what it asks of streams. -/
def Checked.process_8_5_2_3 : Function where
  name := "process_8_5_2_3"
  «section» := "8.5.2.3"
  parameters := ["plane", "refList", "x", "y", "clampedMv"]
  body := [
    .assign (.name "refIdx") .is (.at (.name "ref_frame_idx") (.between .minus (.at (.name "ref_frame") (.name "refList")) (.name "LAST_FRAME"))),
    .said "8.5.2.3/9,10,11,12,13" [
      .require (.between .ge (.between .times (.num 2) (.name "FrameWidth")) (.at (.name "RefFrameWidth") (.name "refIdx"))),
      .require (.between .ge (.between .times (.num 2) (.name "FrameHeight")) (.at (.name "RefFrameHeight") (.name "refIdx"))),
      .require (.between .le (.name "FrameWidth") (.between .times (.num 16) (.at (.name "RefFrameWidth") (.name "refIdx")))),
      .require (.between .le (.name "FrameHeight") (.between .times (.num 16) (.at (.name "RefFrameHeight") (.name "refIdx"))))],
    .assign (.name "xScale") .is (.between .over (.paren (.between .left (.at (.name "RefFrameWidth") (.name "refIdx")) (.name "REF_SCALE_SHIFT"))) (.name "FrameWidth")),
    .assign (.name "yScale") .is (.between .over (.paren (.between .left (.at (.name "RefFrameHeight") (.name "refIdx")) (.name "REF_SCALE_SHIFT"))) (.name "FrameHeight")),
    .assign (.name "baseX") .is (.between .right (.paren (.between .times (.name "x") (.name "xScale"))) (.name "REF_SCALE_SHIFT")),
    .assign (.name "baseY") .is (.between .right (.paren (.between .times (.name "y") (.name "yScale"))) (.name "REF_SCALE_SHIFT")),
    .assign (.name "lumaX") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.between .left (.name "x") (.name "subsampling_x")) (.name "x")),
    .assign (.name "lumaY") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.between .left (.name "y") (.name "subsampling_y")) (.name "y")),
    .assign (.name "fracX") .is (.between .bitAnd (.paren (.between .right (.paren (.between .times (.between .times (.num 16) (.name "lumaX")) (.name "xScale"))) (.name "REF_SCALE_SHIFT"))) (.name "SUBPEL_MASK")),
    .assign (.name "fracY") .is (.between .bitAnd (.paren (.between .right (.paren (.between .times (.between .times (.num 16) (.name "lumaY")) (.name "yScale"))) (.name "REF_SCALE_SHIFT"))) (.name "SUBPEL_MASK")),
    .assign (.name "dX") .is (.between .plus (.paren (.between .right (.paren (.between .times (.at (.name "clampedMv") (.num 1)) (.name "xScale"))) (.name "REF_SCALE_SHIFT"))) (.name "fracX")),
    .assign (.name "dY") .is (.between .plus (.paren (.between .right (.paren (.between .times (.at (.name "clampedMv") (.num 0)) (.name "yScale"))) (.name "REF_SCALE_SHIFT"))) (.name "fracY")),
    .assign (.name "stepX") .is (.between .right (.paren (.between .times (.num 16) (.name "xScale"))) (.name "REF_SCALE_SHIFT")),
    .assign (.name "stepY") .is (.between .right (.paren (.between .times (.num 16) (.name "yScale"))) (.name "REF_SCALE_SHIFT")),
    .assign (.name "startX") .is (.between .plus (.paren (.between .left (.name "baseX") (.name "SUBPEL_BITS"))) (.name "dX")),
    .assign (.name "startY") .is (.between .plus (.paren (.between .left (.name "baseY") (.name "SUBPEL_BITS"))) (.name "dY"))]

/-- Vp9 8.7.1.6, with what it asks of streams. -/
def Checked.process_8_7_1_6 : Function where
  name := "process_8_7_1_6"
  «section» := "8.7.1.6"
  parameters := []
  body := [
    .assign (.name "s0") .is (.between .times (.name "SINPI_1_9") (.at (.name "T") (.num 0))),
    .assign (.name "s1") .is (.between .times (.name "SINPI_2_9") (.at (.name "T") (.num 0))),
    .assign (.name "s2") .is (.between .times (.name "SINPI_3_9") (.at (.name "T") (.num 1))),
    .assign (.name "s3") .is (.between .times (.name "SINPI_4_9") (.at (.name "T") (.num 2))),
    .assign (.name "s4") .is (.between .times (.name "SINPI_1_9") (.at (.name "T") (.num 2))),
    .assign (.name "s5") .is (.between .times (.name "SINPI_2_9") (.at (.name "T") (.num 3))),
    .assign (.name "s6") .is (.between .times (.name "SINPI_4_9") (.at (.name "T") (.num 3))),
    .assign (.name "v") .is (.between .plus (.between .minus (.at (.name "T") (.num 0)) (.at (.name "T") (.num 2))) (.at (.name "T") (.num 3))),
    .assign (.name "s7") .is (.between .times (.name "SINPI_3_9") (.name "v")),
    .assign (.name "x0") .is (.between .plus (.between .plus (.name "s0") (.name "s3")) (.name "s5")),
    .assign (.name "x1") .is (.between .minus (.between .minus (.name "s1") (.name "s4")) (.name "s6")),
    .assign (.name "x2") .is (.name "s7"),
    .assign (.name "x3") .is (.name "s2"),
    .assign (.name "s0") .is (.between .plus (.name "x0") (.name "x3")),
    .assign (.name "s1") .is (.between .plus (.name "x1") (.name "x3")),
    .assign (.name "s2") .is (.name "x2"),
    .assign (.name "s3") .is (.between .minus (.between .plus (.name "x0") (.name "x1")) (.name "x3")),
    .assign (.at (.name "T") (.num 0)) .is (.call "Round2" [.name "s0", .num 14]),
    .assign (.at (.name "T") (.num 1)) .is (.call "Round2" [.name "s1", .num 14]),
    .assign (.at (.name "T") (.num 2)) .is (.call "Round2" [.name "s2", .num 14]),
    .assign (.at (.name "T") (.num 3)) .is (.call "Round2" [.name "s3", .num 14]),
    .said "8.7.1.6/3" [
      .require (.call "is_signed" [.name "v", .between .plus (.num 8) (.name "BitDepth")]),
      .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
        (.require (.call "is_signed" [.at (.name "T") (.name "i"), .between .plus (.num 8) (.name "BitDepth")]))]]

/-- Vp9 8.7.1.7, with what it asks of streams. -/
def Checked.process_8_7_1_7 : Function where
  name := "process_8_7_1_7"
  «section» := "8.7.1.7"
  parameters := []
  body := [
    .invoke "process_8_7_1_4" [.num 3] [],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SB" [.between .times (.num 2) (.name "i"), .between .plus (.num 1) (.between .times (.num 2) (.name "i")), .between .minus (.num 30) (.between .times (.num 8) (.name "i")), .num 1])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SH" [.name "i", .between .plus (.num 4) (.name "i")])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SB" [.between .plus (.num 4) (.between .times (.num 3) (.name "i")), .between .plus (.num 5) (.name "i"), .between .minus (.num 24) (.between .times (.num 16) (.name "i")), .num 1])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SH" [.between .plus (.num 4) (.name "i"), .between .plus (.num 6) (.name "i")])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "H" [.name "i", .between .plus (.num 2) (.name "i"), .num 0])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "B" [.between .plus (.num 2) (.between .times (.num 4) (.name "i")), .between .plus (.num 3) (.between .times (.num 4) (.name "i")), .num 16, .num 1])]),
    .invoke "process_8_7_1_5" [.num 3] [],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "T") (.between .plus (.num 1) (.between .times (.num 2) (.name "i")))) .is (.before .minus (.at (.name "T") (.between .plus (.num 1) (.between .times (.num 2) (.name "i")))))]),
    .said "8.7.1.1/2" [
      .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
        (.require (.call "is_signed" [.at (.name "T") (.name "i"), .between .plus (.num 8) (.name "BitDepth")]))]]

/-- Vp9 8.7.1.8, with what it asks of streams. -/
def Checked.process_8_7_1_8 : Function where
  name := "process_8_7_1_8"
  «section» := "8.7.1.8"
  parameters := []
  body := [
    .invoke "process_8_7_1_4" [.num 4] [],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SB" [.between .times (.num 2) (.name "i"), .between .plus (.num 1) (.between .times (.num 2) (.name "i")), .between .minus (.num 31) (.between .times (.num 4) (.name "i")), .num 1])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SH" [.name "i", .between .plus (.num 8) (.name "i")])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SB" [.between .plus (.num 8) (.between .times (.num 2) (.name "i")), .between .plus (.num 9) (.between .times (.num 2) (.name "i")), .between .minus (.num 28) (.between .times (.num 16) (.name "i")), .num 1])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SH" [.between .plus (.num 8) (.name "i"), .between .plus (.num 12) (.name "i")])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "H" [.name "i", .between .plus (.num 4) (.name "i"), .num 0])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
          (.block [
            .step (.call "SB" [.between .plus (.between .plus (.num 4) (.between .times (.num 8) (.name "i"))) (.between .times (.num 3) (.name "j")), .between .plus (.between .plus (.num 5) (.between .times (.num 8) (.name "i"))) (.name "j"), .between .minus (.num 24) (.between .times (.num 16) (.name "j")), .num 1])])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
          (.block [
            .step (.call "SH" [.between .plus (.between .plus (.num 4) (.between .times (.num 8) (.name "j"))) (.name "i"), .between .plus (.between .plus (.num 6) (.between .times (.num 8) (.name "j"))) (.name "i")])])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
          (.block [
            .step (.call "H" [.between .plus (.between .times (.num 8) (.name "j")) (.name "i"), .between .plus (.between .plus (.num 2) (.between .times (.num 8) (.name "j"))) (.name "i"), .num 0])])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
          (.block [
            .step (.call "B" [.between .plus (.between .plus (.num 2) (.between .times (.num 4) (.name "j"))) (.between .times (.num 8) (.name "i")), .between .plus (.between .plus (.num 3) (.between .times (.num 4) (.name "j"))) (.between .times (.num 8) (.name "i")), .between .plus (.num 48) (.between .times (.num 64) (.paren (.between .bitXor (.name "i") (.name "j")))), .num 0])])]),
    .invoke "process_8_7_1_5" [.num 4] [],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.name "T") (.between .plus (.between .plus (.num 1) (.between .times (.num 12) (.name "j"))) (.between .times (.num 2) (.name "i")))) .is (.before .minus (.at (.name "T") (.between .plus (.between .plus (.num 1) (.between .times (.num 12) (.name "j"))) (.between .times (.num 2) (.name "i")))))])]),
    .said "8.7.1.1/2" [
      .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 16)) (.step (.after (.name "i") true))
        (.require (.call "is_signed" [.at (.name "T") (.name "i"), .between .plus (.num 8) (.name "BitDepth")]))]]

/-- Vp9 8.7.1.10, with what it asks of streams. -/
def Checked.process_8_7_1_10 : Function where
  name := "process_8_7_1_10"
  «section» := "8.7.1.10"
  parameters := ["shift"]
  body := [
    .assign (.name "a") .is (.between .right (.at (.name "T") (.num 0)) (.name "shift")),
    .assign (.name "c") .is (.between .right (.at (.name "T") (.num 1)) (.name "shift")),
    .assign (.name "d") .is (.between .right (.at (.name "T") (.num 2)) (.name "shift")),
    .assign (.name "b") .is (.between .right (.at (.name "T") (.num 3)) (.name "shift")),
    .assign (.name "a") .plus (.name "c"),
    .assign (.name "d") .minus (.name "b"),
    .assign (.name "e") .is (.between .right (.paren (.between .minus (.name "a") (.name "d"))) (.num 1)),
    .assign (.name "b") .is (.between .minus (.name "e") (.name "b")),
    .assign (.name "c") .is (.between .minus (.name "e") (.name "c")),
    .assign (.name "a") .minus (.name "b"),
    .assign (.name "d") .plus (.name "c"),
    .assign (.at (.name "T") (.num 0)) .is (.name "a"),
    .assign (.at (.name "T") (.num 1)) .is (.name "b"),
    .assign (.at (.name "T") (.num 2)) .is (.name "c"),
    .assign (.at (.name "T") (.num 3)) .is (.name "d"),
    .said "8.7.1.1/2" [
      .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 4)) (.step (.after (.name "i") true))
        (.require (.call "is_signed" [.at (.name "T") (.name "i"), .between .plus (.num 8) (.name "BitDepth")]))]]

/-- Vp9 8.7.2, with what it asks of streams. -/
def Checked.process_8_7_2 : Function where
  name := "process_8_7_2"
  «section» := "8.7.2"
  parameters := ["n"]
  body := [
    .said "8.6.2/16" [
      .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.paren (.between .left (.num 1) (.name "n")))) (.step (.after (.name "i") true))
        (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.paren (.between .left (.num 1) (.name "n")))) (.step (.after (.name "j") true))
          (.require (.call "is_signed" [.at (.at (.name "Dequant") (.name "i")) (.name "j"), .between .plus (.num 8) (.name "BitDepth")])))],
    .assign (.name "n0") .is (.between .left (.num 1) (.name "n")),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.name "T") (.name "j")) .is (.at (.at (.name "Dequant") (.name "i")) (.name "j"))]),
        .branch (.between .eq (.name "Lossless") (.num 1))
          (.block [
            .invoke "process_8_7_1_10" [.num 2] []])
          (.branch (.between .or (.paren (.between .eq (.name "TxType") (.name "DCT_DCT"))) (.paren (.between .eq (.name "TxType") (.name "ADST_DCT"))))
            (.block [
              .invoke "process_8_7_1_2" [.name "n"] [],
              .invoke "process_8_7_1_3" [.name "n"] []])
            (.block [
              .invoke "process_8_7_1_9" [.name "n"] []])),
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "Dequant") (.name "i")) (.name "j")) .is (.at (.name "T") (.name "j"))])]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "j") true))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.name "T") (.name "i")) .is (.at (.at (.name "Dequant") (.name "i")) (.name "j"))]),
        .branch (.between .eq (.name "Lossless") (.num 1))
          (.block [
            .invoke "process_8_7_1_10" [.num 0] []])
          (.branch (.between .or (.paren (.between .eq (.name "TxType") (.name "DCT_DCT"))) (.paren (.between .eq (.name "TxType") (.name "DCT_ADST"))))
            (.block [
              .invoke "process_8_7_1_2" [.name "n"] [],
              .invoke "process_8_7_1_3" [.name "n"] []])
            (.block [
              .invoke "process_8_7_1_9" [.name "n"] []])),
        .branch (.between .eq (.name "Lossless") (.num 1))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "i") true))
              (.block [
                .assign (.at (.at (.name "Dequant") (.name "i")) (.name "j")) .is (.at (.name "T") (.name "i"))])])
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "i") true))
              (.block [
                .assign (.at (.at (.name "Dequant") (.name "i")) (.name "j")) .is (.call "Round2" [.at (.name "T") (.name "i"), .call "Min" [.num 6, .between .plus (.name "n") (.num 2)]])])])])]

/-- Vp9 8.10, with what it asks of streams. -/
def Checked.process_8_10 : Function where
  name := "process_8_10"
  «section» := "8.10"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "NUM_REF_FRAMES") (.num 1))) (.step (.after (.name "i") true))
      (.branch (.between .bitAnd (.paren (.between .right (.name "refresh_frame_flags") (.name "i"))) (.num 1))
        (.block [
          .assign (.at (.name "RefFrameWidth") (.name "i")) .is (.name "FrameWidth"),
          .assign (.at (.name "RefFrameHeight") (.name "i")) .is (.name "FrameHeight"),
          .assign (.at (.name "RefSubsamplingX") (.name "i")) .is (.name "subsampling_x"),
          .assign (.at (.name "RefSubsamplingY") (.name "i")) .is (.name "subsampling_y"),
          .assign (.at (.name "RefBitDepth") (.name "i")) .is (.name "BitDepth"),
          .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "FrameWidth") (.num 1))) (.step (.after (.name "x") true))
            (.block [
              .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.name "FrameHeight") (.num 1))) (.step (.after (.name "y") true))
                (.block [
                  .assign (.at (.at (.at (.at (.name "FrameStore") (.name "i")) (.num 0)) (.name "y")) (.name "x")) .is (.at (.at (.at (.name "CurrFrame") (.num 0)) (.name "y")) (.name "x"))])]),
          .forLoop (.assign (.name "plane") .is (.num 1)) (.between .le (.name "plane") (.num 2)) (.step (.after (.name "plane") true))
            (.block [
              .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "FrameWidth") (.name "subsampling_x"))) (.name "subsampling_x"))) (.num 1))) (.step (.after (.name "x") true))
                (.block [
                  .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "FrameHeight") (.name "subsampling_y"))) (.name "subsampling_y"))) (.num 1))) (.step (.after (.name "y") true))
                    (.block [
                      .assign (.at (.at (.at (.at (.name "FrameStore") (.name "i")) (.name "plane")) (.name "y")) (.name "x")) .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.name "y")) (.name "x"))])])])]) .skip),
    .branch (.between .eq (.name "show_existing_frame") (.num 0))
      (.block [
        .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
          (.block [
            .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
              (.block [
                .forLoop (.assign (.name "list") .is (.num 0)) (.between .le (.name "list") (.num 1)) (.step (.after (.name "list") true))
                  (.block [
                    .assign (.at (.at (.at (.name "PrevRefFrames") (.name "row")) (.name "col")) (.name "list")) .is (.at (.at (.at (.name "RefFrames") (.name "row")) (.name "col")) (.name "list"))])])]),
        .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
          (.block [
            .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
              (.block [
                .forLoop (.assign (.name "list") .is (.num 0)) (.between .le (.name "list") (.num 1)) (.step (.after (.name "list") true))
                  (.block [
                    .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
                      (.block [
                        .assign (.at (.at (.at (.at (.name "PrevMvs") (.name "row")) (.name "col")) (.name "list")) (.name "comp")) .is (.at (.at (.at (.at (.name "Mvs") (.name "row")) (.name "col")) (.name "list")) (.name "comp"))])])])])]) .skip,
    .said "7.2/17" [
      .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "NUM_REF_FRAMES") (.num 1))) (.step (.after (.name "i") true))
        (.block [
          .branch (.between .bitAnd (.paren (.between .right (.name "refresh_frame_flags") (.name "i"))) (.num 1))
            (.block [
              .assign (.at (.name "Ref_Profile") (.name "i")) .is (.name "Profile"),
              .assign (.at (.name "Ref_Color_Space") (.name "i")) .is (.name "color_space")]) .skip])]]

/-- Vp9 9.2.1, with what it asks of streams. -/
def Checked.process_9_2_1 : Function where
  name := "process_9_2_1"
  «section» := "9.2.1"
  parameters := ["sz"]
  body := [
    .said "9.2.1/3" [
      .require (.between .ge (.name "sz") (.num 1))],
    .assign (.name "BoolValue") .is (.call "f" [.num 8]),
    .assign (.name "BoolRange") .is (.num 255),
    .assign (.name "BoolMaxBits") .is (.between .minus (.between .times (.num 8) (.name "sz")) (.num 8)),
    .assign (.name "Marker") .is (.call "process_9_2_2" [.num 128]),
    .said "9.2.1/7" [
      .require (.between .eq (.name "Marker") (.num 0))]]

/-- Vp9 9.2.2, with what it asks of streams. -/
def Checked.process_9_2_2 : Function where
  name := "process_9_2_2"
  «section» := "9.2.2"
  parameters := ["p"]
  body := [
    .assign (.name "split") .is (.between .plus (.num 1) (.paren (.between .right (.paren (.between .times (.paren (.between .minus (.name "BoolRange") (.num 1))) (.name "p"))) (.num 8)))),
    .branch (.between .lt (.name "BoolValue") (.name "split"))
      (.block [
        .assign (.name "BoolRange") .is (.name "split"),
        .assign (.name "bool") .is (.num 0)])
      (.block [
        .assign (.name "BoolRange") .minus (.name "split"),
        .assign (.name "BoolValue") .minus (.name "split"),
        .assign (.name "bool") .is (.num 1)]),
    .whileLoop (.between .lt (.name "BoolRange") (.num 128))
      (.block [
        .branch (.between .gt (.name "BoolMaxBits") (.num 0))
          (.block [
            .assign (.name "newBit") .is (.call "f" [.num 1]),
            .said "9.2.2/18" [
              .require (.between .gt (.name "BoolMaxBits") (.num 0))],
            .assign (.name "BoolMaxBits") .minus (.num 1)])
          (.block [
            .assign (.name "newBit") .is (.num 0),
            .said "9.2.2/18" [
              .require (.between .gt (.name "BoolMaxBits") (.num 0))]]),
        .assign (.name "BoolRange") .is (.between .times (.name "BoolRange") (.num 2)),
        .assign (.name "BoolValue") .is (.between .plus (.paren (.between .left (.name "BoolValue") (.num 1))) (.name "newBit"))])]

/-- Vp9 9.2.3, with what it asks of streams. -/
def Checked.process_9_2_3 : Function where
  name := "process_9_2_3"
  «section» := "9.2.3"
  parameters := []
  body := [
    .assign (.name "Padding_Start") .is (.call "get_position" []),
    .step (.call "advance" [.name "BoolMaxBits"]),
    .said "9.2.3/3" [
      .forLoop (.assign (.name "i") .is (.name "Padding_Start")) (.between .lt (.name "i") (.call "get_position" [])) (.step (.after (.name "i") true))
        (.require (.between .eq (.call "bit_at" [.name "i"]) (.num 0)))]]

/-- Vp9 4, with what it asks of streams. -/
def Checked.is_signed : Function where
  name := "is_signed"
  «section» := "4"
  parameters := ["v", "bits"]
  body := [
    .give (some (.between .and (.between .le (.before .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "bits") (.num 1)))))) (.name "v")) (.between .le (.name "v") (.between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "bits") (.num 1))))) (.num 1)))))]

/-- Every function, those with checks among them. -/
def checkedRoutines : List Routine := [
  { function := s, parameters := [{ name := "n", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.frame, parameters := [{ name := "sz", levels := 0 }], locals := [⟨"lastByte", 0⟩, ⟨"i", 0⟩, ⟨"startBitPos", 0⟩, ⟨"endBitPos", 0⟩, ⟨"headerBytes", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.trailing_bits, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := refresh_probs, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.uncompressed_header, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.frame_sync_code, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.color_config, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := frame_size, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := render_size, parameters := [], locals := [⟨"renderWidth", 0⟩, ⟨"renderHeight", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.frame_size_with_refs, parameters := [], locals := [⟨"i", 0⟩, ⟨"isNear", 0⟩, ⟨"w", 0⟩, ⟨"h", 0⟩], outer := [], gives := none, outputs := [] },
  { function := compute_image_size, parameters := [], locals := [⟨"isSame", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩], outer := [], gives := none, outputs := [], before := [
    .assign (.name "isSame") .is (.between .and (.between .and (.before .not (.name "Is_First_Size")) (.between .eq (.name "FrameWidth") (.name "LastWidth"))) (.between .eq (.name "FrameHeight") (.name "LastHeight"))),
    .branch (.before .not (.name "isSame"))
      (.block [
        .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "FrameHeight") (.num 7))) (.num 3))) (.num 1))) (.step (.after (.name "row") true))
          (.forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "FrameWidth") (.num 7))) (.num 3))) (.num 1))) (.step (.after (.name "col") true))
            (.assign (.at (.at (.name "PrevSegmentIds") (.name "row")) (.name "col")) .is (.num 0)))]) .skip,
    .assign (.name "UsePrevFrameMvs") .is (.between .and (.between .and (.between .and (.name "isSame") (.name "LastShowFrame")) (.between .eq (.name "error_resilient_mode") (.num 0))) (.between .eq (.name "FrameIsIntra") (.num 0))),
    .assign (.name "Is_First_Size") .is (.num 0),
    .assign (.name "LastWidth") .is (.name "FrameWidth"),
    .assign (.name "LastHeight") .is (.name "FrameHeight"),
    .assign (.name "LastShowFrame") .is (.name "show_frame")] },
  { function := read_interpolation_filter, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := loop_filter_params, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := quantization_params, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := read_delta_q, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.segmentation_params, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_prob, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.tile_info, parameters := [], locals := [⟨"minLog2TileCols", 0⟩, ⟨"maxLog2TileCols", 0⟩], outer := [], gives := none, outputs := [] },
  { function := calc_min_log2_tile_cols, parameters := [], locals := [⟨"minLog2", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := calc_max_log2_tile_cols, parameters := [], locals := [⟨"maxLog2", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := compressed_header, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := read_tx_mode, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := tx_mode_probs, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := diff_update_prob, parameters := [{ name := "prob", levels := 0 }], locals := [⟨"deltaProb", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := decode_term_subexp, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.inv_remap_prob, parameters := [{ name := "deltaProb", levels := 0 }, { name := "prob", levels := 0 }], locals := [⟨"m", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := inv_recenter_nonneg, parameters := [{ name := "v", levels := 0 }, { name := "m", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := read_coef_probs, parameters := [], locals := [⟨"maxTxSize", 0⟩, ⟨"txSz", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"k", 0⟩, ⟨"maxL", 0⟩, ⟨"l", 0⟩, ⟨"m", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_skip_prob, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_inter_mode_probs, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_interp_filter_probs, parameters := [], locals := [⟨"j", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_is_inter_probs, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := frame_reference_mode, parameters := [], locals := [⟨"compoundReferenceAllowed", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := frame_reference_mode_probs, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_y_mode_probs, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_partition_probs, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := mv_probs, parameters := [], locals := [⟨"j", 0⟩, ⟨"i", 0⟩, ⟨"k", 0⟩], outer := [], gives := none, outputs := [] },
  { function := update_mv_prob, parameters := [{ name := "prob", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := setup_compound_reference_mode, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := decode_tiles, parameters := [{ name := "sz", levels := 0 }], locals := [⟨"tileCols", 0⟩, ⟨"tileRows", 0⟩, ⟨"tileRow", 0⟩, ⟨"tileCol", 0⟩, ⟨"lastTile", 0⟩], outer := [], gives := none, outputs := [] },
  { function := get_tile_offset, parameters := [{ name := "tileNum", levels := 0 }, { name := "mis", levels := 0 }, { name := "tileSzLog2", levels := 0 }], locals := [⟨"sbs", 0⟩, ⟨"offset", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := decode_tile, parameters := [], locals := [⟨"r", 0⟩, ⟨"c", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.decode_partition, parameters := [{ name := "r", levels := 0 }, { name := "c", levels := 0 }, { name := "bsize", levels := 0 }], locals := [⟨"num8x8", 0⟩, ⟨"halfBlock8x8", 0⟩, ⟨"hasRows", 0⟩, ⟨"hasCols", 0⟩, ⟨"subsize", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := decode_block, parameters := [{ name := "r", levels := 0 }, { name := "c", levels := 0 }, { name := "subsize", levels := 0 }], locals := [⟨"y", 0⟩, ⟨"x", 0⟩, ⟨"refList", 0⟩, ⟨"b", 0⟩], outer := [], gives := none, outputs := [] },
  { function := mode_info, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := intra_frame_mode_info, parameters := [], locals := [⟨"b", 0⟩, ⟨"num4x4w", 0⟩, ⟨"num4x4h", 0⟩, ⟨"idy", 0⟩, ⟨"idx", 0⟩, ⟨"y2", 0⟩, ⟨"x2", 0⟩], outer := [], gives := none, outputs := [] },
  { function := intra_segment_id, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := read_skip, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := seg_feature_active, parameters := [{ name := "feature", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := read_tx_size, parameters := [{ name := "allowSelect", levels := 0 }], locals := [⟨"maxTxSize", 0⟩], outer := [], gives := none, outputs := [] },
  { function := inter_frame_mode_info, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := inter_segment_id, parameters := [], locals := [⟨"predictedSegmentId", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_is_inter, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := get_segment_id, parameters := [], locals := [⟨"bw", 0⟩, ⟨"bh", 0⟩, ⟨"xmis", 0⟩, ⟨"ymis", 0⟩, ⟨"seg", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := intra_block_mode_info, parameters := [], locals := [⟨"b", 0⟩, ⟨"num4x4w", 0⟩, ⟨"num4x4h", 0⟩, ⟨"idy", 0⟩, ⟨"idx", 0⟩, ⟨"y2", 0⟩, ⟨"x2", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.inter_block_mode_info, parameters := [], locals := [⟨"j", 0⟩, ⟨"isCompound", 0⟩, ⟨"num4x4w", 0⟩, ⟨"num4x4h", 0⟩, ⟨"idy", 0⟩, ⟨"idx", 0⟩, ⟨"y2", 0⟩, ⟨"x2", 0⟩, ⟨"block", 0⟩, ⟨"refList", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_ref_frames, parameters := [], locals := [⟨"idx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := assign_mv, parameters := [{ name := "isCompound", levels := 0 }], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.read_mv, parameters := [{ name := "ref", levels := 0 }], locals := [⟨"diffMv", 1⟩, ⟨"comp", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_mv_component, parameters := [{ name := "comp", levels := 0 }], locals := [⟨"mag", 0⟩, ⟨"d", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := residual, parameters := [], locals := [⟨"bsize", 0⟩, ⟨"plane", 0⟩, ⟨"txSz", 0⟩, ⟨"step", 0⟩, ⟨"planeSz", 0⟩, ⟨"num4x4w", 0⟩, ⟨"num4x4h", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"baseX", 0⟩, ⟨"baseY", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩, ⟨"maxx", 0⟩, ⟨"maxy", 0⟩, ⟨"blockIdx", 0⟩, ⟨"startX", 0⟩, ⟨"startY", 0⟩, ⟨"nonzero", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := get_uv_tx_size, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := get_plane_block_size, parameters := [{ name := "subsize", levels := 0 }, { name := "plane", levels := 0 }], locals := [⟨"subx", 0⟩, ⟨"suby", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := tokens, parameters := [{ name := "plane", levels := 0 }, { name := "startX", levels := 0 }, { name := "startY", levels := 0 }, { name := "txSz", levels := 0 }, { name := "blockIdx", levels := 0 }], locals := [⟨"segEob", 0⟩, ⟨"scan", 1⟩, ⟨"checkEob", 0⟩, ⟨"c", 0⟩, ⟨"pos", 0⟩, ⟨"band", 0⟩, ⟨"coef", 0⟩, ⟨"nonzero", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := get_scan, parameters := [{ name := "plane", levels := 0 }, { name := "txSz", levels := 0 }, { name := "blockIdx", levels := 0 }], locals := [⟨"scan", 1⟩], outer := [], gives := some 1, outputs := [] },
  { function := read_coef, parameters := [{ name := "token", levels := 0 }], locals := [⟨"cat", 0⟩, ⟨"numExtra", 0⟩, ⟨"coef", 0⟩, ⟨"e", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := find_mv_refs, parameters := [{ name := "refFrame", levels := 0 }, { name := "block", levels := 0 }], locals := [⟨"differentRefFound", 0⟩, ⟨"contextCounter", 0⟩, ⟨"i", 0⟩, ⟨"candidateR", 0⟩, ⟨"candidateC", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := is_inside, parameters := [{ name := "candidateR", levels := 0 }, { name := "candidateC", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := clamp_mv_ref, parameters := [{ name := "i", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := clamp_mv_row, parameters := [{ name := "mvec", levels := 0 }, { name := "border", levels := 0 }], locals := [⟨"bh", 0⟩, ⟨"mbToTopEdge", 0⟩, ⟨"mbToBottomEdge", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := clamp_mv_col, parameters := [{ name := "mvec", levels := 0 }, { name := "border", levels := 0 }], locals := [⟨"bw", 0⟩, ⟨"mbToLeftEdge", 0⟩, ⟨"mbToRightEdge", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := add_mv_ref_list, parameters := [{ name := "refList", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := if_same_ref_frame_add_mv, parameters := [{ name := "candidateR", levels := 0 }, { name := "candidateC", levels := 0 }, { name := "refFrame", levels := 0 }, { name := "usePrev", levels := 0 }], locals := [⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := if_diff_ref_frame_add_mv, parameters := [{ name := "candidateR", levels := 0 }, { name := "candidateC", levels := 0 }, { name := "refFrame", levels := 0 }, { name := "usePrev", levels := 0 }], locals := [⟨"j", 0⟩, ⟨"mvsSame", 0⟩], outer := [], gives := none, outputs := [] },
  { function := scale_mv, parameters := [{ name := "refList", levels := 0 }, { name := "refFrame", levels := 0 }], locals := [⟨"candFrame", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := get_block_mv, parameters := [{ name := "candidateR", levels := 0 }, { name := "candidateC", levels := 0 }, { name := "refList", levels := 0 }, { name := "usePrev", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := get_sub_block_mv, parameters := [{ name := "candidateR", levels := 0 }, { name := "candidateC", levels := 0 }, { name := "refList", levels := 0 }, { name := "deltaCol", levels := 0 }, { name := "block", levels := 0 }], locals := [⟨"idx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := find_best_ref_mvs, parameters := [{ name := "refList", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"deltaRow", 0⟩, ⟨"deltaCol", 0⟩], outer := [], gives := none, outputs := [] },
  { function := use_mv_hp, parameters := [{ name := "deltaMv", levels := 1 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := append_sub8x8_mvs, parameters := [{ name := "block", levels := 0 }, { name := "refList", levels := 0 }], locals := [⟨"dst", 0⟩, ⟨"i", 0⟩, ⟨"sub8x8Mvs", 2⟩, ⟨"idx", 0⟩, ⟨"n", 0⟩], outer := [], gives := none, outputs := [] },
  { function := merge_probs, parameters := [{ name := "tree", levels := 1 }, { name := "i", levels := 0 }, { name := "probs", levels := 1, isReference := true }, { name := "counts", levels := 1 }, { name := "countSat", levels := 0 }, { name := "maxUpdateFactor", levels := 0 }], locals := [⟨"s", 0⟩, ⟨"leftCount", 0⟩, ⟨"r", 0⟩, ⟨"rightCount", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := adapt_probs, parameters := [{ name := "tree", levels := 1 }, { name := "probs", levels := 1, isReference := true }, { name := "counts", levels := 1 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := adapt_prob, parameters := [{ name := "prob", levels := 0 }, { name := "counts", levels := 1 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := round_mv_comp_q2, parameters := [{ name := "value", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := round_mv_comp_q4, parameters := [{ name := "value", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := brev, parameters := [{ name := "numBits", levels := 0 }, { name := "x", levels := 0 }], locals := [⟨"t", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := filter4_clamp, parameters := [{ name := "value", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := pareto, parameters := [{ name := "node", levels := 0 }, { name := "prob", levels := 0 }], locals := [⟨"x", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := superframe, parameters := [{ name := "sz", levels := 0 }], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := superframe_index, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := superframe_header, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := clear_above_context, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := clear_left_context, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := dc_q, parameters := [{ name := "b", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ac_q, parameters := [{ name := "b", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := get_qindex, parameters := [], locals := [⟨"data", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := get_dc_quant, parameters := [{ name := "plane", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := get_ac_quant, parameters := [{ name := "plane", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.B, parameters := [{ name := "a", levels := 0 }, { name := "b", levels := 0 }, { name := "angle", levels := 0 }, { name := "case3", levels := 0 }], locals := [⟨"w", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"exchanged", 0⟩], outer := [], gives := none, outputs := [] },
  { function := cos64, parameters := [{ name := "angle", levels := 0 }], locals := [⟨"angle2", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := sin64, parameters := [{ name := "angle", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.H, parameters := [{ name := "a", levels := 0 }, { name := "b", levels := 0 }, { name := "case2", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := SB, parameters := [{ name := "a", levels := 0 }, { name := "b", levels := 0 }, { name := "angle", levels := 0 }, { name := "case3", levels := 0 }], locals := [⟨"exchanged", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.SH, parameters := [{ name := "a", levels := 0 }, { name := "b", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := Clip3, parameters := [{ name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "z", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Clip1, parameters := [{ name := "x", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Round2, parameters := [{ name := "x", levels := 0 }, { name := "n", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.load_probs, parameters := [{ name := "ctx", levels := 0 }], locals := [⟨"keptTx", 3⟩, ⟨"keptSkip", 1⟩], outer := [], gives := none, outputs := [] },
  { function := load_probs2, parameters := [{ name := "ctx", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := setup_past_independence, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩], outer := [], gives := none, outputs := [] },
  { function := save_probs, parameters := [{ name := "ctx", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := merge_prob, parameters := [{ name := "preProb", levels := 0 }, { name := "ct0", levels := 0 }, { name := "ct1", levels := 0 }, { name := "countSat", levels := 0 }, { name := "maxUpdateFactor", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := is_superframe, parameters := [{ name := "sz", levels := 0 }], locals := [⟨"last", 0⟩, ⟨"i", 0⟩, ⟨"size", 0⟩, ⟨"first", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := process_8_1, parameters := [], locals := [⟨"row", 0⟩, ⟨"col", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_3, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_4, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_4_1, parameters := [{ name := "preProb", levels := 0 }, { name := "ct0", levels := 0 }, { name := "ct1", levels := 0 }, { name := "countSat", levels := 0 }, { name := "maxUpdateFactor", levels := 0 }], locals := [⟨"den", 0⟩, ⟨"prob", 0⟩, ⟨"count", 0⟩, ⟨"factor", 0⟩, ⟨"outProb", 0⟩], outer := [], gives := none, outputs := ["outProb"] },
  { function := process_8_4_2, parameters := [{ name := "tree", levels := 1 }, { name := "i", levels := 0 }, { name := "probs", levels := 1, isReference := true }, { name := "counts", levels := 1 }, { name := "countSat", levels := 0 }, { name := "maxUpdateFactor", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := process_8_4_3, parameters := [], locals := [⟨"updateFactor", 0⟩, ⟨"t", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"k", 0⟩, ⟨"maxL", 0⟩, ⟨"l", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_4_4, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_5, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_5_1, parameters := [{ name := "plane", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "haveLeft", levels := 0 }, { name := "haveAbove", levels := 0 }, { name := "notOnRight", levels := 0 }, { name := "txSz", levels := 0 }, { name := "blockIdx", levels := 0 }], locals := [⟨"mode", 0⟩, ⟨"log2Size", 0⟩, ⟨"size", 0⟩, ⟨"maxX", 0⟩, ⟨"maxY", 0⟩, ⟨"i", 0⟩, ⟨"aboveRow", 1⟩, ⟨"leftCol", 1⟩, ⟨"j", 0⟩, ⟨"pred", 2⟩, ⟨"sum", 0⟩, ⟨"k", 0⟩, ⟨"avg", 0⟩, ⟨"leftAvg", 0⟩, ⟨"aboveAvg", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_5_2, parameters := [{ name := "plane", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }, { name := "blockIdx", levels := 0 }], locals := [⟨"isCompound", 0⟩, ⟨"refList", 0⟩, ⟨"mv", 1⟩, ⟨"clampedMv", 1⟩, ⟨"startX", 0⟩, ⟨"startY", 0⟩, ⟨"stepX", 0⟩, ⟨"stepY", 0⟩, ⟨"preds", 3⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_5_2_1, parameters := [{ name := "plane", levels := 0 }, { name := "refList", levels := 0 }, { name := "blockIdx", levels := 0 }], locals := [⟨"mv", 1⟩, ⟨"comp", 0⟩], outer := [], gives := none, outputs := ["mv"] },
  { function := process_8_5_2_2, parameters := [{ name := "plane", levels := 0 }, { name := "mv", levels := 1 }], locals := [⟨"sx", 0⟩, ⟨"sy", 0⟩, ⟨"bh", 0⟩, ⟨"mbToTopEdge", 0⟩, ⟨"mbToBottomEdge", 0⟩, ⟨"bw", 0⟩, ⟨"mbToLeftEdge", 0⟩, ⟨"mbToRightEdge", 0⟩, ⟨"spelLeft", 0⟩, ⟨"spelRight", 0⟩, ⟨"spelTop", 0⟩, ⟨"spelBottom", 0⟩, ⟨"clampedMv", 1⟩], outer := [], gives := none, outputs := ["clampedMv"] },
  { function := Checked.process_8_5_2_3, parameters := [{ name := "plane", levels := 0 }, { name := "refList", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "clampedMv", levels := 1 }], locals := [⟨"refIdx", 0⟩, ⟨"xScale", 0⟩, ⟨"yScale", 0⟩, ⟨"baseX", 0⟩, ⟨"baseY", 0⟩, ⟨"lumaX", 0⟩, ⟨"lumaY", 0⟩, ⟨"fracX", 0⟩, ⟨"fracY", 0⟩, ⟨"dX", 0⟩, ⟨"dY", 0⟩, ⟨"stepX", 0⟩, ⟨"stepY", 0⟩, ⟨"startX", 0⟩, ⟨"startY", 0⟩], outer := [], gives := none, outputs := ["startX", "startY", "stepX", "stepY"] },
  { function := process_8_5_2_4, parameters := [{ name := "plane", levels := 0 }, { name := "refList", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "xStep", levels := 0 }, { name := "yStep", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"refIdx", 0⟩, ⟨"ref", 3⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"lastX", 0⟩, ⟨"lastY", 0⟩, ⟨"intermediateHeight", 0⟩, ⟨"r", 0⟩, ⟨"c", 0⟩, ⟨"s", 0⟩, ⟨"p", 0⟩, ⟨"t", 0⟩, ⟨"intermediate", 2⟩, ⟨"pred", 2⟩], outer := [], gives := none, outputs := ["pred"] },
  { function := process_8_6_2, parameters := [{ name := "plane", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "txSz", levels := 0 }], locals := [⟨"dqDenom", 0⟩, ⟨"n", 0⟩, ⟨"n0", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_7, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_8_7_1_2, parameters := [{ name := "n", levels := 0 }], locals := [⟨"copyT", 1⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_7_1_3, parameters := [{ name := "n", levels := 0 }], locals := [⟨"n0", 0⟩, ⟨"n1", 0⟩, ⟨"n2", 0⟩, ⟨"n3", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_7_1_4, parameters := [{ name := "n", levels := 0 }], locals := [⟨"n0", 0⟩, ⟨"n1", 0⟩, ⟨"copyT", 1⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_7_1_5, parameters := [{ name := "n", levels := 0 }], locals := [⟨"copyT", 1⟩, ⟨"a", 0⟩, ⟨"b", 0⟩, ⟨"c", 0⟩, ⟨"d", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.process_8_7_1_6, parameters := [], locals := [⟨"s0", 0⟩, ⟨"s1", 0⟩, ⟨"s2", 0⟩, ⟨"s3", 0⟩, ⟨"s4", 0⟩, ⟨"s5", 0⟩, ⟨"s6", 0⟩, ⟨"s7", 0⟩, ⟨"x0", 0⟩, ⟨"x1", 0⟩, ⟨"x2", 0⟩, ⟨"x3", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.process_8_7_1_7, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.process_8_7_1_8, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_7_1_9, parameters := [{ name := "n", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.process_8_7_1_10, parameters := [{ name := "shift", levels := 0 }], locals := [⟨"a", 0⟩, ⟨"c", 0⟩, ⟨"d", 0⟩, ⟨"b", 0⟩, ⟨"e", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.process_8_7_2, parameters := [{ name := "n", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"n0", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_8, parameters := [], locals := [⟨"top", 0⟩, ⟨"side", 0⟩, ⟨"k", 0⟩, ⟨"way", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_8_1, parameters := [], locals := [⟨"nShift", 0⟩, ⟨"lvlSeg", 0⟩, ⟨"ref", 0⟩, ⟨"mode", 0⟩, ⟨"intraLvl", 0⟩, ⟨"interLvl", 0⟩], outer := [], gives := none, outputs := ["LvlLookup"] },
  { function := process_8_8_2, parameters := [{ name := "plane", levels := 0 }, { name := "pass", levels := 0 }, { name := "row", levels := 0 }, { name := "col", levels := 0 }], locals := [⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"dx", 0⟩, ⟨"dy", 0⟩, ⟨"sub", 0⟩, ⟨"edgeLen", 0⟩, ⟨"edge", 0⟩, ⟨"i", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"loopCol", 0⟩, ⟨"loopRow", 0⟩, ⟨"txSz", 0⟩, ⟨"sbSize", 0⟩, ⟨"skip", 0⟩, ⟨"isIntra", 0⟩, ⟨"isBlockEdge", 0⟩, ⟨"isTxEdge", 0⟩, ⟨"is32Edge", 0⟩, ⟨"onScreen", 0⟩, ⟨"applyFilter", 0⟩, ⟨"filterSize", 0⟩, ⟨"lvl", 0⟩, ⟨"limit", 0⟩, ⟨"blimit", 0⟩, ⟨"thresh", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_8_3, parameters := [{ name := "txSz", levels := 0 }, { name := "is32Edge", levels := 0 }, { name := "pass", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "subX", levels := 0 }, { name := "subY", levels := 0 }], locals := [⟨"baseSize", 0⟩, ⟨"filterSize", 0⟩], outer := [], gives := none, outputs := ["filterSize"] },
  { function := process_8_8_4, parameters := [{ name := "loopRow", levels := 0 }, { name := "loopCol", levels := 0 }], locals := [⟨"segment", 0⟩, ⟨"ref", 0⟩, ⟨"mode", 0⟩, ⟨"modeType", 0⟩, ⟨"lvl", 0⟩, ⟨"shift", 0⟩, ⟨"limit", 0⟩, ⟨"blimit", 0⟩, ⟨"thresh", 0⟩], outer := [], gives := none, outputs := ["lvl", "limit", "blimit", "thresh"] },
  { function := process_8_8_5, parameters := [{ name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "plane", levels := 0 }, { name := "limit", levels := 0 }, { name := "blimit", levels := 0 }, { name := "thresh", levels := 0 }, { name := "dx", levels := 0 }, { name := "dy", levels := 0 }, { name := "filterSize", levels := 0 }], locals := [⟨"hevMask", 0⟩, ⟨"filterMask", 0⟩, ⟨"flatMask", 0⟩, ⟨"flatMask2", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_8_5_1, parameters := [{ name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "plane", levels := 0 }, { name := "limit", levels := 0 }, { name := "blimit", levels := 0 }, { name := "thresh", levels := 0 }, { name := "dx", levels := 0 }, { name := "dy", levels := 0 }, { name := "filterSize", levels := 0 }], locals := [⟨"q0", 0⟩, ⟨"q1", 0⟩, ⟨"q2", 0⟩, ⟨"q3", 0⟩, ⟨"q4", 0⟩, ⟨"q5", 0⟩, ⟨"q6", 0⟩, ⟨"q7", 0⟩, ⟨"p0", 0⟩, ⟨"p1", 0⟩, ⟨"p2", 0⟩, ⟨"p3", 0⟩, ⟨"p4", 0⟩, ⟨"p5", 0⟩, ⟨"p6", 0⟩, ⟨"p7", 0⟩, ⟨"hevMask", 0⟩, ⟨"threshBd", 0⟩, ⟨"limitBd", 0⟩, ⟨"blimitBd", 0⟩, ⟨"mask", 0⟩, ⟨"filterMask", 0⟩, ⟨"thresholdBd", 0⟩, ⟨"flatMask", 0⟩, ⟨"flatMask2", 0⟩], outer := [], gives := none, outputs := ["hevMask", "filterMask", "flatMask", "flatMask2"] },
  { function := process_8_8_5_2, parameters := [{ name := "hevMask", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "plane", levels := 0 }, { name := "limit", levels := 0 }, { name := "blimit", levels := 0 }, { name := "thresh", levels := 0 }, { name := "dx", levels := 0 }, { name := "dy", levels := 0 }], locals := [⟨"q0", 0⟩, ⟨"q1", 0⟩, ⟨"p0", 0⟩, ⟨"p1", 0⟩, ⟨"ps1", 0⟩, ⟨"ps0", 0⟩, ⟨"qs0", 0⟩, ⟨"qs1", 0⟩, ⟨"filter", 0⟩, ⟨"filter1", 0⟩, ⟨"filter2", 0⟩, ⟨"oq0", 0⟩, ⟨"op0", 0⟩, ⟨"oq1", 0⟩, ⟨"op1", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_8_5_3, parameters := [{ name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "plane", levels := 0 }, { name := "dx", levels := 0 }, { name := "dy", levels := 0 }, { name := "log2Size", levels := 0 }], locals := [⟨"n", 0⟩, ⟨"i", 0⟩, ⟨"t", 0⟩, ⟨"j", 0⟩, ⟨"p", 0⟩, ⟨"F", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_9, parameters := [], locals := [⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.process_8_10, parameters := [], locals := [⟨"i", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"plane", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩, ⟨"list", 0⟩, ⟨"comp", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_9_1, parameters := [{ name := "n", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := process_9_2, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.process_9_2_1, parameters := [{ name := "sz", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.process_9_2_2, parameters := [{ name := "p", levels := 0 }], locals := [⟨"split", 0⟩, ⟨"bool", 0⟩, ⟨"newBit", 0⟩], outer := [], gives := none, outputs := ["bool"] },
  { function := Checked.process_9_2_3, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_9_2_4, parameters := [{ name := "n", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S partition», parameters := [{ name := "bsize", levels := 0 }, { name := "num8x8", levels := 0 }, { name := "c", levels := 0 }, { name := "r", levels := 0 }, { name := "hasRows", levels := 0 }, { name := "hasCols", levels := 0 }], locals := [⟨"above", 0⟩, ⟨"left", 0⟩, ⟨"bsl", 0⟩, ⟨"boffset", 0⟩, ⟨"i", 0⟩, ⟨"ctx", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"node2", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S default_intra_mode», parameters := [{ name := "idy", levels := 0 }, { name := "idx", levels := 0 }], locals := [⟨"abovemode", 0⟩, ⟨"leftmode", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S default_uv_mode», parameters := [], locals := [⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S intra_mode», parameters := [], locals := [⟨"ctx", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S sub_intra_mode», parameters := [], locals := [⟨"ctx", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S uv_mode», parameters := [], locals := [⟨"ctx", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S segment_id», parameters := [], locals := [⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S skip», parameters := [], locals := [⟨"ctx", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S seg_id_predicted», parameters := [], locals := [⟨"ctx", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S is_inter», parameters := [], locals := [⟨"ctx", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S comp_mode», parameters := [], locals := [⟨"ctx", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S comp_ref», parameters := [], locals := [⟨"ctx", 0⟩, ⟨"vrfa", 0⟩, ⟨"vrfl", 0⟩, ⟨"vrfc", 0⟩, ⟨"rfs", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S single_ref_p1», parameters := [], locals := [⟨"ctx", 0⟩, ⟨"rfs", 0⟩, ⟨"crf1", 0⟩, ⟨"crf2", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S single_ref_p2», parameters := [], locals := [⟨"ctx", 0⟩, ⟨"rfs", 0⟩, ⟨"crf1", 0⟩, ⟨"crf2", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_sign», parameters := [{ name := "comp", levels := 0 }], locals := [⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_bit», parameters := [{ name := "comp", levels := 0 }, { name := "i", levels := 0 }], locals := [⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_class0_bit», parameters := [{ name := "comp", levels := 0 }], locals := [⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S more_coefs», parameters := [{ name := "c", levels := 0 }, { name := "txSz", levels := 0 }, { name := "pos", levels := 0 }, { name := "plane", levels := 0 }, { name := "startX", levels := 0 }, { name := "startY", levels := 0 }, { name := "band", levels := 0 }], locals := [⟨"nb", 1⟩, ⟨"n", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"a", 0⟩, ⟨"a2", 0⟩, ⟨"sx", 0⟩, ⟨"sy", 0⟩, ⟨"maxX", 0⟩, ⟨"maxY", 0⟩, ⟨"numpts", 0⟩, ⟨"x4", 0⟩, ⟨"y4", 0⟩, ⟨"above", 0⟩, ⟨"left", 0⟩, ⟨"ctx", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S tx_size», parameters := [{ name := "maxTxSize", levels := 0 }], locals := [⟨"above", 0⟩, ⟨"left", 0⟩, ⟨"ctx", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S inter_mode», parameters := [], locals := [⟨"ctx", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S interp_filter», parameters := [], locals := [⟨"leftInterp", 0⟩, ⟨"aboveInterp", 0⟩, ⟨"ctx", 0⟩, ⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_joint», parameters := [], locals := [⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_class», parameters := [{ name := "comp", levels := 0 }], locals := [⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_class0_fr», parameters := [{ name := "comp", levels := 0 }], locals := [⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_fr», parameters := [{ name := "comp", levels := 0 }], locals := [⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_class0_hp», parameters := [{ name := "comp", levels := 0 }], locals := [⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_hp», parameters := [{ name := "comp", levels := 0 }], locals := [⟨"n", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S token», parameters := [{ name := "c", levels := 0 }, { name := "txSz", levels := 0 }, { name := "pos", levels := 0 }, { name := "plane", levels := 0 }, { name := "startX", levels := 0 }, { name := "startY", levels := 0 }, { name := "band", levels := 0 }], locals := [⟨"nb", 1⟩, ⟨"n", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"a", 0⟩, ⟨"a2", 0⟩, ⟨"sx", 0⟩, ⟨"sy", 0⟩, ⟨"maxX", 0⟩, ⟨"maxY", 0⟩, ⟨"numpts", 0⟩, ⟨"x4", 0⟩, ⟨"y4", 0⟩, ⟨"above", 0⟩, ⟨"left", 0⟩, ⟨"ctx", 0⟩, ⟨"node", 0⟩, ⟨"syntax", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := Checked.is_signed, parameters := [{ name := "v", levels := 0 }, { name := "bits", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] }]

/-- The program, with what its text asks of a stream. -/
def checked : Program := { program with
  routines := checkedRoutines
  shared := [⟨"AboveIntra", 0⟩, ⟨"AboveNonzeroContext", 2⟩, ⟨"AbovePartitionContext", 1⟩, ⟨"AboveRefFrame", 1⟩, ⟨"AboveSegPredContext", 1⟩, ⟨"AboveSingle", 0⟩, ⟨"Area_coef_probs", 7⟩, ⟨"Area_comp_mode_prob", 2⟩, ⟨"Area_comp_ref_prob", 2⟩, ⟨"Area_inter_mode_probs", 3⟩, ⟨"Area_interp_filter_probs", 3⟩, ⟨"Area_is_inter_prob", 2⟩, ⟨"Area_mv_bits_prob", 3⟩, ⟨"Area_mv_class0_bit_prob", 2⟩, ⟨"Area_mv_class0_fr_probs", 4⟩, ⟨"Area_mv_class0_hp_prob", 2⟩, ⟨"Area_mv_class_probs", 3⟩, ⟨"Area_mv_fr_probs", 3⟩, ⟨"Area_mv_hp_prob", 2⟩, ⟨"Area_mv_joint_probs", 2⟩, ⟨"Area_mv_sign_prob", 2⟩, ⟨"Area_partition_probs", 3⟩, ⟨"Area_single_ref_prob", 3⟩, ⟨"Area_skip_prob", 2⟩, ⟨"Area_tx_probs", 4⟩, ⟨"Area_uv_mode_probs", 3⟩, ⟨"Area_y_mode_probs", 3⟩, ⟨"AvailL", 0⟩, ⟨"AvailU", 0⟩, ⟨"BestMv", 2⟩, ⟨"BitDepth", 0⟩, ⟨"BlockMvs", 3⟩, ⟨"BoolMaxBits", 0⟩, ⟨"BoolRange", 0⟩, ⟨"BoolValue", 0⟩, ⟨"CandidateFrame", 1⟩, ⟨"CandidateMv", 2⟩, ⟨"CompFixedRef", 0⟩, ⟨"CompVarRef", 1⟩, ⟨"CurrFrame", 3⟩, ⟨"Dequant", 2⟩, ⟨"EobTotal", 0⟩, ⟨"FeatureData", 2⟩, ⟨"FeatureEnabled", 2⟩, ⟨"FixRefIdx", 0⟩, ⟨"FrameHeight", 0⟩, ⟨"FrameIsIntra", 0⟩, ⟨"FrameStore", 4⟩, ⟨"FrameWidth", 0⟩, ⟨"Frame_Size", 0⟩, ⟨"InterpFilters", 2⟩, ⟨"Is_First_Size", 0⟩, ⟨"Is_Superframe", 0⟩, ⟨"LastFrameType", 0⟩, ⟨"LastHeight", 0⟩, ⟨"LastShowFrame", 0⟩, ⟨"LastWidth", 0⟩, ⟨"LeftIntra", 0⟩, ⟨"LeftNonzeroContext", 2⟩, ⟨"LeftPartitionContext", 1⟩, ⟨"LeftRefFrame", 1⟩, ⟨"LeftSegPredContext", 1⟩, ⟨"LeftSingle", 0⟩, ⟨"Lossless", 0⟩, ⟨"LvlLookup", 3⟩, ⟨"Marker", 0⟩, ⟨"MiCol", 0⟩, ⟨"MiColEnd", 0⟩, ⟨"MiColStart", 0⟩, ⟨"MiCols", 0⟩, ⟨"MiRow", 0⟩, ⟨"MiRowEnd", 0⟩, ⟨"MiRowStart", 0⟩, ⟨"MiRows", 0⟩, ⟨"MiSize", 0⟩, ⟨"MiSizes", 2⟩, ⟨"ModeContext", 1⟩, ⟨"Mv", 2⟩, ⟨"Mvs", 4⟩, ⟨"NearMv", 2⟩, ⟨"NearestMv", 2⟩, ⟨"NumFrames", 0⟩, ⟨"Padding_Start", 0⟩, ⟨"PrevMvs", 4⟩, ⟨"PrevRefFrames", 3⟩, ⟨"PrevSegmentIds", 2⟩, ⟨"Profile", 0⟩, ⟨"RefBitDepth", 1⟩, ⟨"RefFrameHeight", 1⟩, ⟨"RefFrameWidth", 1⟩, ⟨"RefFrames", 3⟩, ⟨"RefListMv", 2⟩, ⟨"RefMvCount", 0⟩, ⟨"RefSubsamplingX", 1⟩, ⟨"RefSubsamplingY", 1⟩, ⟨"Ref_Color_Space", 1⟩, ⟨"Ref_Profile", 1⟩, ⟨"S", 1⟩, ⟨"Sb64Cols", 0⟩, ⟨"Sb64Rows", 0⟩, ⟨"SegmentIds", 2⟩, ⟨"Skips", 2⟩, ⟨"SubModes", 3⟩, ⟨"SubMvs", 5⟩, ⟨"SzBytes", 0⟩, ⟨"T", 1⟩, ⟨"TokenCache", 1⟩, ⟨"Tokens", 1⟩, ⟨"TxSizes", 2⟩, ⟨"TxType", 0⟩, ⟨"UseHp", 0⟩, ⟨"UsePrevFrameMvs", 0⟩, ⟨"VarRefIdx", 0⟩, ⟨"YModes", 2⟩, ⟨"ZeroMv", 1⟩, ⟨"allow_high_precision_mv", 0⟩, ⟨"base_q_idx", 0⟩, ⟨"bit", 0⟩, ⟨"bits_to_read", 0⟩, ⟨"bytes_per_framesize_minus_1", 0⟩, ⟨"coef_bit", 0⟩, ⟨"coef_probs", 6⟩, ⟨"color_range", 0⟩, ⟨"color_space", 0⟩, ⟨"comp_mode", 0⟩, ⟨"comp_mode_prob", 1⟩, ⟨"comp_ref", 0⟩, ⟨"comp_ref_prob", 1⟩, ⟨"counts_comp_mode", 2⟩, ⟨"counts_comp_ref", 2⟩, ⟨"counts_inter_mode", 2⟩, ⟨"counts_interp_filter", 2⟩, ⟨"counts_intra_mode", 2⟩, ⟨"counts_is_inter", 2⟩, ⟨"counts_more_coefs", 6⟩, ⟨"counts_mv_bits", 3⟩, ⟨"counts_mv_class", 2⟩, ⟨"counts_mv_class0_bit", 2⟩, ⟨"counts_mv_class0_fr", 3⟩, ⟨"counts_mv_class0_hp", 2⟩, ⟨"counts_mv_fr", 2⟩, ⟨"counts_mv_hp", 2⟩, ⟨"counts_mv_joint", 1⟩, ⟨"counts_mv_sign", 2⟩, ⟨"counts_partition", 2⟩, ⟨"counts_single_ref", 3⟩, ⟨"counts_skip", 2⟩, ⟨"counts_token", 6⟩, ⟨"counts_tx_size", 3⟩, ⟨"counts_uv_mode", 2⟩, ⟨"default_intra_mode", 0⟩, ⟨"default_uv_mode", 0⟩, ⟨"delta_coded", 0⟩, ⟨"delta_q", 0⟩, ⟨"delta_q_uv_ac", 0⟩, ⟨"delta_q_uv_dc", 0⟩, ⟨"delta_q_y_dc", 0⟩, ⟨"error_resilient_mode", 0⟩, ⟨"feature_enabled", 0⟩, ⟨"feature_sign", 0⟩, ⟨"feature_value", 0⟩, ⟨"found_ref", 0⟩, ⟨"frame_context_idx", 0⟩, ⟨"frame_height_minus_1", 0⟩, ⟨"frame_marker", 0⟩, ⟨"frame_parallel_decoding_mode", 0⟩, ⟨"frame_sizes", 1⟩, ⟨"frame_sync_byte_0", 0⟩, ⟨"frame_sync_byte_1", 0⟩, ⟨"frame_sync_byte_2", 0⟩, ⟨"frame_to_show_map_idx", 0⟩, ⟨"frame_type", 0⟩, ⟨"frame_width_minus_1", 0⟩, ⟨"frames_in_superframe_minus_1", 0⟩, ⟨"header_size_in_bytes", 0⟩, ⟨"high_bit", 0⟩, ⟨"increment_tile_cols_log2", 0⟩, ⟨"increment_tile_rows_log2", 0⟩, ⟨"inter_mode", 0⟩, ⟨"inter_mode_probs", 2⟩, ⟨"interp_filter", 0⟩, ⟨"interp_filter_probs", 2⟩, ⟨"interpolation_filter", 0⟩, ⟨"intra_mode", 0⟩, ⟨"intra_only", 0⟩, ⟨"is_filter_switchable", 0⟩, ⟨"is_inter", 0⟩, ⟨"is_inter_prob", 1⟩, ⟨"loop_filter_delta_enabled", 0⟩, ⟨"loop_filter_delta_update", 0⟩, ⟨"loop_filter_level", 0⟩, ⟨"loop_filter_mode_deltas", 1⟩, ⟨"loop_filter_ref_deltas", 1⟩, ⟨"loop_filter_sharpness", 0⟩, ⟨"more_coefs", 0⟩, ⟨"mv_bit", 0⟩, ⟨"mv_bits_prob", 2⟩, ⟨"mv_class", 0⟩, ⟨"mv_class0_bit", 0⟩, ⟨"mv_class0_bit_prob", 1⟩, ⟨"mv_class0_fr", 0⟩, ⟨"mv_class0_fr_probs", 3⟩, ⟨"mv_class0_hp", 0⟩, ⟨"mv_class0_hp_prob", 1⟩, ⟨"mv_class_probs", 2⟩, ⟨"mv_fr", 0⟩, ⟨"mv_fr_probs", 2⟩, ⟨"mv_hp", 0⟩, ⟨"mv_hp_prob", 1⟩, ⟨"mv_joint", 0⟩, ⟨"mv_joint_probs", 1⟩, ⟨"mv_prob", 0⟩, ⟨"mv_ref_search", 2⟩, ⟨"mv_sign", 0⟩, ⟨"mv_sign_prob", 1⟩, ⟨"non_single_reference", 0⟩, ⟨"padding_bit", 0⟩, ⟨"partition", 0⟩, ⟨"partition_probs", 2⟩, ⟨"prob", 0⟩, ⟨"prob_coded", 0⟩, ⟨"profile_high_bit", 0⟩, ⟨"profile_low_bit", 0⟩, ⟨"raw_interpolation_filter", 0⟩, ⟨"ref_frame", 1⟩, ⟨"ref_frame_idx", 1⟩, ⟨"ref_frame_sign_bias", 1⟩, ⟨"reference_mode", 0⟩, ⟨"reference_select", 0⟩, ⟨"refresh_frame_context", 0⟩, ⟨"refresh_frame_flags", 0⟩, ⟨"render_and_frame_size_different", 0⟩, ⟨"render_height_minus_1", 0⟩, ⟨"render_width_minus_1", 0⟩, ⟨"reserved_zero", 0⟩, ⟨"reset_frame_context", 0⟩, ⟨"seg_id_predicted", 0⟩, ⟨"segment_id", 0⟩, ⟨"segmentation_abs_or_delta_update", 0⟩, ⟨"segmentation_enabled", 0⟩, ⟨"segmentation_pred_prob", 1⟩, ⟨"segmentation_temporal_update", 0⟩, ⟨"segmentation_tree_probs", 1⟩, ⟨"segmentation_update_data", 0⟩, ⟨"segmentation_update_map", 0⟩, ⟨"show_existing_frame", 0⟩, ⟨"show_frame", 0⟩, ⟨"sign", 0⟩, ⟨"sign_bit", 0⟩, ⟨"single_ref_p1", 0⟩, ⟨"single_ref_p2", 0⟩, ⟨"single_ref_prob", 2⟩, ⟨"skip", 0⟩, ⟨"skip_prob", 1⟩, ⟨"sub_exp_val", 0⟩, ⟨"sub_exp_val_minus_16", 0⟩, ⟨"sub_exp_val_minus_32", 0⟩, ⟨"sub_intra_mode", 0⟩, ⟨"sub_modes", 1⟩, ⟨"subsampling_x", 0⟩, ⟨"subsampling_y", 0⟩, ⟨"superframe_marker", 0⟩, ⟨"ten_or_twelve_bit", 0⟩, ⟨"tile_cols_log2", 0⟩, ⟨"tile_rows_log2", 0⟩, ⟨"tile_size", 0⟩, ⟨"token", 0⟩, ⟨"tx_mode", 0⟩, ⟨"tx_mode_select", 0⟩, ⟨"tx_probs", 3⟩, ⟨"tx_size", 0⟩, ⟨"update_mode_delta", 0⟩, ⟨"update_mv_prob", 0⟩, ⟨"update_prob", 0⟩, ⟨"update_probs", 0⟩, ⟨"update_ref_delta", 0⟩, ⟨"uv_mode", 0⟩, ⟨"uv_mode_probs", 2⟩, ⟨"v", 0⟩, ⟨"value", 0⟩, ⟨"y_mode", 0⟩, ⟨"y_mode_probs", 2⟩, ⟨"zero_bit", 0⟩]
  given := [("LastFrameType", 0), ("frame_type", 0), ("Is_First_Size", 1), ("LastWidth", 0), ("LastHeight", 0), ("LastShowFrame", 0), ("Frame_Size", 0), ("NumFrames", 0), ("SzBytes", 0), ("Is_Superframe", 0)] }

end Codecs.Vp9
