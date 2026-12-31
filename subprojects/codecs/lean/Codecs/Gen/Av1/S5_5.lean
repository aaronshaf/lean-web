-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 5.5 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 5.5.1. -/
def sequence_header_obu : Function where
  name := "sequence_header_obu"
  «section» := "5.5.1"
  parameters := []
  body := [
    .read (.name "seq_profile") (some (.call "f" [.num 3])),
    .read (.name "still_picture") (some (.call "f" [.num 1])),
    .read (.name "reduced_still_picture_header") (some (.call "f" [.num 1])),
    .branch (.name "reduced_still_picture_header")
      (.block [
        .assign (.name "timing_info_present_flag") .is (.num 0),
        .assign (.name "decoder_model_info_present_flag") .is (.num 0),
        .assign (.name "initial_display_delay_present_flag") .is (.num 0),
        .assign (.name "operating_points_cnt_minus_1") .is (.num 0),
        .assign (.at (.name "operating_point_idc") (.num 0)) .is (.num 0),
        .read (.at (.name "seq_level_idx") (.num 0)) (some (.call "f" [.num 5])),
        .assign (.at (.name "seq_tier") (.num 0)) .is (.num 0),
        .assign (.at (.name "decoder_model_present_for_this_op") (.num 0)) .is (.num 0),
        .assign (.at (.name "initial_display_delay_present_for_this_op") (.num 0)) .is (.num 0)])
      (.block [
        .read (.name "timing_info_present_flag") (some (.call "f" [.num 1])),
        .branch (.name "timing_info_present_flag")
          (.block [
            .step (.call "timing_info" []),
            .read (.name "decoder_model_info_present_flag") (some (.call "f" [.num 1])),
            .branch (.name "decoder_model_info_present_flag")
              (.block [
                .step (.call "decoder_model_info" [])]) .skip])
          (.block [
            .assign (.name "decoder_model_info_present_flag") .is (.num 0)]),
        .read (.name "initial_display_delay_present_flag") (some (.call "f" [.num 1])),
        .read (.name "operating_points_cnt_minus_1") (some (.call "f" [.num 5])),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.name "operating_points_cnt_minus_1")) (.step (.after (.name "i") true))
          (.block [
            .read (.at (.name "operating_point_idc") (.name "i")) (some (.call "f" [.num 12])),
            .read (.at (.name "seq_level_idx") (.name "i")) (some (.call "f" [.num 5])),
            .branch (.between .gt (.at (.name "seq_level_idx") (.name "i")) (.num 7))
              (.block [
                .read (.at (.name "seq_tier") (.name "i")) (some (.call "f" [.num 1]))])
              (.block [
                .assign (.at (.name "seq_tier") (.name "i")) .is (.num 0)]),
            .branch (.name "decoder_model_info_present_flag")
              (.block [
                .read (.at (.name "decoder_model_present_for_this_op") (.name "i")) (some (.call "f" [.num 1])),
                .branch (.at (.name "decoder_model_present_for_this_op") (.name "i"))
                  (.block [
                    .step (.call "operating_parameters_info" [.name "i"])]) .skip])
              (.block [
                .assign (.at (.name "decoder_model_present_for_this_op") (.name "i")) .is (.num 0)]),
            .branch (.name "initial_display_delay_present_flag")
              (.block [
                .read (.at (.name "initial_display_delay_present_for_this_op") (.name "i")) (some (.call "f" [.num 1])),
                .branch (.at (.name "initial_display_delay_present_for_this_op") (.name "i"))
                  (.block [
                    .read (.at (.name "initial_display_delay_minus_1") (.name "i")) (some (.call "f" [.num 4]))]) .skip]) .skip])]),
    .assign (.name "operatingPoint") .is (.call "choose_operating_point" []),
    .assign (.name "OperatingPointIdc") .is (.at (.name "operating_point_idc") (.name "operatingPoint")),
    .read (.name "frame_width_bits_minus_1") (some (.call "f" [.num 4])),
    .read (.name "frame_height_bits_minus_1") (some (.call "f" [.num 4])),
    .assign (.name "n") .is (.between .plus (.name "frame_width_bits_minus_1") (.num 1)),
    .read (.name "max_frame_width_minus_1") (some (.call "f" [.name "n"])),
    .assign (.name "n") .is (.between .plus (.name "frame_height_bits_minus_1") (.num 1)),
    .read (.name "max_frame_height_minus_1") (some (.call "f" [.name "n"])),
    .branch (.name "reduced_still_picture_header")
      (.assign (.name "frame_id_numbers_present_flag") .is (.num 0))
      (.read (.name "frame_id_numbers_present_flag") (some (.call "f" [.num 1]))),
    .branch (.name "frame_id_numbers_present_flag")
      (.block [
        .read (.name "delta_frame_id_length_minus_2") (some (.call "f" [.num 4])),
        .read (.name "additional_frame_id_length_minus_1") (some (.call "f" [.num 3]))]) .skip,
    .read (.name "use_128x128_superblock") (some (.call "f" [.num 1])),
    .read (.name "enable_filter_intra") (some (.call "f" [.num 1])),
    .read (.name "enable_intra_edge_filter") (some (.call "f" [.num 1])),
    .branch (.name "reduced_still_picture_header")
      (.block [
        .assign (.name "enable_interintra_compound") .is (.num 0),
        .assign (.name "enable_masked_compound") .is (.num 0),
        .assign (.name "enable_warped_motion") .is (.num 0),
        .assign (.name "enable_dual_filter") .is (.num 0),
        .assign (.name "enable_order_hint") .is (.num 0),
        .assign (.name "enable_jnt_comp") .is (.num 0),
        .assign (.name "enable_ref_frame_mvs") .is (.num 0),
        .assign (.name "seq_force_screen_content_tools") .is (.name "SELECT_SCREEN_CONTENT_TOOLS"),
        .assign (.name "seq_force_integer_mv") .is (.name "SELECT_INTEGER_MV"),
        .assign (.name "OrderHintBits") .is (.num 0)])
      (.block [
        .read (.name "enable_interintra_compound") (some (.call "f" [.num 1])),
        .read (.name "enable_masked_compound") (some (.call "f" [.num 1])),
        .read (.name "enable_warped_motion") (some (.call "f" [.num 1])),
        .read (.name "enable_dual_filter") (some (.call "f" [.num 1])),
        .read (.name "enable_order_hint") (some (.call "f" [.num 1])),
        .branch (.name "enable_order_hint")
          (.block [
            .read (.name "enable_jnt_comp") (some (.call "f" [.num 1])),
            .read (.name "enable_ref_frame_mvs") (some (.call "f" [.num 1]))])
          (.block [
            .assign (.name "enable_jnt_comp") .is (.num 0),
            .assign (.name "enable_ref_frame_mvs") .is (.num 0)]),
        .read (.name "seq_choose_screen_content_tools") (some (.call "f" [.num 1])),
        .branch (.name "seq_choose_screen_content_tools")
          (.block [
            .assign (.name "seq_force_screen_content_tools") .is (.name "SELECT_SCREEN_CONTENT_TOOLS")])
          (.block [
            .read (.name "seq_force_screen_content_tools") (some (.call "f" [.num 1]))]),
        .branch (.between .gt (.name "seq_force_screen_content_tools") (.num 0))
          (.block [
            .read (.name "seq_choose_integer_mv") (some (.call "f" [.num 1])),
            .branch (.name "seq_choose_integer_mv")
              (.block [
                .assign (.name "seq_force_integer_mv") .is (.name "SELECT_INTEGER_MV")])
              (.block [
                .read (.name "seq_force_integer_mv") (some (.call "f" [.num 1]))])])
          (.block [
            .assign (.name "seq_force_integer_mv") .is (.name "SELECT_INTEGER_MV")]),
        .branch (.name "enable_order_hint")
          (.block [
            .read (.name "order_hint_bits_minus_1") (some (.call "f" [.num 3])),
            .assign (.name "OrderHintBits") .is (.between .plus (.name "order_hint_bits_minus_1") (.num 1))])
          (.block [
            .assign (.name "OrderHintBits") .is (.num 0)])]),
    .read (.name "enable_superres") (some (.call "f" [.num 1])),
    .read (.name "enable_cdef") (some (.call "f" [.num 1])),
    .read (.name "enable_restoration") (some (.call "f" [.num 1])),
    .step (.call "color_config" []),
    .read (.name "film_grain_params_present") (some (.call "f" [.num 1]))]

/-- Av1 5.5.2. -/
def color_config : Function where
  name := "color_config"
  «section» := "5.5.2"
  parameters := []
  body := [
    .read (.name "high_bitdepth") (some (.call "f" [.num 1])),
    .branch (.between .and (.between .eq (.name "seq_profile") (.num 2)) (.name "high_bitdepth"))
      (.block [
        .read (.name "twelve_bit") (some (.call "f" [.num 1])),
        .assign (.name "BitDepth") .is (.choice (.name "twelve_bit") (.num 12) (.num 10))])
      (.branch (.between .le (.name "seq_profile") (.num 2))
        (.block [
          .assign (.name "BitDepth") .is (.choice (.name "high_bitdepth") (.num 10) (.num 8))]) .skip),
    .branch (.between .eq (.name "seq_profile") (.num 1))
      (.block [
        .assign (.name "mono_chrome") .is (.num 0)])
      (.block [
        .read (.name "mono_chrome") (some (.call "f" [.num 1]))]),
    .assign (.name "NumPlanes") .is (.choice (.name "mono_chrome") (.num 1) (.num 3)),
    .read (.name "color_description_present_flag") (some (.call "f" [.num 1])),
    .branch (.name "color_description_present_flag")
      (.block [
        .read (.name "color_primaries") (some (.call "f" [.num 8])),
        .read (.name "transfer_characteristics") (some (.call "f" [.num 8])),
        .read (.name "matrix_coefficients") (some (.call "f" [.num 8]))])
      (.block [
        .assign (.name "color_primaries") .is (.name "CP_UNSPECIFIED"),
        .assign (.name "transfer_characteristics") .is (.name "TC_UNSPECIFIED"),
        .assign (.name "matrix_coefficients") .is (.name "MC_UNSPECIFIED")]),
    .branch (.name "mono_chrome")
      (.block [
        .read (.name "color_range") (some (.call "f" [.num 1])),
        .assign (.name "subsampling_x") .is (.num 1),
        .assign (.name "subsampling_y") .is (.num 1),
        .assign (.name "chroma_sample_position") .is (.name "CSP_UNKNOWN"),
        .assign (.name "separate_uv_delta_q") .is (.num 0),
        .give none])
      (.branch (.between .and (.between .and (.between .eq (.name "color_primaries") (.name "CP_BT_709")) (.between .eq (.name "transfer_characteristics") (.name "TC_SRGB"))) (.between .eq (.name "matrix_coefficients") (.name "MC_IDENTITY")))
        (.block [
          .assign (.name "color_range") .is (.num 1),
          .assign (.name "subsampling_x") .is (.num 0),
          .assign (.name "subsampling_y") .is (.num 0)])
        (.block [
          .read (.name "color_range") (some (.call "f" [.num 1])),
          .branch (.between .eq (.name "seq_profile") (.num 0))
            (.block [
              .assign (.name "subsampling_x") .is (.num 1),
              .assign (.name "subsampling_y") .is (.num 1)])
            (.branch (.between .eq (.name "seq_profile") (.num 1))
              (.block [
                .assign (.name "subsampling_x") .is (.num 0),
                .assign (.name "subsampling_y") .is (.num 0)])
              (.block [
                .branch (.between .eq (.name "BitDepth") (.num 12))
                  (.block [
                    .read (.name "subsampling_x") (some (.call "f" [.num 1])),
                    .branch (.name "subsampling_x")
                      (.read (.name "subsampling_y") (some (.call "f" [.num 1])))
                      (.assign (.name "subsampling_y") .is (.num 0))])
                  (.block [
                    .assign (.name "subsampling_x") .is (.num 1),
                    .assign (.name "subsampling_y") .is (.num 0)])])),
          .branch (.between .and (.name "subsampling_x") (.name "subsampling_y"))
            (.block [
              .read (.name "chroma_sample_position") (some (.call "f" [.num 2]))]) .skip])),
    .read (.name "separate_uv_delta_q") (some (.call "f" [.num 1]))]

/-- Av1 5.5.3. -/
def timing_info : Function where
  name := "timing_info"
  «section» := "5.5.3"
  parameters := []
  body := [
    .read (.name "num_units_in_display_tick") (some (.call "f" [.num 32])),
    .read (.name "time_scale") (some (.call "f" [.num 32])),
    .read (.name "equal_picture_interval") (some (.call "f" [.num 1])),
    .branch (.name "equal_picture_interval")
      (.read (.name "num_ticks_per_picture_minus_1") (some (.call "uvlc" []))) .skip]

/-- Av1 5.5.4. -/
def decoder_model_info : Function where
  name := "decoder_model_info"
  «section» := "5.5.4"
  parameters := []
  body := [
    .read (.name "buffer_delay_length_minus_1") (some (.call "f" [.num 5])),
    .read (.name "num_units_in_decoding_tick") (some (.call "f" [.num 32])),
    .read (.name "buffer_removal_time_length_minus_1") (some (.call "f" [.num 5])),
    .read (.name "frame_presentation_time_length_minus_1") (some (.call "f" [.num 5]))]

/-- Av1 5.5.5. -/
def operating_parameters_info : Function where
  name := "operating_parameters_info"
  «section» := "5.5.5"
  parameters := ["op"]
  body := [
    .assign (.name "n") .is (.between .plus (.name "buffer_delay_length_minus_1") (.num 1)),
    .read (.at (.name "decoder_buffer_delay") (.name "op")) (some (.call "f" [.name "n"])),
    .read (.at (.name "encoder_buffer_delay") (.name "op")) (some (.call "f" [.name "n"])),
    .read (.at (.name "low_delay_mode_flag") (.name "op")) (some (.call "f" [.num 1]))]

end Codecs.Av1
