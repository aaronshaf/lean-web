-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section E.1 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 E.1.1. -/
def vui_parameters : Function where
  name := "vui_parameters"
  «section» := "E.1.1"
  parameters := []
  body := [
    .read (.name "aspect_ratio_info_present_flag") (some (.call "read_bits" [.num 1])),
    .branch (.name "aspect_ratio_info_present_flag")
      (.block [
        .read (.name "aspect_ratio_idc") (some (.call "read_bits" [.num 8])),
        .branch (.between .eq (.name "aspect_ratio_idc") (.name "Extended_SAR"))
          (.block [
            .read (.name "sar_width") (some (.call "read_bits" [.num 16])),
            .read (.name "sar_height") (some (.call "read_bits" [.num 16]))]) .skip]) .skip,
    .read (.name "overscan_info_present_flag") (some (.call "read_bits" [.num 1])),
    .branch (.name "overscan_info_present_flag")
      (.read (.name "overscan_appropriate_flag") (some (.call "read_bits" [.num 1]))) .skip,
    .read (.name "video_signal_type_present_flag") (some (.call "read_bits" [.num 1])),
    .branch (.name "video_signal_type_present_flag")
      (.block [
        .read (.name "video_format") (some (.call "read_bits" [.num 3])),
        .read (.name "video_full_range_flag") (some (.call "read_bits" [.num 1])),
        .read (.name "colour_description_present_flag") (some (.call "read_bits" [.num 1])),
        .branch (.name "colour_description_present_flag")
          (.block [
            .read (.name "colour_primaries") (some (.call "read_bits" [.num 8])),
            .read (.name "transfer_characteristics") (some (.call "read_bits" [.num 8])),
            .read (.name "matrix_coefficients") (some (.call "read_bits" [.num 8]))]) .skip]) .skip,
    .read (.name "chroma_loc_info_present_flag") (some (.call "read_bits" [.num 1])),
    .branch (.name "chroma_loc_info_present_flag")
      (.block [
        .read (.name "chroma_sample_loc_type_top_field") (some (.call "ue" [])),
        .read (.name "chroma_sample_loc_type_bottom_field") (some (.call "ue" []))]) .skip,
    .read (.name "timing_info_present_flag") (some (.call "read_bits" [.num 1])),
    .branch (.name "timing_info_present_flag")
      (.block [
        .read (.name "num_units_in_tick") (some (.call "read_bits" [.num 32])),
        .read (.name "time_scale") (some (.call "read_bits" [.num 32])),
        .read (.name "fixed_frame_rate_flag") (some (.call "read_bits" [.num 1]))]) .skip,
    .read (.name "nal_hrd_parameters_present_flag") (some (.call "read_bits" [.num 1])),
    .branch (.name "nal_hrd_parameters_present_flag")
      (.step (.call "hrd_parameters" [])) .skip,
    .read (.name "vcl_hrd_parameters_present_flag") (some (.call "read_bits" [.num 1])),
    .branch (.name "vcl_hrd_parameters_present_flag")
      (.step (.call "hrd_parameters" [])) .skip,
    .branch (.between .or (.name "nal_hrd_parameters_present_flag") (.name "vcl_hrd_parameters_present_flag"))
      (.read (.name "low_delay_hrd_flag") (some (.call "read_bits" [.num 1]))) .skip,
    .read (.name "pic_struct_present_flag") (some (.call "read_bits" [.num 1])),
    .read (.name "bitstream_restriction_flag") (some (.call "read_bits" [.num 1])),
    .branch (.name "bitstream_restriction_flag")
      (.block [
        .read (.name "motion_vectors_over_pic_boundaries_flag") (some (.call "read_bits" [.num 1])),
        .read (.name "max_bytes_per_pic_denom") (some (.call "ue" [])),
        .read (.name "max_bits_per_mb_denom") (some (.call "ue" [])),
        .read (.name "log2_max_mv_length_horizontal") (some (.call "ue" [])),
        .read (.name "log2_max_mv_length_vertical") (some (.call "ue" [])),
        .read (.name "max_num_reorder_frames") (some (.call "ue" [])),
        .read (.name "max_dec_frame_buffering") (some (.call "ue" []))]) .skip]

/-- H264 E.1.2. -/
def hrd_parameters : Function where
  name := "hrd_parameters"
  «section» := "E.1.2"
  parameters := []
  body := [
    .read (.name "cpb_cnt_minus1") (some (.call "ue" [])),
    .read (.name "bit_rate_scale") (some (.call "read_bits" [.num 4])),
    .read (.name "cpb_size_scale") (some (.call "read_bits" [.num 4])),
    .forLoop (.assign (.name "SchedSelIdx") .is (.num 0)) (.between .le (.name "SchedSelIdx") (.name "cpb_cnt_minus1")) (.step (.after (.name "SchedSelIdx") true))
      (.block [
        .read (.at (.name "bit_rate_value_minus1") (.name "SchedSelIdx")) (some (.call "ue" [])),
        .read (.at (.name "cpb_size_value_minus1") (.name "SchedSelIdx")) (some (.call "ue" [])),
        .read (.at (.name "cbr_flag") (.name "SchedSelIdx")) (some (.call "read_bits" [.num 1]))]),
    .read (.name "initial_cpb_removal_delay_length_minus1") (some (.call "read_bits" [.num 5])),
    .read (.name "cpb_removal_delay_length_minus1") (some (.call "read_bits" [.num 5])),
    .read (.name "dpb_output_delay_length_minus1") (some (.call "read_bits" [.num 5])),
    .read (.name "time_offset_length") (some (.call "read_bits" [.num 5]))]

end Codecs.H264
