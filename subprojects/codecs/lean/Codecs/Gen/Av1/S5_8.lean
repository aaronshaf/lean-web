-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 5.8 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 5.8.1. -/
def metadata_obu : Function where
  name := "metadata_obu"
  «section» := "5.8.1"
  parameters := []
  body := [
    .read (.name "metadata_type") (some (.call "leb128" [])),
    .branch (.between .eq (.name "metadata_type") (.name "METADATA_TYPE_ITUT_T35"))
      (.step (.call "metadata_itut_t35" []))
      (.branch (.between .eq (.name "metadata_type") (.name "METADATA_TYPE_HDR_CLL"))
        (.step (.call "metadata_hdr_cll" []))
        (.branch (.between .eq (.name "metadata_type") (.name "METADATA_TYPE_HDR_MDCV"))
          (.step (.call "metadata_hdr_mdcv" []))
          (.branch (.between .eq (.name "metadata_type") (.name "METADATA_TYPE_SCALABILITY"))
            (.step (.call "metadata_scalability" []))
            (.branch (.between .eq (.name "metadata_type") (.name "METADATA_TYPE_TIMECODE"))
              (.step (.call "metadata_timecode" [])) .skip))))]

/-- Av1 5.8.2. -/
def metadata_itut_t35 : Function where
  name := "metadata_itut_t35"
  «section» := "5.8.2"
  parameters := []
  body := [
    .read (.name "itu_t_t35_country_code") (some (.call "f" [.num 8])),
    .branch (.between .eq (.name "itu_t_t35_country_code") (.num 255))
      (.block [
        .read (.name "itu_t_t35_country_code_extension_byte") (some (.call "f" [.num 8]))]) .skip,
    .read (.name "itu_t_t35_payload_bytes") none]

/-- Av1 5.8.3. -/
def metadata_hdr_cll : Function where
  name := "metadata_hdr_cll"
  «section» := "5.8.3"
  parameters := []
  body := [
    .read (.name "max_cll") (some (.call "f" [.num 16])),
    .read (.name "max_fall") (some (.call "f" [.num 16]))]

/-- Av1 5.8.4. -/
def metadata_hdr_mdcv : Function where
  name := "metadata_hdr_mdcv"
  «section» := "5.8.4"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .read (.at (.name "primary_chromaticity_x") (.name "i")) (some (.call "f" [.num 16])),
        .read (.at (.name "primary_chromaticity_y") (.name "i")) (some (.call "f" [.num 16]))]),
    .read (.name "white_point_chromaticity_x") (some (.call "f" [.num 16])),
    .read (.name "white_point_chromaticity_y") (some (.call "f" [.num 16])),
    .read (.name "luminance_max") (some (.call "f" [.num 32])),
    .read (.name "luminance_min") (some (.call "f" [.num 32]))]

/-- Av1 5.8.5. -/
def metadata_scalability : Function where
  name := "metadata_scalability"
  «section» := "5.8.5"
  parameters := []
  body := [
    .read (.name "scalability_mode_idc") (some (.call "f" [.num 8])),
    .branch (.between .eq (.name "scalability_mode_idc") (.name "SCALABILITY_SS"))
      (.step (.call "scalability_structure" [])) .skip]

/-- Av1 5.8.6. -/
def scalability_structure : Function where
  name := "scalability_structure"
  «section» := "5.8.6"
  parameters := []
  body := [
    .read (.name "spatial_layers_cnt_minus_1") (some (.call "f" [.num 2])),
    .read (.name "spatial_layer_dimensions_present_flag") (some (.call "f" [.num 1])),
    .read (.name "spatial_layer_description_present_flag") (some (.call "f" [.num 1])),
    .read (.name "temporal_group_description_present_flag") (some (.call "f" [.num 1])),
    .read (.name "scalability_structure_reserved_3bits") (some (.call "f" [.num 3])),
    .branch (.name "spatial_layer_dimensions_present_flag")
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.name "spatial_layers_cnt_minus_1")) (.step (.after (.name "i") true))
          (.block [
            .read (.at (.name "spatial_layer_max_width") (.name "i")) (some (.call "f" [.num 16])),
            .read (.at (.name "spatial_layer_max_height") (.name "i")) (some (.call "f" [.num 16]))])]) .skip,
    .branch (.name "spatial_layer_description_present_flag")
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.name "spatial_layers_cnt_minus_1")) (.step (.after (.name "i") true))
          (.read (.at (.name "spatial_layer_ref_id") (.name "i")) (some (.call "f" [.num 8])))]) .skip,
    .branch (.name "temporal_group_description_present_flag")
      (.block [
        .read (.name "temporal_group_size") (some (.call "f" [.num 8])),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "temporal_group_size")) (.step (.after (.name "i") true))
          (.block [
            .read (.at (.name "temporal_group_temporal_id") (.name "i")) (some (.call "f" [.num 3])),
            .read (.at (.name "temporal_group_temporal_switching_up_point_flag") (.name "i")) (some (.call "f" [.num 1])),
            .read (.at (.name "temporal_group_spatial_switching_up_point_flag") (.name "i")) (some (.call "f" [.num 1])),
            .read (.at (.name "temporal_group_ref_cnt") (.name "i")) (some (.call "f" [.num 3])),
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.at (.name "temporal_group_ref_cnt") (.name "i"))) (.step (.after (.name "j") true))
              (.block [
                .read (.at (.at (.name "temporal_group_ref_pic_diff") (.name "i")) (.name "j")) (some (.call "f" [.num 8]))])])]) .skip]

/-- Av1 5.8.7. -/
def metadata_timecode : Function where
  name := "metadata_timecode"
  «section» := "5.8.7"
  parameters := []
  body := [
    .read (.name "counting_type") (some (.call "f" [.num 5])),
    .read (.name "full_timestamp_flag") (some (.call "f" [.num 1])),
    .read (.name "discontinuity_flag") (some (.call "f" [.num 1])),
    .read (.name "cnt_dropped_flag") (some (.call "f" [.num 1])),
    .read (.name "n_frames") (some (.call "f" [.num 9])),
    .branch (.name "full_timestamp_flag")
      (.block [
        .read (.name "seconds_value") (some (.call "f" [.num 6])),
        .read (.name "minutes_value") (some (.call "f" [.num 6])),
        .read (.name "hours_value") (some (.call "f" [.num 5]))])
      (.block [
        .read (.name "seconds_flag") (some (.call "f" [.num 1])),
        .branch (.name "seconds_flag")
          (.block [
            .read (.name "seconds_value") (some (.call "f" [.num 6])),
            .read (.name "minutes_flag") (some (.call "f" [.num 1])),
            .branch (.name "minutes_flag")
              (.block [
                .read (.name "minutes_value") (some (.call "f" [.num 6])),
                .read (.name "hours_flag") (some (.call "f" [.num 1])),
                .branch (.name "hours_flag")
                  (.block [
                    .read (.name "hours_value") (some (.call "f" [.num 5]))]) .skip]) .skip]) .skip]),
    .read (.name "time_offset_length") (some (.call "f" [.num 5])),
    .branch (.between .gt (.name "time_offset_length") (.num 0))
      (.block [
        .read (.name "time_offset_value") (some (.call "f" [.name "time_offset_length"]))]) .skip]

end Codecs.Av1
