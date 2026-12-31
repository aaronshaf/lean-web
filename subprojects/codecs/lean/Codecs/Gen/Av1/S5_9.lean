-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 5.9 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 5.9.1. -/
def frame_header_obu : Function where
  name := "frame_header_obu"
  «section» := "5.9.1"
  parameters := []
  body := [
    .branch (.between .eq (.name "SeenFrameHeader") (.num 1))
      (.block [
        .step (.call "frame_header_copy" [])])
      (.block [
        .assign (.name "SeenFrameHeader") .is (.num 1),
        .step (.call "uncompressed_header" []),
        .branch (.name "show_existing_frame")
          (.block [
            .step (.call "decode_frame_wrapup" []),
            .assign (.name "SeenFrameHeader") .is (.num 0)])
          (.block [
            .assign (.name "TileNum") .is (.num 0),
            .assign (.name "SeenFrameHeader") .is (.num 1)])])]

/-- Av1 5.9.2. -/
def uncompressed_header : Function where
  name := "uncompressed_header"
  «section» := "5.9.2"
  parameters := []
  body := [
    .branch (.name "frame_id_numbers_present_flag")
      (.block [
        .assign (.name "idLen") .is (.paren (.between .plus (.between .plus (.name "additional_frame_id_length_minus_1") (.name "delta_frame_id_length_minus_2")) (.num 3)))]) .skip,
    .assign (.name "allFrames") .is (.between .minus (.paren (.between .left (.num 1) (.name "NUM_REF_FRAMES"))) (.num 1)),
    .branch (.name "reduced_still_picture_header")
      (.block [
        .assign (.name "show_existing_frame") .is (.num 0),
        .assign (.name "frame_type") .is (.name "KEY_FRAME"),
        .assign (.name "FrameIsIntra") .is (.num 1),
        .assign (.name "show_frame") .is (.num 1),
        .assign (.name "showable_frame") .is (.num 0)])
      (.block [
        .read (.name "show_existing_frame") (some (.call "f" [.num 1])),
        .branch (.between .eq (.name "show_existing_frame") (.num 1))
          (.block [
            .read (.name "frame_to_show_map_idx") (some (.call "f" [.num 3])),
            .branch (.between .and (.name "decoder_model_info_present_flag") (.before .not (.name "equal_picture_interval")))
              (.block [
                .step (.call "temporal_point_info" [])]) .skip,
            .assign (.name "refresh_frame_flags") .is (.num 0),
            .branch (.name "frame_id_numbers_present_flag")
              (.block [
                .read (.name "display_frame_id") (some (.call "f" [.name "idLen"]))]) .skip,
            .assign (.name "frame_type") .is (.at (.name "RefFrameType") (.name "frame_to_show_map_idx")),
            .branch (.between .eq (.name "frame_type") (.name "KEY_FRAME"))
              (.block [
                .assign (.name "refresh_frame_flags") .is (.name "allFrames")]) .skip,
            .branch (.name "film_grain_params_present")
              (.block [
                .step (.call "load_grain_params" [.name "frame_to_show_map_idx"])]) .skip,
            .give none]) .skip,
        .read (.name "frame_type") (some (.call "f" [.num 2])),
        .assign (.name "FrameIsIntra") .is (.paren (.between .or (.between .eq (.name "frame_type") (.name "INTRA_ONLY_FRAME")) (.between .eq (.name "frame_type") (.name "KEY_FRAME")))),
        .read (.name "show_frame") (some (.call "f" [.num 1])),
        .branch (.between .and (.between .and (.name "show_frame") (.name "decoder_model_info_present_flag")) (.before .not (.name "equal_picture_interval")))
          (.block [
            .step (.call "temporal_point_info" [])]) .skip,
        .branch (.name "show_frame")
          (.block [
            .assign (.name "showable_frame") .is (.between .ne (.name "frame_type") (.name "KEY_FRAME"))])
          (.block [
            .read (.name "showable_frame") (some (.call "f" [.num 1]))]),
        .branch (.between .or (.between .eq (.name "frame_type") (.name "SWITCH_FRAME")) (.paren (.between .and (.between .eq (.name "frame_type") (.name "KEY_FRAME")) (.name "show_frame"))))
          (.assign (.name "error_resilient_mode") .is (.num 1))
          (.read (.name "error_resilient_mode") (some (.call "f" [.num 1])))]),
    .branch (.between .and (.between .eq (.name "frame_type") (.name "KEY_FRAME")) (.name "show_frame"))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.name "RefValid") (.name "i")) .is (.num 0),
            .assign (.at (.name "RefOrderHint") (.name "i")) .is (.num 0)]),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.name "OrderHints") (.between .plus (.name "LAST_FRAME") (.name "i"))) .is (.num 0)])]) .skip,
    .read (.name "disable_cdf_update") (some (.call "f" [.num 1])),
    .branch (.between .eq (.name "seq_force_screen_content_tools") (.name "SELECT_SCREEN_CONTENT_TOOLS"))
      (.block [
        .read (.name "allow_screen_content_tools") (some (.call "f" [.num 1]))])
      (.block [
        .assign (.name "allow_screen_content_tools") .is (.name "seq_force_screen_content_tools")]),
    .branch (.name "allow_screen_content_tools")
      (.block [
        .branch (.between .eq (.name "seq_force_integer_mv") (.name "SELECT_INTEGER_MV"))
          (.block [
            .read (.name "force_integer_mv") (some (.call "f" [.num 1]))])
          (.block [
            .assign (.name "force_integer_mv") .is (.name "seq_force_integer_mv")])])
      (.block [
        .assign (.name "force_integer_mv") .is (.num 0)]),
    .branch (.name "FrameIsIntra")
      (.block [
        .assign (.name "force_integer_mv") .is (.num 1)]) .skip,
    .branch (.name "frame_id_numbers_present_flag")
      (.block [
        .assign (.name "PrevFrameID") .is (.name "current_frame_id"),
        .read (.name "current_frame_id") (some (.call "f" [.name "idLen"])),
        .step (.call "mark_ref_frames" [.name "idLen"])])
      (.block [
        .assign (.name "current_frame_id") .is (.num 0)]),
    .branch (.between .eq (.name "frame_type") (.name "SWITCH_FRAME"))
      (.assign (.name "frame_size_override_flag") .is (.num 1))
      (.branch (.name "reduced_still_picture_header")
        (.assign (.name "frame_size_override_flag") .is (.num 0))
        (.read (.name "frame_size_override_flag") (some (.call "f" [.num 1])))),
    .read (.name "order_hint") (some (.call "f" [.name "OrderHintBits"])),
    .assign (.name "OrderHint") .is (.name "order_hint"),
    .branch (.between .or (.name "FrameIsIntra") (.name "error_resilient_mode"))
      (.block [
        .assign (.name "primary_ref_frame") .is (.name "PRIMARY_REF_NONE")])
      (.block [
        .read (.name "primary_ref_frame") (some (.call "f" [.num 3]))]),
    .branch (.name "decoder_model_info_present_flag")
      (.block [
        .read (.name "buffer_removal_time_present_flag") (some (.call "f" [.num 1])),
        .branch (.name "buffer_removal_time_present_flag")
          (.block [
            .forLoop (.assign (.name "opNum") .is (.num 0)) (.between .le (.name "opNum") (.name "operating_points_cnt_minus_1")) (.step (.after (.name "opNum") true))
              (.block [
                .branch (.at (.name "decoder_model_present_for_this_op") (.name "opNum"))
                  (.block [
                    .assign (.name "opPtIdc") .is (.at (.name "operating_point_idc") (.name "opNum")),
                    .assign (.name "inTemporalLayer") .is (.between .bitAnd (.paren (.between .right (.name "opPtIdc") (.name "temporal_id"))) (.num 1)),
                    .assign (.name "inSpatialLayer") .is (.between .bitAnd (.paren (.between .right (.name "opPtIdc") (.paren (.between .plus (.name "spatial_id") (.num 8))))) (.num 1)),
                    .branch (.between .or (.between .eq (.name "opPtIdc") (.num 0)) (.paren (.between .and (.name "inTemporalLayer") (.name "inSpatialLayer"))))
                      (.block [
                        .assign (.name "n") .is (.between .plus (.name "buffer_removal_time_length_minus_1") (.num 1)),
                        .read (.at (.name "buffer_removal_time") (.name "opNum")) (some (.call "f" [.name "n"]))]) .skip]) .skip])]) .skip]) .skip,
    .assign (.name "allow_high_precision_mv") .is (.num 0),
    .assign (.name "use_ref_frame_mvs") .is (.num 0),
    .assign (.name "allow_intrabc") .is (.num 0),
    .branch (.between .or (.between .eq (.name "frame_type") (.name "SWITCH_FRAME")) (.paren (.between .and (.between .eq (.name "frame_type") (.name "KEY_FRAME")) (.name "show_frame"))))
      (.block [
        .assign (.name "refresh_frame_flags") .is (.name "allFrames")])
      (.block [
        .read (.name "refresh_frame_flags") (some (.call "f" [.num 8]))]),
    .branch (.between .or (.before .not (.name "FrameIsIntra")) (.between .ne (.name "refresh_frame_flags") (.name "allFrames")))
      (.block [
        .branch (.between .and (.name "error_resilient_mode") (.name "enable_order_hint"))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
              (.block [
                .read (.at (.name "ref_order_hint") (.name "i")) (some (.call "f" [.name "OrderHintBits"])),
                .branch (.between .ne (.at (.name "ref_order_hint") (.name "i")) (.at (.name "RefOrderHint") (.name "i")))
                  (.block [
                    .assign (.at (.name "RefValid") (.name "i")) .is (.num 0)]) .skip])]) .skip]) .skip,
    .branch (.name "FrameIsIntra")
      (.block [
        .step (.call "frame_size" []),
        .step (.call "render_size" []),
        .branch (.between .and (.name "allow_screen_content_tools") (.between .eq (.name "UpscaledWidth") (.name "FrameWidth")))
          (.block [
            .read (.name "allow_intrabc") (some (.call "f" [.num 1]))]) .skip])
      (.block [
        .branch (.before .not (.name "enable_order_hint"))
          (.block [
            .assign (.name "frame_refs_short_signaling") .is (.num 0)])
          (.block [
            .read (.name "frame_refs_short_signaling") (some (.call "f" [.num 1])),
            .branch (.name "frame_refs_short_signaling")
              (.block [
                .read (.name "last_frame_idx") (some (.call "f" [.num 3])),
                .read (.name "gold_frame_idx") (some (.call "f" [.num 3])),
                .step (.call "set_frame_refs" [])]) .skip]),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
          (.block [
            .branch (.before .not (.name "frame_refs_short_signaling"))
              (.read (.at (.name "ref_frame_idx") (.name "i")) (some (.call "f" [.num 3]))) .skip,
            .branch (.name "frame_id_numbers_present_flag")
              (.block [
                .assign (.name "n") .is (.between .plus (.name "delta_frame_id_length_minus_2") (.num 2)),
                .read (.name "delta_frame_id_minus_1") (some (.call "f" [.name "n"])),
                .assign (.name "DeltaFrameId") .is (.between .plus (.name "delta_frame_id_minus_1") (.num 1)),
                .assign (.at (.name "expectedFrameId") (.name "i")) .is (.paren (.between .mod (.paren (.between .minus (.between .plus (.name "current_frame_id") (.paren (.between .left (.num 1) (.name "idLen")))) (.name "DeltaFrameId"))) (.paren (.between .left (.num 1) (.name "idLen")))))]) .skip]),
        .branch (.between .and (.name "frame_size_override_flag") (.before .not (.name "error_resilient_mode")))
          (.block [
            .step (.call "frame_size_with_refs" [])])
          (.block [
            .step (.call "frame_size" []),
            .step (.call "render_size" [])]),
        .branch (.name "force_integer_mv")
          (.block [
            .assign (.name "allow_high_precision_mv") .is (.num 0)])
          (.block [
            .read (.name "allow_high_precision_mv") (some (.call "f" [.num 1]))]),
        .step (.call "read_interpolation_filter" []),
        .read (.name "is_motion_mode_switchable") (some (.call "f" [.num 1])),
        .branch (.between .or (.name "error_resilient_mode") (.before .not (.name "enable_ref_frame_mvs")))
          (.block [
            .assign (.name "use_ref_frame_mvs") .is (.num 0)])
          (.block [
            .read (.name "use_ref_frame_mvs") (some (.call "f" [.num 1]))]),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
          (.block [
            .assign (.name "refFrame") .is (.between .plus (.name "LAST_FRAME") (.name "i")),
            .assign (.name "hint") .is (.at (.name "RefOrderHint") (.at (.name "ref_frame_idx") (.name "i"))),
            .assign (.at (.name "OrderHints") (.name "refFrame")) .is (.name "hint"),
            .branch (.before .not (.name "enable_order_hint"))
              (.block [
                .assign (.at (.name "RefFrameSignBias") (.name "refFrame")) .is (.num 0)])
              (.block [
                .assign (.at (.name "RefFrameSignBias") (.name "refFrame")) .is (.between .gt (.call "get_relative_dist" [.name "hint", .name "OrderHint"]) (.num 0))])])]),
    .branch (.between .or (.name "reduced_still_picture_header") (.name "disable_cdf_update"))
      (.assign (.name "disable_frame_end_update_cdf") .is (.num 1))
      (.read (.name "disable_frame_end_update_cdf") (some (.call "f" [.num 1]))),
    .branch (.between .eq (.name "primary_ref_frame") (.name "PRIMARY_REF_NONE"))
      (.block [
        .step (.call "init_non_coeff_cdfs" []),
        .step (.call "setup_past_independence" [])])
      (.block [
        .step (.call "load_cdfs" [.at (.name "ref_frame_idx") (.name "primary_ref_frame")]),
        .step (.call "load_previous" [])]),
    .branch (.between .eq (.name "use_ref_frame_mvs") (.num 1))
      (.step (.call "motion_field_estimation" [])) .skip,
    .step (.call "tile_info" []),
    .step (.call "quantization_params" []),
    .step (.call "segmentation_params" []),
    .step (.call "delta_q_params" []),
    .step (.call "delta_lf_params" []),
    .branch (.between .eq (.name "primary_ref_frame") (.name "PRIMARY_REF_NONE"))
      (.block [
        .step (.call "init_coeff_cdfs" [])])
      (.block [
        .step (.call "load_previous_segment_ids" [])]),
    .assign (.name "CodedLossless") .is (.num 1),
    .forLoop (.assign (.name "segmentId") .is (.num 0)) (.between .lt (.name "segmentId") (.name "MAX_SEGMENTS")) (.step (.after (.name "segmentId") true))
      (.block [
        .assign (.name "qindex") .is (.call "get_qindex" [.num 1, .name "segmentId"]),
        .assign (.at (.name "LosslessArray") (.name "segmentId")) .is (.between .and (.between .and (.between .and (.between .and (.between .and (.between .eq (.name "qindex") (.num 0)) (.between .eq (.name "DeltaQYDc") (.num 0))) (.between .eq (.name "DeltaQUAc") (.num 0))) (.between .eq (.name "DeltaQUDc") (.num 0))) (.between .eq (.name "DeltaQVAc") (.num 0))) (.between .eq (.name "DeltaQVDc") (.num 0))),
        .branch (.before .not (.at (.name "LosslessArray") (.name "segmentId")))
          (.assign (.name "CodedLossless") .is (.num 0)) .skip,
        .branch (.name "using_qmatrix")
          (.block [
            .branch (.at (.name "LosslessArray") (.name "segmentId"))
              (.block [
                .assign (.at (.at (.name "SegQMLevel") (.num 0)) (.name "segmentId")) .is (.num 15),
                .assign (.at (.at (.name "SegQMLevel") (.num 1)) (.name "segmentId")) .is (.num 15),
                .assign (.at (.at (.name "SegQMLevel") (.num 2)) (.name "segmentId")) .is (.num 15)])
              (.block [
                .assign (.at (.at (.name "SegQMLevel") (.num 0)) (.name "segmentId")) .is (.name "qm_y"),
                .assign (.at (.at (.name "SegQMLevel") (.num 1)) (.name "segmentId")) .is (.name "qm_u"),
                .assign (.at (.at (.name "SegQMLevel") (.num 2)) (.name "segmentId")) .is (.name "qm_v")])]) .skip]),
    .assign (.name "AllLossless") .is (.between .and (.name "CodedLossless") (.paren (.between .eq (.name "FrameWidth") (.name "UpscaledWidth")))),
    .step (.call "loop_filter_params" []),
    .step (.call "cdef_params" []),
    .step (.call "lr_params" []),
    .step (.call "read_tx_mode" []),
    .step (.call "frame_reference_mode" []),
    .step (.call "skip_mode_params" []),
    .branch (.between .or (.between .or (.name "FrameIsIntra") (.name "error_resilient_mode")) (.before .not (.name "enable_warped_motion")))
      (.assign (.name "allow_warped_motion") .is (.num 0))
      (.read (.name "allow_warped_motion") (some (.call "f" [.num 1]))),
    .read (.name "reduced_tx_set") (some (.call "f" [.num 1])),
    .step (.call "global_motion_params" []),
    .step (.call "film_grain_params" [])]

/-- Av1 5.9.3. -/
def get_relative_dist : Function where
  name := "get_relative_dist"
  «section» := "5.9.3"
  parameters := ["a", "b"]
  body := [
    .branch (.before .not (.name "enable_order_hint"))
      (.give (some (.num 0))) .skip,
    .assign (.name "diff") .is (.between .minus (.name "a") (.name "b")),
    .assign (.name "m") .is (.between .left (.num 1) (.paren (.between .minus (.name "OrderHintBits") (.num 1)))),
    .assign (.name "diff") .is (.between .minus (.paren (.between .bitAnd (.name "diff") (.paren (.between .minus (.name "m") (.num 1))))) (.paren (.between .bitAnd (.name "diff") (.name "m")))),
    .give (some (.name "diff"))]

/-- Av1 5.9.4. -/
def mark_ref_frames : Function where
  name := "mark_ref_frames"
  «section» := "5.9.4"
  parameters := ["idLen"]
  body := [
    .assign (.name "diffLen") .is (.between .plus (.name "delta_frame_id_length_minus_2") (.num 2)),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .gt (.name "current_frame_id") (.paren (.between .left (.num 1) (.name "diffLen"))))
          (.block [
            .branch (.between .or (.between .gt (.at (.name "RefFrameId") (.name "i")) (.name "current_frame_id")) (.between .lt (.at (.name "RefFrameId") (.name "i")) (.paren (.between .minus (.name "current_frame_id") (.paren (.between .left (.num 1) (.name "diffLen")))))))
              (.assign (.at (.name "RefValid") (.name "i")) .is (.num 0)) .skip])
          (.block [
            .branch (.between .and (.between .gt (.at (.name "RefFrameId") (.name "i")) (.name "current_frame_id")) (.between .lt (.at (.name "RefFrameId") (.name "i")) (.paren (.between .minus (.between .plus (.paren (.between .left (.num 1) (.name "idLen"))) (.name "current_frame_id")) (.paren (.between .left (.num 1) (.name "diffLen")))))))
              (.assign (.at (.name "RefValid") (.name "i")) .is (.num 0)) .skip])])]

/-- Av1 5.9.5. -/
def frame_size : Function where
  name := "frame_size"
  «section» := "5.9.5"
  parameters := []
  body := [
    .branch (.name "frame_size_override_flag")
      (.block [
        .assign (.name "n") .is (.between .plus (.name "frame_width_bits_minus_1") (.num 1)),
        .read (.name "frame_width_minus_1") (some (.call "f" [.name "n"])),
        .assign (.name "n") .is (.between .plus (.name "frame_height_bits_minus_1") (.num 1)),
        .read (.name "frame_height_minus_1") (some (.call "f" [.name "n"])),
        .assign (.name "FrameWidth") .is (.between .plus (.name "frame_width_minus_1") (.num 1)),
        .assign (.name "FrameHeight") .is (.between .plus (.name "frame_height_minus_1") (.num 1))])
      (.block [
        .assign (.name "FrameWidth") .is (.between .plus (.name "max_frame_width_minus_1") (.num 1)),
        .assign (.name "FrameHeight") .is (.between .plus (.name "max_frame_height_minus_1") (.num 1))]),
    .step (.call "superres_params" []),
    .step (.call "compute_image_size" [])]

/-- Av1 5.9.6. -/
def render_size : Function where
  name := "render_size"
  «section» := "5.9.6"
  parameters := []
  body := [
    .read (.name "render_and_frame_size_different") (some (.call "f" [.num 1])),
    .branch (.between .eq (.name "render_and_frame_size_different") (.num 1))
      (.block [
        .read (.name "render_width_minus_1") (some (.call "f" [.num 16])),
        .read (.name "render_height_minus_1") (some (.call "f" [.num 16])),
        .assign (.name "RenderWidth") .is (.between .plus (.name "render_width_minus_1") (.num 1)),
        .assign (.name "RenderHeight") .is (.between .plus (.name "render_height_minus_1") (.num 1))])
      (.block [
        .assign (.name "RenderWidth") .is (.name "UpscaledWidth"),
        .assign (.name "RenderHeight") .is (.name "FrameHeight")])]

/-- Av1 5.9.7. -/
def frame_size_with_refs : Function where
  name := "frame_size_with_refs"
  «section» := "5.9.7"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
      (.block [
        .read (.name "found_ref") (some (.call "f" [.num 1])),
        .branch (.between .eq (.name "found_ref") (.num 1))
          (.block [
            .assign (.name "UpscaledWidth") .is (.at (.name "RefUpscaledWidth") (.at (.name "ref_frame_idx") (.name "i"))),
            .assign (.name "FrameWidth") .is (.name "UpscaledWidth"),
            .assign (.name "FrameHeight") .is (.at (.name "RefFrameHeight") (.at (.name "ref_frame_idx") (.name "i"))),
            .assign (.name "RenderWidth") .is (.at (.name "RefRenderWidth") (.at (.name "ref_frame_idx") (.name "i"))),
            .assign (.name "RenderHeight") .is (.at (.name "RefRenderHeight") (.at (.name "ref_frame_idx") (.name "i"))),
            .leave]) .skip]),
    .branch (.between .eq (.name "found_ref") (.num 0))
      (.block [
        .step (.call "frame_size" []),
        .step (.call "render_size" [])])
      (.block [
        .step (.call "superres_params" []),
        .step (.call "compute_image_size" [])])]

/-- Av1 5.9.8. -/
def superres_params : Function where
  name := "superres_params"
  «section» := "5.9.8"
  parameters := []
  body := [
    .branch (.name "enable_superres")
      (.read (.name "use_superres") (some (.call "f" [.num 1])))
      (.assign (.name "use_superres") .is (.num 0)),
    .branch (.name "use_superres")
      (.block [
        .read (.name "coded_denom") (some (.call "f" [.name "SUPERRES_DENOM_BITS"])),
        .assign (.name "SuperresDenom") .is (.between .plus (.name "coded_denom") (.name "SUPERRES_DENOM_MIN"))])
      (.block [
        .assign (.name "SuperresDenom") .is (.name "SUPERRES_NUM")]),
    .assign (.name "UpscaledWidth") .is (.name "FrameWidth"),
    .assign (.name "FrameWidth") .is (.between .over (.paren (.between .plus (.between .times (.name "UpscaledWidth") (.name "SUPERRES_NUM")) (.paren (.between .over (.name "SuperresDenom") (.num 2))))) (.name "SuperresDenom"))]

/-- Av1 5.9.9. -/
def compute_image_size : Function where
  name := "compute_image_size"
  «section» := "5.9.9"
  parameters := []
  body := [
    .assign (.name "MiCols") .is (.between .times (.num 2) (.paren (.between .right (.paren (.between .plus (.name "FrameWidth") (.num 7))) (.num 3)))),
    .assign (.name "MiRows") .is (.between .times (.num 2) (.paren (.between .right (.paren (.between .plus (.name "FrameHeight") (.num 7))) (.num 3))))]

/-- Av1 5.9.10. -/
def read_interpolation_filter : Function where
  name := "read_interpolation_filter"
  «section» := "5.9.10"
  parameters := []
  body := [
    .read (.name "is_filter_switchable") (some (.call "f" [.num 1])),
    .branch (.between .eq (.name "is_filter_switchable") (.num 1))
      (.block [
        .assign (.name "interpolation_filter") .is (.name "SWITCHABLE")])
      (.block [
        .read (.name "interpolation_filter") (some (.call "f" [.num 2]))])]

/-- Av1 5.9.11. -/
def loop_filter_params : Function where
  name := "loop_filter_params"
  «section» := "5.9.11"
  parameters := []
  body := [
    .branch (.between .or (.name "CodedLossless") (.name "allow_intrabc"))
      (.block [
        .assign (.at (.name "loop_filter_level") (.num 0)) .is (.num 0),
        .assign (.at (.name "loop_filter_level") (.num 1)) .is (.num 0),
        .assign (.at (.name "loop_filter_ref_deltas") (.name "INTRA_FRAME")) .is (.num 1),
        .assign (.at (.name "loop_filter_ref_deltas") (.name "LAST_FRAME")) .is (.num 0),
        .assign (.at (.name "loop_filter_ref_deltas") (.name "LAST2_FRAME")) .is (.num 0),
        .assign (.at (.name "loop_filter_ref_deltas") (.name "LAST3_FRAME")) .is (.num 0),
        .assign (.at (.name "loop_filter_ref_deltas") (.name "BWDREF_FRAME")) .is (.num 0),
        .assign (.at (.name "loop_filter_ref_deltas") (.name "GOLDEN_FRAME")) .is (.before .minus (.num 1)),
        .assign (.at (.name "loop_filter_ref_deltas") (.name "ALTREF_FRAME")) .is (.before .minus (.num 1)),
        .assign (.at (.name "loop_filter_ref_deltas") (.name "ALTREF2_FRAME")) .is (.before .minus (.num 1)),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.name "loop_filter_mode_deltas") (.name "i")) .is (.num 0)]),
        .give none]) .skip,
    .read (.at (.name "loop_filter_level") (.num 0)) (some (.call "f" [.num 6])),
    .read (.at (.name "loop_filter_level") (.num 1)) (some (.call "f" [.num 6])),
    .branch (.between .gt (.name "NumPlanes") (.num 1))
      (.block [
        .branch (.between .or (.at (.name "loop_filter_level") (.num 0)) (.at (.name "loop_filter_level") (.num 1)))
          (.block [
            .read (.at (.name "loop_filter_level") (.num 2)) (some (.call "f" [.num 6])),
            .read (.at (.name "loop_filter_level") (.num 3)) (some (.call "f" [.num 6]))]) .skip]) .skip,
    .read (.name "loop_filter_sharpness") (some (.call "f" [.num 3])),
    .read (.name "loop_filter_delta_enabled") (some (.call "f" [.num 1])),
    .branch (.between .eq (.name "loop_filter_delta_enabled") (.num 1))
      (.block [
        .read (.name "loop_filter_delta_update") (some (.call "f" [.num 1])),
        .branch (.between .eq (.name "loop_filter_delta_update") (.num 1))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "TOTAL_REFS_PER_FRAME")) (.step (.after (.name "i") true))
              (.block [
                .read (.name "update_ref_delta") (some (.call "f" [.num 1])),
                .branch (.between .eq (.name "update_ref_delta") (.num 1))
                  (.read (.at (.name "loop_filter_ref_deltas") (.name "i")) (some (.call "su" [.between .plus (.num 1) (.num 6)]))) .skip]),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
              (.block [
                .read (.name "update_mode_delta") (some (.call "f" [.num 1])),
                .branch (.between .eq (.name "update_mode_delta") (.num 1))
                  (.read (.at (.name "loop_filter_mode_deltas") (.name "i")) (some (.call "su" [.between .plus (.num 1) (.num 6)]))) .skip])]) .skip]) .skip]

/-- Av1 5.9.12. -/
def quantization_params : Function where
  name := "quantization_params"
  «section» := "5.9.12"
  parameters := []
  body := [
    .read (.name "base_q_idx") (some (.call "f" [.num 8])),
    .assign (.name "DeltaQYDc") .is (.call "read_delta_q" []),
    .branch (.between .gt (.name "NumPlanes") (.num 1))
      (.block [
        .branch (.name "separate_uv_delta_q")
          (.read (.name "diff_uv_delta") (some (.call "f" [.num 1])))
          (.assign (.name "diff_uv_delta") .is (.num 0)),
        .assign (.name "DeltaQUDc") .is (.call "read_delta_q" []),
        .assign (.name "DeltaQUAc") .is (.call "read_delta_q" []),
        .branch (.name "diff_uv_delta")
          (.block [
            .assign (.name "DeltaQVDc") .is (.call "read_delta_q" []),
            .assign (.name "DeltaQVAc") .is (.call "read_delta_q" [])])
          (.block [
            .assign (.name "DeltaQVDc") .is (.name "DeltaQUDc"),
            .assign (.name "DeltaQVAc") .is (.name "DeltaQUAc")])])
      (.block [
        .assign (.name "DeltaQUDc") .is (.num 0),
        .assign (.name "DeltaQUAc") .is (.num 0),
        .assign (.name "DeltaQVDc") .is (.num 0),
        .assign (.name "DeltaQVAc") .is (.num 0)]),
    .read (.name "using_qmatrix") (some (.call "f" [.num 1])),
    .branch (.name "using_qmatrix")
      (.block [
        .read (.name "qm_y") (some (.call "f" [.num 4])),
        .read (.name "qm_u") (some (.call "f" [.num 4])),
        .branch (.before .not (.name "separate_uv_delta_q"))
          (.assign (.name "qm_v") .is (.name "qm_u"))
          (.read (.name "qm_v") (some (.call "f" [.num 4])))]) .skip]

/-- Av1 5.9.13. -/
def read_delta_q : Function where
  name := "read_delta_q"
  «section» := "5.9.13"
  parameters := []
  body := [
    .read (.name "delta_coded") (some (.call "f" [.num 1])),
    .branch (.name "delta_coded")
      (.block [
        .read (.name "delta_q") (some (.call "su" [.between .plus (.num 1) (.num 6)]))])
      (.block [
        .assign (.name "delta_q") .is (.num 0)]),
    .give (some (.name "delta_q"))]

/-- Av1 5.9.14. -/
def segmentation_params : Function where
  name := "segmentation_params"
  «section» := "5.9.14"
  parameters := []
  body := [
    .read (.name "segmentation_enabled") (some (.call "f" [.num 1])),
    .branch (.between .eq (.name "segmentation_enabled") (.num 1))
      (.block [
        .branch (.between .eq (.name "primary_ref_frame") (.name "PRIMARY_REF_NONE"))
          (.block [
            .assign (.name "segmentation_update_map") .is (.num 1),
            .assign (.name "segmentation_temporal_update") .is (.num 0),
            .assign (.name "segmentation_update_data") .is (.num 1)])
          (.block [
            .read (.name "segmentation_update_map") (some (.call "f" [.num 1])),
            .branch (.between .eq (.name "segmentation_update_map") (.num 1))
              (.read (.name "segmentation_temporal_update") (some (.call "f" [.num 1]))) .skip,
            .read (.name "segmentation_update_data") (some (.call "f" [.num 1]))]),
        .branch (.between .eq (.name "segmentation_update_data") (.num 1))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "MAX_SEGMENTS")) (.step (.after (.name "i") true))
              (.block [
                .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "SEG_LVL_MAX")) (.step (.after (.name "j") true))
                  (.block [
                    .read (.name "feature_enabled") (some (.call "f" [.num 1])),
                    .assign (.at (.at (.name "FeatureEnabled") (.name "i")) (.name "j")) .is (.name "feature_enabled"),
                    .assign (.name "clippedValue") .is (.num 0),
                    .branch (.between .eq (.name "feature_enabled") (.num 1))
                      (.block [
                        .assign (.name "bitsToRead") .is (.at (.name "Segmentation_Feature_Bits") (.name "j")),
                        .assign (.name "limit") .is (.at (.name "Segmentation_Feature_Max") (.name "j")),
                        .branch (.between .eq (.at (.name "Segmentation_Feature_Signed") (.name "j")) (.num 1))
                          (.block [
                            .read (.name "feature_value") (some (.call "su" [.between .plus (.num 1) (.name "bitsToRead")])),
                            .assign (.name "clippedValue") .is (.call "Clip3" [.before .minus (.name "limit"), .name "limit", .name "feature_value"])])
                          (.block [
                            .read (.name "feature_value") (some (.call "f" [.name "bitsToRead"])),
                            .assign (.name "clippedValue") .is (.call "Clip3" [.num 0, .name "limit", .name "feature_value"])])]) .skip,
                    .assign (.at (.at (.name "FeatureData") (.name "i")) (.name "j")) .is (.name "clippedValue")])])]) .skip])
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "MAX_SEGMENTS")) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "SEG_LVL_MAX")) (.step (.after (.name "j") true))
              (.block [
                .assign (.at (.at (.name "FeatureEnabled") (.name "i")) (.name "j")) .is (.num 0),
                .assign (.at (.at (.name "FeatureData") (.name "i")) (.name "j")) .is (.num 0)])])]),
    .assign (.name "SegIdPreSkip") .is (.num 0),
    .assign (.name "LastActiveSegId") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "MAX_SEGMENTS")) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "SEG_LVL_MAX")) (.step (.after (.name "j") true))
          (.block [
            .branch (.at (.at (.name "FeatureEnabled") (.name "i")) (.name "j"))
              (.block [
                .assign (.name "LastActiveSegId") .is (.name "i"),
                .branch (.between .ge (.name "j") (.name "SEG_LVL_REF_FRAME"))
                  (.block [
                    .assign (.name "SegIdPreSkip") .is (.num 1)]) .skip]) .skip])])]

/-- Av1 5.9.14. -/
def Segmentation_Feature_Bits : Table where
  name := "Segmentation_Feature_Bits"
  «section» := "5.9.14"
  sizes := [.name "SEG_LVL_MAX"]
  values := .numbers [8] 4 (0) [
    0x366668]

/-- Av1 5.9.14. -/
def Segmentation_Feature_Signed : Table where
  name := "Segmentation_Feature_Signed"
  «section» := "5.9.14"
  sizes := [.name "SEG_LVL_MAX"]
  values := .numbers [8] 1 (0) [
    0x1f]

/-- Av1 5.9.14. -/
def Segmentation_Feature_Max : Table where
  name := "Segmentation_Feature_Max"
  «section» := "5.9.14"
  sizes := [.name "SEG_LVL_MAX"]
  values := .written (.list [.num 255, .name "MAX_LOOP_FILTER", .name "MAX_LOOP_FILTER", .name "MAX_LOOP_FILTER", .name "MAX_LOOP_FILTER", .num 7, .num 0, .num 0])

/-- Av1 5.9.15. -/
def tile_info : Function where
  name := "tile_info"
  «section» := "5.9.15"
  parameters := []
  body := [
    .assign (.name "sbCols") .is (.choice (.name "use_128x128_superblock") (.paren (.between .right (.paren (.between .plus (.name "MiCols") (.num 31))) (.num 5))) (.paren (.between .right (.paren (.between .plus (.name "MiCols") (.num 15))) (.num 4)))),
    .assign (.name "sbRows") .is (.choice (.name "use_128x128_superblock") (.paren (.between .right (.paren (.between .plus (.name "MiRows") (.num 31))) (.num 5))) (.paren (.between .right (.paren (.between .plus (.name "MiRows") (.num 15))) (.num 4)))),
    .assign (.name "sbShift") .is (.choice (.name "use_128x128_superblock") (.num 5) (.num 4)),
    .assign (.name "sbSize") .is (.between .plus (.name "sbShift") (.num 2)),
    .assign (.name "maxTileWidthSb") .is (.between .right (.name "MAX_TILE_WIDTH") (.name "sbSize")),
    .assign (.name "maxTileAreaSb") .is (.between .right (.name "MAX_TILE_AREA") (.paren (.between .times (.num 2) (.name "sbSize")))),
    .assign (.name "minLog2TileCols") .is (.call "tile_log2" [.name "maxTileWidthSb", .name "sbCols"]),
    .assign (.name "maxLog2TileCols") .is (.call "tile_log2" [.num 1, .call "Min" [.name "sbCols", .name "MAX_TILE_COLS"]]),
    .assign (.name "maxLog2TileRows") .is (.call "tile_log2" [.num 1, .call "Min" [.name "sbRows", .name "MAX_TILE_ROWS"]]),
    .assign (.name "minLog2Tiles") .is (.call "Max" [.name "minLog2TileCols", .call "tile_log2" [.name "maxTileAreaSb", .between .times (.name "sbRows") (.name "sbCols")]]),
    .read (.name "uniform_tile_spacing_flag") (some (.call "f" [.num 1])),
    .branch (.name "uniform_tile_spacing_flag")
      (.block [
        .assign (.name "TileColsLog2") .is (.name "minLog2TileCols"),
        .whileLoop (.between .lt (.name "TileColsLog2") (.name "maxLog2TileCols"))
          (.block [
            .read (.name "increment_tile_cols_log2") (some (.call "f" [.num 1])),
            .branch (.between .eq (.name "increment_tile_cols_log2") (.num 1))
              (.step (.after (.name "TileColsLog2") true))
              (.leave)]),
        .assign (.name "tileWidthSb") .is (.between .right (.paren (.between .minus (.between .plus (.name "sbCols") (.paren (.between .left (.num 1) (.name "TileColsLog2")))) (.num 1))) (.name "TileColsLog2")),
        .assign (.name "i") .is (.num 0),
        .forLoop (.assign (.name "startSb") .is (.num 0)) (.between .lt (.name "startSb") (.name "sbCols")) (.assign (.name "startSb") .plus (.name "tileWidthSb"))
          (.block [
            .assign (.at (.name "MiColStarts") (.name "i")) .is (.between .left (.name "startSb") (.name "sbShift")),
            .assign (.name "i") .plus (.num 1)]),
        .assign (.at (.name "MiColStarts") (.name "i")) .is (.name "MiCols"),
        .assign (.name "TileCols") .is (.name "i"),
        .assign (.name "minLog2TileRows") .is (.call "Max" [.between .minus (.name "minLog2Tiles") (.name "TileColsLog2"), .num 0]),
        .assign (.name "TileRowsLog2") .is (.name "minLog2TileRows"),
        .whileLoop (.between .lt (.name "TileRowsLog2") (.name "maxLog2TileRows"))
          (.block [
            .read (.name "increment_tile_rows_log2") (some (.call "f" [.num 1])),
            .branch (.between .eq (.name "increment_tile_rows_log2") (.num 1))
              (.step (.after (.name "TileRowsLog2") true))
              (.leave)]),
        .assign (.name "tileHeightSb") .is (.between .right (.paren (.between .minus (.between .plus (.name "sbRows") (.paren (.between .left (.num 1) (.name "TileRowsLog2")))) (.num 1))) (.name "TileRowsLog2")),
        .assign (.name "i") .is (.num 0),
        .forLoop (.assign (.name "startSb") .is (.num 0)) (.between .lt (.name "startSb") (.name "sbRows")) (.assign (.name "startSb") .plus (.name "tileHeightSb"))
          (.block [
            .assign (.at (.name "MiRowStarts") (.name "i")) .is (.between .left (.name "startSb") (.name "sbShift")),
            .assign (.name "i") .plus (.num 1)]),
        .assign (.at (.name "MiRowStarts") (.name "i")) .is (.name "MiRows"),
        .assign (.name "TileRows") .is (.name "i")])
      (.block [
        .assign (.name "widestTileSb") .is (.num 0),
        .assign (.name "startSb") .is (.num 0),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "startSb") (.name "sbCols")) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.name "MiColStarts") (.name "i")) .is (.between .left (.name "startSb") (.name "sbShift")),
            .assign (.name "maxWidth") .is (.call "Min" [.between .minus (.name "sbCols") (.name "startSb"), .name "maxTileWidthSb"]),
            .read (.name "width_in_sbs_minus_1") (some (.call "ns" [.name "maxWidth"])),
            .assign (.name "sizeSb") .is (.between .plus (.name "width_in_sbs_minus_1") (.num 1)),
            .assign (.name "widestTileSb") .is (.call "Max" [.name "sizeSb", .name "widestTileSb"]),
            .assign (.name "startSb") .plus (.name "sizeSb")]),
        .assign (.at (.name "MiColStarts") (.name "i")) .is (.name "MiCols"),
        .assign (.name "TileCols") .is (.name "i"),
        .assign (.name "TileColsLog2") .is (.call "tile_log2" [.num 1, .name "TileCols"]),
        .branch (.between .gt (.name "minLog2Tiles") (.num 0))
          (.assign (.name "maxTileAreaSb") .is (.between .right (.paren (.between .times (.name "sbRows") (.name "sbCols"))) (.paren (.between .plus (.name "minLog2Tiles") (.num 1)))))
          (.assign (.name "maxTileAreaSb") .is (.between .times (.name "sbRows") (.name "sbCols"))),
        .assign (.name "maxTileHeightSb") .is (.call "Max" [.between .over (.name "maxTileAreaSb") (.name "widestTileSb"), .num 1]),
        .assign (.name "startSb") .is (.num 0),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "startSb") (.name "sbRows")) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.name "MiRowStarts") (.name "i")) .is (.between .left (.name "startSb") (.name "sbShift")),
            .assign (.name "maxHeight") .is (.call "Min" [.between .minus (.name "sbRows") (.name "startSb"), .name "maxTileHeightSb"]),
            .read (.name "height_in_sbs_minus_1") (some (.call "ns" [.name "maxHeight"])),
            .assign (.name "sizeSb") .is (.between .plus (.name "height_in_sbs_minus_1") (.num 1)),
            .assign (.name "startSb") .plus (.name "sizeSb")]),
        .assign (.at (.name "MiRowStarts") (.name "i")) .is (.name "MiRows"),
        .assign (.name "TileRows") .is (.name "i"),
        .assign (.name "TileRowsLog2") .is (.call "tile_log2" [.num 1, .name "TileRows"])]),
    .branch (.between .or (.between .gt (.name "TileColsLog2") (.num 0)) (.between .gt (.name "TileRowsLog2") (.num 0)))
      (.block [
        .read (.name "context_update_tile_id") (some (.call "f" [.between .plus (.name "TileRowsLog2") (.name "TileColsLog2")])),
        .read (.name "tile_size_bytes_minus_1") (some (.call "f" [.num 2])),
        .assign (.name "TileSizeBytes") .is (.between .plus (.name "tile_size_bytes_minus_1") (.num 1))])
      (.block [
        .assign (.name "context_update_tile_id") .is (.num 0)])]

/-- Av1 5.9.16. -/
def tile_log2 : Function where
  name := "tile_log2"
  «section» := "5.9.16"
  parameters := ["blkSize", "target"]
  body := [
    .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.paren (.between .left (.name "blkSize") (.name "k"))) (.name "target")) (.step (.after (.name "k") true))
      (.block []),
    .give (some (.name "k"))]

/-- Av1 5.9.17. -/
def delta_q_params : Function where
  name := "delta_q_params"
  «section» := "5.9.17"
  parameters := []
  body := [
    .assign (.name "delta_q_res") .is (.num 0),
    .assign (.name "delta_q_present") .is (.num 0),
    .branch (.between .gt (.name "base_q_idx") (.num 0))
      (.block [
        .read (.name "delta_q_present") (some (.call "f" [.num 1]))]) .skip,
    .branch (.name "delta_q_present")
      (.block [
        .read (.name "delta_q_res") (some (.call "f" [.num 2]))]) .skip]

/-- Av1 5.9.18. -/
def delta_lf_params : Function where
  name := "delta_lf_params"
  «section» := "5.9.18"
  parameters := []
  body := [
    .assign (.name "delta_lf_present") .is (.num 0),
    .assign (.name "delta_lf_res") .is (.num 0),
    .assign (.name "delta_lf_multi") .is (.num 0),
    .branch (.name "delta_q_present")
      (.block [
        .branch (.before .not (.name "allow_intrabc"))
          (.read (.name "delta_lf_present") (some (.call "f" [.num 1]))) .skip,
        .branch (.name "delta_lf_present")
          (.block [
            .read (.name "delta_lf_res") (some (.call "f" [.num 2])),
            .read (.name "delta_lf_multi") (some (.call "f" [.num 1]))]) .skip]) .skip]

/-- Av1 5.9.19. -/
def cdef_params : Function where
  name := "cdef_params"
  «section» := "5.9.19"
  parameters := []
  body := [
    .branch (.between .or (.between .or (.name "CodedLossless") (.name "allow_intrabc")) (.before .not (.name "enable_cdef")))
      (.block [
        .assign (.name "cdef_bits") .is (.num 0),
        .assign (.at (.name "cdef_y_pri_strength") (.num 0)) .is (.num 0),
        .assign (.at (.name "cdef_y_sec_strength") (.num 0)) .is (.num 0),
        .assign (.at (.name "cdef_uv_pri_strength") (.num 0)) .is (.num 0),
        .assign (.at (.name "cdef_uv_sec_strength") (.num 0)) .is (.num 0),
        .assign (.name "CdefDamping") .is (.num 3),
        .give none]) .skip,
    .read (.name "cdef_damping_minus_3") (some (.call "f" [.num 2])),
    .assign (.name "CdefDamping") .is (.between .plus (.name "cdef_damping_minus_3") (.num 3)),
    .read (.name "cdef_bits") (some (.call "f" [.num 2])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.paren (.between .left (.num 1) (.name "cdef_bits")))) (.step (.after (.name "i") true))
      (.block [
        .read (.at (.name "cdef_y_pri_strength") (.name "i")) (some (.call "f" [.num 4])),
        .read (.at (.name "cdef_y_sec_strength") (.name "i")) (some (.call "f" [.num 2])),
        .branch (.between .eq (.at (.name "cdef_y_sec_strength") (.name "i")) (.num 3))
          (.assign (.at (.name "cdef_y_sec_strength") (.name "i")) .plus (.num 1)) .skip,
        .branch (.between .gt (.name "NumPlanes") (.num 1))
          (.block [
            .read (.at (.name "cdef_uv_pri_strength") (.name "i")) (some (.call "f" [.num 4])),
            .read (.at (.name "cdef_uv_sec_strength") (.name "i")) (some (.call "f" [.num 2])),
            .branch (.between .eq (.at (.name "cdef_uv_sec_strength") (.name "i")) (.num 3))
              (.assign (.at (.name "cdef_uv_sec_strength") (.name "i")) .plus (.num 1)) .skip]) .skip])]

/-- Av1 5.9.20. -/
def lr_params : Function where
  name := "lr_params"
  «section» := "5.9.20"
  parameters := []
  body := [
    .branch (.between .or (.between .or (.name "AllLossless") (.name "allow_intrabc")) (.before .not (.name "enable_restoration")))
      (.block [
        .assign (.at (.name "FrameRestorationType") (.num 0)) .is (.name "RESTORE_NONE"),
        .assign (.at (.name "FrameRestorationType") (.num 1)) .is (.name "RESTORE_NONE"),
        .assign (.at (.name "FrameRestorationType") (.num 2)) .is (.name "RESTORE_NONE"),
        .assign (.name "UsesLr") .is (.num 0),
        .give none]) .skip,
    .assign (.name "UsesLr") .is (.num 0),
    .assign (.name "usesChromaLr") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NumPlanes")) (.step (.after (.name "i") true))
      (.block [
        .read (.name "lr_type") (some (.call "f" [.num 2])),
        .assign (.at (.name "FrameRestorationType") (.name "i")) .is (.at (.name "Remap_Lr_Type") (.name "lr_type")),
        .branch (.between .ne (.at (.name "FrameRestorationType") (.name "i")) (.name "RESTORE_NONE"))
          (.block [
            .assign (.name "UsesLr") .is (.num 1),
            .branch (.between .gt (.name "i") (.num 0))
              (.block [
                .assign (.name "usesChromaLr") .is (.num 1)]) .skip]) .skip]),
    .branch (.name "UsesLr")
      (.block [
        .branch (.name "use_128x128_superblock")
          (.block [
            .read (.name "lr_unit_shift") (some (.call "f" [.num 1])),
            .step (.after (.name "lr_unit_shift") true)])
          (.block [
            .read (.name "lr_unit_shift") (some (.call "f" [.num 1])),
            .branch (.name "lr_unit_shift")
              (.block [
                .read (.name "lr_unit_extra_shift") (some (.call "f" [.num 1])),
                .assign (.name "lr_unit_shift") .plus (.name "lr_unit_extra_shift")]) .skip]),
        .assign (.at (.name "LoopRestorationSize") (.num 0)) .is (.between .right (.name "RESTORATION_TILESIZE_MAX") (.paren (.between .minus (.num 2) (.name "lr_unit_shift")))),
        .branch (.between .and (.between .and (.name "subsampling_x") (.name "subsampling_y")) (.name "usesChromaLr"))
          (.block [
            .read (.name "lr_uv_shift") (some (.call "f" [.num 1]))])
          (.block [
            .assign (.name "lr_uv_shift") .is (.num 0)]),
        .assign (.at (.name "LoopRestorationSize") (.num 1)) .is (.between .right (.at (.name "LoopRestorationSize") (.num 0)) (.name "lr_uv_shift")),
        .assign (.at (.name "LoopRestorationSize") (.num 2)) .is (.between .right (.at (.name "LoopRestorationSize") (.num 0)) (.name "lr_uv_shift"))]) .skip]

/-- Av1 5.9.20. -/
def Remap_Lr_Type : Table where
  name := "Remap_Lr_Type"
  «section» := "5.9.20"
  sizes := [.num 4]
  values := .written (.list [.name "RESTORE_NONE", .name "RESTORE_SWITCHABLE", .name "RESTORE_WIENER", .name "RESTORE_SGRPROJ"])

/-- Av1 5.9.21. -/
def read_tx_mode : Function where
  name := "read_tx_mode"
  «section» := "5.9.21"
  parameters := []
  body := [
    .branch (.between .eq (.name "CodedLossless") (.num 1))
      (.block [
        .assign (.name "TxMode") .is (.name "ONLY_4X4")])
      (.block [
        .read (.name "tx_mode_select") (some (.call "f" [.num 1])),
        .branch (.name "tx_mode_select")
          (.block [
            .assign (.name "TxMode") .is (.name "TX_MODE_SELECT")])
          (.block [
            .assign (.name "TxMode") .is (.name "TX_MODE_LARGEST")])])]

/-- Av1 5.9.22. -/
def skip_mode_params : Function where
  name := "skip_mode_params"
  «section» := "5.9.22"
  parameters := []
  body := [
    .branch (.between .or (.between .or (.name "FrameIsIntra") (.before .not (.name "reference_select"))) (.before .not (.name "enable_order_hint")))
      (.block [
        .assign (.name "skipModeAllowed") .is (.num 0)])
      (.block [
        .assign (.name "forwardIdx") .is (.before .minus (.num 1)),
        .assign (.name "backwardIdx") .is (.before .minus (.num 1)),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
          (.block [
            .assign (.name "refHint") .is (.at (.name "RefOrderHint") (.at (.name "ref_frame_idx") (.name "i"))),
            .branch (.between .lt (.call "get_relative_dist" [.name "refHint", .name "OrderHint"]) (.num 0))
              (.block [
                .branch (.between .or (.between .lt (.name "forwardIdx") (.num 0)) (.between .gt (.call "get_relative_dist" [.name "refHint", .name "forwardHint"]) (.num 0)))
                  (.block [
                    .assign (.name "forwardIdx") .is (.name "i"),
                    .assign (.name "forwardHint") .is (.name "refHint")]) .skip])
              (.branch (.between .gt (.call "get_relative_dist" [.name "refHint", .name "OrderHint"]) (.num 0))
                (.block [
                  .branch (.between .or (.between .lt (.name "backwardIdx") (.num 0)) (.between .lt (.call "get_relative_dist" [.name "refHint", .name "backwardHint"]) (.num 0)))
                    (.block [
                      .assign (.name "backwardIdx") .is (.name "i"),
                      .assign (.name "backwardHint") .is (.name "refHint")]) .skip]) .skip)]),
        .branch (.between .lt (.name "forwardIdx") (.num 0))
          (.block [
            .assign (.name "skipModeAllowed") .is (.num 0)])
          (.branch (.between .ge (.name "backwardIdx") (.num 0))
            (.block [
              .assign (.name "skipModeAllowed") .is (.num 1),
              .assign (.at (.name "SkipModeFrame") (.num 0)) .is (.between .plus (.name "LAST_FRAME") (.call "Min" [.name "forwardIdx", .name "backwardIdx"])),
              .assign (.at (.name "SkipModeFrame") (.num 1)) .is (.between .plus (.name "LAST_FRAME") (.call "Max" [.name "forwardIdx", .name "backwardIdx"]))])
            (.block [
              .assign (.name "secondForwardIdx") .is (.before .minus (.num 1)),
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
                (.block [
                  .assign (.name "refHint") .is (.at (.name "RefOrderHint") (.at (.name "ref_frame_idx") (.name "i"))),
                  .branch (.between .lt (.call "get_relative_dist" [.name "refHint", .name "forwardHint"]) (.num 0))
                    (.block [
                      .branch (.between .or (.between .lt (.name "secondForwardIdx") (.num 0)) (.between .gt (.call "get_relative_dist" [.name "refHint", .name "secondForwardHint"]) (.num 0)))
                        (.block [
                          .assign (.name "secondForwardIdx") .is (.name "i"),
                          .assign (.name "secondForwardHint") .is (.name "refHint")]) .skip]) .skip]),
              .branch (.between .lt (.name "secondForwardIdx") (.num 0))
                (.block [
                  .assign (.name "skipModeAllowed") .is (.num 0)])
                (.block [
                  .assign (.name "skipModeAllowed") .is (.num 1),
                  .assign (.at (.name "SkipModeFrame") (.num 0)) .is (.between .plus (.name "LAST_FRAME") (.call "Min" [.name "forwardIdx", .name "secondForwardIdx"])),
                  .assign (.at (.name "SkipModeFrame") (.num 1)) .is (.between .plus (.name "LAST_FRAME") (.call "Max" [.name "forwardIdx", .name "secondForwardIdx"]))])]))]),
    .branch (.name "skipModeAllowed")
      (.block [
        .read (.name "skip_mode_present") (some (.call "f" [.num 1]))])
      (.block [
        .assign (.name "skip_mode_present") .is (.num 0)])]

/-- Av1 5.9.23. -/
def frame_reference_mode : Function where
  name := "frame_reference_mode"
  «section» := "5.9.23"
  parameters := []
  body := [
    .branch (.name "FrameIsIntra")
      (.block [
        .assign (.name "reference_select") .is (.num 0)])
      (.block [
        .read (.name "reference_select") (some (.call "f" [.num 1]))])]

/-- Av1 5.9.24. -/
def global_motion_params : Function where
  name := "global_motion_params"
  «section» := "5.9.24"
  parameters := []
  body := [
    .forLoop (.assign (.name "ref") .is (.name "LAST_FRAME")) (.between .le (.name "ref") (.name "ALTREF_FRAME")) (.step (.after (.name "ref") true))
      (.block [
        .assign (.at (.name "GmType") (.name "ref")) .is (.name "IDENTITY"),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 6)) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.at (.name "gm_params") (.name "ref")) (.name "i")) .is (.paren (.choice (.paren (.between .eq (.between .mod (.name "i") (.num 3)) (.num 2))) (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS")) (.num 0)))])]),
    .branch (.name "FrameIsIntra")
      (.give none) .skip,
    .forLoop (.assign (.name "ref") .is (.name "LAST_FRAME")) (.between .le (.name "ref") (.name "ALTREF_FRAME")) (.step (.after (.name "ref") true))
      (.block [
        .read (.name "is_global") (some (.call "f" [.num 1])),
        .branch (.name "is_global")
          (.block [
            .read (.name "is_rot_zoom") (some (.call "f" [.num 1])),
            .branch (.name "is_rot_zoom")
              (.block [
                .assign (.name "type") .is (.name "ROTZOOM")])
              (.block [
                .read (.name "is_translation") (some (.call "f" [.num 1])),
                .assign (.name "type") .is (.choice (.name "is_translation") (.name "TRANSLATION") (.name "AFFINE"))])])
          (.block [
            .assign (.name "type") .is (.name "IDENTITY")]),
        .assign (.at (.name "GmType") (.name "ref")) .is (.name "type"),
        .branch (.between .ge (.name "type") (.name "ROTZOOM"))
          (.block [
            .step (.call "read_global_param" [.name "type", .name "ref", .num 2]),
            .step (.call "read_global_param" [.name "type", .name "ref", .num 3]),
            .branch (.between .eq (.name "type") (.name "AFFINE"))
              (.block [
                .step (.call "read_global_param" [.name "type", .name "ref", .num 4]),
                .step (.call "read_global_param" [.name "type", .name "ref", .num 5])])
              (.block [
                .assign (.at (.at (.name "gm_params") (.name "ref")) (.num 4)) .is (.before .minus (.at (.at (.name "gm_params") (.name "ref")) (.num 3))),
                .assign (.at (.at (.name "gm_params") (.name "ref")) (.num 5)) .is (.at (.at (.name "gm_params") (.name "ref")) (.num 2))])]) .skip,
        .branch (.between .ge (.name "type") (.name "TRANSLATION"))
          (.block [
            .step (.call "read_global_param" [.name "type", .name "ref", .num 0]),
            .step (.call "read_global_param" [.name "type", .name "ref", .num 1])]) .skip])]

/-- Av1 5.9.25. -/
def read_global_param : Function where
  name := "read_global_param"
  «section» := "5.9.25"
  parameters := ["type", "ref", "idx"]
  body := [
    .assign (.name "absBits") .is (.name "GM_ABS_ALPHA_BITS"),
    .assign (.name "precBits") .is (.name "GM_ALPHA_PREC_BITS"),
    .branch (.between .lt (.name "idx") (.num 2))
      (.block [
        .branch (.between .eq (.name "type") (.name "TRANSLATION"))
          (.block [
            .assign (.name "absBits") .is (.between .minus (.name "GM_ABS_TRANS_ONLY_BITS") (.before .not (.name "allow_high_precision_mv"))),
            .assign (.name "precBits") .is (.between .minus (.name "GM_TRANS_ONLY_PREC_BITS") (.before .not (.name "allow_high_precision_mv")))])
          (.block [
            .assign (.name "absBits") .is (.name "GM_ABS_TRANS_BITS"),
            .assign (.name "precBits") .is (.name "GM_TRANS_PREC_BITS")])]) .skip,
    .assign (.name "precDiff") .is (.between .minus (.name "WARPEDMODEL_PREC_BITS") (.name "precBits")),
    .assign (.name "round") .is (.choice (.between .eq (.paren (.between .mod (.name "idx") (.num 3))) (.num 2)) (.paren (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS"))) (.num 0)),
    .assign (.name "sub") .is (.choice (.between .eq (.paren (.between .mod (.name "idx") (.num 3))) (.num 2)) (.paren (.between .left (.num 1) (.name "precBits"))) (.num 0)),
    .assign (.name "mx") .is (.paren (.between .left (.num 1) (.name "absBits"))),
    .assign (.name "r") .is (.between .minus (.paren (.between .right (.at (.at (.name "PrevGmParams") (.name "ref")) (.name "idx")) (.name "precDiff"))) (.name "sub")),
    .assign (.at (.at (.name "gm_params") (.name "ref")) (.name "idx")) .is (.between .plus (.paren (.between .left (.call "decode_signed_subexp_with_ref" [.before .minus (.name "mx"), .between .plus (.name "mx") (.num 1), .name "r"]) (.name "precDiff"))) (.name "round"))]

/-- Av1 5.9.26. -/
def decode_signed_subexp_with_ref : Function where
  name := "decode_signed_subexp_with_ref"
  «section» := "5.9.26"
  parameters := ["low", "high", "r"]
  body := [
    .assign (.name "x") .is (.call "decode_unsigned_subexp_with_ref" [.between .minus (.name "high") (.name "low"), .between .minus (.name "r") (.name "low")]),
    .give (some (.between .plus (.name "x") (.name "low")))]

/-- Av1 5.9.27. -/
def decode_unsigned_subexp_with_ref : Function where
  name := "decode_unsigned_subexp_with_ref"
  «section» := "5.9.27"
  parameters := ["mx", "r"]
  body := [
    .assign (.name "v") .is (.call "decode_subexp" [.name "mx"]),
    .branch (.between .le (.paren (.between .left (.name "r") (.num 1))) (.name "mx"))
      (.block [
        .give (some (.call "inverse_recenter" [.name "r", .name "v"]))])
      (.block [
        .give (some (.between .minus (.between .minus (.name "mx") (.num 1)) (.call "inverse_recenter" [.between .minus (.between .minus (.name "mx") (.num 1)) (.name "r"), .name "v"])))])]

/-- Av1 5.9.28. -/
def decode_subexp : Function where
  name := "decode_subexp"
  «section» := "5.9.28"
  parameters := ["numSyms"]
  body := [
    .assign (.name "i") .is (.num 0),
    .assign (.name "mk") .is (.num 0),
    .assign (.name "k") .is (.num 3),
    .whileLoop (.num 1)
      (.block [
        .assign (.name "b2") .is (.choice (.name "i") (.between .minus (.between .plus (.name "k") (.name "i")) (.num 1)) (.name "k")),
        .assign (.name "a") .is (.between .left (.num 1) (.name "b2")),
        .branch (.between .le (.name "numSyms") (.between .plus (.name "mk") (.between .times (.num 3) (.name "a"))))
          (.block [
            .read (.name "subexp_final_bits") (some (.call "ns" [.between .minus (.name "numSyms") (.name "mk")])),
            .give (some (.between .plus (.name "subexp_final_bits") (.name "mk")))])
          (.block [
            .read (.name "subexp_more_bits") (some (.call "f" [.num 1])),
            .branch (.name "subexp_more_bits")
              (.block [
                .step (.after (.name "i") true),
                .assign (.name "mk") .plus (.name "a")])
              (.block [
                .read (.name "subexp_bits") (some (.call "f" [.name "b2"])),
                .give (some (.between .plus (.name "subexp_bits") (.name "mk")))])])])]

/-- Av1 5.9.29. -/
def inverse_recenter : Function where
  name := "inverse_recenter"
  «section» := "5.9.29"
  parameters := ["r", "v"]
  body := [
    .branch (.between .gt (.name "v") (.between .times (.num 2) (.name "r")))
      (.give (some (.name "v")))
      (.branch (.between .bitAnd (.name "v") (.num 1))
        (.give (some (.between .minus (.name "r") (.paren (.between .right (.paren (.between .plus (.name "v") (.num 1))) (.num 1))))))
        (.give (some (.between .plus (.name "r") (.paren (.between .right (.name "v") (.num 1)))))))]

/-- Av1 5.9.30. -/
def film_grain_params : Function where
  name := "film_grain_params"
  «section» := "5.9.30"
  parameters := []
  body := [
    .branch (.between .or (.before .not (.name "film_grain_params_present")) (.paren (.between .and (.before .not (.name "show_frame")) (.before .not (.name "showable_frame")))))
      (.block [
        .step (.call "reset_grain_params" []),
        .give none]) .skip,
    .read (.name "apply_grain") (some (.call "f" [.num 1])),
    .branch (.before .not (.name "apply_grain"))
      (.block [
        .step (.call "reset_grain_params" []),
        .give none]) .skip,
    .read (.name "grain_seed") (some (.call "f" [.num 16])),
    .branch (.between .eq (.name "frame_type") (.name "INTER_FRAME"))
      (.read (.name "update_grain") (some (.call "f" [.num 1])))
      (.assign (.name "update_grain") .is (.num 1)),
    .branch (.before .not (.name "update_grain"))
      (.block [
        .read (.name "film_grain_params_ref_idx") (some (.call "f" [.num 3])),
        .assign (.name "tempGrainSeed") .is (.name "grain_seed"),
        .step (.call "load_grain_params" [.name "film_grain_params_ref_idx"]),
        .assign (.name "grain_seed") .is (.name "tempGrainSeed"),
        .give none]) .skip,
    .read (.name "num_y_points") (some (.call "f" [.num 4])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "num_y_points")) (.step (.after (.name "i") true))
      (.block [
        .read (.at (.name "point_y_value") (.name "i")) (some (.call "f" [.num 8])),
        .read (.at (.name "point_y_scaling") (.name "i")) (some (.call "f" [.num 8]))]),
    .branch (.name "mono_chrome")
      (.block [
        .assign (.name "chroma_scaling_from_luma") .is (.num 0)])
      (.block [
        .read (.name "chroma_scaling_from_luma") (some (.call "f" [.num 1]))]),
    .branch (.between .or (.between .or (.name "mono_chrome") (.name "chroma_scaling_from_luma")) (.paren (.between .and (.between .and (.between .eq (.name "subsampling_x") (.num 1)) (.between .eq (.name "subsampling_y") (.num 1))) (.between .eq (.name "num_y_points") (.num 0)))))
      (.block [
        .assign (.name "num_cb_points") .is (.num 0),
        .assign (.name "num_cr_points") .is (.num 0)])
      (.block [
        .read (.name "num_cb_points") (some (.call "f" [.num 4])),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "num_cb_points")) (.step (.after (.name "i") true))
          (.block [
            .read (.at (.name "point_cb_value") (.name "i")) (some (.call "f" [.num 8])),
            .read (.at (.name "point_cb_scaling") (.name "i")) (some (.call "f" [.num 8]))]),
        .read (.name "num_cr_points") (some (.call "f" [.num 4])),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "num_cr_points")) (.step (.after (.name "i") true))
          (.block [
            .read (.at (.name "point_cr_value") (.name "i")) (some (.call "f" [.num 8])),
            .read (.at (.name "point_cr_scaling") (.name "i")) (some (.call "f" [.num 8]))])]),
    .read (.name "grain_scaling_minus_8") (some (.call "f" [.num 2])),
    .read (.name "ar_coeff_lag") (some (.call "f" [.num 2])),
    .assign (.name "numPosLuma") .is (.between .times (.between .times (.num 2) (.name "ar_coeff_lag")) (.paren (.between .plus (.name "ar_coeff_lag") (.num 1)))),
    .branch (.name "num_y_points")
      (.block [
        .assign (.name "numPosChroma") .is (.between .plus (.name "numPosLuma") (.num 1)),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "numPosLuma")) (.step (.after (.name "i") true))
          (.read (.at (.name "ar_coeffs_y_plus_128") (.name "i")) (some (.call "f" [.num 8])))])
      (.block [
        .assign (.name "numPosChroma") .is (.name "numPosLuma")]),
    .branch (.between .or (.name "chroma_scaling_from_luma") (.name "num_cb_points"))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "numPosChroma")) (.step (.after (.name "i") true))
          (.read (.at (.name "ar_coeffs_cb_plus_128") (.name "i")) (some (.call "f" [.num 8])))]) .skip,
    .branch (.between .or (.name "chroma_scaling_from_luma") (.name "num_cr_points"))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "numPosChroma")) (.step (.after (.name "i") true))
          (.read (.at (.name "ar_coeffs_cr_plus_128") (.name "i")) (some (.call "f" [.num 8])))]) .skip,
    .read (.name "ar_coeff_shift_minus_6") (some (.call "f" [.num 2])),
    .read (.name "grain_scale_shift") (some (.call "f" [.num 2])),
    .branch (.name "num_cb_points")
      (.block [
        .read (.name "cb_mult") (some (.call "f" [.num 8])),
        .read (.name "cb_luma_mult") (some (.call "f" [.num 8])),
        .read (.name "cb_offset") (some (.call "f" [.num 9]))]) .skip,
    .branch (.name "num_cr_points")
      (.block [
        .read (.name "cr_mult") (some (.call "f" [.num 8])),
        .read (.name "cr_luma_mult") (some (.call "f" [.num 8])),
        .read (.name "cr_offset") (some (.call "f" [.num 9]))]) .skip,
    .read (.name "overlap_flag") (some (.call "f" [.num 1])),
    .read (.name "clip_to_restricted_range") (some (.call "f" [.num 1]))]

/-- Av1 5.9.31. -/
def temporal_point_info : Function where
  name := "temporal_point_info"
  «section» := "5.9.31"
  parameters := []
  body := [
    .assign (.name "n") .is (.between .plus (.name "frame_presentation_time_length_minus_1") (.num 1)),
    .read (.name "frame_presentation_time") (some (.call "f" [.name "n"]))]

end Codecs.Av1
