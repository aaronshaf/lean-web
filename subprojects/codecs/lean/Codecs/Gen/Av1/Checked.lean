-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Gen.Av1.Program

/-! # AV1, with what it asks of streams -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 4.10.5, with what it asks of streams. -/
def Checked.leb128 : Function where
  name := "leb128"
  «section» := "4.10.5"
  parameters := []
  body := [
    .assign (.name "value") .is (.num 0),
    .assign (.name "Leb128Bytes") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
      (.block [
        .read (.name "leb128_byte") (some (.call "f" [.num 8])),
        .said "4.10.5/7" [
          .require (.between .or (.between .ne (.name "i") (.num 7)) (.between .eq (.paren (.between .bitAnd (.name "leb128_byte") (.num 128))) (.num 0)))],
        .assign (.name "value") .bitOr (.paren (.between .left (.paren (.between .bitAnd (.name "leb128_byte") (.num 127))) (.paren (.between .times (.name "i") (.num 7))))),
        .assign (.name "Leb128Bytes") .plus (.num 1),
        .branch (.before .not (.paren (.between .bitAnd (.name "leb128_byte") (.num 128))))
          (.block [
            .leave]) .skip]),
    .said "4.10.5/5" [
      .require (.between .le (.name "value") (.between .minus (.paren (.between .left (.num 1) (.num 32))) (.num 1)))],
    .give (some (.name "value"))]

/-- Av1 5.3.1, with what it asks of streams. -/
def Checked.open_bitstream_unit : Function where
  name := "open_bitstream_unit"
  «section» := "5.3.1"
  parameters := ["sz"]
  body := [
    .said "B.3/note-1" [
      .assign (.name "Obu_Start") .is (.call "get_position" [])],
    .step (.call "obu_header" []),
    .branch (.name "obu_has_size_field")
      (.block [
        .read (.name "obu_size") (some (.call "leb128" []))])
      (.block [
        .assign (.name "obu_size") .is (.between .minus (.between .minus (.name "sz") (.num 1)) (.name "obu_extension_flag"))]),
    .assign (.name "startPosition") .is (.call "get_position" []),
    .said "B.3/note-1" [
      .branch (.between .and (.name "Is_Delimited") (.name "obu_has_size_field"))
        (.require (.between .eq (.name "obu_size") (.between .minus (.name "sz") (.between .over (.paren (.between .minus (.name "startPosition") (.name "Obu_Start"))) (.num 8))))) .skip],
    .branch (.between .and (.between .and (.between .and (.between .ne (.name "obu_type") (.name "OBU_SEQUENCE_HEADER")) (.between .ne (.name "obu_type") (.name "OBU_TEMPORAL_DELIMITER"))) (.between .ne (.name "OperatingPointIdc") (.num 0))) (.between .eq (.name "obu_extension_flag") (.num 1)))
      (.block [
        .assign (.name "inTemporalLayer") .is (.between .bitAnd (.paren (.between .right (.name "OperatingPointIdc") (.name "temporal_id"))) (.num 1)),
        .assign (.name "inSpatialLayer") .is (.between .bitAnd (.paren (.between .right (.name "OperatingPointIdc") (.paren (.between .plus (.name "spatial_id") (.num 8))))) (.num 1)),
        .branch (.between .or (.before .not (.name "inTemporalLayer")) (.before .not (.name "inSpatialLayer")))
          (.block [
            .step (.call "drop_obu" []),
            .give none]) .skip]) .skip,
    .branch (.between .eq (.name "obu_type") (.name "OBU_SEQUENCE_HEADER"))
      (.step (.call "sequence_header_obu" []))
      (.branch (.between .eq (.name "obu_type") (.name "OBU_TEMPORAL_DELIMITER"))
        (.step (.call "temporal_delimiter_obu" []))
        (.branch (.between .eq (.name "obu_type") (.name "OBU_FRAME_HEADER"))
          (.step (.call "frame_header_obu" []))
          (.branch (.between .eq (.name "obu_type") (.name "OBU_REDUNDANT_FRAME_HEADER"))
            (.step (.call "frame_header_obu" []))
            (.branch (.between .eq (.name "obu_type") (.name "OBU_TILE_GROUP"))
              (.step (.call "tile_group_obu" [.name "obu_size"]))
              (.branch (.between .eq (.name "obu_type") (.name "OBU_METADATA"))
                (.step (.call "metadata_obu" []))
                (.branch (.between .eq (.name "obu_type") (.name "OBU_FRAME"))
                  (.step (.call "frame_obu" [.name "obu_size"]))
                  (.branch (.between .eq (.name "obu_type") (.name "OBU_TILE_LIST"))
                    (.step (.call "tile_list_obu" []))
                    (.branch (.between .eq (.name "obu_type") (.name "OBU_PADDING"))
                      (.step (.call "padding_obu" []))
                      (.step (.call "reserved_obu" [])))))))))),
    .assign (.name "currentPosition") .is (.call "get_position" []),
    .assign (.name "payloadBits") .is (.between .minus (.name "currentPosition") (.name "startPosition")),
    .branch (.between .and (.between .and (.between .and (.between .gt (.name "obu_size") (.num 0)) (.between .ne (.name "obu_type") (.name "OBU_TILE_GROUP"))) (.between .ne (.name "obu_type") (.name "OBU_TILE_LIST"))) (.between .ne (.name "obu_type") (.name "OBU_FRAME")))
      (.block [
        .step (.call "trailing_bits" [.between .minus (.between .times (.name "obu_size") (.num 8)) (.name "payloadBits")])]) .skip]

/-- Av1 5.3.2, with what it asks of streams. -/
def Checked.obu_header : Function where
  name := "obu_header"
  «section» := "5.3.2"
  parameters := []
  body := [
    .said "6.4.1/12,13" [
      .assign (.name "Is_Dropped") .is (.num 0)],
    .assign (.name "temporal_id") .is (.num 0),
    .assign (.name "spatial_id") .is (.num 0),
    .read (.name "obu_forbidden_bit") (some (.call "f" [.num 1])),
    .said "6.2.2/2" [
      .require (.between .eq (.name "obu_forbidden_bit") (.num 0))],
    .read (.name "obu_type") (some (.call "f" [.num 4])),
    .said "7.5/2" [
      .require (.between .or (.between .or (.between .gt (.name "Unit_Count") (.num 0)) (.between .eq (.name "obu_type") (.name "OBU_TEMPORAL_DELIMITER"))) (.name "Is_Large_Scale")),
      .branch (.between .or (.between .eq (.name "obu_type") (.name "OBU_FRAME_HEADER")) (.between .eq (.name "obu_type") (.name "OBU_FRAME")))
        (.assign (.name "Unit_Has_Header") .is (.num 1)) .skip],
    .said "B.3/5" [
      .branch (.name "Is_Delimited")
        (.block [
          .require (.between .eq (.paren (.between .and (.between .eq (.name "Frame_Units") (.num 1)) (.between .eq (.name "Unit_Obus") (.num 0)))) (.paren (.between .eq (.name "obu_type") (.name "OBU_TEMPORAL_DELIMITER")))),
          .assign (.name "Unit_Obus") .is (.between .plus (.name "Unit_Obus") (.num 1))]) .skip],
    .read (.name "obu_extension_flag") (some (.call "f" [.num 1])),
    .said "6.2.2/5" [
      .branch (.between .or (.between .or (.between .eq (.name "obu_type") (.name "OBU_SEQUENCE_HEADER")) (.between .eq (.name "obu_type") (.name "OBU_TEMPORAL_DELIMITER"))) (.between .eq (.name "obu_type") (.name "OBU_TILE_LIST")))
        (.require (.between .eq (.name "obu_extension_flag") (.num 0))) .skip],
    .said "6.4.1/16" [
      .branch (.between .and (.name "Has_Sequence") (.paren (.between .or (.between .or (.between .or (.between .eq (.name "obu_type") (.name "OBU_FRAME_HEADER")) (.between .eq (.name "obu_type") (.name "OBU_REDUNDANT_FRAME_HEADER"))) (.between .eq (.name "obu_type") (.name "OBU_FRAME"))) (.between .eq (.name "obu_type") (.name "OBU_TILE_GROUP")))))
        (.block [
          .forLoop (.assign (.name "op") .is (.num 0)) (.between .le (.name "op") (.name "operating_points_cnt_minus_1")) (.step (.after (.name "op") true))
            (.require (.between .or (.between .eq (.at (.name "operating_point_idc") (.name "op")) (.num 0)) (.between .eq (.name "obu_extension_flag") (.num 1))))]) .skip],
    .said "6.4.1/26" [
      .branch (.between .and (.between .and (.name "Has_Sequence") (.between .ne (.name "obu_type") (.name "OBU_SEQUENCE_HEADER"))) (.between .eq (.name "OperatingPointIdc") (.num 0)))
        (.require (.between .eq (.name "obu_extension_flag") (.num 0))) .skip],
    .read (.name "obu_has_size_field") (some (.call "f" [.num 1])),
    .said "5.2/1" [
      .require (.between .or (.name "Is_Delimited") (.between .eq (.name "obu_has_size_field") (.num 1)))],
    .read (.name "obu_reserved_1bit") (some (.call "f" [.num 1])),
    .said "6.2.2/10" [
      .require (.between .eq (.name "obu_reserved_1bit") (.num 0))],
    .branch (.between .eq (.name "obu_extension_flag") (.num 1))
      (.step (.call "obu_extension_header" [])) .skip,
    .said "7.5/14" [
      .branch (.between .or (.between .or (.between .or (.between .eq (.name "obu_type") (.name "OBU_FRAME_HEADER")) (.between .eq (.name "obu_type") (.name "OBU_REDUNDANT_FRAME_HEADER"))) (.between .eq (.name "obu_type") (.name "OBU_FRAME"))) (.between .eq (.name "obu_type") (.name "OBU_TILE_GROUP")))
        (.block [
          .branch (.before .not (.name "obu_extension_flag"))
            (.assign (.name "Unit_Base_Alone") .is (.num 1))
            (.branch (.between .or (.between .gt (.name "spatial_id") (.num 0)) (.between .gt (.name "temporal_id") (.num 0)))
              (.assign (.name "Unit_Enhancement") .is (.num 1)) .skip)]) .skip]]

/-- Av1 5.3.3, with what it asks of streams. -/
def Checked.obu_extension_header : Function where
  name := "obu_extension_header"
  «section» := "5.3.3"
  parameters := []
  body := [
    .read (.name "temporal_id") (some (.call "f" [.num 3])),
    .read (.name "spatial_id") (some (.call "f" [.num 2])),
    .read (.name "extension_header_reserved_3bits") (some (.call "f" [.num 3])),
    .said "6.2.3/5" [
      .require (.between .eq (.name "extension_header_reserved_3bits") (.num 0))],
    .said "7.5/13" [
      .branch (.between .ne (.name "obu_type") (.name "OBU_TEMPORAL_DELIMITER"))
        (.block [
          .require (.between .or (.before .not (.there (.at (.name "Layer_Time") (.name "spatial_id")))) (.between .eq (.at (.name "Layer_Time") (.name "spatial_id")) (.name "temporal_id"))),
          .forLoop (.assign (.name "layer") .is (.num 0)) (.between .lt (.name "layer") (.num 4)) (.step (.after (.name "layer") true))
            (.branch (.between .and (.there (.at (.name "Layer_Time") (.name "layer"))) (.between .ne (.at (.name "Layer_Time") (.name "layer")) (.name "temporal_id")))
              (.assign (.name "Unit_Several_Times") .is (.num 1)) .skip),
          .assign (.at (.name "Layer_Time") (.name "spatial_id")) .is (.name "temporal_id")]) .skip],
    .said "7.5/15" [
      .branch (.between .ne (.name "obu_type") (.name "OBU_TEMPORAL_DELIMITER"))
        (.block [
          .require (.between .ge (.name "spatial_id") (.name "Last_Spatial")),
          .assign (.name "Last_Spatial") .is (.name "spatial_id")]) .skip]]

/-- Av1 5.3.4, with what it asks of streams. -/
def Checked.trailing_bits : Function where
  name := "trailing_bits"
  «section» := "5.3.4"
  parameters := ["nbBits"]
  body := [
    .said "6.2.4/2" [
      .require (.between .gt (.name "nbBits") (.num 0))],
    .said "5.4/note-1" [
      .branch (.before .not (.call "is_read_whole" []))
        (.block [
          .assign (.name "isThere") .is (.num 0),
          .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.name "nbBits")) (.step (.after (.name "at") true))
            (.assign (.name "isThere") .is (.between .or (.name "isThere") (.call "bit_at" [.between .plus (.call "get_position" []) (.name "at")]))),
          .require (.name "isThere")]) .skip],
    .read (.name "trailing_one_bit") (some (.call "f" [.num 1])),
    .said "6.2.4/1" [
      .require (.between .or (.before .not (.call "is_read_whole" [])) (.between .eq (.name "trailing_one_bit") (.num 1)))],
    .step (.after (.name "nbBits") false),
    .whileLoop (.between .gt (.name "nbBits") (.num 0))
      (.block [
        .read (.name "trailing_zero_bit") (some (.call "f" [.num 1])),
        .said "6.2.4/3" [
          .require (.between .or (.before .not (.call "is_read_whole" [])) (.between .eq (.name "trailing_zero_bit") (.num 0)))],
        .step (.after (.name "nbBits") false)])]

/-- Av1 5.3.5, with what it asks of streams. -/
def Checked.byte_alignment : Function where
  name := "byte_alignment"
  «section» := "5.3.5"
  parameters := []
  body := [
    .whileLoop (.between .bitAnd (.call "get_position" []) (.num 7))
      (.block [
        .read (.name "zero_bit") (some (.call "f" [.num 1])),
        .said "6.2.5/1" [
          .require (.between .eq (.name "zero_bit") (.num 0))]])]

/-- Av1 5.5.1, with what it asks of streams. -/
def Checked.sequence_header_obu : Function where
  name := "sequence_header_obu"
  «section» := "5.5.1"
  parameters := []
  body := [
    .said "7.5/18" [
      .require (.between .or (.before .not (.name "Unit_Has_Header")) (.name "Unit_Has_Sequence")),
      .assign (.name "Unit_Has_Sequence") .is (.num 1)],
    .said "7.5/17" [
      .assign (.name "Header_Start") .is (.call "get_position" []),
      .forget (.name "Parameters_End")],
    .read (.name "seq_profile") (some (.call "f" [.num 3])),
    .said "6.4.1/2" [
      .require (.between .le (.name "seq_profile") (.num 2))],
    .read (.name "still_picture") (some (.call "f" [.num 1])),
    .read (.name "reduced_still_picture_header") (some (.call "f" [.num 1])),
    .said "6.4.1/7" [
      .require (.between .or (.before .not (.name "reduced_still_picture_header")) (.between .eq (.name "still_picture") (.num 1)))],
    .branch (.name "reduced_still_picture_header")
      (.block [
        .assign (.name "timing_info_present_flag") .is (.num 0),
        .assign (.name "decoder_model_info_present_flag") .is (.num 0),
        .assign (.name "initial_display_delay_present_flag") .is (.num 0),
        .assign (.name "operating_points_cnt_minus_1") .is (.num 0),
        .assign (.at (.name "operating_point_idc") (.num 0)) .is (.num 0),
        .said "6.4.1/15" [
          .branch (.before .not (.name "reduced_still_picture_header"))
            (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "i")) (.step (.after (.name "j") true))
              (.require (.between .ne (.at (.name "operating_point_idc") (.name "i")) (.at (.name "operating_point_idc") (.name "j"))))) .skip],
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
            .said "6.4.1/15" [
              .branch (.before .not (.name "reduced_still_picture_header"))
                (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "i")) (.step (.after (.name "j") true))
                  (.require (.between .ne (.at (.name "operating_point_idc") (.name "i")) (.at (.name "operating_point_idc") (.name "j"))))) .skip],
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
    .read (.name "film_grain_params_present") (some (.call "f" [.num 1])),
    .said "6.4.1/16" [
      .assign (.name "Has_Sequence") .is (.num 1)],
    .said "7.5/17" [
      .assign (.name "count") .is (.num 0),
      .assign (.name "isOther") .is (.num 0),
      .forLoop (.assign (.name "at") .is (.name "Header_Start")) (.between .lt (.name "at") (.call "get_position" [])) (.step (.after (.name "at") true))
        (.block [
          .forLoop (.assign (.name "op") .is (.num 0)) (.between .lt (.name "op") (.num 32)) (.step (.after (.name "op") true))
            (.branch (.between .and (.there (.at (.name "Parameters_End") (.name "op"))) (.between .eq (.name "at") (.at (.name "Parameters_Start") (.name "op"))))
              (.assign (.name "at") .is (.at (.name "Parameters_End") (.name "op"))) .skip),
          .branch (.between .or (.before .not (.there (.at (.name "Header_Bits") (.name "count")))) (.between .ne (.at (.name "Header_Bits") (.name "count")) (.call "bit_at" [.name "at"])))
            (.assign (.name "isOther") .is (.num 1)) .skip,
          .assign (.at (.name "New_Bits") (.name "count")) .is (.call "bit_at" [.name "at"]),
          .step (.after (.name "count") true)]),
      .branch (.between .or (.between .or (.name "isOther") (.before .not (.there (.name "Header_Count")))) (.between .ne (.name "Header_Count") (.name "count")))
        (.block [
          .assign (.name "Has_Change") .is (.num 1),
          .assign (.name "Header_Number") .is (.between .plus (.name "Header_Number") (.num 1))]) .skip,
      .assign (.name "Header_Bits") .is (.name "New_Bits"),
      .assign (.name "Header_Count") .is (.name "count")],
    .said "6.4.5/3" [
      .forLoop (.assign (.name "op") .is (.num 0)) (.between .le (.name "op") (.name "operating_points_cnt_minus_1")) (.step (.after (.name "op") true))
        (.block [
          .assign (.at (.name "New_Delay") (.name "op")) .is (.before .minus (.num 1)),
          .branch (.between .and (.name "decoder_model_info_present_flag") (.at (.name "decoder_model_present_for_this_op") (.name "op")))
            (.assign (.at (.name "New_Delay") (.name "op")) .is (.between .plus (.at (.name "decoder_buffer_delay") (.name "op")) (.at (.name "encoder_buffer_delay") (.name "op")))) .skip]),
      .assign (.name "Has_New_Delay") .is (.num 1)],
    .said "7.3.1/35,36,37,38,39,40,41,42,43,44,45" [
      .branch (.name "Is_Large_Scale")
        (.block [
          .require (.between .and (.between .and (.between .and (.between .and (.between .eq (.name "enable_superres") (.num 0)) (.between .eq (.name "enable_order_hint") (.num 0))) (.between .eq (.name "still_picture") (.num 0))) (.between .eq (.name "film_grain_params_present") (.num 0))) (.between .eq (.name "timing_info_present_flag") (.num 0))),
          .require (.between .and (.between .and (.between .and (.between .eq (.name "decoder_model_info_present_flag") (.num 0)) (.between .eq (.name "initial_display_delay_present_flag") (.num 0))) (.between .eq (.name "enable_restoration") (.num 0))) (.between .eq (.name "enable_cdef") (.num 0))),
          .require (.between .eq (.name "mono_chrome") (.num 0))]) .skip]]

/-- Av1 5.5.2, with what it asks of streams. -/
def Checked.color_config : Function where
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
        .said "6.4.2/9" [
          .branch (.between .eq (.name "matrix_coefficients") (.name "MC_IDENTITY"))
            (.require (.between .and (.between .eq (.name "subsampling_x") (.num 0)) (.between .eq (.name "subsampling_y") (.num 0)))) .skip],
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
    .read (.name "separate_uv_delta_q") (some (.call "f" [.num 1])),
    .said "6.4.2/9" [
      .branch (.between .eq (.name "matrix_coefficients") (.name "MC_IDENTITY"))
        (.require (.between .and (.between .eq (.name "subsampling_x") (.num 0)) (.between .eq (.name "subsampling_y") (.num 0)))) .skip]]

/-- Av1 5.5.3, with what it asks of streams. -/
def Checked.timing_info : Function where
  name := "timing_info"
  «section» := "5.5.3"
  parameters := []
  body := [
    .read (.name "num_units_in_display_tick") (some (.call "f" [.num 32])),
    .said "6.4.3/2" [
      .require (.between .gt (.name "num_units_in_display_tick") (.num 0))],
    .read (.name "time_scale") (some (.call "f" [.num 32])),
    .said "6.4.3/4" [
      .require (.between .gt (.name "time_scale") (.num 0))],
    .read (.name "equal_picture_interval") (some (.call "f" [.num 1])),
    .branch (.name "equal_picture_interval")
      (.block [
        .read (.name "num_ticks_per_picture_minus_1") (some (.call "uvlc" [])),
        .said "6.4.3/7" [
          .require (.between .le (.name "num_ticks_per_picture_minus_1") (.between .minus (.paren (.between .left (.num 1) (.num 32))) (.num 2)))]]) .skip]

/-- Av1 5.5.4, with what it asks of streams. -/
def Checked.decoder_model_info : Function where
  name := "decoder_model_info"
  «section» := "5.5.4"
  parameters := []
  body := [
    .read (.name "buffer_delay_length_minus_1") (some (.call "f" [.num 5])),
    .read (.name "num_units_in_decoding_tick") (some (.call "f" [.num 32])),
    .said "6.4.4/3" [
      .require (.between .gt (.name "num_units_in_decoding_tick") (.num 0))],
    .read (.name "buffer_removal_time_length_minus_1") (some (.call "f" [.num 5])),
    .read (.name "frame_presentation_time_length_minus_1") (some (.call "f" [.num 5]))]

/-- Av1 5.5.5, with what it asks of streams. -/
def Checked.operating_parameters_info : Function where
  name := "operating_parameters_info"
  «section» := "5.5.5"
  parameters := ["op"]
  body := [
    .said "7.5/17" [
      .assign (.at (.name "Parameters_Start") (.name "op")) .is (.call "get_position" [])],
    .assign (.name "n") .is (.between .plus (.name "buffer_delay_length_minus_1") (.num 1)),
    .read (.at (.name "decoder_buffer_delay") (.name "op")) (some (.call "f" [.name "n"])),
    .read (.at (.name "encoder_buffer_delay") (.name "op")) (some (.call "f" [.name "n"])),
    .read (.at (.name "low_delay_mode_flag") (.name "op")) (some (.call "f" [.num 1])),
    .said "7.5/17" [
      .assign (.at (.name "Parameters_End") (.name "op")) .is (.call "get_position" [])]]

/-- Av1 5.6, with what it asks of streams. -/
def Checked.temporal_delimiter_obu : Function where
  name := "temporal_delimiter_obu"
  «section» := "5.6"
  parameters := []
  body := [
    .said "6.10.1/8" [
      .require (.between .eq (.name "SeenFrameHeader") (.num 0))],
    .said "7.5/8" [
      .branch (.between .and (.between .and (.between .gt (.name "Unit_Count") (.num 0)) (.name "Has_Sequence")) (.between .eq (.name "OperatingPointIdc") (.num 0)))
        (.require (.between .eq (.name "Unit_Shown") (.num 1))) .skip],
    .said "7.5/2" [
      .require (.between .or (.between .eq (.name "Unit_Count") (.num 0)) (.name "Unit_Has_Header"))],
    .said "7.5/11" [
      .branch (.between .and (.between .and (.between .gt (.name "Unit_Count") (.num 0)) (.name "Has_Sequence")) (.between .ne (.name "OperatingPointIdc") (.num 0)))
        (.block [
          .forLoop (.assign (.name "layer") .is (.num 0)) (.between .lt (.name "layer") (.num 4)) (.step (.after (.name "layer") true))
            (.require (.between .or (.between .or (.before .not (.there (.at (.name "Layer_Time") (.name "layer")))) (.before .not (.at (.name "Layer_Has_Frame") (.name "layer")))) (.paren (.between .and (.between .eq (.at (.name "Layer_Shown") (.name "layer")) (.num 1)) (.at (.name "Layer_Is_Last") (.name "layer"))))))]) .skip],
    .said "7.5/14" [
      .branch (.name "Unit_Begins")
        (.block [
          .assign (.name "Has_Enhancement") .is (.num 0),
          .assign (.name "Has_Base_Alone") .is (.num 0)]) .skip,
      .assign (.name "Has_Enhancement") .is (.between .or (.name "Has_Enhancement") (.name "Unit_Enhancement")),
      .assign (.name "Has_Base_Alone") .is (.between .or (.name "Has_Base_Alone") (.name "Unit_Base_Alone")),
      .require (.between .or (.before .not (.name "Has_Base_Alone")) (.before .not (.name "Has_Enhancement")))],
    .said "6.7.6.1/4" [
      .branch (.name "Unit_Begins")
        (.block [
          .assign (.name "Has_Temporal_Group") .is (.num 0),
          .assign (.name "Has_Several_Times") .is (.num 0)]) .skip,
      .assign (.name "Has_Temporal_Group") .is (.between .or (.name "Has_Temporal_Group") (.name "Unit_Temporal_Group")),
      .assign (.name "Has_Several_Times") .is (.between .or (.name "Has_Several_Times") (.name "Unit_Several_Times")),
      .require (.between .or (.before .not (.name "Has_Temporal_Group")) (.before .not (.name "Has_Several_Times")))],
    .said "6.7.6.1/8" [
      .branch (.name "Unit_Begins")
        (.block [
          .assign (.name "Has_Layer_References") .is (.num 0),
          .assign (.name "Layer_Uses") .is (.every (.num 0))]) .skip,
      .assign (.name "Has_Layer_References") .is (.between .or (.name "Has_Layer_References") (.name "Unit_Layer_References")),
      .forLoop (.assign (.name "layer") .is (.num 0)) (.between .lt (.name "layer") (.num 4)) (.step (.after (.name "layer") true))
        (.block [
          .assign (.at (.name "Layer_Uses") (.name "layer")) .is (.between .bitOr (.at (.name "Layer_Uses") (.name "layer")) (.at (.name "Unit_Layer_Uses") (.name "layer"))),
          .branch (.between .and (.name "Has_Layer_References") (.between .le (.name "layer") (.name "spatial_layers_cnt_minus_1")))
            (.block [
              .branch (.at (.name "Layer_Uses") (.name "layer"))
                (.require (.between .and (.between .lt (.at (.name "spatial_layer_ref_id") (.name "layer")) (.num 4)) (.between .eq (.at (.name "Layer_Uses") (.name "layer")) (.paren (.between .left (.num 1) (.at (.name "spatial_layer_ref_id") (.name "layer")))))))
                (.branch (.between .and (.name "Unit_Layer_References") (.at (.name "Unit_Layer_Coded") (.name "layer")))
                  (.require (.between .eq (.at (.name "spatial_layer_ref_id") (.name "layer")) (.num 255))) .skip)]) .skip])],
    .assign (.name "SeenFrameHeader") .is (.num 0),
    .said "7.5/2" [
      .assign (.name "Unit_Count") .is (.between .plus (.name "Unit_Count") (.num 1)),
      .assign (.name "Unit_Shown") .is (.num 0),
      .assign (.name "Unit_Has_Sequence") .is (.num 0),
      .assign (.name "Unit_Has_Header") .is (.num 0),
      .assign (.name "Unit_Begins") .is (.num 0),
      .assign (.name "Unit_Is_Known") .is (.num 0),
      .assign (.name "Unit_Layer_References") .is (.num 0),
      .assign (.name "Unit_Layer_Uses") .is (.every (.num 0)),
      .assign (.name "Unit_Layer_Coded") .is (.every (.num 0)),
      .assign (.name "Unit_Temporal_Group") .is (.num 0),
      .assign (.name "Unit_Several_Times") .is (.num 0),
      .assign (.name "Unit_Enhancement") .is (.num 0),
      .assign (.name "Unit_Base_Alone") .is (.num 0),
      .assign (.name "Last_Spatial") .is (.num 0),
      .assign (.name "Layer_Shown") .is (.every (.num 0)),
      .assign (.name "Layer_Is_Last") .is (.every (.num 1)),
      .assign (.name "Layer_Has_Frame") .is (.every (.num 0)),
      .forget (.name "Layer_Time")]]

/-- Av1 5.8.1, with what it asks of streams. -/
def Checked.metadata_obu : Function where
  name := "metadata_obu"
  «section» := "5.8.1"
  parameters := []
  body := [
    .read (.name "metadata_type") (some (.call "leb128" [])),
    .said "6.7.1/3,table-1" [
      .branch (.between .or (.between .or (.between .or (.between .eq (.name "metadata_type") (.name "METADATA_TYPE_HDR_CLL")) (.between .eq (.name "metadata_type") (.name "METADATA_TYPE_HDR_MDCV"))) (.between .eq (.name "metadata_type") (.name "METADATA_TYPE_SCALABILITY"))) (.between .eq (.name "metadata_type") (.name "METADATA_TYPE_TIMECODE")))
        (.require (.between .eq (.name "obu_extension_flag") (.num 0))) .skip],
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

/-- Av1 5.8.2, with what it asks of streams. -/
def Checked.metadata_itut_t35 : Function where
  name := "metadata_itut_t35"
  «section» := "5.8.2"
  parameters := []
  body := [
    .read (.name "itu_t_t35_country_code") (some (.call "f" [.num 8])),
    .branch (.between .eq (.name "itu_t_t35_country_code") (.num 255))
      (.block [
        .read (.name "itu_t_t35_country_code_extension_byte") (some (.call "f" [.num 8]))]) .skip,
    .read (.name "itu_t_t35_payload_bytes") none,
    .said "6.7.2/3,4" [
      .assign (.name "Payload_Start") .is (.call "get_position" [])]]

/-- Av1 5.8.6, with what it asks of streams. -/
def Checked.scalability_structure : Function where
  name := "scalability_structure"
  «section» := "5.8.6"
  parameters := []
  body := [
    .read (.name "spatial_layers_cnt_minus_1") (some (.call "f" [.num 2])),
    .read (.name "spatial_layer_dimensions_present_flag") (some (.call "f" [.num 1])),
    .read (.name "spatial_layer_description_present_flag") (some (.call "f" [.num 1])),
    .read (.name "temporal_group_description_present_flag") (some (.call "f" [.num 1])),
    .said "6.7.6.1/4" [
      .assign (.name "Unit_Temporal_Group") .is (.between .or (.name "Unit_Temporal_Group") (.name "temporal_group_description_present_flag"))],
    .read (.name "scalability_structure_reserved_3bits") (some (.call "f" [.num 3])),
    .said "6.7.6.1/5" [
      .require (.between .eq (.name "scalability_structure_reserved_3bits") (.num 0))],
    .branch (.name "spatial_layer_dimensions_present_flag")
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.name "spatial_layers_cnt_minus_1")) (.step (.after (.name "i") true))
          (.block [
            .read (.at (.name "spatial_layer_max_width") (.name "i")) (some (.call "f" [.num 16])),
            .said "6.7.6.1/6" [
              .require (.between .le (.at (.name "spatial_layer_max_width") (.name "i")) (.between .plus (.name "max_frame_width_minus_1") (.num 1)))],
            .read (.at (.name "spatial_layer_max_height") (.name "i")) (some (.call "f" [.num 16])),
            .said "6.7.6.1/7" [
              .require (.between .le (.at (.name "spatial_layer_max_height") (.name "i")) (.between .plus (.name "max_frame_height_minus_1") (.num 1)))]])]) .skip,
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
            .said "6.7.6.1/10" [
              .require (.between .or (.between .ne (.name "i") (.num 0)) (.between .eq (.at (.name "temporal_group_temporal_id") (.name "i")) (.num 0)))],
            .read (.at (.name "temporal_group_temporal_switching_up_point_flag") (.name "i")) (some (.call "f" [.num 1])),
            .read (.at (.name "temporal_group_spatial_switching_up_point_flag") (.name "i")) (some (.call "f" [.num 1])),
            .read (.at (.name "temporal_group_ref_cnt") (.name "i")) (some (.call "f" [.num 3])),
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.at (.name "temporal_group_ref_cnt") (.name "i"))) (.step (.after (.name "j") true))
              (.block [
                .read (.at (.at (.name "temporal_group_ref_pic_diff") (.name "i")) (.name "j")) (some (.call "f" [.num 8]))])])]) .skip,
    .said "6.7.6.1/8" [
      .assign (.name "Unit_Layer_References") .is (.name "spatial_layer_description_present_flag")]]

/-- Av1 5.8.7, with what it asks of streams. -/
def Checked.metadata_timecode : Function where
  name := "metadata_timecode"
  «section» := "5.8.7"
  parameters := []
  body := [
    .read (.name "counting_type") (some (.call "f" [.num 5])),
    .read (.name "full_timestamp_flag") (some (.call "f" [.num 1])),
    .read (.name "discontinuity_flag") (some (.call "f" [.num 1])),
    .read (.name "cnt_dropped_flag") (some (.call "f" [.num 1])),
    .read (.name "n_frames") (some (.call "f" [.num 9])),
    .said "6.7.7/8" [
      .branch (.name "timing_info_present_flag")
        (.require (.between .lt (.between .times (.between .times (.name "n_frames") (.num 2)) (.name "num_units_in_display_tick")) (.name "time_scale"))) .skip],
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
        .read (.name "time_offset_value") (some (.call "f" [.name "time_offset_length"]))]) .skip,
    .said "6.7.7/10" [
      .require (.between .and (.there (.name "seconds_value")) (.between .le (.name "seconds_value") (.num 59)))],
    .said "6.7.7/12" [
      .require (.between .and (.there (.name "minutes_value")) (.between .le (.name "minutes_value") (.num 59)))],
    .said "6.7.7/14" [
      .require (.between .and (.there (.name "hours_value")) (.between .le (.name "hours_value") (.num 23)))],
    .said "6.7.7/6" [
      .branch (.name "timing_info_present_flag")
        (.block [
          .assign (.name "clockTimestamp") .is (.call "clock_timestamp" []),
          .require (.between .or (.between .or (.name "discontinuity_flag") (.before .not (.there (.name "Last_Timestamp")))) (.between .ge (.name "clockTimestamp") (.name "Last_Timestamp"))),
          .assign (.name "Last_Timestamp") .is (.name "clockTimestamp")]) .skip]]

/-- Av1 5.9.1, with what it asks of streams. -/
def Checked.frame_header_obu : Function where
  name := "frame_header_obu"
  «section» := "5.9.1"
  parameters := []
  body := [
    .said "6.8.1/1" [
      .require (.between .eq (.name "Has_Sequence") (.num 1))],
    .said "6.8.1/note-1" [
      .branch (.between .eq (.name "SeenFrameHeader") (.num 0))
        (.assign (.name "Copy_Start") .is (.call "get_position" [])) .skip],
    .said "7.5/12" [
      .require (.between .or (.between .eq (.name "SeenFrameHeader") (.num 0)) (.between .eq (.name "obu_extension_flag") (.name "Frame_Extension"))),
      .assign (.name "Frame_Extension") .is (.name "obu_extension_flag")],
    .require (.choice (.between .eq (.name "obu_type") (.name "OBU_REDUNDANT_FRAME_HEADER")) (.between .eq (.name "SeenFrameHeader") (.num 1)) (.between .eq (.name "SeenFrameHeader") (.num 0))),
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

/-- Av1 5.9.2, with what it asks of streams. -/
def Checked.uncompressed_header : Function where
  name := "uncompressed_header"
  «section» := "5.9.2"
  parameters := []
  body := [
    .said "B.3/6" [
      .branch (.name "Is_Delimited")
        (.block [
          .require (.between .eq (.name "Unit_Frames") (.num 0)),
          .assign (.name "Unit_Frames") .is (.num 1)]) .skip],
    .branch (.name "frame_id_numbers_present_flag")
      (.block [
        .assign (.name "idLen") .is (.paren (.between .plus (.between .plus (.name "additional_frame_id_length_minus_1") (.name "delta_frame_id_length_minus_2")) (.num 3))),
        .said "6.8.2/5" [
          .require (.between .le (.name "idLen") (.num 16))]]) .skip,
    .assign (.name "allFrames") .is (.between .minus (.paren (.between .left (.num 1) (.name "NUM_REF_FRAMES"))) (.num 1)),
    .branch (.name "reduced_still_picture_header")
      (.block [
        .assign (.name "show_existing_frame") .is (.num 0),
        .said "6.8.2/2" [
          .require (.between .or (.between .ne (.name "obu_type") (.name "OBU_FRAME")) (.between .eq (.name "show_existing_frame") (.num 0)))],
        .assign (.name "frame_type") .is (.name "KEY_FRAME"),
        .assign (.name "FrameIsIntra") .is (.num 1),
        .assign (.name "show_frame") .is (.num 1),
        .assign (.name "showable_frame") .is (.num 0)])
      (.block [
        .read (.name "show_existing_frame") (some (.call "f" [.num 1])),
        .said "6.8.2/2" [
          .require (.between .or (.between .ne (.name "obu_type") (.name "OBU_FRAME")) (.between .eq (.name "show_existing_frame") (.num 0)))],
        .branch (.between .eq (.name "show_existing_frame") (.num 1))
          (.block [
            .read (.name "frame_to_show_map_idx") (some (.call "f" [.num 3])),
            .said "6.8.2/9" [
              .branch (.between .ne (.at (.name "RefFrameType") (.name "frame_to_show_map_idx")) (.name "KEY_FRAME"))
                (.require (.between .eq (.at (.name "Ref_Showable") (.name "frame_to_show_map_idx")) (.num 1))) .skip],
            .said "6.8.2/10" [
              .branch (.between .eq (.at (.name "RefFrameType") (.name "frame_to_show_map_idx")) (.name "KEY_FRAME"))
                (.require (.between .eq (.at (.name "Ref_Showable") (.name "frame_to_show_map_idx")) (.num 1))) .skip],
            .branch (.between .and (.name "decoder_model_info_present_flag") (.before .not (.name "equal_picture_interval")))
              (.block [
                .step (.call "temporal_point_info" [])]) .skip,
            .assign (.name "refresh_frame_flags") .is (.num 0),
            .said "6.8.2/32" [
              .require (.between .or (.between .ne (.name "frame_type") (.name "INTRA_ONLY_FRAME")) (.between .ne (.name "refresh_frame_flags") (.num 255)))],
            .branch (.name "frame_id_numbers_present_flag")
              (.block [
                .read (.name "display_frame_id") (some (.call "f" [.name "idLen"])),
                .said "6.8.2/4" [
                  .require (.between .and (.between .eq (.name "display_frame_id") (.at (.name "RefFrameId") (.name "frame_to_show_map_idx"))) (.between .eq (.at (.name "RefValid") (.name "frame_to_show_map_idx")) (.num 1)))]]) .skip,
            .assign (.name "frame_type") .is (.at (.name "RefFrameType") (.name "frame_to_show_map_idx")),
            .branch (.between .eq (.name "frame_type") (.name "KEY_FRAME"))
              (.block [
                .assign (.name "refresh_frame_flags") .is (.name "allFrames"),
                .said "6.8.2/32" [
                  .require (.between .or (.between .ne (.name "frame_type") (.name "INTRA_ONLY_FRAME")) (.between .ne (.name "refresh_frame_flags") (.num 255)))]]) .skip,
            .branch (.name "film_grain_params_present")
              (.block [
                .step (.call "load_grain_params" [.name "frame_to_show_map_idx"])]) .skip,
            .said "6.7.6.1/8" [
              .branch (.between .and (.between .eq (.name "show_existing_frame") (.num 0)) (.name "obu_extension_flag"))
                (.block [
                  .assign (.at (.name "Unit_Layer_Coded") (.name "spatial_id")) .is (.num 1),
                  .branch (.before .not (.name "FrameIsIntra"))
                    (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
                      (.branch (.between .and (.between .eq (.at (.name "Ref_Unit") (.at (.name "ref_frame_idx") (.name "i"))) (.name "Unit_Count")) (.between .ne (.at (.name "Ref_Spatial") (.at (.name "ref_frame_idx") (.name "i"))) (.name "spatial_id")))
                        (.assign (.at (.name "Unit_Layer_Uses") (.name "spatial_id")) .is (.between .bitOr (.at (.name "Unit_Layer_Uses") (.name "spatial_id")) (.paren (.between .left (.num 1) (.at (.name "Ref_Spatial") (.at (.name "ref_frame_idx") (.name "i"))))))) .skip)) .skip]) .skip],
            .said "6.8.1/note-1" [
              .assign (.name "Copy_End") .is (.call "get_position" [])],
            .said "7.5/3,4,5" [
              .assign (.name "Is_Beginning") .is (.call "look_at_header" [.name "show_existing_frame", .name "frame_type", .name "show_frame"])],
            .said "6.4.5/3" [
              .branch (.name "Has_New_Delay")
                (.block [
                  .assign (.name "Has_New_Delay") .is (.num 0),
                  .require (.call "are_delays_kept" [])]) .skip],
            .said "7.5/17" [
              .assign (.name "isWrong") .is (.between .and (.between .and (.name "Has_Change") (.name "Stream_Has_Frame")) (.before .not (.name "Is_Beginning"))),
              .assign (.name "Has_Change") .is (.num 0),
              .assign (.name "Stream_Has_Frame") .is (.num 1),
              .require (.before .not (.name "isWrong"))],
            .said "7.5/7,10,16" [
              .branch (.between .and (.paren (.between .or (.before .not (.name "Has_Frame")) (.between .ne (.name "Frame_Sequence") (.name "Sequence_Number")))) (.before .not (.name "Is_Large_Scale")))
                (.block [
                  .assign (.name "Has_Frame") .is (.num 1),
                  .assign (.name "Frame_Sequence") .is (.name "Sequence_Number"),
                  .require (.between .and (.between .and (.between .and (.name "Has_Sequence") (.between .eq (.name "frame_type") (.name "KEY_FRAME"))) (.between .eq (.name "show_frame") (.num 1))) (.between .eq (.name "show_existing_frame") (.num 0)))]) .skip],
            .said "7.5/8,11" [
              .assign (.name "layer") .is (.choice (.name "obu_extension_flag") (.name "spatial_id") (.num 0)),
              .assign (.name "Unit_Shown") .is (.between .plus (.name "Unit_Shown") (.paren (.between .or (.name "show_existing_frame") (.name "show_frame")))),
              .assign (.at (.name "Layer_Shown") (.name "layer")) .is (.between .plus (.at (.name "Layer_Shown") (.name "layer")) (.paren (.between .or (.name "show_existing_frame") (.name "show_frame")))),
              .assign (.at (.name "Layer_Is_Last") (.name "layer")) .is (.between .or (.name "show_existing_frame") (.name "show_frame")),
              .assign (.at (.name "Layer_Has_Frame") (.name "layer")) .is (.num 1)],
            .said "7.3.1/50,51,52,53,54,55,56,57,58,59,60,61,62,63" [
              .branch (.name "Is_Large_Scale")
                (.block [
                  .require (.between .and (.between .and (.between .and (.between .and (.between .eq (.name "show_existing_frame") (.num 0)) (.between .eq (.name "frame_type") (.name "INTER_FRAME"))) (.between .eq (.name "show_frame") (.num 1))) (.between .eq (.name "error_resilient_mode") (.num 0))) (.between .eq (.name "disable_cdf_update") (.num 1))),
                  .require (.between .and (.between .and (.between .and (.between .eq (.name "disable_frame_end_update_cdf") (.num 1)) (.between .eq (.name "delta_lf_present") (.num 0))) (.between .eq (.name "delta_q_present") (.num 0))) (.between .eq (.name "frame_size_override_flag") (.num 0))),
                  .require (.between .and (.between .and (.between .and (.between .eq (.name "refresh_frame_flags") (.num 0)) (.between .eq (.name "use_ref_frame_mvs") (.num 0))) (.paren (.between .or (.before .not (.name "segmentation_enabled")) (.between .eq (.name "segmentation_temporal_update") (.num 0))))) (.between .eq (.name "reference_select") (.num 0))),
                  .require (.between .and (.between .eq (.at (.name "loop_filter_level") (.num 0)) (.num 0)) (.between .eq (.at (.name "loop_filter_level") (.num 1)) (.num 0)))]) .skip],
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
        .said "6.8.2/14,15,16,17,18,19" [
          .branch (.between .and (.between .and (.name "frame_id_numbers_present_flag") (.paren (.between .or (.between .ne (.name "frame_type") (.name "KEY_FRAME")) (.between .eq (.name "show_frame") (.num 0))))) (.there (.name "PrevFrameID")))
            (.block [
              .require (.between .ne (.name "current_frame_id") (.name "PrevFrameID")),
              .assign (.name "diffFrameId") .is (.choice (.between .gt (.name "current_frame_id") (.name "PrevFrameID")) (.between .minus (.name "current_frame_id") (.name "PrevFrameID")) (.between .minus (.between .plus (.paren (.between .left (.num 1) (.name "idLen"))) (.name "current_frame_id")) (.name "PrevFrameID"))),
              .require (.between .lt (.name "diffFrameId") (.between .left (.num 1) (.paren (.between .minus (.name "idLen") (.num 1)))))]) .skip],
        .step (.call "mark_ref_frames" [.name "idLen"])])
      (.block [
        .assign (.name "current_frame_id") .is (.num 0),
        .said "6.8.2/14,15,16,17,18,19" [
          .branch (.between .and (.between .and (.name "frame_id_numbers_present_flag") (.paren (.between .or (.between .ne (.name "frame_type") (.name "KEY_FRAME")) (.between .eq (.name "show_frame") (.num 0))))) (.there (.name "PrevFrameID")))
            (.block [
              .require (.between .ne (.name "current_frame_id") (.name "PrevFrameID")),
              .assign (.name "diffFrameId") .is (.choice (.between .gt (.name "current_frame_id") (.name "PrevFrameID")) (.between .minus (.name "current_frame_id") (.name "PrevFrameID")) (.between .minus (.between .plus (.paren (.between .left (.num 1) (.name "idLen"))) (.name "current_frame_id")) (.name "PrevFrameID"))),
              .require (.between .lt (.name "diffFrameId") (.between .left (.num 1) (.paren (.between .minus (.name "idLen") (.num 1)))))]) .skip]]),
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
        .assign (.name "refresh_frame_flags") .is (.name "allFrames"),
        .said "6.8.2/32" [
          .require (.between .or (.between .ne (.name "frame_type") (.name "INTRA_ONLY_FRAME")) (.between .ne (.name "refresh_frame_flags") (.num 255)))]])
      (.block [
        .read (.name "refresh_frame_flags") (some (.call "f" [.num 8])),
        .said "6.8.2/32" [
          .require (.between .or (.between .ne (.name "frame_type") (.name "INTRA_ONLY_FRAME")) (.between .ne (.name "refresh_frame_flags") (.num 255)))]]),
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
              (.block [
                .read (.at (.name "ref_frame_idx") (.name "i")) (some (.call "f" [.num 3])),
                .said "6.8.2/38" [
                  .require (.call "is_of_this_format" [.at (.name "ref_frame_idx") (.name "i")])],
                .said "6.2.3/4" [
                  .require (.call "is_of_no_higher_layer" [.at (.name "ref_frame_idx") (.name "i")])]]) .skip,
            .branch (.name "frame_id_numbers_present_flag")
              (.block [
                .assign (.name "n") .is (.between .plus (.name "delta_frame_id_length_minus_2") (.num 2)),
                .read (.name "delta_frame_id_minus_1") (some (.call "f" [.name "n"])),
                .assign (.name "DeltaFrameId") .is (.between .plus (.name "delta_frame_id_minus_1") (.num 1)),
                .assign (.at (.name "expectedFrameId") (.name "i")) .is (.paren (.between .mod (.paren (.between .minus (.between .plus (.name "current_frame_id") (.paren (.between .left (.num 1) (.name "idLen")))) (.name "DeltaFrameId"))) (.paren (.between .left (.num 1) (.name "idLen"))))),
                .said "6.8.2/43" [
                  .require (.between .eq (.at (.name "expectedFrameId") (.name "i")) (.at (.name "RefFrameId") (.at (.name "ref_frame_idx") (.name "i"))))]]) .skip]),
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
    .step (.call "film_grain_params" []),
    .said "6.7.6.1/8" [
      .branch (.between .and (.between .eq (.name "show_existing_frame") (.num 0)) (.name "obu_extension_flag"))
        (.block [
          .assign (.at (.name "Unit_Layer_Coded") (.name "spatial_id")) .is (.num 1),
          .branch (.before .not (.name "FrameIsIntra"))
            (.forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
              (.branch (.between .and (.between .eq (.at (.name "Ref_Unit") (.at (.name "ref_frame_idx") (.name "i"))) (.name "Unit_Count")) (.between .ne (.at (.name "Ref_Spatial") (.at (.name "ref_frame_idx") (.name "i"))) (.name "spatial_id")))
                (.assign (.at (.name "Unit_Layer_Uses") (.name "spatial_id")) .is (.between .bitOr (.at (.name "Unit_Layer_Uses") (.name "spatial_id")) (.paren (.between .left (.num 1) (.at (.name "Ref_Spatial") (.at (.name "ref_frame_idx") (.name "i"))))))) .skip)) .skip]) .skip],
    .said "6.8.1/note-1" [
      .assign (.name "Copy_End") .is (.call "get_position" [])],
    .said "7.5/3,4,5" [
      .assign (.name "Is_Beginning") .is (.call "look_at_header" [.name "show_existing_frame", .name "frame_type", .name "show_frame"])],
    .said "6.4.5/3" [
      .branch (.name "Has_New_Delay")
        (.block [
          .assign (.name "Has_New_Delay") .is (.num 0),
          .require (.call "are_delays_kept" [])]) .skip],
    .said "7.5/17" [
      .assign (.name "isWrong") .is (.between .and (.between .and (.name "Has_Change") (.name "Stream_Has_Frame")) (.before .not (.name "Is_Beginning"))),
      .assign (.name "Has_Change") .is (.num 0),
      .assign (.name "Stream_Has_Frame") .is (.num 1),
      .require (.before .not (.name "isWrong"))],
    .said "7.5/7,10,16" [
      .branch (.between .and (.paren (.between .or (.before .not (.name "Has_Frame")) (.between .ne (.name "Frame_Sequence") (.name "Sequence_Number")))) (.before .not (.name "Is_Large_Scale")))
        (.block [
          .assign (.name "Has_Frame") .is (.num 1),
          .assign (.name "Frame_Sequence") .is (.name "Sequence_Number"),
          .require (.between .and (.between .and (.between .and (.name "Has_Sequence") (.between .eq (.name "frame_type") (.name "KEY_FRAME"))) (.between .eq (.name "show_frame") (.num 1))) (.between .eq (.name "show_existing_frame") (.num 0)))]) .skip],
    .said "7.5/8,11" [
      .assign (.name "layer") .is (.choice (.name "obu_extension_flag") (.name "spatial_id") (.num 0)),
      .assign (.name "Unit_Shown") .is (.between .plus (.name "Unit_Shown") (.paren (.between .or (.name "show_existing_frame") (.name "show_frame")))),
      .assign (.at (.name "Layer_Shown") (.name "layer")) .is (.between .plus (.at (.name "Layer_Shown") (.name "layer")) (.paren (.between .or (.name "show_existing_frame") (.name "show_frame")))),
      .assign (.at (.name "Layer_Is_Last") (.name "layer")) .is (.between .or (.name "show_existing_frame") (.name "show_frame")),
      .assign (.at (.name "Layer_Has_Frame") (.name "layer")) .is (.num 1)],
    .said "7.3.1/50,51,52,53,54,55,56,57,58,59,60,61,62,63" [
      .branch (.name "Is_Large_Scale")
        (.block [
          .require (.between .and (.between .and (.between .and (.between .and (.between .eq (.name "show_existing_frame") (.num 0)) (.between .eq (.name "frame_type") (.name "INTER_FRAME"))) (.between .eq (.name "show_frame") (.num 1))) (.between .eq (.name "error_resilient_mode") (.num 0))) (.between .eq (.name "disable_cdf_update") (.num 1))),
          .require (.between .and (.between .and (.between .and (.between .eq (.name "disable_frame_end_update_cdf") (.num 1)) (.between .eq (.name "delta_lf_present") (.num 0))) (.between .eq (.name "delta_q_present") (.num 0))) (.between .eq (.name "frame_size_override_flag") (.num 0))),
          .require (.between .and (.between .and (.between .and (.between .eq (.name "refresh_frame_flags") (.num 0)) (.between .eq (.name "use_ref_frame_mvs") (.num 0))) (.paren (.between .or (.before .not (.name "segmentation_enabled")) (.between .eq (.name "segmentation_temporal_update") (.num 0))))) (.between .eq (.name "reference_select") (.num 0))),
          .require (.between .and (.between .eq (.at (.name "loop_filter_level") (.num 0)) (.num 0)) (.between .eq (.at (.name "loop_filter_level") (.num 1)) (.num 0)))]) .skip]]

/-- Av1 5.9.5, with what it asks of streams. -/
def Checked.frame_size : Function where
  name := "frame_size"
  «section» := "5.9.5"
  parameters := []
  body := [
    .branch (.name "frame_size_override_flag")
      (.block [
        .assign (.name "n") .is (.between .plus (.name "frame_width_bits_minus_1") (.num 1)),
        .read (.name "frame_width_minus_1") (some (.call "f" [.name "n"])),
        .said "6.8.4/3" [
          .require (.between .le (.name "frame_width_minus_1") (.name "max_frame_width_minus_1"))],
        .assign (.name "n") .is (.between .plus (.name "frame_height_bits_minus_1") (.num 1)),
        .read (.name "frame_height_minus_1") (some (.call "f" [.name "n"])),
        .said "6.8.4/4,5" [
          .require (.between .le (.name "frame_height_minus_1") (.name "max_frame_height_minus_1"))],
        .assign (.name "FrameWidth") .is (.between .plus (.name "frame_width_minus_1") (.num 1)),
        .assign (.name "FrameHeight") .is (.between .plus (.name "frame_height_minus_1") (.num 1))])
      (.block [
        .assign (.name "FrameWidth") .is (.between .plus (.name "max_frame_width_minus_1") (.num 1)),
        .assign (.name "FrameHeight") .is (.between .plus (.name "max_frame_height_minus_1") (.num 1))]),
    .step (.call "superres_params" []),
    .step (.call "compute_image_size" [])]

/-- Av1 5.9.9, with what it asks of streams. -/
def Checked.compute_image_size : Function where
  name := "compute_image_size"
  «section» := "5.9.9"
  parameters := []
  body := [
    .assign (.name "MiCols") .is (.between .times (.num 2) (.paren (.between .right (.paren (.between .plus (.name "FrameWidth") (.num 7))) (.num 3)))),
    .assign (.name "MiRows") .is (.between .times (.num 2) (.paren (.between .right (.paren (.between .plus (.name "FrameHeight") (.num 7))) (.num 3)))),
    .said "6.8.6/3,4,5,6,7" [
      .branch (.before .not (.name "FrameIsIntra"))
        (.block [
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
            (.block [
              .require (.between .ge (.between .times (.num 2) (.name "FrameWidth")) (.at (.name "RefUpscaledWidth") (.at (.name "ref_frame_idx") (.name "i")))),
              .require (.between .ge (.between .times (.num 2) (.name "FrameHeight")) (.at (.name "RefFrameHeight") (.at (.name "ref_frame_idx") (.name "i")))),
              .require (.between .le (.name "FrameWidth") (.between .times (.num 16) (.at (.name "RefUpscaledWidth") (.at (.name "ref_frame_idx") (.name "i"))))),
              .require (.between .le (.name "FrameHeight") (.between .times (.num 16) (.at (.name "RefFrameHeight") (.at (.name "ref_frame_idx") (.name "i")))))])]) .skip]]

/-- Av1 5.9.11, with what it asks of streams. -/
def Checked.loop_filter_params : Function where
  name := "loop_filter_params"
  «section» := "5.9.11"
  parameters := []
  body := [
    .said "6.8.2/51" [
      .require (.between .or (.before .not (.name "CodedLossless")) (.between .eq (.name "delta_q_present") (.num 0)))],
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

/-- Av1 5.9.15, with what it asks of streams. -/
def Checked.tile_info : Function where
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
        .said "6.8.14/8" [
          .require (.between .le (.name "tileWidthSb") (.name "maxTileWidthSb"))],
        .assign (.name "i") .is (.num 0),
        .forLoop (.assign (.name "startSb") .is (.num 0)) (.between .lt (.name "startSb") (.name "sbCols")) (.assign (.name "startSb") .plus (.name "tileWidthSb"))
          (.block [
            .assign (.at (.name "MiColStarts") (.name "i")) .is (.between .left (.name "startSb") (.name "sbShift")),
            .assign (.name "i") .plus (.num 1)]),
        .assign (.at (.name "MiColStarts") (.name "i")) .is (.name "MiCols"),
        .assign (.name "TileCols") .is (.name "i"),
        .said "6.8.14/4" [
          .require (.between .le (.name "TileCols") (.name "MAX_TILE_COLS"))],
        .said "6.8.14/10" [
          .require (.between .or (.name "uniform_tile_spacing_flag") (.between .eq (.name "startSb") (.name "sbCols")))],
        .assign (.name "minLog2TileRows") .is (.call "Max" [.between .minus (.name "minLog2Tiles") (.name "TileColsLog2"), .num 0]),
        .assign (.name "TileRowsLog2") .is (.name "minLog2TileRows"),
        .whileLoop (.between .lt (.name "TileRowsLog2") (.name "maxLog2TileRows"))
          (.block [
            .read (.name "increment_tile_rows_log2") (some (.call "f" [.num 1])),
            .branch (.between .eq (.name "increment_tile_rows_log2") (.num 1))
              (.step (.after (.name "TileRowsLog2") true))
              (.leave)]),
        .assign (.name "tileHeightSb") .is (.between .right (.paren (.between .minus (.between .plus (.name "sbRows") (.paren (.between .left (.num 1) (.name "TileRowsLog2")))) (.num 1))) (.name "TileRowsLog2")),
        .said "6.8.14/9" [
          .require (.between .le (.between .times (.name "tileWidthSb") (.name "tileHeightSb")) (.name "maxTileAreaSb"))],
        .assign (.name "i") .is (.num 0),
        .forLoop (.assign (.name "startSb") .is (.num 0)) (.between .lt (.name "startSb") (.name "sbRows")) (.assign (.name "startSb") .plus (.name "tileHeightSb"))
          (.block [
            .assign (.at (.name "MiRowStarts") (.name "i")) .is (.between .left (.name "startSb") (.name "sbShift")),
            .assign (.name "i") .plus (.num 1)]),
        .assign (.at (.name "MiRowStarts") (.name "i")) .is (.name "MiRows"),
        .assign (.name "TileRows") .is (.name "i"),
        .said "6.8.14/7" [
          .require (.between .le (.name "TileRows") (.name "MAX_TILE_ROWS"))],
        .said "6.8.14/11" [
          .require (.between .or (.name "uniform_tile_spacing_flag") (.between .eq (.name "startSb") (.name "sbRows")))]])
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
        .said "6.8.14/4" [
          .require (.between .le (.name "TileCols") (.name "MAX_TILE_COLS"))],
        .said "6.8.14/10" [
          .require (.between .or (.name "uniform_tile_spacing_flag") (.between .eq (.name "startSb") (.name "sbCols")))],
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
        .said "6.8.14/7" [
          .require (.between .le (.name "TileRows") (.name "MAX_TILE_ROWS"))],
        .said "6.8.14/11" [
          .require (.between .or (.name "uniform_tile_spacing_flag") (.between .eq (.name "startSb") (.name "sbRows")))],
        .assign (.name "TileRowsLog2") .is (.call "tile_log2" [.num 1, .name "TileRows"])]),
    .branch (.between .or (.between .gt (.name "TileColsLog2") (.num 0)) (.between .gt (.name "TileRowsLog2") (.num 0)))
      (.block [
        .read (.name "context_update_tile_id") (some (.call "f" [.between .plus (.name "TileRowsLog2") (.name "TileColsLog2")])),
        .said "6.8.14/17" [
          .require (.between .lt (.name "context_update_tile_id") (.between .times (.name "TileCols") (.name "TileRows")))],
        .read (.name "tile_size_bytes_minus_1") (some (.call "f" [.num 2])),
        .assign (.name "TileSizeBytes") .is (.between .plus (.name "tile_size_bytes_minus_1") (.num 1))])
      (.block [
        .assign (.name "context_update_tile_id") .is (.num 0),
        .said "6.8.14/17" [
          .require (.between .lt (.name "context_update_tile_id") (.between .times (.name "TileCols") (.name "TileRows")))]]),
    .said "7.3.1/46,47,48,49" [
      .branch (.name "Is_Large_Scale")
        (.block [
          .forLoop (.assign (.name "tile") .is (.num 0)) (.between .lt (.name "tile") (.name "TileRows")) (.step (.after (.name "tile") true))
            (.require (.between .eq (.between .times (.paren (.between .minus (.at (.name "MiRowStarts") (.between .plus (.name "tile") (.num 1))) (.at (.name "MiRowStarts") (.name "tile")))) (.name "MI_SIZE")) (.paren (.choice (.name "use_128x128_superblock") (.num 128) (.num 64))))),
          .forLoop (.assign (.name "tile") .is (.num 0)) (.between .lt (.name "tile") (.name "TileCols")) (.step (.after (.name "tile") true))
            (.require (.between .eq (.between .minus (.at (.name "MiColStarts") (.between .plus (.name "tile") (.num 1))) (.at (.name "MiColStarts") (.name "tile"))) (.between .minus (.at (.name "MiColStarts") (.num 1)) (.at (.name "MiColStarts") (.num 0))))),
          .require (.between .eq (.between .mod (.paren (.between .times (.at (.name "MiColStarts") (.num 1)) (.name "MI_SIZE"))) (.paren (.choice (.name "use_128x128_superblock") (.num 128) (.num 64)))) (.num 0)),
          .require (.between .and (.between .eq (.name "FrameWidth") (.between .times (.name "MiCols") (.name "MI_SIZE"))) (.between .eq (.name "FrameHeight") (.between .times (.name "MiRows") (.name "MI_SIZE"))))]) .skip]]

/-- Av1 5.9.30, with what it asks of streams. -/
def Checked.film_grain_params : Function where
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
        .said "6.8.20/6" [
          .assign (.name "isReference") .is (.num 0),
          .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "REFS_PER_FRAME")) (.step (.after (.name "j") true))
            (.branch (.between .eq (.name "film_grain_params_ref_idx") (.at (.name "ref_frame_idx") (.name "j")))
              (.assign (.name "isReference") .is (.num 1)) .skip),
          .require (.name "isReference")],
        .assign (.name "tempGrainSeed") .is (.name "grain_seed"),
        .step (.call "load_grain_params" [.name "film_grain_params_ref_idx"]),
        .assign (.name "grain_seed") .is (.name "tempGrainSeed"),
        .give none]) .skip,
    .read (.name "num_y_points") (some (.call "f" [.num 4])),
    .said "6.8.20/10" [
      .require (.between .le (.name "num_y_points") (.num 14))],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "num_y_points")) (.step (.after (.name "i") true))
      (.block [
        .read (.at (.name "point_y_value") (.name "i")) (some (.call "f" [.num 8])),
        .said "6.8.20/12" [
          .require (.between .or (.between .eq (.name "i") (.num 0)) (.between .gt (.at (.name "point_y_value") (.name "i")) (.at (.name "point_y_value") (.between .minus (.name "i") (.num 1)))))],
        .read (.at (.name "point_y_scaling") (.name "i")) (some (.call "f" [.num 8]))]),
    .branch (.name "mono_chrome")
      (.block [
        .assign (.name "chroma_scaling_from_luma") .is (.num 0)])
      (.block [
        .read (.name "chroma_scaling_from_luma") (some (.call "f" [.num 1]))]),
    .branch (.between .or (.between .or (.name "mono_chrome") (.name "chroma_scaling_from_luma")) (.paren (.between .and (.between .and (.between .eq (.name "subsampling_x") (.num 1)) (.between .eq (.name "subsampling_y") (.num 1))) (.between .eq (.name "num_y_points") (.num 0)))))
      (.block [
        .assign (.name "num_cb_points") .is (.num 0),
        .said "6.8.20/16" [
          .require (.between .le (.name "num_cb_points") (.num 10))],
        .assign (.name "num_cr_points") .is (.num 0),
        .said "6.8.20/21" [
          .require (.between .le (.name "num_cr_points") (.num 10))],
        .said "6.8.20/22" [
          .branch (.between .and (.between .and (.between .eq (.name "subsampling_x") (.num 1)) (.between .eq (.name "subsampling_y") (.num 1))) (.between .eq (.name "num_cb_points") (.num 0)))
            (.require (.between .eq (.name "num_cr_points") (.num 0))) .skip],
        .said "6.8.20/23" [
          .branch (.between .and (.between .and (.between .eq (.name "subsampling_x") (.num 1)) (.between .eq (.name "subsampling_y") (.num 1))) (.between .ne (.name "num_cb_points") (.num 0)))
            (.require (.between .ne (.name "num_cr_points") (.num 0))) .skip]])
      (.block [
        .read (.name "num_cb_points") (some (.call "f" [.num 4])),
        .said "6.8.20/16" [
          .require (.between .le (.name "num_cb_points") (.num 10))],
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "num_cb_points")) (.step (.after (.name "i") true))
          (.block [
            .read (.at (.name "point_cb_value") (.name "i")) (some (.call "f" [.num 8])),
            .said "6.8.20/18" [
              .require (.between .or (.between .eq (.name "i") (.num 0)) (.between .gt (.at (.name "point_cb_value") (.name "i")) (.at (.name "point_cb_value") (.between .minus (.name "i") (.num 1)))))],
            .read (.at (.name "point_cb_scaling") (.name "i")) (some (.call "f" [.num 8]))]),
        .read (.name "num_cr_points") (some (.call "f" [.num 4])),
        .said "6.8.20/21" [
          .require (.between .le (.name "num_cr_points") (.num 10))],
        .said "6.8.20/22" [
          .branch (.between .and (.between .and (.between .eq (.name "subsampling_x") (.num 1)) (.between .eq (.name "subsampling_y") (.num 1))) (.between .eq (.name "num_cb_points") (.num 0)))
            (.require (.between .eq (.name "num_cr_points") (.num 0))) .skip],
        .said "6.8.20/23" [
          .branch (.between .and (.between .and (.between .eq (.name "subsampling_x") (.num 1)) (.between .eq (.name "subsampling_y") (.num 1))) (.between .ne (.name "num_cb_points") (.num 0)))
            (.require (.between .ne (.name "num_cr_points") (.num 0))) .skip],
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "num_cr_points")) (.step (.after (.name "i") true))
          (.block [
            .read (.at (.name "point_cr_value") (.name "i")) (some (.call "f" [.num 8])),
            .said "6.8.20/25" [
              .require (.between .or (.between .eq (.name "i") (.num 0)) (.between .gt (.at (.name "point_cr_value") (.name "i")) (.at (.name "point_cr_value") (.between .minus (.name "i") (.num 1)))))],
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

/-- Av1 5.11.1, with what it asks of streams. -/
def Checked.tile_group_obu : Function where
  name := "tile_group_obu"
  «section» := "5.11.1"
  parameters := ["sz"]
  body := [
    .said "7.5/12" [
      .require (.between .eq (.name "obu_extension_flag") (.name "Frame_Extension"))],
    .assign (.name "NumTiles") .is (.between .times (.name "TileCols") (.name "TileRows")),
    .assign (.name "startBitPos") .is (.call "get_position" []),
    .assign (.name "tile_start_and_end_present_flag") .is (.num 0),
    .said "6.10.1/3" [
      .require (.between .or (.between .ne (.name "obu_type") (.name "OBU_FRAME")) (.between .eq (.name "tile_start_and_end_present_flag") (.num 0)))],
    .branch (.between .gt (.name "NumTiles") (.num 1))
      (.block [
        .read (.name "tile_start_and_end_present_flag") (some (.call "f" [.num 1])),
        .said "6.10.1/3" [
          .require (.between .or (.between .ne (.name "obu_type") (.name "OBU_FRAME")) (.between .eq (.name "tile_start_and_end_present_flag") (.num 0)))]]) .skip,
    .branch (.between .or (.between .eq (.name "NumTiles") (.num 1)) (.before .not (.name "tile_start_and_end_present_flag")))
      (.block [
        .assign (.name "tg_start") .is (.num 0),
        .said "6.10.1/5" [
          .require (.between .eq (.name "tg_start") (.name "TileNum"))],
        .assign (.name "tg_end") .is (.between .minus (.name "NumTiles") (.num 1)),
        .said "6.10.1/7" [
          .require (.between .ge (.name "tg_end") (.name "tg_start"))]])
      (.block [
        .assign (.name "tileBits") .is (.between .plus (.name "TileColsLog2") (.name "TileRowsLog2")),
        .read (.name "tg_start") (some (.call "f" [.name "tileBits"])),
        .said "6.10.1/5" [
          .require (.between .eq (.name "tg_start") (.name "TileNum"))],
        .read (.name "tg_end") (some (.call "f" [.name "tileBits"])),
        .said "6.10.1/7" [
          .require (.between .ge (.name "tg_end") (.name "tg_start"))]]),
    .step (.call "byte_alignment" []),
    .assign (.name "endBitPos") .is (.call "get_position" []),
    .assign (.name "headerBytes") .is (.between .over (.paren (.between .minus (.name "endBitPos") (.name "startBitPos"))) (.num 8)),
    .assign (.name "sz") .minus (.name "headerBytes"),
    .forLoop (.assign (.name "TileNum") .is (.name "tg_start")) (.between .le (.name "TileNum") (.name "tg_end")) (.step (.after (.name "TileNum") true))
      (.block [
        .assign (.name "tileRow") .is (.between .over (.name "TileNum") (.name "TileCols")),
        .assign (.name "tileCol") .is (.between .mod (.name "TileNum") (.name "TileCols")),
        .assign (.name "lastTile") .is (.between .eq (.name "TileNum") (.name "tg_end")),
        .branch (.name "lastTile")
          (.block [
            .assign (.name "tileSize") .is (.name "sz")])
          (.block [
            .read (.name "tile_size_minus_1") (some (.call "le" [.name "TileSizeBytes"])),
            .assign (.name "tileSize") .is (.between .plus (.name "tile_size_minus_1") (.num 1)),
            .assign (.name "sz") .minus (.between .plus (.name "tileSize") (.name "TileSizeBytes"))]),
        .assign (.name "MiRowStart") .is (.at (.name "MiRowStarts") (.name "tileRow")),
        .assign (.name "MiRowEnd") .is (.at (.name "MiRowStarts") (.between .plus (.name "tileRow") (.num 1))),
        .assign (.name "MiColStart") .is (.at (.name "MiColStarts") (.name "tileCol")),
        .assign (.name "MiColEnd") .is (.at (.name "MiColStarts") (.between .plus (.name "tileCol") (.num 1))),
        .assign (.name "CurrentQIndex") .is (.name "base_q_idx"),
        .step (.call "init_symbol" [.name "tileSize"]),
        .step (.call "decode_tile" []),
        .step (.call "exit_symbol" [])]),
    .branch (.between .eq (.name "tg_end") (.between .minus (.name "NumTiles") (.num 1)))
      (.block [
        .branch (.before .not (.name "disable_frame_end_update_cdf"))
          (.block [
            .step (.call "frame_end_update_cdf" [])]) .skip,
        .step (.call "decode_frame_wrapup" []),
        .assign (.name "SeenFrameHeader") .is (.num 0)]) .skip]

/-- Av1 5.11.4, with what it asks of streams. -/
def Checked.decode_partition : Function where
  name := "decode_partition"
  «section» := "5.11.4"
  parameters := ["r", "c", "bSize"]
  body := [
    .branch (.between .or (.between .ge (.name "r") (.name "MiRows")) (.between .ge (.name "c") (.name "MiCols")))
      (.give (some (.num 0))) .skip,
    .assign (.name "AvailU") .is (.call "is_inside" [.between .minus (.name "r") (.num 1), .name "c"]),
    .assign (.name "AvailL") .is (.call "is_inside" [.name "r", .between .minus (.name "c") (.num 1)]),
    .assign (.name "num4x4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "bSize")),
    .assign (.name "halfBlock4x4") .is (.between .right (.name "num4x4") (.num 1)),
    .assign (.name "quarterBlock4x4") .is (.between .right (.name "halfBlock4x4") (.num 1)),
    .assign (.name "hasRows") .is (.between .lt (.paren (.between .plus (.name "r") (.name "halfBlock4x4"))) (.name "MiRows")),
    .assign (.name "hasCols") .is (.between .lt (.paren (.between .plus (.name "c") (.name "halfBlock4x4"))) (.name "MiCols")),
    .branch (.between .lt (.name "bSize") (.name "BLOCK_8X8"))
      (.block [
        .assign (.name "partition") .is (.name "PARTITION_NONE")])
      (.branch (.between .and (.name "hasRows") (.name "hasCols"))
        (.block [
          .read (.name "partition") (some (.call "S" []))])
        (.branch (.name "hasCols")
          (.block [
            .read (.name "split_or_horz") (some (.call "S" [])),
            .assign (.name "partition") .is (.choice (.name "split_or_horz") (.name "PARTITION_SPLIT") (.name "PARTITION_HORZ"))])
          (.branch (.name "hasRows")
            (.block [
              .read (.name "split_or_vert") (some (.call "S" [])),
              .assign (.name "partition") .is (.choice (.name "split_or_vert") (.name "PARTITION_SPLIT") (.name "PARTITION_VERT"))])
            (.block [
              .assign (.name "partition") .is (.name "PARTITION_SPLIT")])))),
    .assign (.name "subSize") .is (.at (.at (.name "Partition_Subsize") (.name "partition")) (.name "bSize")),
    .said "6.10.4/4" [
      .require (.between .ne (.call "get_plane_residual_size" [.name "subSize", .num 1]) (.name "BLOCK_INVALID"))],
    .assign (.name "splitSize") .is (.at (.at (.name "Partition_Subsize") (.name "PARTITION_SPLIT")) (.name "bSize")),
    .branch (.between .eq (.name "partition") (.name "PARTITION_NONE"))
      (.block [
        .step (.call "decode_block" [.name "r", .name "c", .name "subSize"])])
      (.branch (.between .eq (.name "partition") (.name "PARTITION_HORZ"))
        (.block [
          .step (.call "decode_block" [.name "r", .name "c", .name "subSize"]),
          .branch (.name "hasRows")
            (.step (.call "decode_block" [.between .plus (.name "r") (.name "halfBlock4x4"), .name "c", .name "subSize"])) .skip])
        (.branch (.between .eq (.name "partition") (.name "PARTITION_VERT"))
          (.block [
            .step (.call "decode_block" [.name "r", .name "c", .name "subSize"]),
            .branch (.name "hasCols")
              (.step (.call "decode_block" [.name "r", .between .plus (.name "c") (.name "halfBlock4x4"), .name "subSize"])) .skip])
          (.branch (.between .eq (.name "partition") (.name "PARTITION_SPLIT"))
            (.block [
              .step (.call "decode_partition" [.name "r", .name "c", .name "subSize"]),
              .step (.call "decode_partition" [.name "r", .between .plus (.name "c") (.name "halfBlock4x4"), .name "subSize"]),
              .step (.call "decode_partition" [.between .plus (.name "r") (.name "halfBlock4x4"), .name "c", .name "subSize"]),
              .step (.call "decode_partition" [.between .plus (.name "r") (.name "halfBlock4x4"), .between .plus (.name "c") (.name "halfBlock4x4"), .name "subSize"])])
            (.branch (.between .eq (.name "partition") (.name "PARTITION_HORZ_A"))
              (.block [
                .step (.call "decode_block" [.name "r", .name "c", .name "splitSize"]),
                .step (.call "decode_block" [.name "r", .between .plus (.name "c") (.name "halfBlock4x4"), .name "splitSize"]),
                .step (.call "decode_block" [.between .plus (.name "r") (.name "halfBlock4x4"), .name "c", .name "subSize"])])
              (.branch (.between .eq (.name "partition") (.name "PARTITION_HORZ_B"))
                (.block [
                  .step (.call "decode_block" [.name "r", .name "c", .name "subSize"]),
                  .step (.call "decode_block" [.between .plus (.name "r") (.name "halfBlock4x4"), .name "c", .name "splitSize"]),
                  .step (.call "decode_block" [.between .plus (.name "r") (.name "halfBlock4x4"), .between .plus (.name "c") (.name "halfBlock4x4"), .name "splitSize"])])
                (.branch (.between .eq (.name "partition") (.name "PARTITION_VERT_A"))
                  (.block [
                    .step (.call "decode_block" [.name "r", .name "c", .name "splitSize"]),
                    .step (.call "decode_block" [.between .plus (.name "r") (.name "halfBlock4x4"), .name "c", .name "splitSize"]),
                    .step (.call "decode_block" [.name "r", .between .plus (.name "c") (.name "halfBlock4x4"), .name "subSize"])])
                  (.branch (.between .eq (.name "partition") (.name "PARTITION_VERT_B"))
                    (.block [
                      .step (.call "decode_block" [.name "r", .name "c", .name "subSize"]),
                      .step (.call "decode_block" [.name "r", .between .plus (.name "c") (.name "halfBlock4x4"), .name "splitSize"]),
                      .step (.call "decode_block" [.between .plus (.name "r") (.name "halfBlock4x4"), .between .plus (.name "c") (.name "halfBlock4x4"), .name "splitSize"])])
                    (.branch (.between .eq (.name "partition") (.name "PARTITION_HORZ_4"))
                      (.block [
                        .step (.call "decode_block" [.between .plus (.name "r") (.between .times (.name "quarterBlock4x4") (.num 0)), .name "c", .name "subSize"]),
                        .step (.call "decode_block" [.between .plus (.name "r") (.between .times (.name "quarterBlock4x4") (.num 1)), .name "c", .name "subSize"]),
                        .step (.call "decode_block" [.between .plus (.name "r") (.between .times (.name "quarterBlock4x4") (.num 2)), .name "c", .name "subSize"]),
                        .branch (.between .lt (.between .plus (.name "r") (.between .times (.name "quarterBlock4x4") (.num 3))) (.name "MiRows"))
                          (.step (.call "decode_block" [.between .plus (.name "r") (.between .times (.name "quarterBlock4x4") (.num 3)), .name "c", .name "subSize"])) .skip])
                      (.block [
                        .step (.call "decode_block" [.name "r", .between .plus (.name "c") (.between .times (.name "quarterBlock4x4") (.num 0)), .name "subSize"]),
                        .step (.call "decode_block" [.name "r", .between .plus (.name "c") (.between .times (.name "quarterBlock4x4") (.num 1)), .name "subSize"]),
                        .step (.call "decode_block" [.name "r", .between .plus (.name "c") (.between .times (.name "quarterBlock4x4") (.num 2)), .name "subSize"]),
                        .branch (.between .lt (.between .plus (.name "c") (.between .times (.name "quarterBlock4x4") (.num 3))) (.name "MiCols"))
                          (.step (.call "decode_block" [.name "r", .between .plus (.name "c") (.between .times (.name "quarterBlock4x4") (.num 3)), .name "subSize"])) .skip])))))))))]

/-- Av1 5.11.9, with what it asks of streams. -/
def Checked.read_segment_id : Function where
  name := "read_segment_id"
  «section» := "5.11.9"
  parameters := []
  body := [
    .branch (.between .and (.name "AvailU") (.name "AvailL"))
      (.assign (.name "prevUL") .is (.at (.at (.name "SegmentIds") (.between .minus (.name "MiRow") (.num 1))) (.between .minus (.name "MiCol") (.num 1))))
      (.assign (.name "prevUL") .is (.before .minus (.num 1))),
    .branch (.name "AvailU")
      (.assign (.name "prevU") .is (.at (.at (.name "SegmentIds") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")))
      (.assign (.name "prevU") .is (.before .minus (.num 1))),
    .branch (.name "AvailL")
      (.assign (.name "prevL") .is (.at (.at (.name "SegmentIds") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))))
      (.assign (.name "prevL") .is (.before .minus (.num 1))),
    .branch (.between .eq (.name "prevU") (.before .minus (.num 1)))
      (.assign (.name "pred") .is (.choice (.paren (.between .eq (.name "prevL") (.before .minus (.num 1)))) (.num 0) (.name "prevL")))
      (.branch (.between .eq (.name "prevL") (.before .minus (.num 1)))
        (.assign (.name "pred") .is (.name "prevU"))
        (.assign (.name "pred") .is (.choice (.paren (.between .eq (.name "prevUL") (.name "prevU"))) (.name "prevU") (.name "prevL")))),
    .branch (.name "skip")
      (.block [
        .assign (.name "segment_id") .is (.name "pred")])
      (.block [
        .read (.name "segment_id") (some (.call "S" [])),
        .assign (.name "segment_id") .is (.call "neg_deinterleave" [.name "segment_id", .name "pred", .between .plus (.name "LastActiveSegId") (.num 1)])]),
    .said "6.10.8/2" [
      .require (.between .and (.between .ge (.name "segment_id") (.num 0)) (.between .le (.name "segment_id") (.name "LastActiveSegId")))]]

/-- Av1 5.11.25, with what it asks of streams. -/
def Checked.read_ref_frames : Function where
  name := "read_ref_frames"
  «section» := "5.11.25"
  parameters := []
  body := [
    .branch (.name "skip_mode")
      (.block [
        .assign (.at (.name "RefFrame") (.num 0)) .is (.at (.name "SkipModeFrame") (.num 0)),
        .assign (.at (.name "RefFrame") (.num 1)) .is (.at (.name "SkipModeFrame") (.num 1))])
      (.branch (.call "seg_feature_active" [.name "SEG_LVL_REF_FRAME"])
        (.block [
          .assign (.at (.name "RefFrame") (.num 0)) .is (.at (.at (.name "FeatureData") (.name "segment_id")) (.name "SEG_LVL_REF_FRAME")),
          .assign (.at (.name "RefFrame") (.num 1)) .is (.name "NONE")])
        (.branch (.between .or (.call "seg_feature_active" [.name "SEG_LVL_SKIP"]) (.call "seg_feature_active" [.name "SEG_LVL_GLOBALMV"]))
          (.block [
            .assign (.at (.name "RefFrame") (.num 0)) .is (.name "LAST_FRAME"),
            .assign (.at (.name "RefFrame") (.num 1)) .is (.name "NONE")])
          (.block [
            .assign (.name "bw4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize")),
            .assign (.name "bh4") .is (.at (.name "Num_4x4_Blocks_High") (.name "MiSize")),
            .branch (.between .and (.name "reference_select") (.paren (.between .ge (.call "Min" [.name "bw4", .name "bh4"]) (.num 2))))
              (.read (.name "comp_mode") (some (.call "S" [])))
              (.assign (.name "comp_mode") .is (.name "SINGLE_REFERENCE")),
            .branch (.between .eq (.name "comp_mode") (.name "COMPOUND_REFERENCE"))
              (.block [
                .read (.name "comp_ref_type") (some (.call "S" [])),
                .branch (.between .eq (.name "comp_ref_type") (.name "UNIDIR_COMP_REFERENCE"))
                  (.block [
                    .read (.name "uni_comp_ref") (some (.call "S" [])),
                    .branch (.name "uni_comp_ref")
                      (.block [
                        .assign (.at (.name "RefFrame") (.num 0)) .is (.name "BWDREF_FRAME"),
                        .assign (.at (.name "RefFrame") (.num 1)) .is (.name "ALTREF_FRAME")])
                      (.block [
                        .read (.name "uni_comp_ref_p1") (some (.call "S" [])),
                        .branch (.name "uni_comp_ref_p1")
                          (.block [
                            .read (.name "uni_comp_ref_p2") (some (.call "S" [])),
                            .branch (.name "uni_comp_ref_p2")
                              (.block [
                                .assign (.at (.name "RefFrame") (.num 0)) .is (.name "LAST_FRAME"),
                                .assign (.at (.name "RefFrame") (.num 1)) .is (.name "GOLDEN_FRAME")])
                              (.block [
                                .assign (.at (.name "RefFrame") (.num 0)) .is (.name "LAST_FRAME"),
                                .assign (.at (.name "RefFrame") (.num 1)) .is (.name "LAST3_FRAME")])])
                          (.block [
                            .assign (.at (.name "RefFrame") (.num 0)) .is (.name "LAST_FRAME"),
                            .assign (.at (.name "RefFrame") (.num 1)) .is (.name "LAST2_FRAME")])])])
                  (.block [
                    .read (.name "comp_ref") (some (.call "S" [])),
                    .branch (.between .eq (.name "comp_ref") (.num 0))
                      (.block [
                        .read (.name "comp_ref_p1") (some (.call "S" [])),
                        .assign (.at (.name "RefFrame") (.num 0)) .is (.choice (.name "comp_ref_p1") (.name "LAST2_FRAME") (.name "LAST_FRAME"))])
                      (.block [
                        .read (.name "comp_ref_p2") (some (.call "S" [])),
                        .assign (.at (.name "RefFrame") (.num 0)) .is (.choice (.name "comp_ref_p2") (.name "GOLDEN_FRAME") (.name "LAST3_FRAME"))]),
                    .read (.name "comp_bwdref") (some (.call "S" [])),
                    .branch (.between .eq (.name "comp_bwdref") (.num 0))
                      (.block [
                        .read (.name "comp_bwdref_p1") (some (.call "S" [])),
                        .assign (.at (.name "RefFrame") (.num 1)) .is (.choice (.name "comp_bwdref_p1") (.name "ALTREF2_FRAME") (.name "BWDREF_FRAME"))])
                      (.block [
                        .assign (.at (.name "RefFrame") (.num 1)) .is (.name "ALTREF_FRAME")])])])
              (.block [
                .read (.name "single_ref_p1") (some (.call "S" [])),
                .branch (.name "single_ref_p1")
                  (.block [
                    .read (.name "single_ref_p2") (some (.call "S" [])),
                    .branch (.between .eq (.name "single_ref_p2") (.num 0))
                      (.block [
                        .read (.name "single_ref_p6") (some (.call "S" [])),
                        .assign (.at (.name "RefFrame") (.num 0)) .is (.choice (.name "single_ref_p6") (.name "ALTREF2_FRAME") (.name "BWDREF_FRAME"))])
                      (.block [
                        .assign (.at (.name "RefFrame") (.num 0)) .is (.name "ALTREF_FRAME")])])
                  (.block [
                    .read (.name "single_ref_p3") (some (.call "S" [])),
                    .branch (.name "single_ref_p3")
                      (.block [
                        .read (.name "single_ref_p5") (some (.call "S" [])),
                        .assign (.at (.name "RefFrame") (.num 0)) .is (.choice (.name "single_ref_p5") (.name "GOLDEN_FRAME") (.name "LAST3_FRAME"))])
                      (.block [
                        .read (.name "single_ref_p4") (some (.call "S" [])),
                        .assign (.at (.name "RefFrame") (.num 0)) .is (.choice (.name "single_ref_p4") (.name "LAST2_FRAME") (.name "LAST_FRAME"))])]),
                .assign (.at (.name "RefFrame") (.num 1)) .is (.name "NONE")])]))),
    .said "7.3.2/4,5,6" [
      .branch (.name "Is_Large_Scale")
        (.require (.between .and (.between .eq (.at (.name "RefFrame") (.num 0)) (.name "LAST_FRAME")) (.between .eq (.at (.name "RefFrame") (.num 1)) (.name "NONE")))) .skip]]

/-- Av1 5.11.26, with what it asks of streams. -/
def Checked.assign_mv : Function where
  name := "assign_mv"
  «section» := "5.11.26"
  parameters := ["isCompound"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .plus (.num 1) (.name "isCompound"))) (.step (.after (.name "i") true))
      (.block [
        .branch (.name "use_intrabc")
          (.block [
            .assign (.name "compMode") .is (.name "NEWMV")])
          (.block [
            .assign (.name "compMode") .is (.call "get_mode" [.name "i"])]),
        .branch (.name "use_intrabc")
          (.block [
            .assign (.at (.name "PredMv") (.num 0)) .is (.at (.at (.name "RefStackMv") (.num 0)) (.num 0)),
            .branch (.between .and (.between .eq (.at (.at (.name "PredMv") (.num 0)) (.num 0)) (.num 0)) (.between .eq (.at (.at (.name "PredMv") (.num 0)) (.num 1)) (.num 0)))
              (.block [
                .assign (.at (.name "PredMv") (.num 0)) .is (.at (.at (.name "RefStackMv") (.num 1)) (.num 0))]) .skip,
            .branch (.between .and (.between .eq (.at (.at (.name "PredMv") (.num 0)) (.num 0)) (.num 0)) (.between .eq (.at (.at (.name "PredMv") (.num 0)) (.num 1)) (.num 0)))
              (.block [
                .assign (.name "sbSize") .is (.choice (.name "use_128x128_superblock") (.name "BLOCK_128X128") (.name "BLOCK_64X64")),
                .assign (.name "sbSize4") .is (.at (.name "Num_4x4_Blocks_High") (.name "sbSize")),
                .branch (.between .lt (.between .minus (.name "MiRow") (.name "sbSize4")) (.name "MiRowStart"))
                  (.block [
                    .assign (.at (.at (.name "PredMv") (.num 0)) (.num 0)) .is (.num 0),
                    .assign (.at (.at (.name "PredMv") (.num 0)) (.num 1)) .is (.between .times (.before .minus (.paren (.between .plus (.between .times (.name "sbSize4") (.name "MI_SIZE")) (.name "INTRABC_DELAY_PIXELS")))) (.num 8))])
                  (.block [
                    .assign (.at (.at (.name "PredMv") (.num 0)) (.num 0)) .is (.before .minus (.paren (.between .times (.between .times (.name "sbSize4") (.name "MI_SIZE")) (.num 8)))),
                    .assign (.at (.at (.name "PredMv") (.num 0)) (.num 1)) .is (.num 0)])]) .skip])
          (.branch (.between .eq (.name "compMode") (.name "GLOBALMV"))
            (.block [
              .assign (.at (.name "PredMv") (.name "i")) .is (.at (.name "GlobalMvs") (.name "i"))])
            (.block [
              .assign (.name "pos") .is (.choice (.paren (.between .eq (.name "compMode") (.name "NEARESTMV"))) (.num 0) (.name "RefMvIdx")),
              .branch (.between .and (.between .eq (.name "compMode") (.name "NEWMV")) (.between .le (.name "NumMvFound") (.num 1)))
                (.assign (.name "pos") .is (.num 0)) .skip,
              .assign (.at (.name "PredMv") (.name "i")) .is (.at (.at (.name "RefStackMv") (.name "pos")) (.name "i"))])),
        .branch (.between .eq (.name "compMode") (.name "NEWMV"))
          (.block [
            .step (.call "read_mv" [.name "i"])])
          (.block [
            .assign (.at (.name "Mv") (.name "i")) .is (.at (.name "PredMv") (.name "i"))])]),
    .said "6.10.25/1" [
      .require (.between .eq (.call "is_mv_valid" [.name "isCompound"]) (.num 1))]]

/-- Av1 5.11.39, with what it asks of streams. -/
def Checked.coeffs : Function where
  name := "coeffs"
  «section» := "5.11.39"
  parameters := ["plane", "startX", "startY", "txSz"]
  body := [
    .assign (.name "x4") .is (.between .right (.name "startX") (.num 2)),
    .assign (.name "y4") .is (.between .right (.name "startY") (.num 2)),
    .assign (.name "w4") .is (.between .right (.at (.name "Tx_Width") (.name "txSz")) (.num 2)),
    .assign (.name "h4") .is (.between .right (.at (.name "Tx_Height") (.name "txSz")) (.num 2)),
    .assign (.name "txSzCtx") .is (.between .right (.paren (.between .plus (.between .plus (.at (.name "Tx_Size_Sqr") (.name "txSz")) (.at (.name "Tx_Size_Sqr_Up") (.name "txSz"))) (.num 1))) (.num 1)),
    .assign (.name "ptype") .is (.between .gt (.name "plane") (.num 0)),
    .assign (.name "segEob") .is (.choice (.paren (.between .or (.between .eq (.name "txSz") (.name "TX_16X64")) (.between .eq (.name "txSz") (.name "TX_64X16")))) (.num 512) (.call "Min" [.num 1024, .between .times (.at (.name "Tx_Width") (.name "txSz")) (.at (.name "Tx_Height") (.name "txSz"))])),
    .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.name "segEob")) (.step (.after (.name "c") true))
      (.assign (.at (.name "Quant") (.name "c")) .is (.num 0)),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 64)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 64)) (.step (.after (.name "j") true))
        (.assign (.at (.at (.name "Dequant") (.name "i")) (.name "j")) .is (.num 0))),
    .assign (.name "eob") .is (.num 0),
    .assign (.name "culLevel") .is (.num 0),
    .assign (.name "dcCategory") .is (.num 0),
    .read (.name "all_zero") (some (.call "S" [])),
    .branch (.name "all_zero")
      (.block [
        .assign (.name "c") .is (.num 0),
        .branch (.between .eq (.name "plane") (.num 0))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "w4")) (.step (.after (.name "i") true))
              (.block [
                .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "h4")) (.step (.after (.name "j") true))
                  (.block [
                    .assign (.at (.at (.name "TxTypes") (.between .plus (.name "y4") (.name "j"))) (.between .plus (.name "x4") (.name "i"))) .is (.name "DCT_DCT")])])]) .skip])
      (.block [
        .branch (.between .eq (.name "plane") (.num 0))
          (.step (.call "transform_type" [.name "x4", .name "y4", .name "txSz"])) .skip,
        .assign (.name "PlaneTxType") .is (.call "compute_tx_type" [.name "plane", .name "txSz", .name "x4", .name "y4"]),
        .assign (.name "scan") .is (.call "get_scan" [.name "txSz"]),
        .assign (.name "eobMultisize") .is (.between .minus (.between .plus (.call "Min" [.at (.name "Tx_Width_Log2") (.name "txSz"), .num 5]) (.call "Min" [.at (.name "Tx_Height_Log2") (.name "txSz"), .num 5])) (.num 4)),
        .branch (.between .eq (.name "eobMultisize") (.num 0))
          (.block [
            .read (.name "eob_pt_16") (some (.call "S" [])),
            .assign (.name "eobPt") .is (.between .plus (.name "eob_pt_16") (.num 1))])
          (.branch (.between .eq (.name "eobMultisize") (.num 1))
            (.block [
              .read (.name "eob_pt_32") (some (.call "S" [])),
              .assign (.name "eobPt") .is (.between .plus (.name "eob_pt_32") (.num 1))])
            (.branch (.between .eq (.name "eobMultisize") (.num 2))
              (.block [
                .read (.name "eob_pt_64") (some (.call "S" [])),
                .assign (.name "eobPt") .is (.between .plus (.name "eob_pt_64") (.num 1))])
              (.branch (.between .eq (.name "eobMultisize") (.num 3))
                (.block [
                  .read (.name "eob_pt_128") (some (.call "S" [])),
                  .assign (.name "eobPt") .is (.between .plus (.name "eob_pt_128") (.num 1))])
                (.branch (.between .eq (.name "eobMultisize") (.num 4))
                  (.block [
                    .read (.name "eob_pt_256") (some (.call "S" [])),
                    .assign (.name "eobPt") .is (.between .plus (.name "eob_pt_256") (.num 1))])
                  (.branch (.between .eq (.name "eobMultisize") (.num 5))
                    (.block [
                      .read (.name "eob_pt_512") (some (.call "S" [])),
                      .assign (.name "eobPt") .is (.between .plus (.name "eob_pt_512") (.num 1))])
                    (.block [
                      .read (.name "eob_pt_1024") (some (.call "S" [])),
                      .assign (.name "eobPt") .is (.between .plus (.name "eob_pt_1024") (.num 1))])))))),
        .assign (.name "eob") .is (.choice (.paren (.between .lt (.name "eobPt") (.num 2))) (.name "eobPt") (.paren (.between .plus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "eobPt") (.num 2))))) (.num 1)))),
        .assign (.name "eobShift") .is (.call "Max" [.before .minus (.num 1), .between .minus (.name "eobPt") (.num 3)]),
        .branch (.between .ge (.name "eobShift") (.num 0))
          (.block [
            .read (.name "eob_extra") (some (.call "S" [])),
            .branch (.name "eob_extra")
              (.block [
                .assign (.name "eob") .plus (.paren (.between .left (.num 1) (.name "eobShift")))]) .skip,
            .forLoop (.assign (.name "i") .is (.num 1)) (.between .lt (.name "i") (.call "Max" [.num 0, .between .minus (.name "eobPt") (.num 2)])) (.step (.after (.name "i") true))
              (.block [
                .assign (.name "eobShift") .is (.between .minus (.between .minus (.call "Max" [.num 0, .between .minus (.name "eobPt") (.num 2)]) (.num 1)) (.name "i")),
                .read (.name "eob_extra_bit") (some (.call "L" [.num 1])),
                .branch (.name "eob_extra_bit")
                  (.block [
                    .assign (.name "eob") .plus (.paren (.between .left (.num 1) (.name "eobShift")))]) .skip])]) .skip,
        .forLoop (.assign (.name "c") .is (.between .minus (.name "eob") (.num 1))) (.between .ge (.name "c") (.num 0)) (.step (.after (.name "c") false))
          (.block [
            .assign (.name "pos") .is (.at (.name "scan") (.name "c")),
            .branch (.between .eq (.name "c") (.paren (.between .minus (.name "eob") (.num 1))))
              (.block [
                .read (.name "coeff_base_eob") (some (.call "S" [])),
                .assign (.name "level") .is (.between .plus (.name "coeff_base_eob") (.num 1))])
              (.block [
                .read (.name "coeff_base") (some (.call "S" [])),
                .assign (.name "level") .is (.name "coeff_base")]),
            .branch (.between .gt (.name "level") (.name "NUM_BASE_LEVELS"))
              (.block [
                .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.between .over (.name "COEFF_BASE_RANGE") (.paren (.between .minus (.name "BR_CDF_SIZE") (.num 1))))) (.step (.after (.name "idx") true))
                  (.block [
                    .read (.name "coeff_br") (some (.call "S" [])),
                    .assign (.name "level") .plus (.name "coeff_br"),
                    .branch (.between .lt (.name "coeff_br") (.paren (.between .minus (.name "BR_CDF_SIZE") (.num 1))))
                      (.leave) .skip])]) .skip,
            .assign (.at (.name "Quant") (.name "pos")) .is (.name "level")]),
        .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.name "eob")) (.step (.after (.name "c") true))
          (.block [
            .assign (.name "pos") .is (.at (.name "scan") (.name "c")),
            .branch (.between .ne (.at (.name "Quant") (.name "pos")) (.num 0))
              (.block [
                .branch (.between .eq (.name "c") (.num 0))
                  (.block [
                    .read (.name "dc_sign") (some (.call "S" [])),
                    .assign (.name "sign") .is (.name "dc_sign")])
                  (.block [
                    .read (.name "sign_bit") (some (.call "L" [.num 1])),
                    .assign (.name "sign") .is (.name "sign_bit")])])
              (.block [
                .assign (.name "sign") .is (.num 0)]),
            .branch (.between .gt (.at (.name "Quant") (.name "pos")) (.paren (.between .plus (.name "NUM_BASE_LEVELS") (.name "COEFF_BASE_RANGE"))))
              (.block [
                .assign (.name "length") .is (.num 0),
                .doLoop
                  (.block [
                    .step (.after (.name "length") true),
                    .read (.name "golomb_length_bit") (some (.call "L" [.num 1])),
                    .said "6.10.34/13" [
                      .require (.between .or (.between .ne (.name "length") (.num 20)) (.between .eq (.name "golomb_length_bit") (.num 1)))]])
                  (.before .not (.name "golomb_length_bit")),
                .assign (.name "x") .is (.num 1),
                .forLoop (.assign (.name "i") .is (.between .minus (.name "length") (.num 2))) (.between .ge (.name "i") (.num 0)) (.step (.after (.name "i") false))
                  (.block [
                    .read (.name "golomb_data_bit") (some (.call "L" [.num 1])),
                    .assign (.name "x") .is (.between .bitOr (.paren (.between .left (.name "x") (.num 1))) (.name "golomb_data_bit"))]),
                .assign (.at (.name "Quant") (.name "pos")) .is (.between .plus (.between .plus (.name "x") (.name "COEFF_BASE_RANGE")) (.name "NUM_BASE_LEVELS"))]) .skip,
            .branch (.between .and (.between .eq (.name "pos") (.num 0)) (.between .gt (.at (.name "Quant") (.name "pos")) (.num 0)))
              (.block [
                .assign (.name "dcCategory") .is (.choice (.name "sign") (.num 1) (.num 2))]) .skip,
            .assign (.at (.name "Quant") (.name "pos")) .is (.between .bitAnd (.at (.name "Quant") (.name "pos")) (.num 1048575)),
            .assign (.name "culLevel") .plus (.at (.name "Quant") (.name "pos")),
            .branch (.name "sign")
              (.assign (.at (.name "Quant") (.name "pos")) .is (.before .minus (.at (.name "Quant") (.name "pos")))) .skip]),
        .assign (.name "culLevel") .is (.call "Min" [.num 63, .name "culLevel"])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "w4")) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "AboveLevelContext") (.name "plane")) (.between .plus (.name "x4") (.name "i"))) .is (.name "culLevel"),
        .assign (.at (.at (.name "AboveDcContext") (.name "plane")) (.between .plus (.name "x4") (.name "i"))) .is (.name "dcCategory")]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h4")) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "LeftLevelContext") (.name "plane")) (.between .plus (.name "y4") (.name "i"))) .is (.name "culLevel"),
        .assign (.at (.at (.name "LeftDcContext") (.name "plane")) (.between .plus (.name "y4") (.name "i"))) .is (.name "dcCategory")]),
    .give (some (.name "eob"))]

/-- Av1 5.12.1, with what it asks of streams. -/
def Checked.tile_list_obu : Function where
  name := "tile_list_obu"
  «section» := "5.12.1"
  parameters := []
  body := [
    .read (.name "output_frame_width_in_tiles_minus_1") (some (.call "f" [.num 8])),
    .read (.name "output_frame_height_in_tiles_minus_1") (some (.call "f" [.num 8])),
    .read (.name "tile_count_minus_1") (some (.call "f" [.num 16])),
    .said "6.11.1/4" [
      .require (.between .le (.name "tile_count_minus_1") (.num 511))],
    .said "7.3.1/64" [
      .require (.between .le (.between .plus (.name "tile_count_minus_1") (.num 1)) (.between .times (.paren (.between .plus (.name "output_frame_width_in_tiles_minus_1") (.num 1))) (.paren (.between .plus (.name "output_frame_height_in_tiles_minus_1") (.num 1)))))],
    .forLoop (.assign (.name "tile") .is (.num 0)) (.between .le (.name "tile") (.name "tile_count_minus_1")) (.step (.after (.name "tile") true))
      (.step (.call "tile_list_entry" []))]

/-- Av1 5.12.2, with what it asks of streams. -/
def Checked.tile_list_entry : Function where
  name := "tile_list_entry"
  «section» := "5.12.2"
  parameters := []
  body := [
    .read (.name "anchor_frame_idx") (some (.call "f" [.num 8])),
    .said "6.11.2/2" [
      .require (.between .le (.name "anchor_frame_idx") (.num 127))],
    .read (.name "anchor_tile_row") (some (.call "f" [.num 8])),
    .said "6.11.2/4" [
      .require (.between .lt (.name "anchor_tile_row") (.name "TileRows"))],
    .read (.name "anchor_tile_col") (some (.call "f" [.num 8])),
    .said "6.11.2/6" [
      .require (.between .lt (.name "anchor_tile_col") (.name "TileCols"))],
    .read (.name "tile_data_size_minus_1") (some (.call "f" [.num 16])),
    .assign (.name "N") .is (.between .times (.num 8) (.paren (.between .plus (.name "tile_data_size_minus_1") (.num 1)))),
    .read (.name "coded_tile_data") (some (.call "f" [.name "N"]))]

/-- Av1 7.13.2.1, with what it asks of streams. -/
def Checked.B : Function where
  name := "B"
  «section» := "7.13.2.1"
  parameters := ["a", "b", "angle", "case3", "r"]
  body := [
    .branch (.between .eq (.name "case3") (.num 0))
      (.block [
        .assign (.name "x") .is (.between .minus (.between .times (.at (.name "T") (.name "a")) (.call "cos128" [.name "angle"])) (.between .times (.at (.name "T") (.name "b")) (.call "sin128" [.name "angle"]))),
        .assign (.name "y") .is (.between .plus (.between .times (.at (.name "T") (.name "a")) (.call "sin128" [.name "angle"])) (.between .times (.at (.name "T") (.name "b")) (.call "cos128" [.name "angle"]))),
        .assign (.at (.name "T") (.name "a")) .is (.call "Round2" [.name "x", .num 12]),
        .assign (.at (.name "T") (.name "b")) .is (.call "Round2" [.name "y", .num 12])]) .skip,
    .branch (.between .eq (.name "case3") (.num 1))
      (.block [
        .step (.call "B" [.name "a", .name "b", .name "angle", .num 0, .name "r"]),
        .assign (.name "exchanged") .is (.at (.name "T") (.name "a")),
        .assign (.at (.name "T") (.name "a")) .is (.at (.name "T") (.name "b")),
        .assign (.at (.name "T") (.name "b")) .is (.name "exchanged")]) .skip,
    .said "7.13.2.1/9,25" [
      .require (.between .and (.call "is_signed" [.at (.name "T") (.name "a"), .name "r"]) (.call "is_signed" [.at (.name "T") (.name "b"), .name "r"]))]]

/-- Av1 6.2.1, with what it asks of streams. -/
def Checked.drop_obu : Function where
  name := "drop_obu"
  «section» := "6.2.1"
  parameters := []
  body := [
    .said "6.4.1/12,13" [
      .assign (.name "Is_Dropped") .is (.num 1)],
    .said "7.5/3,4,5" [
      .branch (.call "is_new_header" [])
        (.block [
          .assign (.name "at") .is (.call "get_position" []),
          .assign (.name "Is_Beginning") .is (.call "look_at_header" [.call "bit_at" [.name "at"], .between .plus (.between .times (.num 2) (.call "bit_at" [.between .plus (.name "at") (.num 1)])) (.call "bit_at" [.between .plus (.name "at") (.num 2)]), .call "bit_at" [.between .plus (.name "at") (.num 3)]])]) .skip],
    .said "6.4.5/3" [
      .branch (.between .and (.name "Has_New_Delay") (.call "is_new_header" []))
        (.block [
          .assign (.name "Has_New_Delay") .is (.num 0),
          .require (.call "are_delays_kept" [])]) .skip],
    .said "7.5/17" [
      .branch (.call "is_new_header" [])
        (.block [
          .assign (.name "isWrong") .is (.between .and (.between .and (.name "Has_Change") (.name "Stream_Has_Frame")) (.before .not (.name "Is_Beginning"))),
          .assign (.name "Has_Change") .is (.num 0),
          .assign (.name "Stream_Has_Frame") .is (.num 1),
          .require (.before .not (.name "isWrong"))]) .skip],
    .step (.call "advance" [.between .times (.name "obu_size") (.num 8)])]

/-- Av1 6.8.1, with what it asks of streams. -/
def Checked.frame_header_copy : Function where
  name := "frame_header_copy"
  «section» := "6.8.1"
  parameters := []
  body := [
    .said "6.8.1/note-1" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.between .minus (.name "Copy_End") (.name "Copy_Start"))) (.step (.after (.name "at") true))
        (.require (.between .eq (.call "bit_at" [.between .plus (.call "get_position" []) (.name "at")]) (.call "bit_at" [.between .plus (.name "Copy_Start") (.name "at")]))),
      .step (.call "advance" [.between .minus (.name "Copy_End") (.name "Copy_Start")])]]

/-- Av1 7.8, with what it asks of streams. -/
def Checked.process_7_8 : Function where
  name := "process_7_8"
  «section» := "7.8"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
      (.assign (.at (.name "ref_frame_idx") (.name "i")) .is (.before .minus (.num 1))),
    .assign (.at (.name "ref_frame_idx") (.between .minus (.name "LAST_FRAME") (.name "LAST_FRAME"))) .is (.name "last_frame_idx"),
    .assign (.at (.name "ref_frame_idx") (.between .minus (.name "GOLDEN_FRAME") (.name "LAST_FRAME"))) .is (.name "gold_frame_idx"),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
      (.assign (.at (.name "usedFrame") (.name "i")) .is (.num 0)),
    .assign (.at (.name "usedFrame") (.name "last_frame_idx")) .is (.num 1),
    .assign (.at (.name "usedFrame") (.name "gold_frame_idx")) .is (.num 1),
    .assign (.name "curFrameHint") .is (.between .left (.num 1) (.paren (.between .minus (.name "OrderHintBits") (.num 1)))),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
      (.assign (.at (.name "shiftedOrderHints") (.name "i")) .is (.between .plus (.name "curFrameHint") (.call "get_relative_dist" [.at (.name "RefOrderHint") (.name "i"), .name "OrderHint"]))),
    .assign (.name "lastOrderHint") .is (.at (.name "shiftedOrderHints") (.name "last_frame_idx")),
    .said "7.8/10" [
      .require (.between .lt (.name "lastOrderHint") (.name "curFrameHint"))],
    .assign (.name "goldOrderHint") .is (.at (.name "shiftedOrderHints") (.name "gold_frame_idx")),
    .said "7.8/12" [
      .require (.between .lt (.name "goldOrderHint") (.name "curFrameHint"))],
    .assign (.name "ref") .is (.call "find_latest_backward" []),
    .branch (.between .ge (.name "ref") (.num 0))
      (.block [
        .assign (.at (.name "ref_frame_idx") (.between .minus (.name "ALTREF_FRAME") (.name "LAST_FRAME"))) .is (.name "ref"),
        .assign (.at (.name "usedFrame") (.name "ref")) .is (.num 1)]) .skip,
    .assign (.name "ref") .is (.call "find_earliest_backward" []),
    .branch (.between .ge (.name "ref") (.num 0))
      (.block [
        .assign (.at (.name "ref_frame_idx") (.between .minus (.name "BWDREF_FRAME") (.name "LAST_FRAME"))) .is (.name "ref"),
        .assign (.at (.name "usedFrame") (.name "ref")) .is (.num 1)]) .skip,
    .assign (.name "ref") .is (.call "find_earliest_backward" []),
    .branch (.between .ge (.name "ref") (.num 0))
      (.block [
        .assign (.at (.name "ref_frame_idx") (.between .minus (.name "ALTREF2_FRAME") (.name "LAST_FRAME"))) .is (.name "ref"),
        .assign (.at (.name "usedFrame") (.name "ref")) .is (.num 1)]) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .minus (.name "REFS_PER_FRAME") (.num 2))) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "refFrame") .is (.at (.name "Ref_Frame_List") (.name "i")),
        .branch (.between .lt (.at (.name "ref_frame_idx") (.between .minus (.name "refFrame") (.name "LAST_FRAME"))) (.num 0))
          (.block [
            .assign (.name "ref") .is (.call "find_latest_forward" []),
            .branch (.between .ge (.name "ref") (.num 0))
              (.block [
                .assign (.at (.name "ref_frame_idx") (.between .minus (.name "refFrame") (.name "LAST_FRAME"))) .is (.name "ref"),
                .assign (.at (.name "usedFrame") (.name "ref")) .is (.num 1)]) .skip]) .skip]),
    .assign (.name "ref") .is (.before .minus (.num 1)),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "hint") .is (.at (.name "shiftedOrderHints") (.name "i")),
        .branch (.between .or (.between .lt (.name "ref") (.num 0)) (.between .lt (.name "hint") (.name "earliestOrderHint")))
          (.block [
            .assign (.name "ref") .is (.name "i"),
            .assign (.name "earliestOrderHint") .is (.name "hint")]) .skip]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .lt (.at (.name "ref_frame_idx") (.name "i")) (.num 0))
          (.block [
            .assign (.at (.name "ref_frame_idx") (.name "i")) .is (.name "ref")]) .skip]),
    .said "6.8.2/38" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.name "REFS_PER_FRAME")) (.step (.after (.name "at") true))
        (.require (.call "is_of_this_format" [.at (.name "ref_frame_idx") (.name "at")]))],
    .said "6.2.3/4" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.name "REFS_PER_FRAME")) (.step (.after (.name "at") true))
        (.require (.call "is_of_no_higher_layer" [.at (.name "ref_frame_idx") (.name "at")]))]]

/-- Av1 7.13.2.6, with what it asks of streams. -/
def Checked.process_7_13_2_6 : Function where
  name := "process_7_13_2_6"
  «section» := "7.13.2.6"
  parameters := ["r"]
  body := [
    .assign (.at (.name "s") (.num 0)) .is (.between .times (.name "SINPI_1_9") (.at (.name "T") (.num 0))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 7)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "s") (.name "at")))) (.call "is_signed" [.at (.name "s") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "s") (.num 1)) .is (.between .times (.name "SINPI_2_9") (.at (.name "T") (.num 0))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 7)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "s") (.name "at")))) (.call "is_signed" [.at (.name "s") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "s") (.num 2)) .is (.between .times (.name "SINPI_3_9") (.at (.name "T") (.num 1))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 7)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "s") (.name "at")))) (.call "is_signed" [.at (.name "s") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "s") (.num 3)) .is (.between .times (.name "SINPI_4_9") (.at (.name "T") (.num 2))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 7)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "s") (.name "at")))) (.call "is_signed" [.at (.name "s") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "s") (.num 4)) .is (.between .times (.name "SINPI_1_9") (.at (.name "T") (.num 2))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 7)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "s") (.name "at")))) (.call "is_signed" [.at (.name "s") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "s") (.num 5)) .is (.between .times (.name "SINPI_2_9") (.at (.name "T") (.num 3))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 7)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "s") (.name "at")))) (.call "is_signed" [.at (.name "s") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "s") (.num 6)) .is (.between .times (.name "SINPI_4_9") (.at (.name "T") (.num 3))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 7)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "s") (.name "at")))) (.call "is_signed" [.at (.name "s") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.name "a7") .is (.between .minus (.at (.name "T") (.num 0)) (.at (.name "T") (.num 2))),
    .said "7.13.2.6/6" [
      .require (.call "is_signed" [.name "a7", .between .plus (.name "r") (.num 1)])],
    .assign (.name "b7") .is (.between .plus (.name "a7") (.at (.name "T") (.num 3))),
    .said "7.13.2.6/7" [
      .require (.call "is_signed" [.name "b7", .name "r"])],
    .assign (.at (.name "s") (.num 0)) .is (.between .plus (.at (.name "s") (.num 0)) (.at (.name "s") (.num 3))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 7)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "s") (.name "at")))) (.call "is_signed" [.at (.name "s") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "s") (.num 1)) .is (.between .minus (.at (.name "s") (.num 1)) (.at (.name "s") (.num 4))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 7)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "s") (.name "at")))) (.call "is_signed" [.at (.name "s") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "s") (.num 3)) .is (.at (.name "s") (.num 2)),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 7)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "s") (.name "at")))) (.call "is_signed" [.at (.name "s") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "s") (.num 2)) .is (.between .times (.name "SINPI_3_9") (.name "b7")),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 7)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "s") (.name "at")))) (.call "is_signed" [.at (.name "s") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "s") (.num 0)) .is (.between .plus (.at (.name "s") (.num 0)) (.at (.name "s") (.num 5))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 7)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "s") (.name "at")))) (.call "is_signed" [.at (.name "s") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "s") (.num 1)) .is (.between .minus (.at (.name "s") (.num 1)) (.at (.name "s") (.num 6))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 7)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "s") (.name "at")))) (.call "is_signed" [.at (.name "s") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "x") (.num 0)) .is (.between .plus (.at (.name "s") (.num 0)) (.at (.name "s") (.num 3))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 4)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "x") (.name "at")))) (.call "is_signed" [.at (.name "x") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "x") (.num 1)) .is (.between .plus (.at (.name "s") (.num 1)) (.at (.name "s") (.num 3))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 4)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "x") (.name "at")))) (.call "is_signed" [.at (.name "x") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "x") (.num 2)) .is (.at (.name "s") (.num 2)),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 4)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "x") (.name "at")))) (.call "is_signed" [.at (.name "x") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "x") (.num 3)) .is (.between .plus (.at (.name "s") (.num 0)) (.at (.name "s") (.num 1))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 4)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "x") (.name "at")))) (.call "is_signed" [.at (.name "x") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "x") (.num 3)) .is (.between .minus (.at (.name "x") (.num 3)) (.at (.name "s") (.num 3))),
    .said "7.13.2.6/5" [
      .forLoop (.assign (.name "at") .is (.num 0)) (.between .lt (.name "at") (.num 4)) (.step (.after (.name "at") true))
        (.require (.between .or (.before .not (.there (.at (.name "x") (.name "at")))) (.call "is_signed" [.at (.name "x") (.name "at"), .between .plus (.name "r") (.num 12)])))],
    .assign (.at (.name "T") (.num 0)) .is (.call "Round2" [.at (.name "x") (.num 0), .num 12]),
    .assign (.at (.name "T") (.num 1)) .is (.call "Round2" [.at (.name "x") (.num 1), .num 12]),
    .assign (.at (.name "T") (.num 2)) .is (.call "Round2" [.at (.name "x") (.num 2), .num 12]),
    .assign (.at (.name "T") (.num 3)) .is (.call "Round2" [.at (.name "x") (.num 3), .num 12])]

/-- Av1 7.13.3, with what it asks of streams. -/
def Checked.process_7_13_3 : Function where
  name := "process_7_13_3"
  «section» := "7.13.3"
  parameters := ["txSz"]
  body := [
    .assign (.name "log2W") .is (.at (.name "Tx_Width_Log2") (.name "txSz")),
    .assign (.name "log2H") .is (.at (.name "Tx_Height_Log2") (.name "txSz")),
    .assign (.name "w") .is (.between .left (.num 1) (.name "log2W")),
    .assign (.name "h") .is (.between .left (.num 1) (.name "log2H")),
    .assign (.name "rowShift") .is (.choice (.name "Lossless") (.num 0) (.at (.name "Transform_Row_Shift") (.name "txSz"))),
    .assign (.name "colShift") .is (.choice (.name "Lossless") (.num 0) (.num 4)),
    .assign (.name "rowClampRange") .is (.between .plus (.name "BitDepth") (.num 8)),
    .assign (.name "colClampRange") .is (.call "Max" [.between .plus (.name "BitDepth") (.num 6), .num 16]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "h") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "w") (.num 1)))) (.step (.after (.name "j") true))
          (.block [
            .branch (.between .and (.between .lt (.name "i") (.num 32)) (.between .lt (.name "j") (.num 32)))
              (.block [
                .assign (.at (.name "T") (.name "j")) .is (.at (.at (.name "Dequant") (.name "i")) (.name "j"))])
              (.block [
                .assign (.at (.name "T") (.name "j")) .is (.num 0)])]),
        .branch (.between .eq (.call "Abs" [.between .minus (.name "log2W") (.name "log2H")]) (.num 1))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "w") (.num 1)))) (.step (.after (.name "j") true))
              (.block [
                .assign (.at (.name "T") (.name "j")) .is (.call "Round2" [.between .times (.at (.name "T") (.name "j")) (.num 2896), .num 12])])]) .skip,
        .branch (.between .eq (.name "Lossless") (.num 1))
          (.block [
            .invoke "process_7_13_2_10" [.num 2] []])
          (.branch (.paren (.between .or (.between .or (.between .or (.between .eq (.name "PlaneTxType") (.name "DCT_DCT")) (.between .eq (.name "PlaneTxType") (.name "ADST_DCT"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_DCT"))) (.between .eq (.name "PlaneTxType") (.name "H_DCT"))))
            (.block [
              .invoke "process_7_13_2_3" [.name "log2W", .name "rowClampRange"] []])
            (.branch (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "PlaneTxType") (.name "DCT_ADST")) (.between .eq (.name "PlaneTxType") (.name "ADST_ADST"))) (.between .eq (.name "PlaneTxType") (.name "DCT_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "ADST_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_ADST"))) (.between .eq (.name "PlaneTxType") (.name "H_ADST"))) (.between .eq (.name "PlaneTxType") (.name "H_FLIPADST"))))
              (.block [
                .invoke "process_7_13_2_9" [.name "log2W", .name "rowClampRange"] []])
              (.block [
                .invoke "process_7_13_2_15" [.name "log2W"] []]))),
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "w") (.num 1)))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "Residual") (.name "i")) (.name "j")) .is (.call "Round2" [.at (.name "T") (.name "j"), .name "rowShift"])])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "h") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "w") (.num 1)))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "Residual") (.name "i")) (.name "j")) .is (.call "Clip3" [.before .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "colClampRange") (.num 1))))), .between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "colClampRange") (.num 1))))) (.num 1), .at (.at (.name "Residual") (.name "i")) (.name "j")])])]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "w") (.num 1)))) (.step (.after (.name "j") true))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "h") (.num 1)))) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.name "T") (.name "i")) .is (.at (.at (.name "Residual") (.name "i")) (.name "j"))]),
        .branch (.between .eq (.name "Lossless") (.num 1))
          (.block [
            .invoke "process_7_13_2_10" [.num 0] []])
          (.branch (.paren (.between .or (.between .or (.between .or (.between .eq (.name "PlaneTxType") (.name "DCT_DCT")) (.between .eq (.name "PlaneTxType") (.name "DCT_ADST"))) (.between .eq (.name "PlaneTxType") (.name "DCT_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "V_DCT"))))
            (.block [
              .invoke "process_7_13_2_3" [.name "log2H", .name "colClampRange"] []])
            (.branch (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "PlaneTxType") (.name "ADST_DCT")) (.between .eq (.name "PlaneTxType") (.name "ADST_ADST"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_DCT"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "ADST_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_ADST"))) (.between .eq (.name "PlaneTxType") (.name "V_ADST"))) (.between .eq (.name "PlaneTxType") (.name "V_FLIPADST"))))
              (.block [
                .invoke "process_7_13_2_9" [.name "log2H", .name "colClampRange"] []])
              (.block [
                .invoke "process_7_13_2_15" [.name "log2H"] []]))),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "h") (.num 1)))) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.at (.name "Residual") (.name "i")) (.name "j")) .is (.call "Round2" [.at (.name "T") (.name "i"), .name "colShift"])])]),
    .said "7.12.3/37" [
      .branch (.name "Lossless")
        (.block [
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h")) (.step (.after (.name "i") true))
            (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w")) (.step (.after (.name "j") true))
              (.require (.call "is_signed" [.at (.at (.name "Residual") (.name "i")) (.name "j"), .between .plus (.num 1) (.name "BitDepth")])))]) .skip]]

/-- Av1 7.16, with what it asks of streams. -/
def Checked.process_7_16 : Function where
  name := "process_7_16"
  «section» := "7.16"
  parameters := ["inputFrame"]
  body := [
    .branch (.between .eq (.name "use_superres") (.num 0))
      (.block [
        .give (some (.name "inputFrame"))]) .skip,
    .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.name "NumPlanes")) (.step (.after (.name "plane") true))
      (.block [
        .branch (.between .gt (.name "plane") (.num 0))
          (.block [
            .assign (.name "subX") .is (.name "subsampling_x"),
            .assign (.name "subY") .is (.name "subsampling_y")])
          (.block [
            .assign (.name "subX") .is (.num 0),
            .assign (.name "subY") .is (.num 0)]),
        .assign (.name "downscaledPlaneW") .is (.call "Round2" [.name "FrameWidth", .name "subX"]),
        .assign (.name "upscaledPlaneW") .is (.call "Round2" [.name "UpscaledWidth", .name "subX"]),
        .said "7.16/6" [
          .require (.between .gt (.name "upscaledPlaneW") (.name "downscaledPlaneW"))],
        .assign (.name "planeH") .is (.call "Round2" [.name "FrameHeight", .name "subY"]),
        .assign (.name "stepX") .is (.between .over (.paren (.between .plus (.paren (.between .left (.name "downscaledPlaneW") (.name "SUPERRES_SCALE_BITS"))) (.paren (.between .over (.name "upscaledPlaneW") (.num 2))))) (.name "upscaledPlaneW")),
        .assign (.name "err") .is (.between .minus (.paren (.between .times (.name "upscaledPlaneW") (.name "stepX"))) (.paren (.between .left (.name "downscaledPlaneW") (.name "SUPERRES_SCALE_BITS")))),
        .assign (.name "initialSubpelX") .is (.between .minus (.between .plus (.between .over (.paren (.between .plus (.before .minus (.paren (.between .left (.paren (.between .minus (.name "upscaledPlaneW") (.name "downscaledPlaneW"))) (.paren (.between .minus (.name "SUPERRES_SCALE_BITS") (.num 1)))))) (.between .over (.name "upscaledPlaneW") (.num 2)))) (.name "upscaledPlaneW")) (.paren (.between .left (.num 1) (.paren (.between .minus (.name "SUPERRES_EXTRA_BITS") (.num 1)))))) (.between .over (.name "err") (.num 2))),
        .assign (.name "initialSubpelX") .bitAnd (.name "SUPERRES_SCALE_MASK"),
        .assign (.name "miW") .is (.between .right (.name "MiCols") (.name "subX")),
        .assign (.name "minX") .is (.num 0),
        .assign (.name "maxX") .is (.between .minus (.between .times (.name "miW") (.name "MI_SIZE")) (.num 1)),
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "planeH")) (.step (.after (.name "y") true))
          (.block [
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "upscaledPlaneW")) (.step (.after (.name "x") true))
              (.block [
                .assign (.name "srcX") .is (.between .plus (.between .plus (.before .minus (.paren (.between .left (.num 1) (.name "SUPERRES_SCALE_BITS")))) (.name "initialSubpelX")) (.between .times (.name "x") (.name "stepX"))),
                .assign (.name "srcXPx") .is (.paren (.between .right (.name "srcX") (.name "SUPERRES_SCALE_BITS"))),
                .assign (.name "srcXSubpel") .is (.between .right (.paren (.between .bitAnd (.name "srcX") (.name "SUPERRES_SCALE_MASK"))) (.name "SUPERRES_EXTRA_BITS")),
                .assign (.name "sum") .is (.num 0),
                .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "SUPERRES_FILTER_TAPS")) (.step (.after (.name "k") true))
                  (.block [
                    .assign (.name "sampleX") .is (.call "Clip3" [.name "minX", .name "maxX", .between .plus (.name "srcXPx") (.paren (.between .minus (.name "k") (.name "SUPERRES_FILTER_OFFSET")))]),
                    .assign (.name "px") .is (.at (.at (.at (.name "inputFrame") (.name "plane")) (.name "y")) (.name "sampleX")),
                    .assign (.name "sum") .plus (.between .times (.name "px") (.at (.at (.name "Upscale_Filter") (.name "srcXSubpel")) (.name "k")))]),
                .assign (.at (.at (.at (.name "outputFrame") (.name "plane")) (.name "y")) (.name "x")) .is (.call "Clip1" [.call "Round2" [.name "sum", .name "FILTER_BITS"]])])])]),
    .give (some (.name "outputFrame"))]

/-- Av1 7.20, with what it asks of streams. -/
def Checked.process_7_20 : Function where
  name := "process_7_20"
  «section» := "7.20"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "NUM_REF_FRAMES") (.num 1))) (.step (.after (.name "i") true))
      (.branch (.between .bitAnd (.paren (.between .right (.name "refresh_frame_flags") (.name "i"))) (.num 1))
        (.block [
          .assign (.at (.name "RefValid") (.name "i")) .is (.num 1),
          .assign (.at (.name "RefFrameId") (.name "i")) .is (.name "current_frame_id"),
          .assign (.at (.name "RefUpscaledWidth") (.name "i")) .is (.name "UpscaledWidth"),
          .assign (.at (.name "RefFrameWidth") (.name "i")) .is (.name "FrameWidth"),
          .assign (.at (.name "RefFrameHeight") (.name "i")) .is (.name "FrameHeight"),
          .assign (.at (.name "RefRenderWidth") (.name "i")) .is (.name "RenderWidth"),
          .assign (.at (.name "RefRenderHeight") (.name "i")) .is (.name "RenderHeight"),
          .assign (.at (.name "RefMiCols") (.name "i")) .is (.name "MiCols"),
          .assign (.at (.name "RefMiRows") (.name "i")) .is (.name "MiRows"),
          .assign (.at (.name "RefFrameType") (.name "i")) .is (.name "frame_type"),
          .assign (.at (.name "RefSubsamplingX") (.name "i")) .is (.name "subsampling_x"),
          .assign (.at (.name "RefSubsamplingY") (.name "i")) .is (.name "subsampling_y"),
          .assign (.at (.name "RefBitDepth") (.name "i")) .is (.name "BitDepth"),
          .assign (.at (.name "RefOrderHint") (.name "i")) .is (.name "OrderHint"),
          .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "REFS_PER_FRAME") (.num 1))) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "SavedOrderHints") (.name "i")) (.between .plus (.name "j") (.name "LAST_FRAME"))) .is (.at (.name "OrderHints") (.between .plus (.name "j") (.name "LAST_FRAME")))]),
          .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "UpscaledWidth") (.num 1))) (.step (.after (.name "x") true))
            (.block [
              .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.name "FrameHeight") (.num 1))) (.step (.after (.name "y") true))
                (.block [
                  .assign (.at (.at (.at (.at (.name "FrameStore") (.name "i")) (.num 0)) (.name "y")) (.name "x")) .is (.at (.at (.at (.name "LrFrame") (.num 0)) (.name "y")) (.name "x"))])]),
          .forLoop (.assign (.name "plane") .is (.num 1)) (.between .le (.name "plane") (.num 2)) (.step (.after (.name "plane") true))
            (.block [
              .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "UpscaledWidth") (.name "subsampling_x"))) (.name "subsampling_x"))) (.num 1))) (.step (.after (.name "x") true))
                (.block [
                  .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "FrameHeight") (.name "subsampling_y"))) (.name "subsampling_y"))) (.num 1))) (.step (.after (.name "y") true))
                    (.block [
                      .assign (.at (.at (.at (.at (.name "FrameStore") (.name "i")) (.name "plane")) (.name "y")) (.name "x")) .is (.at (.at (.at (.name "LrFrame") (.name "plane")) (.name "y")) (.name "x"))])])]),
          .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
            (.block [
              .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
                (.block [
                  .assign (.at (.at (.at (.name "SavedRefFrames") (.name "i")) (.name "row")) (.name "col")) .is (.at (.at (.name "MfRefFrames") (.name "row")) (.name "col"))])]),
          .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
            (.block [
              .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
                (.block [
                  .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
                    (.block [
                      .assign (.at (.at (.at (.at (.name "SavedMvs") (.name "i")) (.name "row")) (.name "col")) (.name "comp")) .is (.at (.at (.at (.name "MfMvs") (.name "row")) (.name "col")) (.name "comp"))])])]),
          .forLoop (.assign (.name "ref") .is (.name "LAST_FRAME")) (.between .le (.name "ref") (.name "ALTREF_FRAME")) (.step (.after (.name "ref") true))
            (.block [
              .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 5)) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.at (.name "SavedGmParams") (.name "i")) (.name "ref")) (.name "j")) .is (.at (.at (.name "gm_params") (.name "ref")) (.name "j"))])]),
          .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
            (.block [
              .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
                (.block [
                  .assign (.at (.at (.at (.name "SavedSegmentIds") (.name "i")) (.name "row")) (.name "col")) .is (.at (.at (.name "SegmentIds") (.name "row")) (.name "col"))])]),
          .step (.call "save_cdfs" [.name "i"]),
          .branch (.between .eq (.name "film_grain_params_present") (.num 1))
            (.block [
              .step (.call "save_grain_params" [.name "i"])]) .skip,
          .step (.call "save_loop_filter_params" [.name "i"]),
          .step (.call "save_segmentation_params" [.name "i"])]) .skip),
    .said "6.8.2/9" [
      .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
        (.block [
          .branch (.between .bitAnd (.paren (.between .right (.name "refresh_frame_flags") (.name "i"))) (.num 1))
            (.block [
              .assign (.at (.name "Ref_Showable") (.name "i")) .is (.choice (.name "show_existing_frame") (.num 0) (.name "showable_frame")),
              .assign (.at (.name "Ref_Profile") (.name "i")) .is (.name "seq_profile"),
              .assign (.at (.name "Ref_Monochrome") (.name "i")) .is (.name "mono_chrome"),
              .assign (.at (.name "Ref_Matrix") (.name "i")) .is (.name "matrix_coefficients"),
              .assign (.at (.name "Ref_Primaries") (.name "i")) .is (.name "color_primaries"),
              .assign (.at (.name "Ref_Transfer") (.name "i")) .is (.name "transfer_characteristics"),
              .assign (.at (.name "Ref_Temporal") (.name "i")) .is (.choice (.name "obu_extension_flag") (.name "temporal_id") (.num 0)),
              .assign (.at (.name "Ref_Spatial") (.name "i")) .is (.choice (.name "obu_extension_flag") (.name "spatial_id") (.num 0)),
              .assign (.at (.name "Ref_Unit") (.name "i")) .is (.name "Unit_Count")]) .skip])]]

/-- Av1 4.1, with what it asks of streams. -/
def Checked.is_signed : Function where
  name := "is_signed"
  «section» := "4.1"
  parameters := ["v", "bits"]
  body := [
    .give (some (.between .and (.between .le (.before .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "bits") (.num 1)))))) (.name "v")) (.between .le (.name "v") (.between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "bits") (.num 1))))) (.num 1)))))]

/-- Av1 5.4, with what it asks of streams. -/
def Checked.is_read_whole : Function where
  name := "is_read_whole"
  «section» := "5.4"
  parameters := []
  body := [
    .branch (.between .eq (.name "obu_type") (.name "OBU_METADATA"))
      (.give (some (.between .or (.between .or (.between .or (.between .eq (.name "metadata_type") (.name "METADATA_TYPE_HDR_CLL")) (.between .eq (.name "metadata_type") (.name "METADATA_TYPE_HDR_MDCV"))) (.between .eq (.name "metadata_type") (.name "METADATA_TYPE_SCALABILITY"))) (.between .eq (.name "metadata_type") (.name "METADATA_TYPE_TIMECODE"))))) .skip,
    .give (some (.between .and (.between .and (.between .ne (.name "obu_type") (.name "OBU_PADDING")) (.between .ne (.name "obu_type") (.num 0))) (.paren (.between .or (.between .lt (.name "obu_type") (.num 9)) (.between .gt (.name "obu_type") (.num 14))))))]

/-- Av1 6.7.7, with what it asks of streams. -/
def Checked.clock_timestamp : Function where
  name := "clock_timestamp"
  «section» := "6.7.7"
  parameters := []
  body := [
    .assign (.name "ticksPerPicture") .is (.choice (.name "equal_picture_interval") (.between .plus (.name "num_ticks_per_picture_minus_1") (.num 1)) (.num 1)),
    .assign (.name "ss") .is (.between .plus (.between .times (.paren (.between .plus (.between .times (.name "hours_value") (.num 60)) (.name "minutes_value"))) (.num 60)) (.name "seconds_value")),
    .give (some (.between .plus (.between .plus (.between .times (.name "ss") (.name "time_scale")) (.between .times (.name "n_frames") (.name "ticksPerPicture"))) (.paren (.choice (.between .gt (.name "time_offset_length") (.num 0)) (.name "time_offset_value") (.num 0)))))]

/-- Av1 6.8.2, with what it asks of streams. -/
def Checked.is_of_this_format : Function where
  name := "is_of_this_format"
  «section» := "6.8.2"
  parameters := ["ref"]
  body := [
    .branch (.between .ne (.at (.name "RefValid") (.name "ref")) (.num 1))
      (.give (some (.num 0))) .skip,
    .give (some (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .and (.between .eq (.at (.name "RefBitDepth") (.name "ref")) (.name "BitDepth")) (.between .eq (.at (.name "RefSubsamplingX") (.name "ref")) (.name "subsampling_x"))) (.between .eq (.at (.name "RefSubsamplingY") (.name "ref")) (.name "subsampling_y"))) (.between .eq (.at (.name "Ref_Profile") (.name "ref")) (.name "seq_profile"))) (.between .eq (.at (.name "Ref_Matrix") (.name "ref")) (.name "matrix_coefficients"))) (.between .eq (.at (.name "Ref_Primaries") (.name "ref")) (.name "color_primaries"))) (.between .eq (.at (.name "Ref_Transfer") (.name "ref")) (.name "transfer_characteristics"))) (.between .eq (.at (.name "Ref_Monochrome") (.name "ref")) (.name "mono_chrome"))))]

/-- Av1 6.2.3, with what it asks of streams. -/
def Checked.is_of_no_higher_layer : Function where
  name := "is_of_no_higher_layer"
  «section» := "6.2.3"
  parameters := ["ref"]
  body := [
    .give (some (.between .or (.before .not (.name "obu_extension_flag")) (.paren (.between .and (.between .le (.at (.name "Ref_Temporal") (.name "ref")) (.name "temporal_id")) (.between .le (.at (.name "Ref_Spatial") (.name "ref")) (.name "spatial_id"))))))]

/-- Av1 7.5, with what it asks of streams. -/
def Checked.is_new_header : Function where
  name := "is_new_header"
  «section» := "7.5"
  parameters := []
  body := [
    .give (some (.between .and (.paren (.between .or (.between .eq (.name "obu_type") (.name "OBU_FRAME_HEADER")) (.between .eq (.name "obu_type") (.name "OBU_FRAME")))) (.between .gt (.name "obu_size") (.num 0))))]

/-- Av1 7.5, with what it asks of streams. -/
def Checked.look_at_header : Function where
  name := "look_at_header"
  «section» := "7.5"
  parameters := ["isAgain", "type", "isShown"]
  body := [
    .assign (.name "isFirst") .is (.before .not (.name "Unit_Is_Known")),
    .branch (.name "isFirst")
      (.block [
        .assign (.name "Unit_Begins") .is (.between .and (.between .and (.between .and (.between .and (.name "Unit_Has_Sequence") (.before .not (.name "isAgain"))) (.between .eq (.name "type") (.name "KEY_FRAME"))) (.name "isShown")) (.paren (.between .or (.before .not (.name "obu_extension_flag")) (.between .eq (.name "temporal_id") (.num 0))))),
        .assign (.name "Sequence_Number") .is (.between .plus (.name "Sequence_Number") (.name "Unit_Begins")),
        .assign (.name "Unit_Is_Known") .is (.num 1)]) .skip,
    .give (some (.between .and (.name "isFirst") (.name "Unit_Begins")))]

/-- Av1 6.4.5, with what it asks of streams. -/
def Checked.are_delays_kept : Function where
  name := "are_delays_kept"
  «section» := "6.4.5"
  parameters := []
  body := [
    .assign (.name "isKept") .is (.num 1),
    .forLoop (.assign (.name "op") .is (.num 0)) (.between .le (.name "op") (.name "operating_points_cnt_minus_1")) (.step (.after (.name "op") true))
      (.block [
        .branch (.between .and (.between .and (.before .not (.name "Unit_Begins")) (.there (.at (.name "Delay_Sum") (.name "op")))) (.between .ne (.at (.name "Delay_Sum") (.name "op")) (.at (.name "New_Delay") (.name "op"))))
          (.assign (.name "isKept") .is (.num 0)) .skip,
        .assign (.at (.name "Delay_Sum") (.name "op")) .is (.at (.name "New_Delay") (.name "op"))]),
    .give (some (.name "isKept"))]

/-- Av1 7.3.1, with what it asks of streams. -/
def Checked.expect_anchor_frames : Function where
  name := "expect_anchor_frames"
  «section» := "7.3.1"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "RefValid") (.name "i")) .is (.num 1),
        .assign (.at (.name "RefUpscaledWidth") (.name "i")) .is (.between .plus (.name "max_frame_width_minus_1") (.num 1)),
        .assign (.at (.name "RefFrameWidth") (.name "i")) .is (.between .plus (.name "max_frame_width_minus_1") (.num 1)),
        .assign (.at (.name "RefFrameHeight") (.name "i")) .is (.between .plus (.name "max_frame_height_minus_1") (.num 1)),
        .assign (.at (.name "RefBitDepth") (.name "i")) .is (.name "BitDepth"),
        .assign (.at (.name "RefSubsamplingX") (.name "i")) .is (.name "subsampling_x"),
        .assign (.at (.name "RefSubsamplingY") (.name "i")) .is (.name "subsampling_y"),
        .assign (.at (.name "Ref_Profile") (.name "i")) .is (.name "seq_profile"),
        .assign (.at (.name "Ref_Monochrome") (.name "i")) .is (.name "mono_chrome"),
        .assign (.at (.name "Ref_Matrix") (.name "i")) .is (.name "matrix_coefficients"),
        .assign (.at (.name "Ref_Primaries") (.name "i")) .is (.name "color_primaries"),
        .assign (.at (.name "Ref_Transfer") (.name "i")) .is (.name "transfer_characteristics")])]

/-- Av1 7.3.1, with what it asks of streams. -/
def Checked.use_anchor_frame : Function where
  name := "use_anchor_frame"
  «section» := "7.3.1"
  parameters := []
  body := [
    .assign (.name "last") .is (.at (.name "ref_frame_idx") (.num 0)),
    .assign (.at (.name "RefValid") (.name "last")) .is (.num 1),
    .assign (.at (.name "RefUpscaledWidth") (.name "last")) .is (.name "UpscaledWidth"),
    .assign (.at (.name "RefFrameWidth") (.name "last")) .is (.name "FrameWidth"),
    .assign (.at (.name "RefFrameHeight") (.name "last")) .is (.name "FrameHeight"),
    .assign (.at (.name "RefMiCols") (.name "last")) .is (.name "MiCols"),
    .assign (.at (.name "RefMiRows") (.name "last")) .is (.name "MiRows"),
    .assign (.at (.name "RefSubsamplingX") (.name "last")) .is (.name "subsampling_x"),
    .assign (.at (.name "RefSubsamplingY") (.name "last")) .is (.name "subsampling_y"),
    .assign (.at (.name "RefBitDepth") (.name "last")) .is (.name "BitDepth")]

/-- Av1 7.3.2, with what it asks of streams. -/
def Checked.decode_camera_tile : Function where
  name := "decode_camera_tile"
  «section» := "7.3.2"
  parameters := []
  body := [
    .assign (.name "CurrentQIndex") .is (.name "base_q_idx"),
    .step (.call "init_symbol" [.between .plus (.name "tile_data_size_minus_1") (.num 1)]),
    .step (.call "clear_above_context" []),
    .assign (.name "sbSize") .is (.choice (.name "use_128x128_superblock") (.name "BLOCK_128X128") (.name "BLOCK_64X64")),
    .assign (.name "sbSize4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "sbSize")),
    .assign (.name "MiRowStart") .is (.at (.name "MiRowStarts") (.name "anchor_tile_row")),
    .assign (.name "MiRowEnd") .is (.at (.name "MiRowStarts") (.between .plus (.name "anchor_tile_row") (.num 1))),
    .assign (.name "MiColStart") .is (.at (.name "MiColStarts") (.name "anchor_tile_col")),
    .assign (.name "MiColEnd") .is (.at (.name "MiColStarts") (.between .plus (.name "anchor_tile_col") (.num 1))),
    .forLoop (.assign (.name "r") .is (.name "MiRowStart")) (.between .lt (.name "r") (.name "MiRowEnd")) (.assign (.name "r") .plus (.name "sbSize4"))
      (.block [
        .step (.call "clear_left_context" []),
        .forLoop (.assign (.name "c") .is (.name "MiColStart")) (.between .lt (.name "c") (.name "MiColEnd")) (.assign (.name "c") .plus (.name "sbSize4"))
          (.block [
            .assign (.name "ReadDeltas") .is (.name "delta_q_present"),
            .step (.call "clear_block_decoded_flags" [.name "r", .name "c", .name "sbSize4"]),
            .step (.call "decode_partition" [.name "r", .name "c", .name "sbSize"])])]),
    .step (.call "exit_symbol" []),
    .assign (.name "w") .is (.between .times (.paren (.between .minus (.name "MiColEnd") (.name "MiColStart"))) (.name "MI_SIZE")),
    .assign (.name "h") .is (.between .times (.paren (.between .minus (.name "MiRowEnd") (.name "MiRowStart"))) (.name "MI_SIZE")),
    .assign (.name "x0") .is (.between .times (.name "MiColStart") (.name "MI_SIZE")),
    .assign (.name "y0") .is (.between .times (.name "MiRowStart") (.name "MI_SIZE")),
    .assign (.name "subX") .is (.name "subsampling_x"),
    .assign (.name "subY") .is (.name "subsampling_y"),
    .assign (.name "xC0") .is (.between .right (.paren (.between .times (.name "MiColStart") (.name "MI_SIZE"))) (.name "subX")),
    .assign (.name "yC0") .is (.between .right (.paren (.between .times (.name "MiRowStart") (.name "MI_SIZE"))) (.name "subY"))]

/-- Every function, those with checks among them. -/
def checkedRoutines : List Routine := [
  { function := Round2, parameters := [{ name := "x", levels := 0 }, { name := "n", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := FloorLog2, parameters := [{ name := "x", levels := 0 }], locals := [⟨"s", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := CeilLog2, parameters := [{ name := "x", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"p", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := uvlc, parameters := [], locals := [⟨"leadingZeros", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := le, parameters := [{ name := "n", levels := 0 }], locals := [⟨"t", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := Checked.leb128, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := su, parameters := [{ name := "n", levels := 0 }], locals := [⟨"signMask", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ns, parameters := [{ name := "n", levels := 0 }], locals := [⟨"w", 0⟩, ⟨"m", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := NS, parameters := [{ name := "n", levels := 0 }], locals := [⟨"w", 0⟩, ⟨"m", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := Checked.open_bitstream_unit, parameters := [{ name := "sz", levels := 0 }], locals := [⟨"startPosition", 0⟩, ⟨"inTemporalLayer", 0⟩, ⟨"inSpatialLayer", 0⟩, ⟨"currentPosition", 0⟩, ⟨"payloadBits", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.obu_header, parameters := [], locals := [⟨"op", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.obu_extension_header, parameters := [], locals := [⟨"layer", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.trailing_bits, parameters := [{ name := "nbBits", levels := 0 }], locals := [⟨"isThere", 0⟩, ⟨"at", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.byte_alignment, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := reserved_obu, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.sequence_header_obu, parameters := [], locals := [⟨"j", 0⟩, ⟨"i", 0⟩, ⟨"operatingPoint", 0⟩, ⟨"n", 0⟩, ⟨"count", 0⟩, ⟨"isOther", 0⟩, ⟨"at", 0⟩, ⟨"op", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.color_config, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.timing_info, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.decoder_model_info, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.operating_parameters_info, parameters := [{ name := "op", levels := 0 }], locals := [⟨"n", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.temporal_delimiter_obu, parameters := [], locals := [⟨"layer", 0⟩], outer := [], gives := none, outputs := [] },
  { function := padding_obu, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.metadata_obu, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.metadata_itut_t35, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := metadata_hdr_cll, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := metadata_hdr_mdcv, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := metadata_scalability, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.scalability_structure, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.metadata_timecode, parameters := [], locals := [⟨"clockTimestamp", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.frame_header_obu, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.uncompressed_header, parameters := [], locals := [⟨"idLen", 0⟩, ⟨"allFrames", 0⟩, ⟨"i", 0⟩, ⟨"isWrong", 0⟩, ⟨"layer", 0⟩, ⟨"diffFrameId", 0⟩, ⟨"opNum", 0⟩, ⟨"opPtIdc", 0⟩, ⟨"inTemporalLayer", 0⟩, ⟨"inSpatialLayer", 0⟩, ⟨"n", 0⟩, ⟨"expectedFrameId", 1⟩, ⟨"refFrame", 0⟩, ⟨"hint", 0⟩, ⟨"segmentId", 0⟩, ⟨"qindex", 0⟩], outer := [], gives := none, outputs := [] },
  { function := get_relative_dist, parameters := [{ name := "a", levels := 0 }, { name := "b", levels := 0 }], locals := [⟨"diff", 0⟩, ⟨"m", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := mark_ref_frames, parameters := [{ name := "idLen", levels := 0 }], locals := [⟨"diffLen", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.frame_size, parameters := [], locals := [⟨"n", 0⟩], outer := [], gives := none, outputs := [] },
  { function := render_size, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := frame_size_with_refs, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := superres_params, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.compute_image_size, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_interpolation_filter, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.loop_filter_params, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := quantization_params, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := read_delta_q, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := segmentation_params, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"clippedValue", 0⟩, ⟨"bitsToRead", 0⟩, ⟨"limit", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.tile_info, parameters := [], locals := [⟨"sbCols", 0⟩, ⟨"sbRows", 0⟩, ⟨"sbShift", 0⟩, ⟨"sbSize", 0⟩, ⟨"maxTileWidthSb", 0⟩, ⟨"maxTileAreaSb", 0⟩, ⟨"minLog2TileCols", 0⟩, ⟨"maxLog2TileCols", 0⟩, ⟨"maxLog2TileRows", 0⟩, ⟨"minLog2Tiles", 0⟩, ⟨"tileWidthSb", 0⟩, ⟨"i", 0⟩, ⟨"startSb", 0⟩, ⟨"minLog2TileRows", 0⟩, ⟨"tileHeightSb", 0⟩, ⟨"widestTileSb", 0⟩, ⟨"maxWidth", 0⟩, ⟨"sizeSb", 0⟩, ⟨"maxTileHeightSb", 0⟩, ⟨"maxHeight", 0⟩, ⟨"tile", 0⟩], outer := [], gives := none, outputs := [] },
  { function := tile_log2, parameters := [{ name := "blkSize", levels := 0 }, { name := "target", levels := 0 }], locals := [⟨"k", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := delta_q_params, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := delta_lf_params, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := cdef_params, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := lr_params, parameters := [], locals := [⟨"usesChromaLr", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_tx_mode, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := skip_mode_params, parameters := [], locals := [⟨"skipModeAllowed", 0⟩, ⟨"forwardIdx", 0⟩, ⟨"backwardIdx", 0⟩, ⟨"i", 0⟩, ⟨"refHint", 0⟩, ⟨"forwardHint", 0⟩, ⟨"backwardHint", 0⟩, ⟨"secondForwardIdx", 0⟩, ⟨"secondForwardHint", 0⟩], outer := [], gives := none, outputs := [] },
  { function := frame_reference_mode, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := global_motion_params, parameters := [], locals := [⟨"ref", 0⟩, ⟨"i", 0⟩, ⟨"type", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_global_param, parameters := [{ name := "type", levels := 0 }, { name := "ref", levels := 0 }, { name := "idx", levels := 0 }], locals := [⟨"absBits", 0⟩, ⟨"precBits", 0⟩, ⟨"precDiff", 0⟩, ⟨"round", 0⟩, ⟨"sub", 0⟩, ⟨"mx", 0⟩, ⟨"r", 0⟩], outer := [], gives := none, outputs := [] },
  { function := decode_signed_subexp_with_ref, parameters := [{ name := "low", levels := 0 }, { name := "high", levels := 0 }, { name := "r", levels := 0 }], locals := [⟨"x", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := decode_unsigned_subexp_with_ref, parameters := [{ name := "mx", levels := 0 }, { name := "r", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := decode_subexp, parameters := [{ name := "numSyms", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"mk", 0⟩, ⟨"k", 0⟩, ⟨"b2", 0⟩, ⟨"a", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := inverse_recenter, parameters := [{ name := "r", levels := 0 }, { name := "v", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.film_grain_params, parameters := [], locals := [⟨"isReference", 0⟩, ⟨"j", 0⟩, ⟨"tempGrainSeed", 0⟩, ⟨"i", 0⟩, ⟨"numPosLuma", 0⟩, ⟨"numPosChroma", 0⟩], outer := [], gives := none, outputs := [] },
  { function := temporal_point_info, parameters := [], locals := [⟨"n", 0⟩], outer := [], gives := none, outputs := [] },
  { function := frame_obu, parameters := [{ name := "sz", levels := 0 }], locals := [⟨"startBitPos", 0⟩, ⟨"endBitPos", 0⟩, ⟨"headerBytes", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.tile_group_obu, parameters := [{ name := "sz", levels := 0 }], locals := [⟨"startBitPos", 0⟩, ⟨"tileBits", 0⟩, ⟨"endBitPos", 0⟩, ⟨"headerBytes", 0⟩, ⟨"tileRow", 0⟩, ⟨"tileCol", 0⟩, ⟨"lastTile", 0⟩, ⟨"tileSize", 0⟩], outer := [], gives := none, outputs := [] },
  { function := decode_tile, parameters := [], locals := [⟨"i", 0⟩, ⟨"plane", 0⟩, ⟨"pass", 0⟩, ⟨"sbSize", 0⟩, ⟨"sbSize4", 0⟩, ⟨"r", 0⟩, ⟨"c", 0⟩], outer := [], gives := none, outputs := [] },
  { function := clear_block_decoded_flags, parameters := [{ name := "r", levels := 0 }, { name := "c", levels := 0 }, { name := "sbSize4", levels := 0 }], locals := [⟨"plane", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"sbWidth4", 0⟩, ⟨"sbHeight4", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.decode_partition, parameters := [{ name := "r", levels := 0 }, { name := "c", levels := 0 }, { name := "bSize", levels := 0 }], locals := [⟨"num4x4", 0⟩, ⟨"halfBlock4x4", 0⟩, ⟨"quarterBlock4x4", 0⟩, ⟨"hasRows", 0⟩, ⟨"hasCols", 0⟩, ⟨"subSize", 0⟩, ⟨"splitSize", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := decode_block, parameters := [{ name := "r", levels := 0 }, { name := "c", levels := 0 }, { name := "subSize", levels := 0 }], locals := [⟨"bw4", 0⟩, ⟨"bh4", 0⟩, ⟨"isCompound", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩, ⟨"refList", 0⟩, ⟨"dir", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := reset_block_context, parameters := [{ name := "bw4", levels := 0 }, { name := "bh4", levels := 0 }], locals := [⟨"plane", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := mode_info, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := intra_frame_mode_info, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := intra_segment_id, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.read_segment_id, parameters := [], locals := [⟨"prevUL", 0⟩, ⟨"prevU", 0⟩, ⟨"prevL", 0⟩, ⟨"pred", 0⟩], outer := [], gives := none, outputs := [] },
  { function := neg_deinterleave, parameters := [{ name := "diff", levels := 0 }, { name := "ref", levels := 0 }, { name := "max", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := read_skip_mode, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := read_skip, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := read_delta_qindex, parameters := [], locals := [⟨"sbSize", 0⟩, ⟨"reducedDeltaQIndex", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_delta_lf, parameters := [], locals := [⟨"sbSize", 0⟩, ⟨"frameLfCount", 0⟩, ⟨"i", 0⟩, ⟨"n", 0⟩, ⟨"deltaLfAbs", 0⟩, ⟨"reducedDeltaLfLevel", 0⟩], outer := [], gives := none, outputs := [] },
  { function := seg_feature_active_idx, parameters := [{ name := "idx", levels := 0 }, { name := "feature", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := seg_feature_active, parameters := [{ name := "feature", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := read_tx_size, parameters := [{ name := "allowSelect", levels := 0 }], locals := [⟨"maxRectTxSize", 0⟩, ⟨"maxTxDepth", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_block_tx_size, parameters := [], locals := [⟨"bw4", 0⟩, ⟨"bh4", 0⟩, ⟨"maxTxSz", 0⟩, ⟨"txW4", 0⟩, ⟨"txH4", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_var_tx_size, parameters := [{ name := "row", levels := 0 }, { name := "col", levels := 0 }, { name := "txSz", levels := 0 }, { name := "depth", levels := 0 }], locals := [⟨"w4", 0⟩, ⟨"h4", 0⟩, ⟨"subTxSz", 0⟩, ⟨"stepW", 0⟩, ⟨"stepH", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := inter_frame_mode_info, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := inter_segment_id, parameters := [{ name := "preSkip", levels := 0 }], locals := [⟨"predictedSegmentId", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_is_inter, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := get_segment_id, parameters := [], locals := [⟨"bw4", 0⟩, ⟨"bh4", 0⟩, ⟨"xMis", 0⟩, ⟨"yMis", 0⟩, ⟨"seg", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := intra_block_mode_info, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := inter_block_mode_info, parameters := [], locals := [⟨"isCompound", 0⟩, ⟨"idx", 0⟩, ⟨"dir", 0⟩], outer := [], gives := none, outputs := [] },
  { function := has_nearmv, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := needs_interp_filter, parameters := [], locals := [⟨"large", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := filter_intra_mode_info, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.read_ref_frames, parameters := [], locals := [⟨"bw4", 0⟩, ⟨"bh4", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.assign_mv, parameters := [{ name := "isCompound", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"compMode", 0⟩, ⟨"sbSize", 0⟩, ⟨"sbSize4", 0⟩, ⟨"pos", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_motion_mode, parameters := [{ name := "isCompound", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := is_scaled, parameters := [{ name := "refFrame", levels := 0 }], locals := [⟨"refIdx", 0⟩, ⟨"xScale", 0⟩, ⟨"yScale", 0⟩, ⟨"noScale", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := read_interintra_mode, parameters := [{ name := "isCompound", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := read_compound_type, parameters := [{ name := "isCompound", levels := 0 }], locals := [⟨"n", 0⟩], outer := [], gives := none, outputs := [] },
  { function := get_mode, parameters := [{ name := "refList", levels := 0 }], locals := [⟨"compMode", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := read_mv, parameters := [{ name := "ref", levels := 0 }], locals := [⟨"diffMv", 1⟩], outer := [], gives := none, outputs := [] },
  { function := read_mv_component, parameters := [{ name := "comp", levels := 0 }], locals := [⟨"mag", 0⟩, ⟨"d", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := compute_prediction, parameters := [], locals := [⟨"sbMask", 0⟩, ⟨"subBlockMiRow", 0⟩, ⟨"subBlockMiCol", 0⟩, ⟨"plane", 0⟩, ⟨"planeSz", 0⟩, ⟨"num4x4W", 0⟩, ⟨"num4x4H", 0⟩, ⟨"log2W", 0⟩, ⟨"log2H", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"baseX", 0⟩, ⟨"baseY", 0⟩, ⟨"candRow", 0⟩, ⟨"candCol", 0⟩, ⟨"mode", 0⟩, ⟨"predW", 0⟩, ⟨"predH", 0⟩, ⟨"someUseIntra", 0⟩, ⟨"r", 0⟩, ⟨"c", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩], outer := [], gives := none, outputs := [] },
  { function := residual, parameters := [], locals := [⟨"sbMask", 0⟩, ⟨"widthChunks", 0⟩, ⟨"heightChunks", 0⟩, ⟨"miSizeChunk", 0⟩, ⟨"chunkY", 0⟩, ⟨"chunkX", 0⟩, ⟨"miRowChunk", 0⟩, ⟨"miColChunk", 0⟩, ⟨"subBlockMiRow", 0⟩, ⟨"subBlockMiCol", 0⟩, ⟨"plane", 0⟩, ⟨"txSz", 0⟩, ⟨"stepX", 0⟩, ⟨"stepY", 0⟩, ⟨"planeSz", 0⟩, ⟨"num4x4W", 0⟩, ⟨"num4x4H", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"baseX", 0⟩, ⟨"baseY", 0⟩, ⟨"baseXBlock", 0⟩, ⟨"baseYBlock", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩], outer := [], gives := none, outputs := [] },
  { function := transform_block, parameters := [{ name := "plane", levels := 0 }, { name := "baseX", levels := 0 }, { name := "baseY", levels := 0 }, { name := "txSz", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }], locals := [⟨"startX", 0⟩, ⟨"startY", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩, ⟨"sbMask", 0⟩, ⟨"subBlockMiRow", 0⟩, ⟨"subBlockMiCol", 0⟩, ⟨"stepX", 0⟩, ⟨"stepY", 0⟩, ⟨"maxX", 0⟩, ⟨"maxY", 0⟩, ⟨"isCfl", 0⟩, ⟨"mode", 0⟩, ⟨"log2W", 0⟩, ⟨"log2H", 0⟩, ⟨"eob", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := transform_tree, parameters := [{ name := "startX", levels := 0 }, { name := "startY", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"maxX", 0⟩, ⟨"maxY", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩, ⟨"lumaTxSz", 0⟩, ⟨"lumaW", 0⟩, ⟨"lumaH", 0⟩, ⟨"txSz", 0⟩], outer := [], gives := none, outputs := [] },
  { function := find_tx_size, parameters := [{ name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"txSz", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := get_tx_size, parameters := [{ name := "plane", levels := 0 }, { name := "txSz", levels := 0 }], locals := [⟨"uvTx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := get_plane_residual_size, parameters := [{ name := "subsize", levels := 0 }, { name := "plane", levels := 0 }], locals := [⟨"subx", 0⟩, ⟨"suby", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := Checked.coeffs, parameters := [{ name := "plane", levels := 0 }, { name := "startX", levels := 0 }, { name := "startY", levels := 0 }, { name := "txSz", levels := 0 }], locals := [⟨"x4", 0⟩, ⟨"y4", 0⟩, ⟨"w4", 0⟩, ⟨"h4", 0⟩, ⟨"txSzCtx", 0⟩, ⟨"ptype", 0⟩, ⟨"segEob", 0⟩, ⟨"c", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"eob", 0⟩, ⟨"culLevel", 0⟩, ⟨"dcCategory", 0⟩, ⟨"scan", 1⟩, ⟨"eobMultisize", 0⟩, ⟨"eobPt", 0⟩, ⟨"eobShift", 0⟩, ⟨"pos", 0⟩, ⟨"level", 0⟩, ⟨"idx", 0⟩, ⟨"sign", 0⟩, ⟨"length", 0⟩, ⟨"x", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := compute_tx_type, parameters := [{ name := "plane", levels := 0 }, { name := "txSz", levels := 0 }, { name := "blockX", levels := 0 }, { name := "blockY", levels := 0 }], locals := [⟨"txSzSqrUp", 0⟩, ⟨"txSet", 0⟩, ⟨"x4", 0⟩, ⟨"y4", 0⟩, ⟨"txType", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := is_tx_type_in_set, parameters := [{ name := "txSet", levels := 0 }, { name := "txType", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := get_mrow_scan, parameters := [{ name := "txSz", levels := 0 }], locals := [], outer := [], gives := some 1, outputs := [] },
  { function := get_mcol_scan, parameters := [{ name := "txSz", levels := 0 }], locals := [], outer := [], gives := some 1, outputs := [] },
  { function := get_default_scan, parameters := [{ name := "txSz", levels := 0 }], locals := [], outer := [], gives := some 1, outputs := [] },
  { function := get_scan, parameters := [{ name := "txSz", levels := 0 }], locals := [⟨"preferRow", 0⟩, ⟨"preferCol", 0⟩], outer := [], gives := some 1, outputs := [] },
  { function := intra_angle_info_y, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := intra_angle_info_uv, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := is_directional_mode, parameters := [{ name := "mode", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := read_cfl_alphas, parameters := [], locals := [⟨"signU", 0⟩, ⟨"signV", 0⟩], outer := [], gives := none, outputs := [] },
  { function := palette_mode_info, parameters := [], locals := [⟨"bsizeCtx", 0⟩, ⟨"cacheN", 0⟩, ⟨"idx", 0⟩, ⟨"i", 0⟩, ⟨"minBits", 0⟩, ⟨"paletteBits", 0⟩, ⟨"range", 0⟩, ⟨"maxVal", 0⟩, ⟨"val", 0⟩], outer := [], gives := none, outputs := [] },
  { function := get_palette_cache, parameters := [{ name := "plane", levels := 0 }], locals := [⟨"aboveN", 0⟩, ⟨"leftN", 0⟩, ⟨"aboveIdx", 0⟩, ⟨"leftIdx", 0⟩, ⟨"n", 0⟩, ⟨"aboveC", 0⟩, ⟨"leftC", 0⟩, ⟨"val", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := transform_type, parameters := [{ name := "x4", levels := 0 }, { name := "y4", levels := 0 }, { name := "txSz", levels := 0 }], locals := [⟨"set", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := get_tx_set, parameters := [{ name := "txSz", levels := 0 }], locals := [⟨"txSzSqr", 0⟩, ⟨"txSzSqrUp", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := palette_tokens, parameters := [], locals := [⟨"blockHeight", 0⟩, ⟨"blockWidth", 0⟩, ⟨"onscreenHeight", 0⟩, ⟨"onscreenWidth", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := get_palette_color_context, parameters := [{ name := "colorMap", levels := 2 }, { name := "r", levels := 0 }, { name := "c", levels := 0 }, { name := "n", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"scores", 1⟩, ⟨"neighbor", 0⟩, ⟨"maxScore", 0⟩, ⟨"maxIdx", 0⟩, ⟨"j", 0⟩, ⟨"maxColorOrder", 0⟩, ⟨"k", 0⟩], outer := [], gives := none, outputs := [] },
  { function := is_inside, parameters := [{ name := "candidateR", levels := 0 }, { name := "candidateC", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := is_inside_filter_region, parameters := [{ name := "candidateR", levels := 0 }, { name := "candidateC", levels := 0 }], locals := [⟨"colStart", 0⟩, ⟨"colEnd", 0⟩, ⟨"rowStart", 0⟩, ⟨"rowEnd", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := clamp_mv_row, parameters := [{ name := "mvec", levels := 0 }, { name := "border", levels := 0 }], locals := [⟨"bh4", 0⟩, ⟨"mbToTopEdge", 0⟩, ⟨"mbToBottomEdge", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := clamp_mv_col, parameters := [{ name := "mvec", levels := 0 }, { name := "border", levels := 0 }], locals := [⟨"bw4", 0⟩, ⟨"mbToLeftEdge", 0⟩, ⟨"mbToRightEdge", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := clear_cdef, parameters := [{ name := "r", levels := 0 }, { name := "c", levels := 0 }], locals := [⟨"cdefSize4", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_cdef, parameters := [], locals := [⟨"cdefSize4", 0⟩, ⟨"cdefMask4", 0⟩, ⟨"r", 0⟩, ⟨"c", 0⟩, ⟨"w4", 0⟩, ⟨"h4", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := read_lr, parameters := [{ name := "r", levels := 0 }, { name := "c", levels := 0 }, { name := "bSize", levels := 0 }], locals := [⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"plane", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"unitSize", 0⟩, ⟨"unitRows", 0⟩, ⟨"unitCols", 0⟩, ⟨"unitRowStart", 0⟩, ⟨"unitRowEnd", 0⟩, ⟨"numerator", 0⟩, ⟨"denominator", 0⟩, ⟨"unitColStart", 0⟩, ⟨"unitColEnd", 0⟩, ⟨"unitRow", 0⟩, ⟨"unitCol", 0⟩], outer := [], gives := none, outputs := [] },
  { function := count_units_in_frame, parameters := [{ name := "unitSize", levels := 0 }, { name := "frameSize", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := read_lr_unit, parameters := [{ name := "plane", levels := 0 }, { name := "unitRow", levels := 0 }, { name := "unitCol", levels := 0 }], locals := [⟨"pass", 0⟩, ⟨"firstCoeff", 0⟩, ⟨"j", 0⟩, ⟨"min", 0⟩, ⟨"max", 0⟩, ⟨"k", 0⟩, ⟨"i", 0⟩, ⟨"radius", 0⟩], outer := [], gives := none, outputs := [] },
  { function := decode_signed_subexp_with_ref_bool, parameters := [{ name := "low", levels := 0 }, { name := "high", levels := 0 }, { name := "k", levels := 0 }, { name := "r", levels := 0 }], locals := [⟨"x", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := decode_unsigned_subexp_with_ref_bool, parameters := [{ name := "mx", levels := 0 }, { name := "k", levels := 0 }, { name := "r", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := decode_subexp_bool, parameters := [{ name := "numSyms", levels := 0 }, { name := "k", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"mk", 0⟩, ⟨"b2", 0⟩, ⟨"a", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := Checked.tile_list_obu, parameters := [], locals := [⟨"tile", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.tile_list_entry, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := is_mv_valid, parameters := [{ name := "isCompound", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"comp", 0⟩, ⟨"bw", 0⟩, ⟨"bh", 0⟩, ⟨"deltaRow", 0⟩, ⟨"deltaCol", 0⟩, ⟨"srcTopEdge", 0⟩, ⟨"srcLeftEdge", 0⟩, ⟨"srcBottomEdge", 0⟩, ⟨"srcRightEdge", 0⟩, ⟨"sbSize", 0⟩, ⟨"sbH", 0⟩, ⟨"activeSbRow", 0⟩, ⟨"activeSb64Col", 0⟩, ⟨"srcSbRow", 0⟩, ⟨"srcSb64Col", 0⟩, ⟨"totalSb64PerRow", 0⟩, ⟨"activeSb64", 0⟩, ⟨"srcSb64", 0⟩, ⟨"gradient", 0⟩, ⟨"wfOffset", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := find_latest_backward, parameters := [], locals := [⟨"ref", 0⟩, ⟨"i", 0⟩, ⟨"hint", 0⟩, ⟨"latestOrderHint", 0⟩], outer := [("shiftedOrderHints", "7.8: shiftedOrderHints"), ("usedFrame", "7.8: usedFrame"), ("curFrameHint", "7.8: curFrameHint")], gives := some 0, outputs := [] },
  { function := find_earliest_backward, parameters := [], locals := [⟨"ref", 0⟩, ⟨"i", 0⟩, ⟨"hint", 0⟩, ⟨"earliestOrderHint", 0⟩], outer := [("shiftedOrderHints", "7.8: shiftedOrderHints"), ("usedFrame", "7.8: usedFrame"), ("curFrameHint", "7.8: curFrameHint")], gives := some 0, outputs := [] },
  { function := find_latest_forward, parameters := [], locals := [⟨"ref", 0⟩, ⟨"i", 0⟩, ⟨"hint", 0⟩, ⟨"latestOrderHint", 0⟩], outer := [("shiftedOrderHints", "7.8: shiftedOrderHints"), ("usedFrame", "7.8: usedFrame"), ("curFrameHint", "7.8: curFrameHint")], gives := some 0, outputs := [] },
  { function := project, parameters := [{ name := "v8", levels := 0 }, { name := "delta", levels := 0 }, { name := "dstSign", levels := 0 }, { name := "max8", levels := 0 }, { name := "maxOff8", levels := 0 }], locals := [⟨"base8", 0⟩, ⟨"offset8", 0⟩], outer := [("posValid", "7.9.4: posValid")], gives := some 0, outputs := [] },
  { function := check_sb_border, parameters := [{ name := "deltaRow", levels := 0 }, { name := "deltaCol", levels := 0 }], locals := [⟨"row", 0⟩, ⟨"col", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := has_newmv, parameters := [{ name := "mode", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := swap_stack, parameters := [{ name := "i", levels := 0 }, { name := "j", levels := 0 }], locals := [⟨"temp", 0⟩, ⟨"list", 0⟩, ⟨"comp", 0⟩], outer := [("isCompound", "7.10.2.11: isCompound")], gives := none, outputs := [] },
  { function := has_overlappable_candidates, parameters := [], locals := [⟨"w4", 0⟩, ⟨"x4", 0⟩, ⟨"h4", 0⟩, ⟨"y4", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := get_filter_type, parameters := [{ name := "plane", levels := 0 }], locals := [⟨"aboveSmooth", 0⟩, ⟨"leftSmooth", 0⟩, ⟨"r", 0⟩, ⟨"c", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := is_smooth, parameters := [{ name := "row", levels := 0 }, { name := "col", levels := 0 }, { name := "plane", levels := 0 }], locals := [⟨"mode", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ls_product, parameters := [{ name := "a", levels := 0 }, { name := "b", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := nondiag, parameters := [{ name := "v", levels := 0 }], locals := [], outer := [("divFactor", "7.11.3.8: divFactor"), ("divShift", "7.11.3.8: divShift")], gives := some 0, outputs := [] },
  { function := diag, parameters := [{ name := "v", levels := 0 }], locals := [], outer := [("divFactor", "7.11.3.8: divFactor"), ("divShift", "7.11.3.8: divShift")], gives := some 0, outputs := [] },
  { function := get_obmc_mask, parameters := [{ name := "length", levels := 0 }], locals := [], outer := [], gives := some 1, outputs := [] },
  { function := initialise_wedge_mask_table, parameters := [], locals := [⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"j", 0⟩, ⟨"shift", 0⟩, ⟨"i", 0⟩, ⟨"msk", 0⟩, ⟨"bsize", 0⟩, ⟨"wedge", 0⟩, ⟨"dir", 0⟩, ⟨"xoff", 0⟩, ⟨"yoff", 0⟩, ⟨"sum", 0⟩, ⟨"avg", 0⟩, ⟨"flipSign", 0⟩], outer := [], gives := none, outputs := [] },
  { function := block_shape, parameters := [{ name := "bsize", levels := 0 }], locals := [⟨"w4", 0⟩, ⟨"h4", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := get_wedge_direction, parameters := [{ name := "bsize", levels := 0 }, { name := "index", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := get_wedge_xoff, parameters := [{ name := "bsize", levels := 0 }, { name := "index", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := get_wedge_yoff, parameters := [{ name := "bsize", levels := 0 }, { name := "index", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := brev, parameters := [{ name := "numBits", levels := 0 }, { name := "x", levels := 0 }], locals := [⟨"t", 0⟩, ⟨"i", 0⟩, ⟨"bit", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := filter4_clamp, parameters := [{ name := "value", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := constrain, parameters := [{ name := "diff", levels := 0 }, { name := "threshold", levels := 0 }, { name := "damping", levels := 0 }], locals := [⟨"dampingAdj", 0⟩, ⟨"sign", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := cdef_get_at, parameters := [{ name := "plane", levels := 0 }, { name := "x0", levels := 0 }, { name := "y0", levels := 0 }, { name := "i", levels := 0 }, { name := "j", levels := 0 }, { name := "dir", levels := 0 }, { name := "k", levels := 0 }, { name := "sign", levels := 0 }, { name := "subX", levels := 0 }, { name := "subY", levels := 0 }], locals := [⟨"y", 0⟩, ⟨"x", 0⟩, ⟨"candidateR", 0⟩, ⟨"candidateC", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := get_random_number, parameters := [{ name := "bits", levels := 0 }], locals := [⟨"r", 0⟩, ⟨"bit", 0⟩, ⟨"result", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := get_x, parameters := [{ name := "plane", levels := 0 }, { name := "i", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := get_y, parameters := [{ name := "plane", levels := 0 }, { name := "i", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := scale_lut, parameters := [{ name := "plane", levels := 0 }, { name := "index", levels := 0 }], locals := [⟨"shift", 0⟩, ⟨"x", 0⟩, ⟨"rem", 0⟩, ⟨"start", 0⟩, ⟨"end", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := get_above_tx_width, parameters := [{ name := "row", levels := 0 }, { name := "col", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := get_left_tx_height, parameters := [{ name := "row", levels := 0 }, { name := "col", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := check_backward, parameters := [{ name := "refFrame", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := count_refs, parameters := [{ name := "frameType", levels := 0 }], locals := [⟨"c", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := ref_count_ctx, parameters := [{ name := "counts0", levels := 0 }, { name := "counts1", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := get_coeff_base_ctx, parameters := [{ name := "txSz", levels := 0 }, { name := "plane", levels := 0 }, { name := "blockX", levels := 0 }, { name := "blockY", levels := 0 }, { name := "pos", levels := 0 }, { name := "c", levels := 0 }, { name := "isEob", levels := 0 }], locals := [⟨"adjTxSz", 0⟩, ⟨"bwl", 0⟩, ⟨"width", 0⟩, ⟨"height", 0⟩, ⟨"txType", 0⟩, ⟨"txClass", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩, ⟨"mag", 0⟩, ⟨"idx", 0⟩, ⟨"refRow", 0⟩, ⟨"refCol", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := get_tx_class, parameters := [{ name := "txType", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := is_samedir_ref_pair, parameters := [{ name := "ref0", levels := 0 }, { name := "ref1", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := bitstream, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := temporal_unit, parameters := [{ name := "sz", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := frame_unit, parameters := [{ name := "sz", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := setup_past_independence, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩, ⟨"ref", 0⟩], outer := [], gives := none, outputs := [] },
  { function := init_non_coeff_cdfs, parameters := [], locals := [⟨"i", 0⟩, ⟨"comp", 0⟩], outer := [], gives := none, outputs := [] },
  { function := init_coeff_cdfs, parameters := [], locals := [⟨"idx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := load_previous, parameters := [], locals := [⟨"prevFrame", 0⟩], outer := [], gives := none, outputs := [] },
  { function := load_previous_segment_ids, parameters := [], locals := [⟨"prevFrame", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩], outer := [], gives := none, outputs := [] },
  { function := clear_left_context, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := clear_above_context, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := predict_overlap, parameters := [], locals := [⟨"mv", 1⟩, ⟨"refIdx", 0⟩, ⟨"predX", 0⟩, ⟨"predY", 0⟩, ⟨"startX", 0⟩, ⟨"startY", 0⟩, ⟨"stepX", 0⟩, ⟨"stepY", 0⟩, ⟨"obmcPred", 2⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [("candRow", "7.11.3.9: candRow"), ("candCol", "7.11.3.9: candCol"), ("x4", "7.11.3.9: x4"), ("subX", "7.11.3.9: subX"), ("y4", "7.11.3.9: y4"), ("subY", "7.11.3.9: subY"), ("plane", "7.11.3.9: plane"), ("predW", "7.11.3.9: predW"), ("predH", "7.11.3.9: predH"), ("pass", "7.11.3.9: pass"), ("mask", "7.11.3.9: mask")], gives := none, outputs := [] },
  { function := dc_q, parameters := [{ name := "b", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := ac_q, parameters := [{ name := "b", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := get_qindex, parameters := [{ name := "ignoreDeltaQ", levels := 0 }, { name := "segmentId", levels := 0 }], locals := [⟨"data", 0⟩, ⟨"qindex", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := get_dc_quant, parameters := [{ name := "plane", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := get_ac_quant, parameters := [{ name := "plane", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.B, parameters := [{ name := "a", levels := 0 }, { name := "b", levels := 0 }, { name := "angle", levels := 0 }, { name := "case3", levels := 0 }, { name := "r", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"exchanged", 0⟩], outer := [], gives := none, outputs := [] },
  { function := cos128, parameters := [{ name := "angle", levels := 0 }], locals := [⟨"angle2", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := sin128, parameters := [{ name := "angle", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := H, parameters := [{ name := "a", levels := 0 }, { name := "b", levels := 0 }, { name := "case2", levels := 0 }, { name := "r", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := [] },
  { function := L, parameters := [{ name := "n", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Clip3, parameters := [{ name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "z", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Clip1, parameters := [{ name := "x", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Round2Signed, parameters := [{ name := "x", levels := 0 }, { name := "n", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := sort, parameters := [{ name := "arr", levels := 1, isReference := true }, { name := "i1", levels := 0 }, { name := "i2", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"other", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.drop_obu, parameters := [], locals := [⟨"at", 0⟩, ⟨"isWrong", 0⟩], outer := [], gives := none, outputs := [] },
  { function := choose_operating_point, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.frame_header_copy, parameters := [], locals := [⟨"at", 0⟩], outer := [], gives := none, outputs := [] },
  { function := load_cdfs, parameters := [{ name := "ctx", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := reset_grain_params, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := load_grain_params, parameters := [{ name := "idx", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := save_cdfs, parameters := [{ name := "ctx", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := save_grain_params, parameters := [{ name := "i", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := save_loop_filter_params, parameters := [{ name := "i", levels := 0 }], locals := [⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := save_segmentation_params, parameters := [{ name := "i", levels := 0 }], locals := [⟨"j", 0⟩, ⟨"k", 0⟩], outer := [], gives := none, outputs := [] },
  { function := load_loop_filter_params, parameters := [{ name := "i", levels := 0 }], locals := [⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := load_segmentation_params, parameters := [{ name := "i", levels := 0 }], locals := [⟨"j", 0⟩, ⟨"k", 0⟩], outer := [], gives := none, outputs := [] },
  { function := more_data_in_bitstream, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := process_7_4, parameters := [], locals := [⟨"row", 0⟩, ⟨"col", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_7, parameters := [], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.process_7_8, parameters := [], locals := [⟨"i", 0⟩, ⟨"lastOrderHint", 0⟩, ⟨"goldOrderHint", 0⟩, ⟨"ref", 0⟩, ⟨"refFrame", 0⟩, ⟨"hint", 0⟩, ⟨"earliestOrderHint", 0⟩, ⟨"at", 0⟩], outer := [("curFrameHint", "7.8: curFrameHint"), ("shiftedOrderHints", "7.8: shiftedOrderHints"), ("usedFrame", "7.8: usedFrame")], gives := none, outputs := [] },
  { function := process_7_9_1, parameters := [], locals := [⟨"w8", 0⟩, ⟨"h8", 0⟩, ⟨"ref", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩, ⟨"j", 0⟩, ⟨"lastIdx", 0⟩, ⟨"curGoldOrderHint", 0⟩, ⟨"lastAltOrderHint", 0⟩, ⟨"useLast", 0⟩, ⟨"refStamp", 0⟩, ⟨"useBwd", 0⟩, ⟨"projOutput", 0⟩, ⟨"useAlt2", 0⟩, ⟨"useAlt", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_9_2, parameters := [{ name := "src", levels := 0 }, { name := "dstSign", levels := 0 }], locals := [⟨"srcIdx", 0⟩, ⟨"w8", 0⟩, ⟨"h8", 0⟩, ⟨"y8", 0⟩, ⟨"x8", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩, ⟨"srcRef", 0⟩, ⟨"refToCur", 0⟩, ⟨"refOffset", 0⟩, ⟨"posValid", 0⟩, ⟨"mv", 1⟩, ⟨"projMv", 1⟩, ⟨"dst", 0⟩, ⟨"refToDst", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := process_7_9_3, parameters := [{ name := "mv", levels := 1 }, { name := "numerator", levels := 0 }, { name := "denominator", levels := 0 }], locals := [⟨"clippedDenominator", 0⟩, ⟨"clippedNumerator", 0⟩, ⟨"i", 0⟩, ⟨"scaled", 0⟩, ⟨"projMv", 1⟩], outer := [], gives := none, outputs := ["projMv"] },
  { function := process_7_9_4, parameters := [{ name := "x8", levels := 0 }, { name := "y8", levels := 0 }, { name := "dstSign", levels := 0 }, { name := "projMv", levels := 1 }], locals := [], outer := [("posValid", "7.9.4: posValid")], gives := none, outputs := ["posValid"] },
  { function := process_7_10_2, parameters := [{ name := "isCompound", levels := 0 }], locals := [⟨"bw4", 0⟩, ⟨"bh4", 0⟩, ⟨"foundAboveMatch", 0⟩, ⟨"foundLeftMatch", 0⟩, ⟨"numNearest", 0⟩, ⟨"numNew", 0⟩, ⟨"idx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_2_1, parameters := [{ name := "refList", levels := 0 }], locals := [⟨"ref", 0⟩, ⟨"typ", 0⟩, ⟨"bw", 0⟩, ⟨"bh", 0⟩, ⟨"mv", 1⟩, ⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"xc", 0⟩, ⟨"yc", 0⟩], outer := [], gives := none, outputs := ["mv"] },
  { function := process_7_10_2_2, parameters := [{ name := "deltaRow", levels := 0 }, { name := "isCompound", levels := 0 }], locals := [⟨"bw4", 0⟩, ⟨"end4", 0⟩, ⟨"deltaCol", 0⟩, ⟨"useStep16", 0⟩, ⟨"i", 0⟩, ⟨"mvRow", 0⟩, ⟨"mvCol", 0⟩, ⟨"len", 0⟩, ⟨"weight", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_2_3, parameters := [{ name := "deltaCol", levels := 0 }, { name := "isCompound", levels := 0 }], locals := [⟨"bh4", 0⟩, ⟨"end4", 0⟩, ⟨"deltaRow", 0⟩, ⟨"useStep16", 0⟩, ⟨"i", 0⟩, ⟨"mvRow", 0⟩, ⟨"mvCol", 0⟩, ⟨"len", 0⟩, ⟨"weight", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_2_4, parameters := [{ name := "deltaRow", levels := 0 }, { name := "deltaCol", levels := 0 }, { name := "isCompound", levels := 0 }], locals := [⟨"mvRow", 0⟩, ⟨"mvCol", 0⟩, ⟨"weight", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_2_5, parameters := [{ name := "isCompound", levels := 0 }], locals := [⟨"bw4", 0⟩, ⟨"bh4", 0⟩, ⟨"stepW4", 0⟩, ⟨"stepH4", 0⟩, ⟨"deltaRow", 0⟩, ⟨"deltaCol", 0⟩, ⟨"allowExtension", 0⟩, ⟨"tplSamplePos", 2⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_2_6, parameters := [{ name := "deltaRow", levels := 0 }, { name := "deltaCol", levels := 0 }, { name := "isCompound", levels := 0 }], locals := [⟨"mvRow", 0⟩, ⟨"mvCol", 0⟩, ⟨"x8", 0⟩, ⟨"y8", 0⟩, ⟨"candMv", 1⟩, ⟨"idx", 0⟩, ⟨"candMv0", 1⟩, ⟨"candMv1", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_2_7, parameters := [{ name := "mvRow", levels := 0 }, { name := "mvCol", levels := 0 }, { name := "isCompound", levels := 0 }, { name := "weight", levels := 0 }], locals := [⟨"candList", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_2_8, parameters := [{ name := "mvRow", levels := 0 }, { name := "mvCol", levels := 0 }, { name := "candList", levels := 0 }, { name := "weight", levels := 0 }], locals := [⟨"candMode", 0⟩, ⟨"candSize", 0⟩, ⟨"large", 0⟩, ⟨"candMv", 1⟩, ⟨"idx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_2_9, parameters := [{ name := "mvRow", levels := 0 }, { name := "mvCol", levels := 0 }, { name := "weight", levels := 0 }], locals := [⟨"candMvs", 2⟩, ⟨"candMode", 0⟩, ⟨"candSize", 0⟩, ⟨"refList", 0⟩, ⟨"i", 0⟩, ⟨"idx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_2_10, parameters := [{ name := "candMv", levels := 1, isReference := true }], locals := [⟨"i", 0⟩, ⟨"a", 0⟩, ⟨"aInt", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_2_11, parameters := [{ name := "start", levels := 0 }, { name := "end", levels := 0 }, { name := "isCompound", levels := 0 }], locals := [⟨"newEnd", 0⟩, ⟨"idx", 0⟩], outer := [("isCompound", "7.10.2.11: isCompound")], gives := none, outputs := [] },
  { function := process_7_10_2_12, parameters := [{ name := "isCompound", levels := 0 }], locals := [⟨"list", 0⟩, ⟨"w4", 0⟩, ⟨"h4", 0⟩, ⟨"num4x4", 0⟩, ⟨"pass", 0⟩, ⟨"idx", 0⟩, ⟨"mvRow", 0⟩, ⟨"mvCol", 0⟩, ⟨"compCount", 0⟩, ⟨"combinedMvs", 3⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_2_13, parameters := [{ name := "mvRow", levels := 0 }, { name := "mvCol", levels := 0 }, { name := "isCompound", levels := 0 }], locals := [⟨"candList", 0⟩, ⟨"candRef", 0⟩, ⟨"list", 0⟩, ⟨"candMv", 1⟩, ⟨"idx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_2_14, parameters := [{ name := "isCompound", levels := 0 }, { name := "numNew", levels := 0 }], locals := [⟨"bw", 0⟩, ⟨"bh", 0⟩, ⟨"numLists", 0⟩, ⟨"idx", 0⟩, ⟨"z", 0⟩, ⟨"w0", 0⟩, ⟨"w1", 0⟩, ⟨"list", 0⟩, ⟨"refMv", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_3, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := process_7_10_4_1, parameters := [], locals := [⟨"w4", 0⟩, ⟨"h4", 0⟩, ⟨"doTopLeft", 0⟩, ⟨"doTopRight", 0⟩, ⟨"srcSize", 0⟩, ⟨"srcW", 0⟩, ⟨"colOffset", 0⟩, ⟨"i", 0⟩, ⟨"miStep", 0⟩, ⟨"srcH", 0⟩, ⟨"rowOffset", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_10_4_2, parameters := [{ name := "deltaRow", levels := 0 }, { name := "deltaCol", levels := 0 }], locals := [⟨"mvRow", 0⟩, ⟨"mvCol", 0⟩, ⟨"candSz", 0⟩, ⟨"candW4", 0⟩, ⟨"candH4", 0⟩, ⟨"candRow", 0⟩, ⟨"candCol", 0⟩, ⟨"midY", 0⟩, ⟨"midX", 0⟩, ⟨"threshold", 0⟩, ⟨"mvDiffRow", 0⟩, ⟨"mvDiffCol", 0⟩, ⟨"valid", 0⟩, ⟨"cand", 1⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_11_2_1, parameters := [{ name := "plane", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "haveLeft", levels := 0 }, { name := "haveAbove", levels := 0 }, { name := "haveAboveRight", levels := 0 }, { name := "haveBelowLeft", levels := 0 }, { name := "mode", levels := 0 }, { name := "log2W", levels := 0 }, { name := "log2H", levels := 0 }], locals := [⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"maxX", 0⟩, ⟨"maxY", 0⟩, ⟨"i", 0⟩, ⟨"aboveLimit", 0⟩, ⟨"leftLimit", 0⟩, ⟨"pred", 2⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_11_2_2, parameters := [{ name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"base", 0⟩, ⟨"pLeft", 0⟩, ⟨"pTop", 0⟩, ⟨"pTopLeft", 0⟩, ⟨"pred", 2⟩], outer := [], gives := none, outputs := ["pred"] },
  { function := process_7_11_2_3, parameters := [{ name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"w4", 0⟩, ⟨"h2", 0⟩, ⟨"i2", 0⟩, ⟨"j4", 0⟩, ⟨"i", 0⟩, ⟨"p", 1⟩, ⟨"pred", 2⟩, ⟨"i1", 0⟩, ⟨"j1", 0⟩, ⟨"pr", 0⟩], outer := [], gives := none, outputs := ["pred"] },
  { function := process_7_11_2_4, parameters := [{ name := "plane", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "haveLeft", levels := 0 }, { name := "haveAbove", levels := 0 }, { name := "mode", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }, { name := "maxX", levels := 0 }, { name := "maxY", levels := 0 }], locals := [⟨"angleDelta", 0⟩, ⟨"pAngle", 0⟩, ⟨"upsampleAbove", 0⟩, ⟨"upsampleLeft", 0⟩, ⟨"filterType", 0⟩, ⟨"strength", 0⟩, ⟨"numPx", 0⟩, ⟨"dx", 0⟩, ⟨"dy", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"idx", 0⟩, ⟨"base", 0⟩, ⟨"shift", 0⟩, ⟨"maxBaseX", 0⟩, ⟨"pred", 2⟩], outer := [], gives := none, outputs := ["pred"] },
  { function := process_7_11_2_5, parameters := [{ name := "haveLeft", levels := 0 }, { name := "haveAbove", levels := 0 }, { name := "log2W", levels := 0 }, { name := "log2H", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"sum", 0⟩, ⟨"k", 0⟩, ⟨"avg", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"pred", 2⟩, ⟨"leftAvg", 0⟩, ⟨"aboveAvg", 0⟩], outer := [], gives := none, outputs := ["pred"] },
  { function := process_7_11_2_6, parameters := [{ name := "mode", levels := 0 }, { name := "log2W", levels := 0 }, { name := "log2H", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"smWeightsX", 1⟩, ⟨"smWeightsY", 1⟩, ⟨"smoothPred", 0⟩, ⟨"pred", 2⟩, ⟨"smWeights", 1⟩], outer := [], gives := none, outputs := ["pred"] },
  { function := process_7_11_2_7, parameters := [], locals := [⟨"s", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := process_7_11_2_8, parameters := [{ name := "plane", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := process_7_11_2_9, parameters := [{ name := "w", levels := 0 }, { name := "h", levels := 0 }, { name := "filterType", levels := 0 }, { name := "delta", levels := 0 }], locals := [⟨"d", 0⟩, ⟨"blkWh", 0⟩, ⟨"strength", 0⟩], outer := [], gives := none, outputs := ["strength"] },
  { function := process_7_11_2_10, parameters := [{ name := "w", levels := 0 }, { name := "h", levels := 0 }, { name := "filterType", levels := 0 }, { name := "delta", levels := 0 }], locals := [⟨"d", 0⟩, ⟨"blkWh", 0⟩, ⟨"useUpsample", 0⟩], outer := [], gives := none, outputs := ["useUpsample"] },
  { function := process_7_11_2_11, parameters := [{ name := "numPx", levels := 0 }, { name := "dir", levels := 0 }], locals := [⟨"buf", 1⟩, ⟨"dup", 1⟩, ⟨"i", 0⟩, ⟨"s", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_11_2_12, parameters := [{ name := "sz", levels := 0 }, { name := "strength", levels := 0 }, { name := "left", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"edge", 1⟩, ⟨"s", 0⟩, ⟨"j", 0⟩, ⟨"k", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_11_3_1, parameters := [{ name := "plane", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }, { name := "candRow", levels := 0 }, { name := "candCol", levels := 0 }], locals := [⟨"isCompound", 0⟩, ⟨"refList", 0⟩, ⟨"refFrame", 0⟩, ⟨"globalValid", 0⟩, ⟨"useWarp", 0⟩, ⟨"mv", 1⟩, ⟨"refIdx", 0⟩, ⟨"startX", 0⟩, ⟨"startY", 0⟩, ⟨"stepX", 0⟩, ⟨"stepY", 0⟩, ⟨"i8", 0⟩, ⟨"j8", 0⟩, ⟨"preds", 3⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_11_3_2, parameters := [{ name := "isCompound", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_7_11_3_3, parameters := [{ name := "plane", levels := 0 }, { name := "refIdx", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "mv", levels := 1 }], locals := [⟨"xScale", 0⟩, ⟨"yScale", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"halfSample", 0⟩, ⟨"origX", 0⟩, ⟨"origY", 0⟩, ⟨"baseX", 0⟩, ⟨"baseY", 0⟩, ⟨"off", 0⟩, ⟨"startX", 0⟩, ⟨"startY", 0⟩, ⟨"stepX", 0⟩, ⟨"stepY", 0⟩], outer := [], gives := none, outputs := ["startX", "startY", "stepX", "stepY"] },
  { function := process_7_11_3_4, parameters := [{ name := "plane", levels := 0 }, { name := "refIdx", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "xStep", levels := 0 }, { name := "yStep", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }, { name := "candRow", levels := 0 }, { name := "candCol", levels := 0 }], locals := [⟨"ref", 3⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"lastX", 0⟩, ⟨"lastY", 0⟩, ⟨"intermediateHeight", 0⟩, ⟨"interpFilter", 0⟩, ⟨"r", 0⟩, ⟨"c", 0⟩, ⟨"s", 0⟩, ⟨"p", 0⟩, ⟨"t", 0⟩, ⟨"intermediate", 2⟩, ⟨"pred", 2⟩], outer := [], gives := none, outputs := ["pred"] },
  { function := process_7_11_3_5, parameters := [{ name := "useWarp", levels := 0 }, { name := "plane", levels := 0 }, { name := "refList", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "i8", levels := 0 }, { name := "j8", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"refIdx", 0⟩, ⟨"ref", 3⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"lastX", 0⟩, ⟨"lastY", 0⟩, ⟨"srcX", 0⟩, ⟨"srcY", 0⟩, ⟨"warpParams", 1⟩, ⟨"dstX", 0⟩, ⟨"dstY", 0⟩, ⟨"warpValid", 0⟩, ⟨"alpha", 0⟩, ⟨"beta", 0⟩, ⟨"gamma", 0⟩, ⟨"delta", 0⟩, ⟨"x4", 0⟩, ⟨"y4", 0⟩, ⟨"ix4", 0⟩, ⟨"sx4", 0⟩, ⟨"iy4", 0⟩, ⟨"sy4", 0⟩, ⟨"i1", 0⟩, ⟨"i2", 0⟩, ⟨"sx", 0⟩, ⟨"offs", 0⟩, ⟨"s", 0⟩, ⟨"i3", 0⟩, ⟨"intermediate", 2⟩, ⟨"sy", 0⟩, ⟨"pred", 2⟩], outer := [], gives := none, outputs := ["pred"] },
  { function := process_7_11_3_6, parameters := [{ name := "warpParams", levels := 1 }], locals := [⟨"alpha0", 0⟩, ⟨"beta0", 0⟩, ⟨"divShift", 0⟩, ⟨"divFactor", 0⟩, ⟨"v", 0⟩, ⟨"gamma0", 0⟩, ⟨"w", 0⟩, ⟨"delta0", 0⟩, ⟨"alpha", 0⟩, ⟨"beta", 0⟩, ⟨"gamma", 0⟩, ⟨"delta", 0⟩, ⟨"warpValid", 0⟩], outer := [], gives := none, outputs := ["warpValid", "alpha", "beta", "gamma", "delta"] },
  { function := process_7_11_3_7, parameters := [{ name := "d", levels := 0 }], locals := [⟨"n", 0⟩, ⟨"e", 0⟩, ⟨"f", 0⟩, ⟨"divShift", 0⟩, ⟨"divFactor", 0⟩], outer := [], gives := none, outputs := ["divShift", "divFactor"] },
  { function := process_7_11_3_8, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"A", 2⟩, ⟨"Bx", 1⟩, ⟨"By", 1⟩, ⟨"w4", 0⟩, ⟨"h4", 0⟩, ⟨"midY", 0⟩, ⟨"midX", 0⟩, ⟨"suy", 0⟩, ⟨"sux", 0⟩, ⟨"duy", 0⟩, ⟨"dux", 0⟩, ⟨"sy", 0⟩, ⟨"sx", 0⟩, ⟨"dy", 0⟩, ⟨"dx", 0⟩, ⟨"det", 0⟩, ⟨"mvx", 0⟩, ⟨"mvy", 0⟩, ⟨"vx", 0⟩, ⟨"vy", 0⟩], outer := [("divFactor", "7.11.3.8: divFactor"), ("divShift", "7.11.3.8: divShift")], gives := none, outputs := [] },
  { function := process_7_11_3_9, parameters := [{ name := "plane", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"w4", 0⟩, ⟨"nCount", 0⟩, ⟨"nLimit", 0⟩, ⟨"candSz", 0⟩, ⟨"step4", 0⟩, ⟨"h4", 0⟩], outer := [("candCol", "7.11.3.9: candCol"), ("candRow", "7.11.3.9: candRow"), ("mask", "7.11.3.9: mask"), ("pass", "7.11.3.9: pass"), ("plane", "7.11.3.9: plane"), ("predH", "7.11.3.9: predH"), ("predW", "7.11.3.9: predW"), ("subX", "7.11.3.9: subX"), ("subY", "7.11.3.9: subY"), ("x4", "7.11.3.9: x4"), ("y4", "7.11.3.9: y4")], gives := none, outputs := [] },
  { function := process_7_11_3_10, parameters := [{ name := "plane", levels := 0 }, { name := "predX", levels := 0 }, { name := "predY", levels := 0 }, { name := "predW", levels := 0 }, { name := "predH", levels := 0 }, { name := "pass", levels := 0 }, { name := "obmcPred", levels := 2 }, { name := "mask", levels := 1 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"m", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_11_3_11, parameters := [{ name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_11_3_12, parameters := [{ name := "preds", levels := 3 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"diff", 0⟩, ⟨"m", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_11_3_13, parameters := [{ name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"sizeScale", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_11_3_14, parameters := [{ name := "preds", levels := 3 }, { name := "plane", levels := 0 }, { name := "dstX", levels := 0 }, { name := "dstY", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩, ⟨"m", 0⟩, ⟨"pred0", 0⟩, ⟨"pred1", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_11_3_15, parameters := [{ name := "candRow", levels := 0 }, { name := "candCol", levels := 0 }], locals := [⟨"refList", 0⟩, ⟨"h", 0⟩, ⟨"dist", 1⟩, ⟨"d0", 0⟩, ⟨"d1", 0⟩, ⟨"order", 0⟩, ⟨"i", 0⟩, ⟨"c0", 0⟩, ⟨"c1", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_11_4, parameters := [{ name := "plane", levels := 0 }, { name := "startX", levels := 0 }, { name := "startY", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "txSz", levels := 0 }], locals := [⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"palette", 1⟩, ⟨"map", 2⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_11_5, parameters := [{ name := "plane", levels := 0 }, { name := "startX", levels := 0 }, { name := "startY", levels := 0 }, { name := "txSz", levels := 0 }], locals := [⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"alpha", 0⟩, ⟨"lumaAvg", 0⟩, ⟨"i", 0⟩, ⟨"lumaY", 0⟩, ⟨"j", 0⟩, ⟨"lumaX", 0⟩, ⟨"t", 0⟩, ⟨"dy", 0⟩, ⟨"dx", 0⟩, ⟨"dc", 0⟩, ⟨"scaledLuma", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_12_3, parameters := [{ name := "plane", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "txSz", levels := 0 }], locals := [⟨"dqDenom", 0⟩, ⟨"log2W", 0⟩, ⟨"log2H", 0⟩, ⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"tw", 0⟩, ⟨"th", 0⟩, ⟨"flipUD", 0⟩, ⟨"flipLR", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"q", 0⟩, ⟨"q2", 0⟩, ⟨"dq", 0⟩, ⟨"sign", 0⟩, ⟨"dq2", 0⟩, ⟨"xx", 0⟩, ⟨"yy", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_13_2_2, parameters := [{ name := "n", levels := 0 }], locals := [⟨"copyT", 1⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_13_2_3, parameters := [{ name := "n", levels := 0 }, { name := "r", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_13_2_4, parameters := [{ name := "n", levels := 0 }], locals := [⟨"n0", 0⟩, ⟨"copyT", 1⟩, ⟨"i", 0⟩, ⟨"idx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_13_2_5, parameters := [{ name := "n", levels := 0 }], locals := [⟨"n0", 0⟩, ⟨"copyT", 1⟩, ⟨"i", 0⟩, ⟨"a", 0⟩, ⟨"b", 0⟩, ⟨"c", 0⟩, ⟨"d", 0⟩, ⟨"idx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.process_7_13_2_6, parameters := [{ name := "r", levels := 0 }], locals := [⟨"s", 1⟩, ⟨"at", 0⟩, ⟨"a7", 0⟩, ⟨"b7", 0⟩, ⟨"x", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_13_2_7, parameters := [{ name := "r", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_13_2_8, parameters := [{ name := "r", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_13_2_9, parameters := [{ name := "n", levels := 0 }, { name := "r", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_7_13_2_10, parameters := [{ name := "shift", levels := 0 }], locals := [⟨"a", 0⟩, ⟨"c", 0⟩, ⟨"d", 0⟩, ⟨"b", 0⟩, ⟨"e", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_13_2_11, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_13_2_12, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_13_2_13, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_13_2_14, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_13_2_15, parameters := [{ name := "n", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := Checked.process_7_13_3, parameters := [{ name := "txSz", levels := 0 }], locals := [⟨"log2W", 0⟩, ⟨"log2H", 0⟩, ⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"rowShift", 0⟩, ⟨"colShift", 0⟩, ⟨"rowClampRange", 0⟩, ⟨"colClampRange", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_14_1, parameters := [], locals := [⟨"plane", 0⟩, ⟨"pass", 0⟩, ⟨"rowStep", 0⟩, ⟨"colStep", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_14_2, parameters := [{ name := "plane", levels := 0 }, { name := "pass", levels := 0 }, { name := "row", levels := 0 }, { name := "col", levels := 0 }], locals := [⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"dx", 0⟩, ⟨"dy", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"onScreen", 0⟩, ⟨"xP", 0⟩, ⟨"yP", 0⟩, ⟨"prevRow", 0⟩, ⟨"prevCol", 0⟩, ⟨"txSz", 0⟩, ⟨"planeSize", 0⟩, ⟨"skip", 0⟩, ⟨"isIntra", 0⟩, ⟨"prevTxSz", 0⟩, ⟨"isBlockEdge", 0⟩, ⟨"isTxEdge", 0⟩, ⟨"applyFilter", 0⟩, ⟨"filterSize", 0⟩, ⟨"lvl", 0⟩, ⟨"limit", 0⟩, ⟨"blimit", 0⟩, ⟨"thresh", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_14_3, parameters := [{ name := "txSz", levels := 0 }, { name := "prevTxSz", levels := 0 }, { name := "pass", levels := 0 }, { name := "plane", levels := 0 }], locals := [⟨"baseSize", 0⟩, ⟨"filterSize", 0⟩], outer := [], gives := none, outputs := ["filterSize"] },
  { function := process_7_14_4, parameters := [{ name := "row", levels := 0 }, { name := "col", levels := 0 }, { name := "plane", levels := 0 }, { name := "pass", levels := 0 }], locals := [⟨"segment", 0⟩, ⟨"ref", 0⟩, ⟨"mode", 0⟩, ⟨"modeType", 0⟩, ⟨"deltaLF", 0⟩, ⟨"lvl", 0⟩, ⟨"shift", 0⟩, ⟨"limit", 0⟩, ⟨"blimit", 0⟩, ⟨"thresh", 0⟩], outer := [], gives := none, outputs := ["lvl", "limit", "blimit", "thresh"] },
  { function := process_7_14_5, parameters := [{ name := "segment", levels := 0 }, { name := "ref", levels := 0 }, { name := "modeType", levels := 0 }, { name := "deltaLF", levels := 0 }, { name := "plane", levels := 0 }, { name := "pass", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"baseFilterLevel", 0⟩, ⟨"lvlSeg", 0⟩, ⟨"feature", 0⟩, ⟨"nShift", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := process_7_14_6_1, parameters := [{ name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "plane", levels := 0 }, { name := "limit", levels := 0 }, { name := "blimit", levels := 0 }, { name := "thresh", levels := 0 }, { name := "dx", levels := 0 }, { name := "dy", levels := 0 }, { name := "filterSize", levels := 0 }], locals := [⟨"hevMask", 0⟩, ⟨"filterMask", 0⟩, ⟨"flatMask", 0⟩, ⟨"flatMask2", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_14_6_2, parameters := [{ name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "plane", levels := 0 }, { name := "limit", levels := 0 }, { name := "blimit", levels := 0 }, { name := "thresh", levels := 0 }, { name := "dx", levels := 0 }, { name := "dy", levels := 0 }, { name := "filterSize", levels := 0 }], locals := [⟨"q0", 0⟩, ⟨"q1", 0⟩, ⟨"q2", 0⟩, ⟨"q3", 0⟩, ⟨"q4", 0⟩, ⟨"q5", 0⟩, ⟨"q6", 0⟩, ⟨"p0", 0⟩, ⟨"p1", 0⟩, ⟨"p2", 0⟩, ⟨"p3", 0⟩, ⟨"p4", 0⟩, ⟨"p5", 0⟩, ⟨"p6", 0⟩, ⟨"hevMask", 0⟩, ⟨"threshBd", 0⟩, ⟨"filterLen", 0⟩, ⟨"limitBd", 0⟩, ⟨"blimitBd", 0⟩, ⟨"mask", 0⟩, ⟨"filterMask", 0⟩, ⟨"thresholdBd", 0⟩, ⟨"flatMask", 0⟩, ⟨"flatMask2", 0⟩], outer := [], gives := none, outputs := ["hevMask", "filterMask", "flatMask", "flatMask2"] },
  { function := process_7_14_6_3, parameters := [{ name := "hevMask", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "plane", levels := 0 }, { name := "dx", levels := 0 }, { name := "dy", levels := 0 }], locals := [⟨"q0", 0⟩, ⟨"q1", 0⟩, ⟨"p0", 0⟩, ⟨"p1", 0⟩, ⟨"ps1", 0⟩, ⟨"ps0", 0⟩, ⟨"qs0", 0⟩, ⟨"qs1", 0⟩, ⟨"filter", 0⟩, ⟨"filter1", 0⟩, ⟨"filter2", 0⟩, ⟨"oq0", 0⟩, ⟨"op0", 0⟩, ⟨"oq1", 0⟩, ⟨"op1", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_14_6_4, parameters := [{ name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "plane", levels := 0 }, { name := "dx", levels := 0 }, { name := "dy", levels := 0 }, { name := "log2Size", levels := 0 }], locals := [⟨"n", 0⟩, ⟨"n2", 0⟩, ⟨"i", 0⟩, ⟨"t", 0⟩, ⟨"j", 0⟩, ⟨"p", 0⟩, ⟨"tap", 0⟩, ⟨"F", 1⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_15, parameters := [], locals := [⟨"step4", 0⟩, ⟨"cdefSize4", 0⟩, ⟨"cdefMask4", 0⟩, ⟨"r", 0⟩, ⟨"c", 0⟩, ⟨"baseR", 0⟩, ⟨"baseC", 0⟩, ⟨"idx", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_15_1, parameters := [{ name := "r", levels := 0 }, { name := "c", levels := 0 }, { name := "idx", levels := 0 }], locals := [⟨"startY", 0⟩, ⟨"endY", 0⟩, ⟨"startX", 0⟩, ⟨"endX", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩, ⟨"coeffShift", 0⟩, ⟨"skip", 0⟩, ⟨"yDir", 0⟩, ⟨"var", 0⟩, ⟨"priStr", 0⟩, ⟨"secStr", 0⟩, ⟨"dir", 0⟩, ⟨"varStr", 0⟩, ⟨"damping", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_15_2, parameters := [{ name := "r", levels := 0 }, { name := "c", levels := 0 }], locals := [⟨"i", 0⟩, ⟨"cost", 1⟩, ⟨"j", 0⟩, ⟨"partial", 2⟩, ⟨"bestCost", 0⟩, ⟨"yDir", 0⟩, ⟨"x0", 0⟩, ⟨"y0", 0⟩, ⟨"x", 0⟩, ⟨"var", 0⟩], outer := [], gives := none, outputs := ["yDir", "var"] },
  { function := process_7_15_3, parameters := [{ name := "plane", levels := 0 }, { name := "r", levels := 0 }, { name := "c", levels := 0 }, { name := "priStr", levels := 0 }, { name := "secStr", levels := 0 }, { name := "damping", levels := 0 }, { name := "dir", levels := 0 }], locals := [⟨"tile", 0⟩, ⟨"coeffShift", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"x0", 0⟩, ⟨"y0", 0⟩, ⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"sum", 0⟩, ⟨"x", 0⟩, ⟨"max", 0⟩, ⟨"min", 0⟩, ⟨"k", 0⟩, ⟨"sign", 0⟩, ⟨"p", 0⟩, ⟨"dirOff", 0⟩, ⟨"s", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.process_7_16, parameters := [{ name := "inputFrame", levels := 3 }], locals := [⟨"plane", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"downscaledPlaneW", 0⟩, ⟨"upscaledPlaneW", 0⟩, ⟨"planeH", 0⟩, ⟨"stepX", 0⟩, ⟨"err", 0⟩, ⟨"initialSubpelX", 0⟩, ⟨"miW", 0⟩, ⟨"minX", 0⟩, ⟨"maxX", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩, ⟨"srcX", 0⟩, ⟨"srcXPx", 0⟩, ⟨"srcXSubpel", 0⟩, ⟨"sum", 0⟩, ⟨"k", 0⟩, ⟨"sampleX", 0⟩, ⟨"px", 0⟩, ⟨"outputFrame", 3⟩], outer := [], gives := some 3, outputs := [] },
  { function := process_7_17, parameters := [], locals := [⟨"y", 0⟩, ⟨"x", 0⟩, ⟨"plane", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩], outer := [], gives := none, outputs := ["LrFrame"] },
  { function := process_7_17_1, parameters := [{ name := "plane", levels := 0 }, { name := "row", levels := 0 }, { name := "col", levels := 0 }], locals := [⟨"lumaY", 0⟩, ⟨"stripeNum", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"unitSize", 0⟩, ⟨"unitRows", 0⟩, ⟨"unitCols", 0⟩, ⟨"unitRow", 0⟩, ⟨"unitCol", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"rType", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_17_2, parameters := [{ name := "plane", levels := 0 }, { name := "unitRow", levels := 0 }, { name := "unitCol", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"set", 0⟩, ⟨"pass", 0⟩, ⟨"flt0", 2⟩, ⟨"flt1", 2⟩, ⟨"w0", 0⟩, ⟨"w1", 0⟩, ⟨"w2", 0⟩, ⟨"r0", 0⟩, ⟨"r1", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"u", 0⟩, ⟨"s", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_17_3, parameters := [{ name := "plane", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }, { name := "set", levels := 0 }, { name := "pass", levels := 0 }], locals := [⟨"r", 0⟩, ⟨"eps", 0⟩, ⟨"n", 0⟩, ⟨"n2e", 0⟩, ⟨"s", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"a", 0⟩, ⟨"b", 0⟩, ⟨"dy", 0⟩, ⟨"dx", 0⟩, ⟨"c", 0⟩, ⟨"d", 0⟩, ⟨"p", 0⟩, ⟨"z", 0⟩, ⟨"a2", 0⟩, ⟨"oneOverN", 0⟩, ⟨"b2", 0⟩, ⟨"A", 2⟩, ⟨"B", 2⟩, ⟨"shift", 0⟩, ⟨"weight", 0⟩, ⟨"F", 2⟩], outer := [], gives := none, outputs := ["F"] },
  { function := process_7_17_4, parameters := [{ name := "plane", levels := 0 }, { name := "unitRow", levels := 0 }, { name := "unitCol", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }, { name := "w", levels := 0 }, { name := "h", levels := 0 }], locals := [⟨"vfilter", 1⟩, ⟨"hfilter", 1⟩, ⟨"offset", 0⟩, ⟨"limit", 0⟩, ⟨"r", 0⟩, ⟨"c", 0⟩, ⟨"s", 0⟩, ⟨"t", 0⟩, ⟨"intermediate", 2⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_17_5, parameters := [{ name := "coeff", levels := 1 }], locals := [⟨"filter", 1⟩, ⟨"i", 0⟩, ⟨"c", 0⟩], outer := [], gives := none, outputs := ["filter"] },
  { function := process_7_17_6, parameters := [{ name := "plane", levels := 0 }, { name := "x", levels := 0 }, { name := "y", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := process_7_18_1, parameters := [], locals := [⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_18_2, parameters := [], locals := [⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩], outer := [], gives := none, outputs := ["w", "h", "subX", "subY"] },
  { function := process_7_18_3_1, parameters := [{ name := "w", levels := 0 }, { name := "h", levels := 0 }, { name := "subX", levels := 0 }, { name := "subY", levels := 0 }], locals := [], outer := [], gives := none, outputs := [] },
  { function := process_7_18_3_2, parameters := [{ name := "bits", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := process_7_18_3_3, parameters := [], locals := [⟨"shift", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩, ⟨"g", 0⟩, ⟨"s", 0⟩, ⟨"pos", 0⟩, ⟨"deltaRow", 0⟩, ⟨"deltaCol", 0⟩, ⟨"c", 0⟩, ⟨"chromaW", 0⟩, ⟨"chromaH", 0⟩, ⟨"s0", 0⟩, ⟨"s1", 0⟩, ⟨"c0", 0⟩, ⟨"c1", 0⟩, ⟨"luma", 0⟩, ⟨"lumaX", 0⟩, ⟨"lumaY", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_18_3_4, parameters := [], locals := [⟨"plane", 0⟩, ⟨"numPoints", 0⟩, ⟨"x", 0⟩, ⟨"i", 0⟩, ⟨"deltaY", 0⟩, ⟨"deltaX", 0⟩, ⟨"delta", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_18_3_5, parameters := [{ name := "w", levels := 0 }, { name := "h", levels := 0 }, { name := "subX", levels := 0 }, { name := "subY", levels := 0 }], locals := [⟨"lumaNum", 0⟩, ⟨"y", 0⟩, ⟨"x", 0⟩, ⟨"rand", 0⟩, ⟨"offsetX", 0⟩, ⟨"offsetY", 0⟩, ⟨"plane", 0⟩, ⟨"planeSubX", 0⟩, ⟨"planeSubY", 0⟩, ⟨"planeOffsetX", 0⟩, ⟨"planeOffsetY", 0⟩, ⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"g", 0⟩, ⟨"noiseStripe", 4⟩, ⟨"old", 0⟩, ⟨"noiseImage", 3⟩, ⟨"minValue", 0⟩, ⟨"maxLuma", 0⟩, ⟨"maxChroma", 0⟩, ⟨"lumaX", 0⟩, ⟨"lumaY", 0⟩, ⟨"lumaNextX", 0⟩, ⟨"averageLuma", 0⟩, ⟨"orig", 0⟩, ⟨"merged", 0⟩, ⟨"combined", 0⟩, ⟨"noise", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_19, parameters := [], locals := [⟨"row", 0⟩, ⟨"col", 0⟩, ⟨"list", 0⟩, ⟨"r", 0⟩, ⟨"refIdx", 0⟩, ⟨"dist", 0⟩, ⟨"mvRow", 0⟩, ⟨"mvCol", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.process_7_20, parameters := [], locals := [⟨"i", 0⟩, ⟨"j", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"plane", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩, ⟨"comp", 0⟩, ⟨"ref", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_7_21, parameters := [], locals := [⟨"j", 0⟩, ⟨"x", 0⟩, ⟨"y", 0⟩, ⟨"plane", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩, ⟨"comp", 0⟩, ⟨"ref", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_1, parameters := [{ name := "n", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := ["x"] },
  { function := process_8_2_2, parameters := [{ name := "sz", levels := 0 }], locals := [⟨"numBits", 0⟩, ⟨"buf", 0⟩, ⟨"paddedBuf", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_3, parameters := [], locals := [⟨"cdf", 1⟩], outer := [], gives := some 0, outputs := [] },
  { function := process_8_2_4, parameters := [], locals := [⟨"trailingBitPosition", 0⟩, ⟨"paddingEndPosition", 0⟩, ⟨"x", 0⟩], outer := [], gives := none, outputs := [] },
  { function := process_8_2_5, parameters := [{ name := "n", levels := 0 }], locals := [⟨"x", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := ["x"] },
  { function := process_8_2_6, parameters := [{ name := "cdf", levels := 1, isReference := true }], locals := [⟨"N", 0⟩, ⟨"cur", 0⟩, ⟨"symbol", 0⟩, ⟨"prev", 0⟩, ⟨"f", 0⟩, ⟨"bits", 0⟩, ⟨"numBits", 0⟩, ⟨"newData", 0⟩, ⟨"paddedData", 0⟩, ⟨"rate", 0⟩, ⟨"tmp", 0⟩, ⟨"i", 0⟩], outer := [], gives := none, outputs := ["symbol"] },
  { function := «S use_intrabc», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S intra_frame_y_mode», parameters := [], locals := [⟨"abovemode", 0⟩, ⟨"leftmode", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S y_mode», parameters := [], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S uv_mode», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S angle_delta_y», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S angle_delta_uv», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S partition», parameters := [{ name := "bSize", levels := 0 }, { name := "r", levels := 0 }, { name := "c", levels := 0 }], locals := [⟨"bsl", 0⟩, ⟨"above", 0⟩, ⟨"left", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S split_or_horz», parameters := [{ name := "bSize", levels := 0 }, { name := "r", levels := 0 }, { name := "c", levels := 0 }], locals := [⟨"bsl", 0⟩, ⟨"above", 0⟩, ⟨"left", 0⟩, ⟨"ctx", 0⟩, ⟨"partitionCdf", 1⟩, ⟨"psum", 0⟩, ⟨"cdf", 1⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S split_or_vert», parameters := [{ name := "bSize", levels := 0 }, { name := "r", levels := 0 }, { name := "c", levels := 0 }], locals := [⟨"bsl", 0⟩, ⟨"above", 0⟩, ⟨"left", 0⟩, ⟨"ctx", 0⟩, ⟨"partitionCdf", 1⟩, ⟨"psum", 0⟩, ⟨"cdf", 1⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S tx_depth», parameters := [{ name := "maxRectTxSize", levels := 0 }, { name := "maxTxDepth", levels := 0 }], locals := [⟨"maxTxWidth", 0⟩, ⟨"maxTxHeight", 0⟩, ⟨"aboveW", 0⟩, ⟨"leftH", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S txfm_split», parameters := [{ name := "row", levels := 0 }, { name := "col", levels := 0 }, { name := "txSz", levels := 0 }], locals := [⟨"above", 0⟩, ⟨"left", 0⟩, ⟨"size", 0⟩, ⟨"maxTxSz", 0⟩, ⟨"txSzSqrUp", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S segment_id», parameters := [{ name := "prevUL", levels := 0 }, { name := "prevU", levels := 0 }, { name := "prevL", levels := 0 }], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S seg_id_predicted», parameters := [], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S new_mv», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S zero_mv», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S ref_mv», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S drl_mode», parameters := [{ name := "idx", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S is_inter», parameters := [], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S use_filter_intra», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S filter_intra_mode», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S comp_mode», parameters := [], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S skip_mode», parameters := [], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S skip», parameters := [], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S comp_ref», parameters := [], locals := [⟨"last12Count", 0⟩, ⟨"last3GoldCount", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S comp_ref_p1», parameters := [], locals := [⟨"lastCount", 0⟩, ⟨"last2Count", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S comp_ref_p2», parameters := [], locals := [⟨"last3Count", 0⟩, ⟨"goldCount", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S comp_bwdref», parameters := [], locals := [⟨"brfarf2Count", 0⟩, ⟨"arfCount", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S comp_bwdref_p1», parameters := [], locals := [⟨"brfCount", 0⟩, ⟨"arf2Count", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S single_ref_p1», parameters := [], locals := [⟨"fwdCount", 0⟩, ⟨"bwdCount", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S single_ref_p2», parameters := [], locals := [⟨"brfarf2Count", 0⟩, ⟨"arfCount", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S single_ref_p3», parameters := [], locals := [⟨"last12Count", 0⟩, ⟨"last3GoldCount", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S single_ref_p4», parameters := [], locals := [⟨"lastCount", 0⟩, ⟨"last2Count", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S single_ref_p5», parameters := [], locals := [⟨"last3Count", 0⟩, ⟨"goldCount", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S single_ref_p6», parameters := [], locals := [⟨"brfCount", 0⟩, ⟨"arf2Count", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S compound_mode», parameters := [], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S interp_filter», parameters := [{ name := "dir", levels := 0 }], locals := [⟨"ctx", 0⟩, ⟨"leftType", 0⟩, ⟨"aboveType", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S motion_mode», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_joint», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_sign», parameters := [{ name := "comp", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_class», parameters := [{ name := "comp", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_class0_bit», parameters := [{ name := "comp", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_class0_fr», parameters := [{ name := "comp", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_class0_hp», parameters := [{ name := "comp", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_fr», parameters := [{ name := "comp", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_hp», parameters := [{ name := "comp", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S mv_bit», parameters := [{ name := "comp", levels := 0 }, { name := "i", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S all_zero», parameters := [{ name := "plane", levels := 0 }, { name := "txSz", levels := 0 }, { name := "w4", levels := 0 }, { name := "x4", levels := 0 }, { name := "h4", levels := 0 }, { name := "y4", levels := 0 }, { name := "txSzCtx", levels := 0 }], locals := [⟨"maxX4", 0⟩, ⟨"maxY4", 0⟩, ⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"bsize", 0⟩, ⟨"bw", 0⟩, ⟨"bh", 0⟩, ⟨"top", 0⟩, ⟨"left", 0⟩, ⟨"k", 0⟩, ⟨"ctx", 0⟩, ⟨"above", 0⟩, ⟨"i", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S eob_pt_16», parameters := [{ name := "plane", levels := 0 }, { name := "txSz", levels := 0 }, { name := "x4", levels := 0 }, { name := "y4", levels := 0 }, { name := "ptype", levels := 0 }], locals := [⟨"txType", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S eob_pt_32», parameters := [{ name := "plane", levels := 0 }, { name := "txSz", levels := 0 }, { name := "x4", levels := 0 }, { name := "y4", levels := 0 }, { name := "ptype", levels := 0 }], locals := [⟨"txType", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S eob_pt_64», parameters := [{ name := "plane", levels := 0 }, { name := "txSz", levels := 0 }, { name := "x4", levels := 0 }, { name := "y4", levels := 0 }, { name := "ptype", levels := 0 }], locals := [⟨"txType", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S eob_pt_128», parameters := [{ name := "plane", levels := 0 }, { name := "txSz", levels := 0 }, { name := "x4", levels := 0 }, { name := "y4", levels := 0 }, { name := "ptype", levels := 0 }], locals := [⟨"txType", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S eob_pt_256», parameters := [{ name := "plane", levels := 0 }, { name := "txSz", levels := 0 }, { name := "x4", levels := 0 }, { name := "y4", levels := 0 }, { name := "ptype", levels := 0 }], locals := [⟨"txType", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S eob_pt_512», parameters := [{ name := "ptype", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S eob_pt_1024», parameters := [{ name := "ptype", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S eob_extra», parameters := [{ name := "txSzCtx", levels := 0 }, { name := "ptype", levels := 0 }, { name := "eobPt", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S coeff_base», parameters := [{ name := "txSz", levels := 0 }, { name := "plane", levels := 0 }, { name := "x4", levels := 0 }, { name := "y4", levels := 0 }, { name := "scan", levels := 1 }, { name := "c", levels := 0 }, { name := "txSzCtx", levels := 0 }, { name := "ptype", levels := 0 }], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S coeff_base_eob», parameters := [{ name := "txSz", levels := 0 }, { name := "plane", levels := 0 }, { name := "x4", levels := 0 }, { name := "y4", levels := 0 }, { name := "scan", levels := 1 }, { name := "c", levels := 0 }, { name := "txSzCtx", levels := 0 }, { name := "ptype", levels := 0 }], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S dc_sign», parameters := [{ name := "plane", levels := 0 }, { name := "w4", levels := 0 }, { name := "x4", levels := 0 }, { name := "h4", levels := 0 }, { name := "y4", levels := 0 }, { name := "ptype", levels := 0 }], locals := [⟨"maxX4", 0⟩, ⟨"maxY4", 0⟩, ⟨"dcSign", 0⟩, ⟨"k", 0⟩, ⟨"sign", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S coeff_br», parameters := [{ name := "txSz", levels := 0 }, { name := "pos", levels := 0 }, { name := "plane", levels := 0 }, { name := "x4", levels := 0 }, { name := "y4", levels := 0 }, { name := "txSzCtx", levels := 0 }, { name := "ptype", levels := 0 }], locals := [⟨"adjTxSz", 0⟩, ⟨"bwl", 0⟩, ⟨"txw", 0⟩, ⟨"txh", 0⟩, ⟨"row", 0⟩, ⟨"col", 0⟩, ⟨"mag", 0⟩, ⟨"txType", 0⟩, ⟨"txClass", 0⟩, ⟨"idx", 0⟩, ⟨"refRow", 0⟩, ⟨"refCol", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S has_palette_y», parameters := [{ name := "bsizeCtx", levels := 0 }], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S has_palette_uv», parameters := [], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S palette_size_y_minus_2», parameters := [{ name := "bsizeCtx", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S palette_size_uv_minus_2», parameters := [{ name := "bsizeCtx", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S palette_color_idx_y», parameters := [], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S palette_color_idx_uv», parameters := [], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S delta_q_abs», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S delta_lf_abs», parameters := [{ name := "i", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S intra_tx_type», parameters := [{ name := "set", levels := 0 }, { name := "txSz", levels := 0 }], locals := [⟨"intraDir", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S inter_tx_type», parameters := [{ name := "set", levels := 0 }, { name := "txSz", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S comp_ref_type», parameters := [], locals := [⟨"above0", 0⟩, ⟨"above1", 0⟩, ⟨"left0", 0⟩, ⟨"left1", 0⟩, ⟨"aboveCompInter", 0⟩, ⟨"leftCompInter", 0⟩, ⟨"aboveUniComp", 0⟩, ⟨"leftUniComp", 0⟩, ⟨"samedir", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S uni_comp_ref», parameters := [], locals := [⟨"fwdCount", 0⟩, ⟨"bwdCount", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S uni_comp_ref_p1», parameters := [], locals := [⟨"last2Count", 0⟩, ⟨"last3GoldCount", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S uni_comp_ref_p2», parameters := [], locals := [⟨"last3Count", 0⟩, ⟨"goldCount", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S comp_group_idx», parameters := [], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S compound_idx», parameters := [], locals := [⟨"fwd", 0⟩, ⟨"bck", 0⟩, ⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S compound_type», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S interintra», parameters := [], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S interintra_mode», parameters := [], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S wedge_index», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S wedge_interintra», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S use_obmc», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S cfl_alpha_signs», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S cfl_alpha_u», parameters := [{ name := "signU", levels := 0 }, { name := "signV", levels := 0 }], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S cfl_alpha_v», parameters := [{ name := "signV", levels := 0 }, { name := "signU", levels := 0 }], locals := [⟨"ctx", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := «S use_wiener», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S use_sgrproj», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := «S restoration_type», parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.is_signed, parameters := [{ name := "v", levels := 0 }, { name := "bits", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.is_read_whole, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.clock_timestamp, parameters := [], locals := [⟨"ticksPerPicture", 0⟩, ⟨"ss", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := Checked.is_of_this_format, parameters := [{ name := "ref", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.is_of_no_higher_layer, parameters := [{ name := "ref", levels := 0 }], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.is_new_header, parameters := [], locals := [], outer := [], gives := some 0, outputs := [] },
  { function := Checked.look_at_header, parameters := [{ name := "isAgain", levels := 0 }, { name := "type", levels := 0 }, { name := "isShown", levels := 0 }], locals := [⟨"isFirst", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := Checked.are_delays_kept, parameters := [], locals := [⟨"isKept", 0⟩, ⟨"op", 0⟩], outer := [], gives := some 0, outputs := [] },
  { function := Checked.expect_anchor_frames, parameters := [], locals := [⟨"i", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.use_anchor_frame, parameters := [], locals := [⟨"last", 0⟩], outer := [], gives := none, outputs := [] },
  { function := Checked.decode_camera_tile, parameters := [], locals := [⟨"sbSize", 0⟩, ⟨"sbSize4", 0⟩, ⟨"r", 0⟩, ⟨"c", 0⟩, ⟨"w", 0⟩, ⟨"h", 0⟩, ⟨"x0", 0⟩, ⟨"y0", 0⟩, ⟨"subX", 0⟩, ⟨"subY", 0⟩, ⟨"xC0", 0⟩, ⟨"yC0", 0⟩], outer := [], gives := none, outputs := [] }]

/-- The program, with what its text asks of a stream. -/
def checked : Program := { program with
  routines := checkedRoutines
  shared := [⟨"7.10.2.11: isCompound", 0⟩, ⟨"7.11.3.8: divFactor", 0⟩, ⟨"7.11.3.8: divShift", 0⟩, ⟨"7.11.3.9: candCol", 0⟩, ⟨"7.11.3.9: candRow", 0⟩, ⟨"7.11.3.9: mask", 1⟩, ⟨"7.11.3.9: pass", 0⟩, ⟨"7.11.3.9: plane", 0⟩, ⟨"7.11.3.9: predH", 0⟩, ⟨"7.11.3.9: predW", 0⟩, ⟨"7.11.3.9: subX", 0⟩, ⟨"7.11.3.9: subY", 0⟩, ⟨"7.11.3.9: x4", 0⟩, ⟨"7.11.3.9: y4", 0⟩, ⟨"7.8: curFrameHint", 0⟩, ⟨"7.8: shiftedOrderHints", 1⟩, ⟨"7.8: usedFrame", 1⟩, ⟨"7.9.4: posValid", 0⟩, ⟨"AboveDcContext", 2⟩, ⟨"AboveIntra", 0⟩, ⟨"AboveLevelContext", 2⟩, ⟨"AboveRefFrame", 1⟩, ⟨"AboveRow", 1⟩, ⟨"AboveSegPredContext", 1⟩, ⟨"AboveSingle", 0⟩, ⟨"AllLossless", 0⟩, ⟨"AngleDeltaCdf", 2⟩, ⟨"AngleDeltaUV", 0⟩, ⟨"AngleDeltaY", 0⟩, ⟨"Area_AngleDeltaCdf", 3⟩, ⟨"Area_CflAlphaCdf", 3⟩, ⟨"Area_CflSignCdf", 2⟩, ⟨"Area_CoeffBaseCdf", 5⟩, ⟨"Area_CoeffBaseEobCdf", 5⟩, ⟨"Area_CoeffBrCdf", 5⟩, ⟨"Area_CompBwdRefCdf", 4⟩, ⟨"Area_CompGroupIdxCdf", 3⟩, ⟨"Area_CompModeCdf", 3⟩, ⟨"Area_CompRefCdf", 4⟩, ⟨"Area_CompRefTypeCdf", 3⟩, ⟨"Area_CompoundIdxCdf", 3⟩, ⟨"Area_CompoundModeCdf", 3⟩, ⟨"Area_CompoundTypeCdf", 3⟩, ⟨"Area_DcSignCdf", 4⟩, ⟨"Area_DeltaLFCdf", 2⟩, ⟨"Area_DeltaLFMultiCdf", 3⟩, ⟨"Area_DeltaQCdf", 2⟩, ⟨"Area_DrlModeCdf", 3⟩, ⟨"Area_EobExtraCdf", 5⟩, ⟨"Area_EobPt1024Cdf", 3⟩, ⟨"Area_EobPt128Cdf", 4⟩, ⟨"Area_EobPt16Cdf", 4⟩, ⟨"Area_EobPt256Cdf", 4⟩, ⟨"Area_EobPt32Cdf", 4⟩, ⟨"Area_EobPt512Cdf", 3⟩, ⟨"Area_EobPt64Cdf", 4⟩, ⟨"Area_FeatureData", 3⟩, ⟨"Area_FeatureEnabled", 3⟩, ⟨"Area_FilterIntraCdf", 3⟩, ⟨"Area_FilterIntraModeCdf", 2⟩, ⟨"Area_InterIntraCdf", 3⟩, ⟨"Area_InterIntraModeCdf", 3⟩, ⟨"Area_InterTxTypeSet1Cdf", 3⟩, ⟨"Area_InterTxTypeSet2Cdf", 2⟩, ⟨"Area_InterTxTypeSet3Cdf", 3⟩, ⟨"Area_InterpFilterCdf", 3⟩, ⟨"Area_IntraTxTypeSet1Cdf", 4⟩, ⟨"Area_IntraTxTypeSet2Cdf", 4⟩, ⟨"Area_IntrabcCdf", 2⟩, ⟨"Area_IsInterCdf", 3⟩, ⟨"Area_MotionModeCdf", 3⟩, ⟨"Area_MvBitCdf", 5⟩, ⟨"Area_MvClass0BitCdf", 4⟩, ⟨"Area_MvClass0FrCdf", 5⟩, ⟨"Area_MvClass0HpCdf", 4⟩, ⟨"Area_MvClassCdf", 4⟩, ⟨"Area_MvFrCdf", 4⟩, ⟨"Area_MvHpCdf", 4⟩, ⟨"Area_MvJointCdf", 3⟩, ⟨"Area_MvSignCdf", 4⟩, ⟨"Area_NewMvCdf", 3⟩, ⟨"Area_PaletteSize2UVColorCdf", 3⟩, ⟨"Area_PaletteSize2YColorCdf", 3⟩, ⟨"Area_PaletteSize3UVColorCdf", 3⟩, ⟨"Area_PaletteSize3YColorCdf", 3⟩, ⟨"Area_PaletteSize4UVColorCdf", 3⟩, ⟨"Area_PaletteSize4YColorCdf", 3⟩, ⟨"Area_PaletteSize5UVColorCdf", 3⟩, ⟨"Area_PaletteSize5YColorCdf", 3⟩, ⟨"Area_PaletteSize6UVColorCdf", 3⟩, ⟨"Area_PaletteSize6YColorCdf", 3⟩, ⟨"Area_PaletteSize7UVColorCdf", 3⟩, ⟨"Area_PaletteSize7YColorCdf", 3⟩, ⟨"Area_PaletteSize8UVColorCdf", 3⟩, ⟨"Area_PaletteSize8YColorCdf", 3⟩, ⟨"Area_PaletteUVModeCdf", 3⟩, ⟨"Area_PaletteUVSizeCdf", 3⟩, ⟨"Area_PaletteYModeCdf", 4⟩, ⟨"Area_PaletteYSizeCdf", 3⟩, ⟨"Area_PartitionW128Cdf", 3⟩, ⟨"Area_PartitionW16Cdf", 3⟩, ⟨"Area_PartitionW32Cdf", 3⟩, ⟨"Area_PartitionW64Cdf", 3⟩, ⟨"Area_PartitionW8Cdf", 3⟩, ⟨"Area_RefMvCdf", 3⟩, ⟨"Area_RestorationTypeCdf", 2⟩, ⟨"Area_SegmentIdCdf", 3⟩, ⟨"Area_SegmentIdPredictedCdf", 3⟩, ⟨"Area_SingleRefCdf", 4⟩, ⟨"Area_SkipCdf", 3⟩, ⟨"Area_SkipModeCdf", 3⟩, ⟨"Area_Tx16x16Cdf", 3⟩, ⟨"Area_Tx32x32Cdf", 3⟩, ⟨"Area_Tx64x64Cdf", 3⟩, ⟨"Area_Tx8x8Cdf", 3⟩, ⟨"Area_TxbSkipCdf", 4⟩, ⟨"Area_TxfmSplitCdf", 3⟩, ⟨"Area_UVModeCflAllowedCdf", 3⟩, ⟨"Area_UVModeCflNotAllowedCdf", 3⟩, ⟨"Area_UniCompRefCdf", 4⟩, ⟨"Area_UseObmcCdf", 3⟩, ⟨"Area_UseSgrprojCdf", 2⟩, ⟨"Area_UseWienerCdf", 2⟩, ⟨"Area_WedgeIndexCdf", 3⟩, ⟨"Area_WedgeInterIntraCdf", 3⟩, ⟨"Area_YModeCdf", 3⟩, ⟨"Area_ZeroMvCdf", 3⟩, ⟨"Area_apply_grain", 1⟩, ⟨"Area_ar_coeff_lag", 1⟩, ⟨"Area_ar_coeff_shift_minus_6", 1⟩, ⟨"Area_ar_coeffs_cb_plus_128", 2⟩, ⟨"Area_ar_coeffs_cr_plus_128", 2⟩, ⟨"Area_ar_coeffs_y_plus_128", 2⟩, ⟨"Area_cb_luma_mult", 1⟩, ⟨"Area_cb_mult", 1⟩, ⟨"Area_cb_offset", 1⟩, ⟨"Area_chroma_scaling_from_luma", 1⟩, ⟨"Area_clip_to_restricted_range", 1⟩, ⟨"Area_cr_luma_mult", 1⟩, ⟨"Area_cr_mult", 1⟩, ⟨"Area_cr_offset", 1⟩, ⟨"Area_film_grain_params_ref_idx", 1⟩, ⟨"Area_grain_scale_shift", 1⟩, ⟨"Area_grain_scaling_minus_8", 1⟩, ⟨"Area_grain_seed", 1⟩, ⟨"Area_loop_filter_mode_deltas", 2⟩, ⟨"Area_loop_filter_ref_deltas", 2⟩, ⟨"Area_num_cb_points", 1⟩, ⟨"Area_num_cr_points", 1⟩, ⟨"Area_num_y_points", 1⟩, ⟨"Area_overlap_flag", 1⟩, ⟨"Area_point_cb_scaling", 2⟩, ⟨"Area_point_cb_value", 2⟩, ⟨"Area_point_cr_scaling", 2⟩, ⟨"Area_point_cr_value", 2⟩, ⟨"Area_point_y_scaling", 2⟩, ⟨"Area_point_y_value", 2⟩, ⟨"Area_update_grain", 1⟩, ⟨"AvailL", 0⟩, ⟨"AvailLChroma", 0⟩, ⟨"AvailU", 0⟩, ⟨"AvailUChroma", 0⟩, ⟨"BckWeight", 0⟩, ⟨"BitDepth", 0⟩, ⟨"BlockDecoded", 3⟩, ⟨"CandList", 2⟩, ⟨"CbGrain", 2⟩, ⟨"CdefAvailable", 0⟩, ⟨"CdefDamping", 0⟩, ⟨"CdefFrame", 3⟩, ⟨"CflAlphaCdf", 2⟩, ⟨"CflAlphaU", 0⟩, ⟨"CflAlphaV", 0⟩, ⟨"CflSignCdf", 1⟩, ⟨"CloseMatches", 0⟩, ⟨"CodedLossless", 0⟩, ⟨"CoeffBaseCdf", 4⟩, ⟨"CoeffBaseEobCdf", 4⟩, ⟨"CoeffBrCdf", 4⟩, ⟨"ColorContextHash", 0⟩, ⟨"ColorMapUV", 2⟩, ⟨"ColorMapY", 2⟩, ⟨"ColorOrder", 1⟩, ⟨"CompBwdRefCdf", 3⟩, ⟨"CompGroupIdxCdf", 2⟩, ⟨"CompGroupIdxs", 2⟩, ⟨"CompModeCdf", 2⟩, ⟨"CompRefCdf", 3⟩, ⟨"CompRefTypeCdf", 2⟩, ⟨"CompoundIdxCdf", 2⟩, ⟨"CompoundIdxs", 2⟩, ⟨"CompoundModeCdf", 2⟩, ⟨"CompoundTypeCdf", 2⟩, ⟨"Copy_End", 0⟩, ⟨"Copy_Start", 0⟩, ⟨"CrGrain", 2⟩, ⟨"CurrFrame", 3⟩, ⟨"CurrentQIndex", 0⟩, ⟨"DcSignCdf", 3⟩, ⟨"Delay_Sum", 1⟩, ⟨"DeltaFrameId", 0⟩, ⟨"DeltaLF", 1⟩, ⟨"DeltaLFCdf", 1⟩, ⟨"DeltaLFMultiCdf", 2⟩, ⟨"DeltaLFs", 3⟩, ⟨"DeltaQCdf", 1⟩, ⟨"DeltaQUAc", 0⟩, ⟨"DeltaQUDc", 0⟩, ⟨"DeltaQVAc", 0⟩, ⟨"DeltaQVDc", 0⟩, ⟨"DeltaQYDc", 0⟩, ⟨"Dequant", 2⟩, ⟨"DrlCtxStack", 1⟩, ⟨"DrlModeCdf", 2⟩, ⟨"EobExtraCdf", 4⟩, ⟨"EobPt1024Cdf", 2⟩, ⟨"EobPt128Cdf", 3⟩, ⟨"EobPt16Cdf", 3⟩, ⟨"EobPt256Cdf", 3⟩, ⟨"EobPt32Cdf", 3⟩, ⟨"EobPt512Cdf", 2⟩, ⟨"EobPt64Cdf", 3⟩, ⟨"FeatureData", 2⟩, ⟨"FeatureEnabled", 2⟩, ⟨"FilterIntraCdf", 2⟩, ⟨"FilterIntraModeCdf", 1⟩, ⟨"FoundMatch", 0⟩, ⟨"FrameHeight", 0⟩, ⟨"FrameIsIntra", 0⟩, ⟨"FrameRestorationType", 1⟩, ⟨"FrameStore", 4⟩, ⟨"FrameWidth", 0⟩, ⟨"Frame_Extension", 0⟩, ⟨"Frame_Sequence", 0⟩, ⟨"Frame_Units", 0⟩, ⟨"FwdWeight", 0⟩, ⟨"GlobalMvs", 2⟩, ⟨"GmType", 1⟩, ⟨"GrainCenter", 0⟩, ⟨"GrainMax", 0⟩, ⟨"GrainMin", 0⟩, ⟨"HasChroma", 0⟩, ⟨"Has_Base_Alone", 0⟩, ⟨"Has_Change", 0⟩, ⟨"Has_Enhancement", 0⟩, ⟨"Has_Frame", 0⟩, ⟨"Has_Layer_References", 0⟩, ⟨"Has_New_Delay", 0⟩, ⟨"Has_Sequence", 0⟩, ⟨"Has_Several_Times", 0⟩, ⟨"Has_Temporal_Group", 0⟩, ⟨"Header_Bits", 1⟩, ⟨"Header_Count", 0⟩, ⟨"Header_Number", 0⟩, ⟨"Header_Start", 0⟩, ⟨"InterIntraCdf", 2⟩, ⟨"InterIntraModeCdf", 2⟩, ⟨"InterPostRound", 0⟩, ⟨"InterRound0", 0⟩, ⟨"InterRound1", 0⟩, ⟨"InterTxSizes", 2⟩, ⟨"InterTxTypeSet1Cdf", 2⟩, ⟨"InterTxTypeSet2Cdf", 1⟩, ⟨"InterTxTypeSet3Cdf", 2⟩, ⟨"InterpFilterCdf", 2⟩, ⟨"InterpFilters", 3⟩, ⟨"IntraTxTypeSet1Cdf", 3⟩, ⟨"IntraTxTypeSet2Cdf", 3⟩, ⟨"IntrabcCdf", 1⟩, ⟨"IsInterCdf", 2⟩, ⟨"IsInterIntra", 0⟩, ⟨"IsInters", 2⟩, ⟨"Is_Beginning", 0⟩, ⟨"Is_Delimited", 0⟩, ⟨"Is_Dropped", 0⟩, ⟨"Is_Large_Scale", 0⟩, ⟨"L", 2⟩, ⟨"LastActiveSegId", 0⟩, ⟨"Last_Spatial", 0⟩, ⟨"Last_Timestamp", 0⟩, ⟨"Layer_Has_Frame", 1⟩, ⟨"Layer_Is_Last", 1⟩, ⟨"Layer_Shown", 1⟩, ⟨"Layer_Time", 1⟩, ⟨"Layer_Uses", 1⟩, ⟨"Leb128Bytes", 0⟩, ⟨"LeftCol", 1⟩, ⟨"LeftDcContext", 2⟩, ⟨"LeftIntra", 0⟩, ⟨"LeftLevelContext", 2⟩, ⟨"LeftRefFrame", 1⟩, ⟨"LeftSegPredContext", 1⟩, ⟨"LeftSingle", 0⟩, ⟨"LocalValid", 0⟩, ⟨"LocalWarpParams", 1⟩, ⟨"LoopRestorationSize", 1⟩, ⟨"LoopfilterTxSizes", 3⟩, ⟨"Lossless", 0⟩, ⟨"LosslessArray", 1⟩, ⟨"LrFrame", 3⟩, ⟨"LrSgrSet", 3⟩, ⟨"LrSgrXqd", 4⟩, ⟨"LrType", 3⟩, ⟨"LrWiener", 5⟩, ⟨"LumaGrain", 2⟩, ⟨"Mask", 2⟩, ⟨"MasterMask", 3⟩, ⟨"MaxLumaH", 0⟩, ⟨"MaxLumaW", 0⟩, ⟨"MfMvs", 3⟩, ⟨"MfRefFrames", 2⟩, ⟨"MiCol", 0⟩, ⟨"MiColEnd", 0⟩, ⟨"MiColStart", 0⟩, ⟨"MiColStarts", 1⟩, ⟨"MiCols", 0⟩, ⟨"MiRow", 0⟩, ⟨"MiRowEnd", 0⟩, ⟨"MiRowStart", 0⟩, ⟨"MiRowStarts", 1⟩, ⟨"MiRows", 0⟩, ⟨"MiSize", 0⟩, ⟨"MiSizes", 2⟩, ⟨"MotionFieldMvs", 4⟩, ⟨"MotionModeCdf", 2⟩, ⟨"Mv", 2⟩, ⟨"MvBitCdf", 4⟩, ⟨"MvClass0BitCdf", 3⟩, ⟨"MvClass0FrCdf", 4⟩, ⟨"MvClass0HpCdf", 3⟩, ⟨"MvClassCdf", 3⟩, ⟨"MvCtx", 0⟩, ⟨"MvFrCdf", 3⟩, ⟨"MvHpCdf", 3⟩, ⟨"MvJointCdf", 2⟩, ⟨"MvSignCdf", 3⟩, ⟨"Mvs", 4⟩, ⟨"N", 0⟩, ⟨"NewMvCdf", 2⟩, ⟨"NewMvContext", 0⟩, ⟨"NewMvCount", 0⟩, ⟨"New_Bits", 1⟩, ⟨"New_Delay", 1⟩, ⟨"NumMvFound", 0⟩, ⟨"NumPlanes", 0⟩, ⟨"NumSamples", 0⟩, ⟨"NumSamplesScanned", 0⟩, ⟨"NumTiles", 0⟩, ⟨"Obu_Start", 0⟩, ⟨"OperatingPointIdc", 0⟩, ⟨"Operating_Point", 0⟩, ⟨"OrderHint", 0⟩, ⟨"OrderHintBits", 0⟩, ⟨"OrderHints", 1⟩, ⟨"OutU", 2⟩, ⟨"OutV", 2⟩, ⟨"OutY", 2⟩, ⟨"PaletteCache", 1⟩, ⟨"PaletteColors", 4⟩, ⟨"PaletteSize2UVColorCdf", 2⟩, ⟨"PaletteSize2YColorCdf", 2⟩, ⟨"PaletteSize3UVColorCdf", 2⟩, ⟨"PaletteSize3YColorCdf", 2⟩, ⟨"PaletteSize4UVColorCdf", 2⟩, ⟨"PaletteSize4YColorCdf", 2⟩, ⟨"PaletteSize5UVColorCdf", 2⟩, ⟨"PaletteSize5YColorCdf", 2⟩, ⟨"PaletteSize6UVColorCdf", 2⟩, ⟨"PaletteSize6YColorCdf", 2⟩, ⟨"PaletteSize7UVColorCdf", 2⟩, ⟨"PaletteSize7YColorCdf", 2⟩, ⟨"PaletteSize8UVColorCdf", 2⟩, ⟨"PaletteSize8YColorCdf", 2⟩, ⟨"PaletteSizeUV", 0⟩, ⟨"PaletteSizeY", 0⟩, ⟨"PaletteSizes", 3⟩, ⟨"PaletteUVModeCdf", 2⟩, ⟨"PaletteUVSizeCdf", 2⟩, ⟨"PaletteYModeCdf", 3⟩, ⟨"PaletteYSizeCdf", 2⟩, ⟨"Parameters_End", 1⟩, ⟨"Parameters_Start", 1⟩, ⟨"PartitionW128Cdf", 2⟩, ⟨"PartitionW16Cdf", 2⟩, ⟨"PartitionW32Cdf", 2⟩, ⟨"PartitionW64Cdf", 2⟩, ⟨"PartitionW8Cdf", 2⟩, ⟨"Payload_Start", 0⟩, ⟨"PlaneEndX", 0⟩, ⟨"PlaneEndY", 0⟩, ⟨"PlaneTxType", 0⟩, ⟨"PosX8", 0⟩, ⟨"PosY8", 0⟩, ⟨"PredMv", 2⟩, ⟨"PrevFrameID", 0⟩, ⟨"PrevGmParams", 2⟩, ⟨"PrevSegmentIds", 2⟩, ⟨"Quant", 1⟩, ⟨"RandomRegister", 0⟩, ⟨"ReadDeltas", 0⟩, ⟨"RefBitDepth", 1⟩, ⟨"RefDiffCount", 1⟩, ⟨"RefDiffMvs", 3⟩, ⟨"RefFrame", 1⟩, ⟨"RefFrameHeight", 1⟩, ⟨"RefFrameId", 1⟩, ⟨"RefFrameSignBias", 1⟩, ⟨"RefFrameType", 1⟩, ⟨"RefFrameWidth", 1⟩, ⟨"RefFrames", 3⟩, ⟨"RefIdCount", 1⟩, ⟨"RefIdMvs", 3⟩, ⟨"RefLrWiener", 3⟩, ⟨"RefMiCols", 1⟩, ⟨"RefMiRows", 1⟩, ⟨"RefMvCdf", 2⟩, ⟨"RefMvContext", 0⟩, ⟨"RefMvIdx", 0⟩, ⟨"RefOrderHint", 1⟩, ⟨"RefRenderHeight", 1⟩, ⟨"RefRenderWidth", 1⟩, ⟨"RefSgrXqd", 2⟩, ⟨"RefStackMv", 3⟩, ⟨"RefSubsamplingX", 1⟩, ⟨"RefSubsamplingY", 1⟩, ⟨"RefUpscaledWidth", 1⟩, ⟨"RefValid", 1⟩, ⟨"Ref_Matrix", 1⟩, ⟨"Ref_Monochrome", 1⟩, ⟨"Ref_Primaries", 1⟩, ⟨"Ref_Profile", 1⟩, ⟨"Ref_Showable", 1⟩, ⟨"Ref_Spatial", 1⟩, ⟨"Ref_Temporal", 1⟩, ⟨"Ref_Transfer", 1⟩, ⟨"Ref_Unit", 1⟩, ⟨"RenderHeight", 0⟩, ⟨"RenderWidth", 0⟩, ⟨"Residual", 2⟩, ⟨"RestorationTypeCdf", 1⟩, ⟨"SavedAngleDeltaCdf", 2⟩, ⟨"SavedCflAlphaCdf", 2⟩, ⟨"SavedCflSignCdf", 1⟩, ⟨"SavedCoeffBaseCdf", 4⟩, ⟨"SavedCoeffBaseEobCdf", 4⟩, ⟨"SavedCoeffBrCdf", 4⟩, ⟨"SavedCompBwdRefCdf", 3⟩, ⟨"SavedCompGroupIdxCdf", 2⟩, ⟨"SavedCompModeCdf", 2⟩, ⟨"SavedCompRefCdf", 3⟩, ⟨"SavedCompRefTypeCdf", 2⟩, ⟨"SavedCompoundIdxCdf", 2⟩, ⟨"SavedCompoundModeCdf", 2⟩, ⟨"SavedCompoundTypeCdf", 2⟩, ⟨"SavedDcSignCdf", 3⟩, ⟨"SavedDeltaLFCdf", 1⟩, ⟨"SavedDeltaLFMultiCdf", 2⟩, ⟨"SavedDeltaQCdf", 1⟩, ⟨"SavedDrlModeCdf", 2⟩, ⟨"SavedEobExtraCdf", 4⟩, ⟨"SavedEobPt1024Cdf", 2⟩, ⟨"SavedEobPt128Cdf", 3⟩, ⟨"SavedEobPt16Cdf", 3⟩, ⟨"SavedEobPt256Cdf", 3⟩, ⟨"SavedEobPt32Cdf", 3⟩, ⟨"SavedEobPt512Cdf", 2⟩, ⟨"SavedEobPt64Cdf", 3⟩, ⟨"SavedFilterIntraCdf", 2⟩, ⟨"SavedFilterIntraModeCdf", 1⟩, ⟨"SavedGmParams", 3⟩, ⟨"SavedInterIntraCdf", 2⟩, ⟨"SavedInterIntraModeCdf", 2⟩, ⟨"SavedInterTxTypeSet1Cdf", 2⟩, ⟨"SavedInterTxTypeSet2Cdf", 1⟩, ⟨"SavedInterTxTypeSet3Cdf", 2⟩, ⟨"SavedInterpFilterCdf", 2⟩, ⟨"SavedIntraTxTypeSet1Cdf", 3⟩, ⟨"SavedIntraTxTypeSet2Cdf", 3⟩, ⟨"SavedIntrabcCdf", 1⟩, ⟨"SavedIsInterCdf", 2⟩, ⟨"SavedMotionModeCdf", 2⟩, ⟨"SavedMvBitCdf", 4⟩, ⟨"SavedMvClass0BitCdf", 3⟩, ⟨"SavedMvClass0FrCdf", 4⟩, ⟨"SavedMvClass0HpCdf", 3⟩, ⟨"SavedMvClassCdf", 3⟩, ⟨"SavedMvFrCdf", 3⟩, ⟨"SavedMvHpCdf", 3⟩, ⟨"SavedMvJointCdf", 2⟩, ⟨"SavedMvSignCdf", 3⟩, ⟨"SavedMvs", 4⟩, ⟨"SavedNewMvCdf", 2⟩, ⟨"SavedOrderHints", 2⟩, ⟨"SavedPaletteSize2UVColorCdf", 2⟩, ⟨"SavedPaletteSize2YColorCdf", 2⟩, ⟨"SavedPaletteSize3UVColorCdf", 2⟩, ⟨"SavedPaletteSize3YColorCdf", 2⟩, ⟨"SavedPaletteSize4UVColorCdf", 2⟩, ⟨"SavedPaletteSize4YColorCdf", 2⟩, ⟨"SavedPaletteSize5UVColorCdf", 2⟩, ⟨"SavedPaletteSize5YColorCdf", 2⟩, ⟨"SavedPaletteSize6UVColorCdf", 2⟩, ⟨"SavedPaletteSize6YColorCdf", 2⟩, ⟨"SavedPaletteSize7UVColorCdf", 2⟩, ⟨"SavedPaletteSize7YColorCdf", 2⟩, ⟨"SavedPaletteSize8UVColorCdf", 2⟩, ⟨"SavedPaletteSize8YColorCdf", 2⟩, ⟨"SavedPaletteUVModeCdf", 2⟩, ⟨"SavedPaletteUVSizeCdf", 2⟩, ⟨"SavedPaletteYModeCdf", 3⟩, ⟨"SavedPaletteYSizeCdf", 2⟩, ⟨"SavedPartitionW128Cdf", 2⟩, ⟨"SavedPartitionW16Cdf", 2⟩, ⟨"SavedPartitionW32Cdf", 2⟩, ⟨"SavedPartitionW64Cdf", 2⟩, ⟨"SavedPartitionW8Cdf", 2⟩, ⟨"SavedRefFrames", 3⟩, ⟨"SavedRefMvCdf", 2⟩, ⟨"SavedRestorationTypeCdf", 1⟩, ⟨"SavedSegmentIdCdf", 2⟩, ⟨"SavedSegmentIdPredictedCdf", 2⟩, ⟨"SavedSegmentIds", 3⟩, ⟨"SavedSingleRefCdf", 3⟩, ⟨"SavedSkipCdf", 2⟩, ⟨"SavedSkipModeCdf", 2⟩, ⟨"SavedTx16x16Cdf", 2⟩, ⟨"SavedTx32x32Cdf", 2⟩, ⟨"SavedTx64x64Cdf", 2⟩, ⟨"SavedTx8x8Cdf", 2⟩, ⟨"SavedTxbSkipCdf", 3⟩, ⟨"SavedTxfmSplitCdf", 2⟩, ⟨"SavedUVModeCflAllowedCdf", 2⟩, ⟨"SavedUVModeCflNotAllowedCdf", 2⟩, ⟨"SavedUniCompRefCdf", 3⟩, ⟨"SavedUseObmcCdf", 2⟩, ⟨"SavedUseSgrprojCdf", 1⟩, ⟨"SavedUseWienerCdf", 1⟩, ⟨"SavedWedgeIndexCdf", 2⟩, ⟨"SavedWedgeInterIntraCdf", 2⟩, ⟨"SavedYModeCdf", 2⟩, ⟨"SavedZeroMvCdf", 2⟩, ⟨"ScalingLut", 2⟩, ⟨"ScalingShift", 0⟩, ⟨"SeenFrameHeader", 0⟩, ⟨"SegIdPreSkip", 0⟩, ⟨"SegQMLevel", 2⟩, ⟨"SegmentIdCdf", 2⟩, ⟨"SegmentIdPredictedCdf", 2⟩, ⟨"SegmentIds", 2⟩, ⟨"Sequence_Number", 0⟩, ⟨"SingleRefCdf", 3⟩, ⟨"SkipCdf", 2⟩, ⟨"SkipModeCdf", 2⟩, ⟨"SkipModeFrame", 1⟩, ⟨"SkipModes", 2⟩, ⟨"Skips", 2⟩, ⟨"Stream_Has_Frame", 0⟩, ⟨"StripeEndY", 0⟩, ⟨"StripeStartY", 0⟩, ⟨"SuperresDenom", 0⟩, ⟨"SymbolMaxBits", 0⟩, ⟨"SymbolRange", 0⟩, ⟨"SymbolValue", 0⟩, ⟨"T", 1⟩, ⟨"TileAngleDeltaCdf", 2⟩, ⟨"TileCflAlphaCdf", 2⟩, ⟨"TileCflSignCdf", 1⟩, ⟨"TileCoeffBaseCdf", 4⟩, ⟨"TileCoeffBaseEobCdf", 4⟩, ⟨"TileCoeffBrCdf", 4⟩, ⟨"TileCols", 0⟩, ⟨"TileColsLog2", 0⟩, ⟨"TileCompBwdRefCdf", 3⟩, ⟨"TileCompGroupIdxCdf", 2⟩, ⟨"TileCompModeCdf", 2⟩, ⟨"TileCompRefCdf", 3⟩, ⟨"TileCompRefTypeCdf", 2⟩, ⟨"TileCompoundIdxCdf", 2⟩, ⟨"TileCompoundModeCdf", 2⟩, ⟨"TileCompoundTypeCdf", 2⟩, ⟨"TileDcSignCdf", 3⟩, ⟨"TileDeltaLFCdf", 1⟩, ⟨"TileDeltaLFMultiCdf", 2⟩, ⟨"TileDeltaQCdf", 1⟩, ⟨"TileDrlModeCdf", 2⟩, ⟨"TileEobExtraCdf", 4⟩, ⟨"TileEobPt1024Cdf", 2⟩, ⟨"TileEobPt128Cdf", 3⟩, ⟨"TileEobPt16Cdf", 3⟩, ⟨"TileEobPt256Cdf", 3⟩, ⟨"TileEobPt32Cdf", 3⟩, ⟨"TileEobPt512Cdf", 2⟩, ⟨"TileEobPt64Cdf", 3⟩, ⟨"TileFilterIntraCdf", 2⟩, ⟨"TileFilterIntraModeCdf", 1⟩, ⟨"TileInterIntraCdf", 2⟩, ⟨"TileInterIntraModeCdf", 2⟩, ⟨"TileInterTxTypeSet1Cdf", 2⟩, ⟨"TileInterTxTypeSet2Cdf", 1⟩, ⟨"TileInterTxTypeSet3Cdf", 2⟩, ⟨"TileInterpFilterCdf", 2⟩, ⟨"TileIntraFrameYModeCdf", 3⟩, ⟨"TileIntraTxTypeSet1Cdf", 3⟩, ⟨"TileIntraTxTypeSet2Cdf", 3⟩, ⟨"TileIntrabcCdf", 1⟩, ⟨"TileIsInterCdf", 2⟩, ⟨"TileMotionModeCdf", 2⟩, ⟨"TileMvBitCdf", 4⟩, ⟨"TileMvClass0BitCdf", 3⟩, ⟨"TileMvClass0FrCdf", 4⟩, ⟨"TileMvClass0HpCdf", 3⟩, ⟨"TileMvClassCdf", 3⟩, ⟨"TileMvFrCdf", 3⟩, ⟨"TileMvHpCdf", 3⟩, ⟨"TileMvJointCdf", 2⟩, ⟨"TileMvSignCdf", 3⟩, ⟨"TileNewMvCdf", 2⟩, ⟨"TileNum", 0⟩, ⟨"TilePaletteSize2UVColorCdf", 2⟩, ⟨"TilePaletteSize2YColorCdf", 2⟩, ⟨"TilePaletteSize3UVColorCdf", 2⟩, ⟨"TilePaletteSize3YColorCdf", 2⟩, ⟨"TilePaletteSize4UVColorCdf", 2⟩, ⟨"TilePaletteSize4YColorCdf", 2⟩, ⟨"TilePaletteSize5UVColorCdf", 2⟩, ⟨"TilePaletteSize5YColorCdf", 2⟩, ⟨"TilePaletteSize6UVColorCdf", 2⟩, ⟨"TilePaletteSize6YColorCdf", 2⟩, ⟨"TilePaletteSize7UVColorCdf", 2⟩, ⟨"TilePaletteSize7YColorCdf", 2⟩, ⟨"TilePaletteSize8UVColorCdf", 2⟩, ⟨"TilePaletteSize8YColorCdf", 2⟩, ⟨"TilePaletteUVModeCdf", 2⟩, ⟨"TilePaletteUVSizeCdf", 2⟩, ⟨"TilePaletteYModeCdf", 3⟩, ⟨"TilePaletteYSizeCdf", 2⟩, ⟨"TilePartitionW128Cdf", 2⟩, ⟨"TilePartitionW16Cdf", 2⟩, ⟨"TilePartitionW32Cdf", 2⟩, ⟨"TilePartitionW64Cdf", 2⟩, ⟨"TilePartitionW8Cdf", 2⟩, ⟨"TileRefMvCdf", 2⟩, ⟨"TileRestorationTypeCdf", 1⟩, ⟨"TileRows", 0⟩, ⟨"TileRowsLog2", 0⟩, ⟨"TileSegmentIdCdf", 2⟩, ⟨"TileSegmentIdPredictedCdf", 2⟩, ⟨"TileSingleRefCdf", 3⟩, ⟨"TileSizeBytes", 0⟩, ⟨"TileSkipCdf", 2⟩, ⟨"TileSkipModeCdf", 2⟩, ⟨"TileTx16x16Cdf", 2⟩, ⟨"TileTx32x32Cdf", 2⟩, ⟨"TileTx64x64Cdf", 2⟩, ⟨"TileTx8x8Cdf", 2⟩, ⟨"TileTxbSkipCdf", 3⟩, ⟨"TileTxfmSplitCdf", 2⟩, ⟨"TileUVModeCflAllowedCdf", 2⟩, ⟨"TileUVModeCflNotAllowedCdf", 2⟩, ⟨"TileUniCompRefCdf", 3⟩, ⟨"TileUseObmcCdf", 2⟩, ⟨"TileUseSgrprojCdf", 1⟩, ⟨"TileUseWienerCdf", 1⟩, ⟨"TileWedgeIndexCdf", 2⟩, ⟨"TileWedgeInterIntraCdf", 2⟩, ⟨"TileYModeCdf", 2⟩, ⟨"TileZeroMvCdf", 2⟩, ⟨"TotalMatches", 0⟩, ⟨"Tx16x16Cdf", 2⟩, ⟨"Tx32x32Cdf", 2⟩, ⟨"Tx64x64Cdf", 2⟩, ⟨"Tx8x8Cdf", 2⟩, ⟨"TxMode", 0⟩, ⟨"TxSize", 0⟩, ⟨"TxSizes", 2⟩, ⟨"TxType", 0⟩, ⟨"TxTypes", 2⟩, ⟨"TxbSkipCdf", 3⟩, ⟨"TxfmSplitCdf", 2⟩, ⟨"UVMode", 0⟩, ⟨"UVModeCflAllowedCdf", 2⟩, ⟨"UVModeCflNotAllowedCdf", 2⟩, ⟨"UVModes", 2⟩, ⟨"UniCompRefCdf", 3⟩, ⟨"Unit_Base_Alone", 0⟩, ⟨"Unit_Begins", 0⟩, ⟨"Unit_Count", 0⟩, ⟨"Unit_Enhancement", 0⟩, ⟨"Unit_Frames", 0⟩, ⟨"Unit_Has_Header", 0⟩, ⟨"Unit_Has_Sequence", 0⟩, ⟨"Unit_Is_Known", 0⟩, ⟨"Unit_Layer_Coded", 1⟩, ⟨"Unit_Layer_References", 0⟩, ⟨"Unit_Layer_Uses", 1⟩, ⟨"Unit_Obus", 0⟩, ⟨"Unit_Several_Times", 0⟩, ⟨"Unit_Shown", 0⟩, ⟨"Unit_Temporal_Group", 0⟩, ⟨"UpscaledCdefFrame", 3⟩, ⟨"UpscaledCurrFrame", 3⟩, ⟨"UpscaledWidth", 0⟩, ⟨"UseObmcCdf", 2⟩, ⟨"UseSgrprojCdf", 1⟩, ⟨"UseWienerCdf", 1⟩, ⟨"UsesLr", 0⟩, ⟨"WedgeIndexCdf", 2⟩, ⟨"WedgeInterIntraCdf", 2⟩, ⟨"WedgeMasks", 5⟩, ⟨"WeightStack", 1⟩, ⟨"YMode", 0⟩, ⟨"YModeCdf", 2⟩, ⟨"YModes", 2⟩, ⟨"ZeroMvCdf", 2⟩, ⟨"ZeroMvContext", 0⟩, ⟨"additional_frame_id_length_minus_1", 0⟩, ⟨"all_zero", 0⟩, ⟨"allow_high_precision_mv", 0⟩, ⟨"allow_intrabc", 0⟩, ⟨"allow_screen_content_tools", 0⟩, ⟨"allow_warped_motion", 0⟩, ⟨"anchor_frame_idx", 0⟩, ⟨"anchor_tile_col", 0⟩, ⟨"anchor_tile_row", 0⟩, ⟨"angle_delta_uv", 0⟩, ⟨"angle_delta_y", 0⟩, ⟨"apply_grain", 0⟩, ⟨"ar_coeff_lag", 0⟩, ⟨"ar_coeff_shift_minus_6", 0⟩, ⟨"ar_coeffs_cb_plus_128", 1⟩, ⟨"ar_coeffs_cr_plus_128", 1⟩, ⟨"ar_coeffs_y_plus_128", 1⟩, ⟨"base_q_idx", 0⟩, ⟨"buffer_delay_length_minus_1", 0⟩, ⟨"buffer_removal_time", 1⟩, ⟨"buffer_removal_time_length_minus_1", 0⟩, ⟨"buffer_removal_time_present_flag", 0⟩, ⟨"byte", 0⟩, ⟨"cb_luma_mult", 0⟩, ⟨"cb_mult", 0⟩, ⟨"cb_offset", 0⟩, ⟨"cdef_bits", 0⟩, ⟨"cdef_damping_minus_3", 0⟩, ⟨"cdef_idx", 2⟩, ⟨"cdef_uv_pri_strength", 1⟩, ⟨"cdef_uv_sec_strength", 1⟩, ⟨"cdef_y_pri_strength", 1⟩, ⟨"cdef_y_sec_strength", 1⟩, ⟨"cfl_alpha_signs", 0⟩, ⟨"cfl_alpha_u", 0⟩, ⟨"cfl_alpha_v", 0⟩, ⟨"chroma_sample_position", 0⟩, ⟨"chroma_scaling_from_luma", 0⟩, ⟨"clip_to_restricted_range", 0⟩, ⟨"cnt_dropped_flag", 0⟩, ⟨"coded_denom", 0⟩, ⟨"coded_tile_data", 0⟩, ⟨"coeff_base", 0⟩, ⟨"coeff_base_eob", 0⟩, ⟨"coeff_br", 0⟩, ⟨"color_description_present_flag", 0⟩, ⟨"color_index_map_uv", 0⟩, ⟨"color_index_map_y", 0⟩, ⟨"color_primaries", 0⟩, ⟨"color_range", 0⟩, ⟨"comp_bwdref", 0⟩, ⟨"comp_bwdref_p1", 0⟩, ⟨"comp_group_idx", 0⟩, ⟨"comp_mode", 0⟩, ⟨"comp_ref", 0⟩, ⟨"comp_ref_p1", 0⟩, ⟨"comp_ref_p2", 0⟩, ⟨"comp_ref_type", 0⟩, ⟨"compound_idx", 0⟩, ⟨"compound_mode", 0⟩, ⟨"compound_type", 0⟩, ⟨"context_update_tile_id", 0⟩, ⟨"counting_type", 0⟩, ⟨"cr_luma_mult", 0⟩, ⟨"cr_mult", 0⟩, ⟨"cr_offset", 0⟩, ⟨"current_frame_id", 0⟩, ⟨"dc_sign", 0⟩, ⟨"decoder_buffer_delay", 1⟩, ⟨"decoder_model_info_present_flag", 0⟩, ⟨"decoder_model_present_for_this_op", 1⟩, ⟨"delta_coded", 0⟩, ⟨"delta_encode_palette_colors_v", 0⟩, ⟨"delta_frame_id_length_minus_2", 0⟩, ⟨"delta_frame_id_minus_1", 0⟩, ⟨"delta_lf_abs", 0⟩, ⟨"delta_lf_abs_bits", 0⟩, ⟨"delta_lf_multi", 0⟩, ⟨"delta_lf_present", 0⟩, ⟨"delta_lf_rem_bits", 0⟩, ⟨"delta_lf_res", 0⟩, ⟨"delta_lf_sign_bit", 0⟩, ⟨"delta_q", 0⟩, ⟨"delta_q_abs", 0⟩, ⟨"delta_q_abs_bits", 0⟩, ⟨"delta_q_present", 0⟩, ⟨"delta_q_rem_bits", 0⟩, ⟨"delta_q_res", 0⟩, ⟨"delta_q_sign_bit", 0⟩, ⟨"diff_uv_delta", 0⟩, ⟨"disable_cdf_update", 0⟩, ⟨"disable_frame_end_update_cdf", 0⟩, ⟨"discontinuity_flag", 0⟩, ⟨"display_frame_id", 0⟩, ⟨"done", 0⟩, ⟨"drl_mode", 0⟩, ⟨"enable_cdef", 0⟩, ⟨"enable_dual_filter", 0⟩, ⟨"enable_filter_intra", 0⟩, ⟨"enable_interintra_compound", 0⟩, ⟨"enable_intra_edge_filter", 0⟩, ⟨"enable_jnt_comp", 0⟩, ⟨"enable_masked_compound", 0⟩, ⟨"enable_order_hint", 0⟩, ⟨"enable_ref_frame_mvs", 0⟩, ⟨"enable_restoration", 0⟩, ⟨"enable_superres", 0⟩, ⟨"enable_warped_motion", 0⟩, ⟨"encoder_buffer_delay", 1⟩, ⟨"eob_extra", 0⟩, ⟨"eob_extra_bit", 0⟩, ⟨"eob_pt_1024", 0⟩, ⟨"eob_pt_128", 0⟩, ⟨"eob_pt_16", 0⟩, ⟨"eob_pt_256", 0⟩, ⟨"eob_pt_32", 0⟩, ⟨"eob_pt_512", 0⟩, ⟨"eob_pt_64", 0⟩, ⟨"equal_picture_interval", 0⟩, ⟨"error_resilient_mode", 0⟩, ⟨"extension_header_reserved_3bits", 0⟩, ⟨"extra_bit", 0⟩, ⟨"feature_enabled", 0⟩, ⟨"feature_value", 0⟩, ⟨"film_grain_params_present", 0⟩, ⟨"film_grain_params_ref_idx", 0⟩, ⟨"filter_intra_mode", 0⟩, ⟨"force_integer_mv", 0⟩, ⟨"found_ref", 0⟩, ⟨"frame_height_bits_minus_1", 0⟩, ⟨"frame_height_minus_1", 0⟩, ⟨"frame_id_numbers_present_flag", 0⟩, ⟨"frame_presentation_time", 0⟩, ⟨"frame_presentation_time_length_minus_1", 0⟩, ⟨"frame_refs_short_signaling", 0⟩, ⟨"frame_size_override_flag", 0⟩, ⟨"frame_to_show_map_idx", 0⟩, ⟨"frame_type", 0⟩, ⟨"frame_unit_size", 0⟩, ⟨"frame_width_bits_minus_1", 0⟩, ⟨"frame_width_minus_1", 0⟩, ⟨"full_timestamp_flag", 0⟩, ⟨"gm_params", 2⟩, ⟨"gold_frame_idx", 0⟩, ⟨"golomb_data_bit", 0⟩, ⟨"golomb_length_bit", 0⟩, ⟨"grain_scale_shift", 0⟩, ⟨"grain_scaling_minus_8", 0⟩, ⟨"grain_seed", 0⟩, ⟨"has_palette_uv", 0⟩, ⟨"has_palette_y", 0⟩, ⟨"height_in_sbs_minus_1", 0⟩, ⟨"high_bitdepth", 0⟩, ⟨"hours_flag", 0⟩, ⟨"hours_value", 0⟩, ⟨"increment_tile_cols_log2", 0⟩, ⟨"increment_tile_rows_log2", 0⟩, ⟨"initial_display_delay_minus_1", 1⟩, ⟨"initial_display_delay_present_flag", 0⟩, ⟨"initial_display_delay_present_for_this_op", 1⟩, ⟨"inter_tx_type", 0⟩, ⟨"interintra", 0⟩, ⟨"interintra_mode", 0⟩, ⟨"interp_filter", 1⟩, ⟨"interpolation_filter", 0⟩, ⟨"intra_frame_y_mode", 0⟩, ⟨"intra_tx_type", 0⟩, ⟨"is_filter_switchable", 0⟩, ⟨"is_global", 0⟩, ⟨"is_inter", 0⟩, ⟨"is_motion_mode_switchable", 0⟩, ⟨"is_rot_zoom", 0⟩, ⟨"is_translation", 0⟩, ⟨"itu_t_t35_country_code", 0⟩, ⟨"itu_t_t35_country_code_extension_byte", 0⟩, ⟨"itu_t_t35_payload_bytes", 0⟩, ⟨"last_frame_idx", 0⟩, ⟨"leb128_byte", 0⟩, ⟨"loop_filter_delta_enabled", 0⟩, ⟨"loop_filter_delta_update", 0⟩, ⟨"loop_filter_level", 1⟩, ⟨"loop_filter_mode_deltas", 1⟩, ⟨"loop_filter_ref_deltas", 1⟩, ⟨"loop_filter_sharpness", 0⟩, ⟨"low_delay_mode_flag", 1⟩, ⟨"lr_sgr_set", 0⟩, ⟨"lr_type", 0⟩, ⟨"lr_unit_extra_shift", 0⟩, ⟨"lr_unit_shift", 0⟩, ⟨"lr_uv_shift", 0⟩, ⟨"luminance_max", 0⟩, ⟨"luminance_min", 0⟩, ⟨"mask_type", 0⟩, ⟨"matrix_coefficients", 0⟩, ⟨"max_cll", 0⟩, ⟨"max_fall", 0⟩, ⟨"max_frame_height_minus_1", 0⟩, ⟨"max_frame_width_minus_1", 0⟩, ⟨"metadata_type", 0⟩, ⟨"minutes_flag", 0⟩, ⟨"minutes_value", 0⟩, ⟨"mono_chrome", 0⟩, ⟨"motion_mode", 0⟩, ⟨"mv_bit", 0⟩, ⟨"mv_class", 0⟩, ⟨"mv_class0_bit", 0⟩, ⟨"mv_class0_fr", 0⟩, ⟨"mv_class0_hp", 0⟩, ⟨"mv_fr", 0⟩, ⟨"mv_hp", 0⟩, ⟨"mv_joint", 0⟩, ⟨"mv_sign", 0⟩, ⟨"n_frames", 0⟩, ⟨"new_mv", 0⟩, ⟨"num_cb_points", 0⟩, ⟨"num_cr_points", 0⟩, ⟨"num_ticks_per_picture_minus_1", 0⟩, ⟨"num_units_in_decoding_tick", 0⟩, ⟨"num_units_in_display_tick", 0⟩, ⟨"num_y_points", 0⟩, ⟨"obu_extension_flag", 0⟩, ⟨"obu_forbidden_bit", 0⟩, ⟨"obu_has_size_field", 0⟩, ⟨"obu_length", 0⟩, ⟨"obu_padding_byte", 0⟩, ⟨"obu_padding_length", 0⟩, ⟨"obu_reserved_1bit", 0⟩, ⟨"obu_size", 0⟩, ⟨"obu_type", 0⟩, ⟨"operating_point_idc", 1⟩, ⟨"operating_points_cnt_minus_1", 0⟩, ⟨"order_hint", 0⟩, ⟨"order_hint_bits_minus_1", 0⟩, ⟨"output_frame_height_in_tiles_minus_1", 0⟩, ⟨"output_frame_width_in_tiles_minus_1", 0⟩, ⟨"overlap_flag", 0⟩, ⟨"palette_color_idx_uv", 0⟩, ⟨"palette_color_idx_y", 0⟩, ⟨"palette_colors_u", 1⟩, ⟨"palette_colors_v", 1⟩, ⟨"palette_colors_y", 1⟩, ⟨"palette_delta_sign_bit_v", 0⟩, ⟨"palette_delta_u", 0⟩, ⟨"palette_delta_v", 0⟩, ⟨"palette_delta_y", 0⟩, ⟨"palette_num_extra_bits_u", 0⟩, ⟨"palette_num_extra_bits_v", 0⟩, ⟨"palette_num_extra_bits_y", 0⟩, ⟨"palette_size_uv_minus_2", 0⟩, ⟨"palette_size_y_minus_2", 0⟩, ⟨"partition", 0⟩, ⟨"point_cb_scaling", 1⟩, ⟨"point_cb_value", 1⟩, ⟨"point_cr_scaling", 1⟩, ⟨"point_cr_value", 1⟩, ⟨"point_y_scaling", 1⟩, ⟨"point_y_value", 1⟩, ⟨"primary_chromaticity_x", 1⟩, ⟨"primary_chromaticity_y", 1⟩, ⟨"primary_ref_frame", 0⟩, ⟨"qm_u", 0⟩, ⟨"qm_v", 0⟩, ⟨"qm_y", 0⟩, ⟨"reduced_still_picture_header", 0⟩, ⟨"reduced_tx_set", 0⟩, ⟨"ref_frame_idx", 1⟩, ⟨"ref_mv", 0⟩, ⟨"ref_order_hint", 1⟩, ⟨"reference_select", 0⟩, ⟨"refresh_frame_flags", 0⟩, ⟨"render_and_frame_size_different", 0⟩, ⟨"render_height_minus_1", 0⟩, ⟨"render_width_minus_1", 0⟩, ⟨"restoration_type", 0⟩, ⟨"scalability_mode_idc", 0⟩, ⟨"scalability_structure_reserved_3bits", 0⟩, ⟨"seconds_flag", 0⟩, ⟨"seconds_value", 0⟩, ⟨"seg_id_predicted", 0⟩, ⟨"segment_id", 0⟩, ⟨"segmentation_enabled", 0⟩, ⟨"segmentation_temporal_update", 0⟩, ⟨"segmentation_update_data", 0⟩, ⟨"segmentation_update_map", 0⟩, ⟨"separate_uv_delta_q", 0⟩, ⟨"seq_choose_integer_mv", 0⟩, ⟨"seq_choose_screen_content_tools", 0⟩, ⟨"seq_force_integer_mv", 0⟩, ⟨"seq_force_screen_content_tools", 0⟩, ⟨"seq_level_idx", 1⟩, ⟨"seq_profile", 0⟩, ⟨"seq_tier", 1⟩, ⟨"show_existing_frame", 0⟩, ⟨"show_frame", 0⟩, ⟨"showable_frame", 0⟩, ⟨"sign_bit", 0⟩, ⟨"single_ref_p1", 0⟩, ⟨"single_ref_p2", 0⟩, ⟨"single_ref_p3", 0⟩, ⟨"single_ref_p4", 0⟩, ⟨"single_ref_p5", 0⟩, ⟨"single_ref_p6", 0⟩, ⟨"skip", 0⟩, ⟨"skip_mode", 0⟩, ⟨"skip_mode_present", 0⟩, ⟨"spatial_id", 0⟩, ⟨"spatial_layer_description_present_flag", 0⟩, ⟨"spatial_layer_dimensions_present_flag", 0⟩, ⟨"spatial_layer_max_height", 1⟩, ⟨"spatial_layer_max_width", 1⟩, ⟨"spatial_layer_ref_id", 1⟩, ⟨"spatial_layers_cnt_minus_1", 0⟩, ⟨"split_or_horz", 0⟩, ⟨"split_or_vert", 0⟩, ⟨"still_picture", 0⟩, ⟨"subexp_bits", 0⟩, ⟨"subexp_bools", 0⟩, ⟨"subexp_final_bits", 0⟩, ⟨"subexp_more_bits", 0⟩, ⟨"subexp_more_bools", 0⟩, ⟨"subexp_unif_bools", 0⟩, ⟨"subsampling_x", 0⟩, ⟨"subsampling_y", 0⟩, ⟨"temporal_group_description_present_flag", 0⟩, ⟨"temporal_group_ref_cnt", 1⟩, ⟨"temporal_group_ref_pic_diff", 2⟩, ⟨"temporal_group_size", 0⟩, ⟨"temporal_group_spatial_switching_up_point_flag", 1⟩, ⟨"temporal_group_temporal_id", 1⟩, ⟨"temporal_group_temporal_switching_up_point_flag", 1⟩, ⟨"temporal_id", 0⟩, ⟨"temporal_unit_size", 0⟩, ⟨"tg_end", 0⟩, ⟨"tg_start", 0⟩, ⟨"tile_count_minus_1", 0⟩, ⟨"tile_data_size_minus_1", 0⟩, ⟨"tile_size_bytes_minus_1", 0⟩, ⟨"tile_size_minus_1", 0⟩, ⟨"tile_start_and_end_present_flag", 0⟩, ⟨"time_offset_length", 0⟩, ⟨"time_offset_value", 0⟩, ⟨"time_scale", 0⟩, ⟨"timing_info_present_flag", 0⟩, ⟨"trailing_one_bit", 0⟩, ⟨"trailing_zero_bit", 0⟩, ⟨"transfer_characteristics", 0⟩, ⟨"twelve_bit", 0⟩, ⟨"tx_depth", 0⟩, ⟨"tx_mode_select", 0⟩, ⟨"txfm_split", 0⟩, ⟨"uni_comp_ref", 0⟩, ⟨"uni_comp_ref_p1", 0⟩, ⟨"uni_comp_ref_p2", 0⟩, ⟨"uniform_tile_spacing_flag", 0⟩, ⟨"update_grain", 0⟩, ⟨"update_mode_delta", 0⟩, ⟨"update_ref_delta", 0⟩, ⟨"use_128x128_superblock", 0⟩, ⟨"use_filter_intra", 0⟩, ⟨"use_intrabc", 0⟩, ⟨"use_obmc", 0⟩, ⟨"use_palette_color_cache_u", 0⟩, ⟨"use_palette_color_cache_y", 0⟩, ⟨"use_ref_frame_mvs", 0⟩, ⟨"use_sgrproj", 0⟩, ⟨"use_superres", 0⟩, ⟨"use_wiener", 0⟩, ⟨"using_qmatrix", 0⟩, ⟨"uv_mode", 0⟩, ⟨"v", 0⟩, ⟨"value", 0⟩, ⟨"wedge_index", 0⟩, ⟨"wedge_interintra", 0⟩, ⟨"wedge_sign", 0⟩, ⟨"white_point_chromaticity_x", 0⟩, ⟨"white_point_chromaticity_y", 0⟩, ⟨"width_in_sbs_minus_1", 0⟩, ⟨"y_mode", 0⟩, ⟨"zero_bit", 0⟩, ⟨"zero_mv", 0⟩]
  given := [("obu_padding_length", 0), ("OperatingPointIdc", 0), ("RefFrameId", 0), ("RefOrderHint", 0), ("OrderHints", 0), ("Operating_Point", 0), ("Is_Delimited", 0), ("Is_Dropped", 0), ("Has_Sequence", 0), ("SeenFrameHeader", 0), ("Unit_Count", 0), ("Unit_Shown", 0), ("Unit_Has_Sequence", 0), ("Unit_Has_Header", 0), ("Unit_Begins", 0), ("Unit_Is_Known", 0), ("Is_Beginning", 0), ("Sequence_Number", 0), ("Frame_Sequence", 0), ("Stream_Has_Frame", 0), ("Has_New_Delay", 0), ("Unit_Layer_References", 0), ("Unit_Layer_Uses", 0), ("Unit_Layer_Coded", 0), ("Has_Layer_References", 0), ("Layer_Uses", 0), ("Unit_Temporal_Group", 0), ("Unit_Several_Times", 0), ("Unit_Enhancement", 0), ("Unit_Base_Alone", 0), ("Has_Temporal_Group", 0), ("Has_Several_Times", 0), ("Last_Spatial", 0), ("Layer_Shown", 0), ("Layer_Is_Last", 1), ("Has_Frame", 0), ("Has_Enhancement", 0), ("Has_Base_Alone", 0), ("Has_Change", 0), ("Frame_Extension", 0), ("Header_Number", 0), ("Frame_Units", 0), ("Unit_Frames", 0), ("Unit_Obus", 0), ("Is_Large_Scale", 0)] }

end Codecs.Av1
