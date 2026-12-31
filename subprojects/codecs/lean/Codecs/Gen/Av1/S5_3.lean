-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 5.3 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 5.3.1. -/
def open_bitstream_unit : Function where
  name := "open_bitstream_unit"
  «section» := "5.3.1"
  parameters := ["sz"]
  body := [
    .step (.call "obu_header" []),
    .branch (.name "obu_has_size_field")
      (.block [
        .read (.name "obu_size") (some (.call "leb128" []))])
      (.block [
        .assign (.name "obu_size") .is (.between .minus (.between .minus (.name "sz") (.num 1)) (.name "obu_extension_flag"))]),
    .assign (.name "startPosition") .is (.call "get_position" []),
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

/-- Av1 5.3.2. -/
def obu_header : Function where
  name := "obu_header"
  «section» := "5.3.2"
  parameters := []
  body := [
    .read (.name "obu_forbidden_bit") (some (.call "f" [.num 1])),
    .read (.name "obu_type") (some (.call "f" [.num 4])),
    .read (.name "obu_extension_flag") (some (.call "f" [.num 1])),
    .read (.name "obu_has_size_field") (some (.call "f" [.num 1])),
    .read (.name "obu_reserved_1bit") (some (.call "f" [.num 1])),
    .branch (.between .eq (.name "obu_extension_flag") (.num 1))
      (.step (.call "obu_extension_header" [])) .skip]

/-- Av1 5.3.3. -/
def obu_extension_header : Function where
  name := "obu_extension_header"
  «section» := "5.3.3"
  parameters := []
  body := [
    .read (.name "temporal_id") (some (.call "f" [.num 3])),
    .read (.name "spatial_id") (some (.call "f" [.num 2])),
    .read (.name "extension_header_reserved_3bits") (some (.call "f" [.num 3]))]

/-- Av1 5.3.4. -/
def trailing_bits : Function where
  name := "trailing_bits"
  «section» := "5.3.4"
  parameters := ["nbBits"]
  body := [
    .read (.name "trailing_one_bit") (some (.call "f" [.num 1])),
    .step (.after (.name "nbBits") false),
    .whileLoop (.between .gt (.name "nbBits") (.num 0))
      (.block [
        .read (.name "trailing_zero_bit") (some (.call "f" [.num 1])),
        .step (.after (.name "nbBits") false)])]

/-- Av1 5.3.5. -/
def byte_alignment : Function where
  name := "byte_alignment"
  «section» := "5.3.5"
  parameters := []
  body := [
    .whileLoop (.between .bitAnd (.call "get_position" []) (.num 7))
      (.read (.name "zero_bit") (some (.call "f" [.num 1])))]

end Codecs.Av1
