-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 6.4 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 6.4. -/
def decode_tiles : Function where
  name := "decode_tiles"
  «section» := "6.4"
  parameters := ["sz"]
  body := [
    .assign (.name "tileCols") .is (.between .left (.num 1) (.name "tile_cols_log2")),
    .assign (.name "tileRows") .is (.between .left (.num 1) (.name "tile_rows_log2")),
    .step (.call "clear_above_context" []),
    .forLoop (.assign (.name "tileRow") .is (.num 0)) (.between .lt (.name "tileRow") (.name "tileRows")) (.step (.after (.name "tileRow") true))
      (.block [
        .forLoop (.assign (.name "tileCol") .is (.num 0)) (.between .lt (.name "tileCol") (.name "tileCols")) (.step (.after (.name "tileCol") true))
          (.block [
            .assign (.name "lastTile") .is (.between .and (.paren (.between .eq (.name "tileRow") (.between .minus (.name "tileRows") (.num 1)))) (.paren (.between .eq (.name "tileCol") (.between .minus (.name "tileCols") (.num 1))))),
            .branch (.name "lastTile")
              (.block [
                .assign (.name "tile_size") .is (.name "sz")])
              (.block [
                .read (.name "tile_size") (some (.call "f" [.num 32])),
                .assign (.name "sz") .minus (.between .plus (.name "tile_size") (.num 4))]),
            .assign (.name "MiRowStart") .is (.call "get_tile_offset" [.name "tileRow", .name "MiRows", .name "tile_rows_log2"]),
            .assign (.name "MiRowEnd") .is (.call "get_tile_offset" [.between .plus (.name "tileRow") (.num 1), .name "MiRows", .name "tile_rows_log2"]),
            .assign (.name "MiColStart") .is (.call "get_tile_offset" [.name "tileCol", .name "MiCols", .name "tile_cols_log2"]),
            .assign (.name "MiColEnd") .is (.call "get_tile_offset" [.between .plus (.name "tileCol") (.num 1), .name "MiCols", .name "tile_cols_log2"]),
            .step (.call "init_bool" [.name "tile_size"]),
            .step (.call "decode_tile" []),
            .step (.call "exit_bool" [])])])]

/-- Vp9 6.4.1. -/
def get_tile_offset : Function where
  name := "get_tile_offset"
  «section» := "6.4.1"
  parameters := ["tileNum", "mis", "tileSzLog2"]
  body := [
    .assign (.name "sbs") .is (.between .right (.paren (.between .plus (.name "mis") (.num 7))) (.num 3)),
    .assign (.name "offset") .is (.between .left (.paren (.between .right (.paren (.between .times (.name "tileNum") (.name "sbs"))) (.name "tileSzLog2"))) (.num 3)),
    .give (some (.call "Min" [.name "offset", .name "mis"]))]

/-- Vp9 6.4.2. -/
def decode_tile : Function where
  name := "decode_tile"
  «section» := "6.4.2"
  parameters := []
  body := [
    .forLoop (.assign (.name "r") .is (.name "MiRowStart")) (.between .lt (.name "r") (.name "MiRowEnd")) (.assign (.name "r") .plus (.num 8))
      (.block [
        .step (.call "clear_left_context" []),
        .forLoop (.assign (.name "c") .is (.name "MiColStart")) (.between .lt (.name "c") (.name "MiColEnd")) (.assign (.name "c") .plus (.num 8))
          (.step (.call "decode_partition" [.name "r", .name "c", .name "BLOCK_64X64"]))])]

/-- Vp9 6.4.3. -/
def decode_partition : Function where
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

/-- Vp9 6.4.4. -/
def decode_block : Function where
  name := "decode_block"
  «section» := "6.4.4"
  parameters := ["r", "c", "subsize"]
  body := [
    .assign (.name "MiRow") .is (.name "r"),
    .assign (.name "MiCol") .is (.name "c"),
    .assign (.name "MiSize") .is (.name "subsize"),
    .assign (.name "AvailU") .is (.between .gt (.name "r") (.num 0)),
    .assign (.name "AvailL") .is (.between .gt (.name "c") (.name "MiColStart")),
    .step (.call "mode_info" []),
    .assign (.name "EobTotal") .is (.num 0),
    .step (.call "residual" []),
    .branch (.between .and (.between .and (.name "is_inter") (.between .ge (.name "subsize") (.name "BLOCK_8X8"))) (.between .eq (.name "EobTotal") (.num 0)))
      (.block [
        .assign (.name "skip") .is (.num 1)]) .skip,
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.at (.name "num_8x8_blocks_high_lookup") (.name "subsize"))) (.step (.after (.name "y") true))
      (.forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.at (.name "num_8x8_blocks_wide_lookup") (.name "subsize"))) (.step (.after (.name "x") true))
        (.block [
          .assign (.at (.at (.name "Skips") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "skip"),
          .assign (.at (.at (.name "TxSizes") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "tx_size"),
          .assign (.at (.at (.name "MiSizes") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "MiSize"),
          .assign (.at (.at (.name "YModes") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "y_mode"),
          .assign (.at (.at (.name "SegmentIds") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "segment_id"),
          .forLoop (.assign (.name "refList") .is (.num 0)) (.between .lt (.name "refList") (.num 2)) (.step (.after (.name "refList") true))
            (.assign (.at (.at (.at (.name "RefFrames") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) (.name "refList")) .is (.at (.name "ref_frame") (.name "refList"))),
          .branch (.name "is_inter")
            (.block [
              .assign (.at (.at (.name "InterpFilters") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "interp_filter"),
              .forLoop (.assign (.name "refList") .is (.num 0)) (.between .lt (.name "refList") (.num 2)) (.step (.after (.name "refList") true))
                (.block [
                  .assign (.at (.at (.at (.name "Mvs") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) (.name "refList")) .is (.at (.at (.name "BlockMvs") (.name "refList")) (.num 3)),
                  .forLoop (.assign (.name "b") .is (.num 0)) (.between .lt (.name "b") (.num 4)) (.step (.after (.name "b") true))
                    (.assign (.at (.at (.at (.at (.name "SubMvs") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) (.name "refList")) (.name "b")) .is (.at (.at (.name "BlockMvs") (.name "refList")) (.name "b")))])])
            (.block [
              .forLoop (.assign (.name "b") .is (.num 0)) (.between .lt (.name "b") (.num 4)) (.step (.after (.name "b") true))
                (.assign (.at (.at (.at (.name "SubModes") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) (.name "b")) .is (.at (.name "sub_modes") (.name "b")))])]))]

/-- Vp9 6.4.5. -/
def mode_info : Function where
  name := "mode_info"
  «section» := "6.4.5"
  parameters := []
  body := [
    .branch (.name "FrameIsIntra")
      (.step (.call "intra_frame_mode_info" []))
      (.step (.call "inter_frame_mode_info" []))]

/-- Vp9 6.4.6. -/
def intra_frame_mode_info : Function where
  name := "intra_frame_mode_info"
  «section» := "6.4.6"
  parameters := []
  body := [
    .step (.call "intra_segment_id" []),
    .step (.call "read_skip" []),
    .step (.call "read_tx_size" [.num 1]),
    .assign (.at (.name "ref_frame") (.num 0)) .is (.name "INTRA_FRAME"),
    .assign (.at (.name "ref_frame") (.num 1)) .is (.name "NONE"),
    .assign (.name "is_inter") .is (.num 0),
    .branch (.between .ge (.name "MiSize") (.name "BLOCK_8X8"))
      (.block [
        .read (.name "default_intra_mode") (some (.call "S" [])),
        .assign (.name "y_mode") .is (.name "default_intra_mode"),
        .forLoop (.assign (.name "b") .is (.num 0)) (.between .lt (.name "b") (.num 4)) (.step (.after (.name "b") true))
          (.assign (.at (.name "sub_modes") (.name "b")) .is (.name "y_mode"))])
      (.block [
        .assign (.name "num4x4w") .is (.at (.name "num_4x4_blocks_wide_lookup") (.name "MiSize")),
        .assign (.name "num4x4h") .is (.at (.name "num_4x4_blocks_high_lookup") (.name "MiSize")),
        .forLoop (.assign (.name "idy") .is (.num 0)) (.between .lt (.name "idy") (.num 2)) (.assign (.name "idy") .plus (.name "num4x4h"))
          (.block [
            .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.num 2)) (.assign (.name "idx") .plus (.name "num4x4w"))
              (.block [
                .read (.name "default_intra_mode") (some (.call "S" [])),
                .forLoop (.assign (.name "y2") .is (.num 0)) (.between .lt (.name "y2") (.name "num4x4h")) (.step (.after (.name "y2") true))
                  (.forLoop (.assign (.name "x2") .is (.num 0)) (.between .lt (.name "x2") (.name "num4x4w")) (.step (.after (.name "x2") true))
                    (.assign (.at (.name "sub_modes") (.between .plus (.between .plus (.between .times (.paren (.between .plus (.name "idy") (.name "y2"))) (.num 2)) (.name "idx")) (.name "x2"))) .is (.name "default_intra_mode")))])]),
        .assign (.name "y_mode") .is (.name "default_intra_mode")]),
    .read (.name "default_uv_mode") (some (.call "S" [])),
    .assign (.name "uv_mode") .is (.name "default_uv_mode")]

/-- Vp9 6.4.7. -/
def intra_segment_id : Function where
  name := "intra_segment_id"
  «section» := "6.4.7"
  parameters := []
  body := [
    .branch (.between .and (.name "segmentation_enabled") (.name "segmentation_update_map"))
      (.read (.name "segment_id") (some (.call "S" [])))
      (.assign (.name "segment_id") .is (.num 0))]

/-- Vp9 6.4.8. -/
def read_skip : Function where
  name := "read_skip"
  «section» := "6.4.8"
  parameters := []
  body := [
    .branch (.call "seg_feature_active" [.name "SEG_LVL_SKIP"])
      (.block [
        .assign (.name "skip") .is (.num 1)])
      (.block [
        .read (.name "skip") (some (.call "S" []))])]

/-- Vp9 6.4.9. -/
def seg_feature_active : Function where
  name := "seg_feature_active"
  «section» := "6.4.9"
  parameters := ["feature"]
  body := [
    .give (some (.between .and (.name "segmentation_enabled") (.at (.at (.name "FeatureEnabled") (.name "segment_id")) (.name "feature"))))]

/-- Vp9 6.4.10. -/
def read_tx_size : Function where
  name := "read_tx_size"
  «section» := "6.4.10"
  parameters := ["allowSelect"]
  body := [
    .assign (.name "maxTxSize") .is (.at (.name "max_txsize_lookup") (.name "MiSize")),
    .branch (.between .and (.between .and (.name "allowSelect") (.between .eq (.name "tx_mode") (.name "TX_MODE_SELECT"))) (.between .ge (.name "MiSize") (.name "BLOCK_8X8")))
      (.read (.name "tx_size") (some (.call "S" [])))
      (.assign (.name "tx_size") .is (.call "Min" [.name "maxTxSize", .at (.name "tx_mode_to_biggest_tx_size") (.name "tx_mode")]))]

/-- Vp9 6.4.10. -/
def max_txsize_lookup : Table where
  name := "max_txsize_lookup"
  «section» := "6.4.10"
  sizes := [.name "BLOCK_SIZES"]
  values := .written (.list [.name "TX_4X4", .name "TX_4X4", .name "TX_4X4", .name "TX_8X8", .name "TX_8X8", .name "TX_8X8", .name "TX_16X16", .name "TX_16X16", .name "TX_16X16", .name "TX_32X32", .name "TX_32X32", .name "TX_32X32", .name "TX_32X32"])

/-- Vp9 6.4.11. -/
def inter_frame_mode_info : Function where
  name := "inter_frame_mode_info"
  «section» := "6.4.11"
  parameters := []
  body := [
    .assign (.at (.name "LeftRefFrame") (.num 0)) .is (.choice (.name "AvailL") (.at (.at (.at (.name "RefFrames") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.num 0)) (.name "INTRA_FRAME")),
    .assign (.at (.name "AboveRefFrame") (.num 0)) .is (.choice (.name "AvailU") (.at (.at (.at (.name "RefFrames") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.num 0)) (.name "INTRA_FRAME")),
    .assign (.at (.name "LeftRefFrame") (.num 1)) .is (.choice (.name "AvailL") (.at (.at (.at (.name "RefFrames") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.num 1)) (.name "NONE")),
    .assign (.at (.name "AboveRefFrame") (.num 1)) .is (.choice (.name "AvailU") (.at (.at (.at (.name "RefFrames") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.num 1)) (.name "NONE")),
    .assign (.name "LeftIntra") .is (.between .le (.at (.name "LeftRefFrame") (.num 0)) (.name "INTRA_FRAME")),
    .assign (.name "AboveIntra") .is (.between .le (.at (.name "AboveRefFrame") (.num 0)) (.name "INTRA_FRAME")),
    .assign (.name "LeftSingle") .is (.between .le (.at (.name "LeftRefFrame") (.num 1)) (.name "NONE")),
    .assign (.name "AboveSingle") .is (.between .le (.at (.name "AboveRefFrame") (.num 1)) (.name "NONE")),
    .step (.call "inter_segment_id" []),
    .step (.call "read_skip" []),
    .step (.call "read_is_inter" []),
    .step (.call "read_tx_size" [.between .or (.before .not (.name "skip")) (.before .not (.name "is_inter"))]),
    .branch (.name "is_inter")
      (.step (.call "inter_block_mode_info" []))
      (.step (.call "intra_block_mode_info" []))]

/-- Vp9 6.4.12. -/
def inter_segment_id : Function where
  name := "inter_segment_id"
  «section» := "6.4.12"
  parameters := []
  body := [
    .branch (.name "segmentation_enabled")
      (.block [
        .assign (.name "predictedSegmentId") .is (.call "get_segment_id" []),
        .branch (.name "segmentation_update_map")
          (.block [
            .branch (.name "segmentation_temporal_update")
              (.block [
                .read (.name "seg_id_predicted") (some (.call "S" [])),
                .branch (.name "seg_id_predicted")
                  (.assign (.name "segment_id") .is (.name "predictedSegmentId"))
                  (.read (.name "segment_id") (some (.call "S" []))),
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.at (.name "num_8x8_blocks_wide_lookup") (.name "MiSize"))) (.step (.after (.name "i") true))
                  (.assign (.at (.name "AboveSegPredContext") (.between .plus (.name "MiCol") (.name "i"))) .is (.name "seg_id_predicted")),
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.at (.name "num_8x8_blocks_high_lookup") (.name "MiSize"))) (.step (.after (.name "i") true))
                  (.assign (.at (.name "LeftSegPredContext") (.between .plus (.name "MiRow") (.name "i"))) .is (.name "seg_id_predicted"))])
              (.block [
                .read (.name "segment_id") (some (.call "S" []))])])
          (.block [
            .assign (.name "segment_id") .is (.name "predictedSegmentId")])])
      (.block [
        .assign (.name "segment_id") .is (.num 0)])]

/-- Vp9 6.4.13. -/
def read_is_inter : Function where
  name := "read_is_inter"
  «section» := "6.4.13"
  parameters := []
  body := [
    .branch (.call "seg_feature_active" [.name "SEG_LVL_REF_FRAME"])
      (.assign (.name "is_inter") .is (.between .ne (.at (.at (.name "FeatureData") (.name "segment_id")) (.name "SEG_LVL_REF_FRAME")) (.name "INTRA_FRAME")))
      (.read (.name "is_inter") (some (.call "S" [])))]

/-- Vp9 6.4.14. -/
def get_segment_id : Function where
  name := "get_segment_id"
  «section» := "6.4.14"
  parameters := []
  body := [
    .assign (.name "bw") .is (.at (.name "num_8x8_blocks_wide_lookup") (.name "MiSize")),
    .assign (.name "bh") .is (.at (.name "num_8x8_blocks_high_lookup") (.name "MiSize")),
    .assign (.name "xmis") .is (.call "Min" [.between .minus (.name "MiCols") (.name "MiCol"), .name "bw"]),
    .assign (.name "ymis") .is (.call "Min" [.between .minus (.name "MiRows") (.name "MiRow"), .name "bh"]),
    .assign (.name "seg") .is (.num 7),
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "ymis")) (.step (.after (.name "y") true))
      (.forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "xmis")) (.step (.after (.name "x") true))
        (.assign (.name "seg") .is (.call "Min" [.name "seg", .at (.at (.name "PrevSegmentIds") (.between .plus (.name "MiRow") (.name "y"))) (.between .plus (.name "MiCol") (.name "x"))]))),
    .give (some (.name "seg"))]

/-- Vp9 6.4.15. -/
def intra_block_mode_info : Function where
  name := "intra_block_mode_info"
  «section» := "6.4.15"
  parameters := []
  body := [
    .assign (.at (.name "ref_frame") (.num 0)) .is (.name "INTRA_FRAME"),
    .assign (.at (.name "ref_frame") (.num 1)) .is (.name "NONE"),
    .branch (.between .ge (.name "MiSize") (.name "BLOCK_8X8"))
      (.block [
        .read (.name "intra_mode") (some (.call "S" [])),
        .assign (.name "y_mode") .is (.name "intra_mode"),
        .forLoop (.assign (.name "b") .is (.num 0)) (.between .lt (.name "b") (.num 4)) (.step (.after (.name "b") true))
          (.assign (.at (.name "sub_modes") (.name "b")) .is (.name "y_mode"))])
      (.block [
        .assign (.name "num4x4w") .is (.at (.name "num_4x4_blocks_wide_lookup") (.name "MiSize")),
        .assign (.name "num4x4h") .is (.at (.name "num_4x4_blocks_high_lookup") (.name "MiSize")),
        .forLoop (.assign (.name "idy") .is (.num 0)) (.between .lt (.name "idy") (.num 2)) (.assign (.name "idy") .plus (.name "num4x4h"))
          (.block [
            .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.num 2)) (.assign (.name "idx") .plus (.name "num4x4w"))
              (.block [
                .read (.name "sub_intra_mode") (some (.call "S" [])),
                .forLoop (.assign (.name "y2") .is (.num 0)) (.between .lt (.name "y2") (.name "num4x4h")) (.step (.after (.name "y2") true))
                  (.forLoop (.assign (.name "x2") .is (.num 0)) (.between .lt (.name "x2") (.name "num4x4w")) (.step (.after (.name "x2") true))
                    (.assign (.at (.name "sub_modes") (.between .plus (.between .plus (.between .times (.paren (.between .plus (.name "idy") (.name "y2"))) (.num 2)) (.name "idx")) (.name "x2"))) .is (.name "sub_intra_mode")))])]),
        .assign (.name "y_mode") .is (.name "sub_intra_mode")]),
    .read (.name "uv_mode") (some (.call "S" []))]

/-- Vp9 6.4.16. -/
def inter_block_mode_info : Function where
  name := "inter_block_mode_info"
  «section» := "6.4.16"
  parameters := []
  body := [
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

/-- Vp9 6.4.17. -/
def read_ref_frames : Function where
  name := "read_ref_frames"
  «section» := "6.4.17"
  parameters := []
  body := [
    .branch (.call "seg_feature_active" [.name "SEG_LVL_REF_FRAME"])
      (.block [
        .assign (.at (.name "ref_frame") (.num 0)) .is (.at (.at (.name "FeatureData") (.name "segment_id")) (.name "SEG_LVL_REF_FRAME")),
        .assign (.at (.name "ref_frame") (.num 1)) .is (.name "NONE")])
      (.block [
        .branch (.between .eq (.name "reference_mode") (.name "REFERENCE_MODE_SELECT"))
          (.read (.name "comp_mode") (some (.call "S" [])))
          (.assign (.name "comp_mode") .is (.name "reference_mode")),
        .branch (.between .eq (.name "comp_mode") (.name "COMPOUND_REFERENCE"))
          (.block [
            .assign (.name "idx") .is (.at (.name "ref_frame_sign_bias") (.name "CompFixedRef")),
            .read (.name "comp_ref") (some (.call "S" [])),
            .assign (.at (.name "ref_frame") (.name "idx")) .is (.name "CompFixedRef"),
            .assign (.at (.name "ref_frame") (.before .not (.name "idx"))) .is (.at (.name "CompVarRef") (.name "comp_ref"))])
          (.block [
            .read (.name "single_ref_p1") (some (.call "S" [])),
            .branch (.name "single_ref_p1")
              (.block [
                .read (.name "single_ref_p2") (some (.call "S" [])),
                .assign (.at (.name "ref_frame") (.num 0)) .is (.choice (.name "single_ref_p2") (.name "ALTREF_FRAME") (.name "GOLDEN_FRAME"))])
              (.block [
                .assign (.at (.name "ref_frame") (.num 0)) .is (.name "LAST_FRAME")]),
            .assign (.at (.name "ref_frame") (.num 1)) .is (.name "NONE")])])]

/-- Vp9 6.4.18. -/
def assign_mv : Function where
  name := "assign_mv"
  «section» := "6.4.18"
  parameters := ["isCompound"]
  body := [
    .assign (.at (.name "Mv") (.num 1)) .is (.name "ZeroMv"),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .plus (.num 1) (.name "isCompound"))) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .eq (.name "y_mode") (.name "NEWMV"))
          (.step (.call "read_mv" [.name "i"]))
          (.branch (.between .eq (.name "y_mode") (.name "NEARESTMV"))
            (.assign (.at (.name "Mv") (.name "i")) .is (.at (.name "NearestMv") (.name "i")))
            (.branch (.between .eq (.name "y_mode") (.name "NEARMV"))
              (.assign (.at (.name "Mv") (.name "i")) .is (.at (.name "NearMv") (.name "i")))
              (.assign (.at (.name "Mv") (.name "i")) .is (.name "ZeroMv"))))])]

/-- Vp9 6.4.19. -/
def read_mv : Function where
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
    .assign (.at (.at (.name "Mv") (.name "ref")) (.num 1)) .is (.between .plus (.at (.at (.name "BestMv") (.name "ref")) (.num 1)) (.at (.name "diffMv") (.num 1)))]

/-- Vp9 6.4.20. -/
def read_mv_component : Function where
  name := "read_mv_component"
  «section» := "6.4.20"
  parameters := ["comp"]
  body := [
    .read (.name "mv_sign") (some (.call "S" [])),
    .read (.name "mv_class") (some (.call "S" [])),
    .branch (.between .eq (.name "mv_class") (.name "MV_CLASS_0"))
      (.block [
        .read (.name "mv_class0_bit") (some (.call "S" [])),
        .read (.name "mv_class0_fr") (some (.call "S" [])),
        .read (.name "mv_class0_hp") (some (.call "S" [])),
        .assign (.name "mag") .is (.between .plus (.paren (.between .bitOr (.between .bitOr (.paren (.between .left (.name "mv_class0_bit") (.num 3))) (.paren (.between .left (.name "mv_class0_fr") (.num 1)))) (.name "mv_class0_hp"))) (.num 1))])
      (.block [
        .assign (.name "d") .is (.num 0),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "mv_class")) (.step (.after (.name "i") true))
          (.block [
            .read (.name "mv_bit") (some (.call "S" [])),
            .assign (.name "d") .bitOr (.between .left (.name "mv_bit") (.name "i"))]),
        .assign (.name "mag") .is (.between .left (.name "CLASS0_SIZE") (.paren (.between .plus (.name "mv_class") (.num 2)))),
        .read (.name "mv_fr") (some (.call "S" [])),
        .read (.name "mv_hp") (some (.call "S" [])),
        .assign (.name "mag") .plus (.between .plus (.paren (.between .bitOr (.between .bitOr (.paren (.between .left (.name "d") (.num 3))) (.paren (.between .left (.name "mv_fr") (.num 1)))) (.name "mv_hp"))) (.num 1))]),
    .give (some (.choice (.name "mv_sign") (.before .minus (.name "mag")) (.name "mag")))]

/-- Vp9 6.4.21. -/
def residual : Function where
  name := "residual"
  «section» := "6.4.21"
  parameters := []
  body := [
    .assign (.name "bsize") .is (.choice (.between .lt (.name "MiSize") (.name "BLOCK_8X8")) (.name "BLOCK_8X8") (.name "MiSize")),
    .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.num 3)) (.step (.after (.name "plane") true))
      (.block [
        .assign (.name "txSz") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.call "get_uv_tx_size" []) (.name "tx_size")),
        .assign (.name "step") .is (.between .left (.num 1) (.name "txSz")),
        .assign (.name "planeSz") .is (.call "get_plane_block_size" [.name "bsize", .name "plane"]),
        .assign (.name "num4x4w") .is (.at (.name "num_4x4_blocks_wide_lookup") (.name "planeSz")),
        .assign (.name "num4x4h") .is (.at (.name "num_4x4_blocks_high_lookup") (.name "planeSz")),
        .assign (.name "subX") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_x") (.num 0)),
        .assign (.name "subY") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_y") (.num 0)),
        .assign (.name "baseX") .is (.paren (.between .right (.paren (.between .times (.name "MiCol") (.num 8))) (.name "subX"))),
        .assign (.name "baseY") .is (.paren (.between .right (.paren (.between .times (.name "MiRow") (.num 8))) (.name "subY"))),
        .branch (.name "is_inter")
          (.block [
            .branch (.between .lt (.name "MiSize") (.name "BLOCK_8X8"))
              (.block [
                .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "num4x4h")) (.step (.after (.name "y") true))
                  (.forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "num4x4w")) (.step (.after (.name "x") true))
                    (.step (.call "predict_inter" [.name "plane", .between .plus (.name "baseX") (.between .times (.num 4) (.name "x")), .between .plus (.name "baseY") (.between .times (.num 4) (.name "y")), .num 4, .num 4, .between .plus (.between .times (.name "y") (.name "num4x4w")) (.name "x")])))])
              (.block [
                .step (.call "predict_inter" [.name "plane", .name "baseX", .name "baseY", .between .times (.name "num4x4w") (.num 4), .between .times (.name "num4x4h") (.num 4), .num 0])])]) .skip,
        .assign (.name "maxx") .is (.between .right (.paren (.between .times (.name "MiCols") (.num 8))) (.name "subX")),
        .assign (.name "maxy") .is (.between .right (.paren (.between .times (.name "MiRows") (.num 8))) (.name "subY")),
        .assign (.name "blockIdx") .is (.num 0),
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "num4x4h")) (.assign (.name "y") .plus (.name "step"))
          (.block [
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "num4x4w")) (.assign (.name "x") .plus (.name "step"))
              (.block [
                .assign (.name "startX") .is (.between .plus (.name "baseX") (.between .times (.num 4) (.name "x"))),
                .assign (.name "startY") .is (.between .plus (.name "baseY") (.between .times (.num 4) (.name "y"))),
                .assign (.name "nonzero") .is (.num 0),
                .branch (.between .and (.between .lt (.name "startX") (.name "maxx")) (.between .lt (.name "startY") (.name "maxy")))
                  (.block [
                    .branch (.before .not (.name "is_inter"))
                      (.step (.call "predict_intra" [.name "plane", .name "startX", .name "startY", .between .or (.name "AvailL") (.between .gt (.name "x") (.num 0)), .between .or (.name "AvailU") (.between .gt (.name "y") (.num 0)), .between .lt (.between .plus (.name "x") (.name "step")) (.name "num4x4w"), .name "txSz", .name "blockIdx"])) .skip,
                    .branch (.before .not (.name "skip"))
                      (.block [
                        .assign (.name "nonzero") .is (.call "tokens" [.name "plane", .name "startX", .name "startY", .name "txSz", .name "blockIdx"]),
                        .step (.call "reconstruct" [.name "plane", .name "startX", .name "startY", .name "txSz"])]) .skip]) .skip,
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "step")) (.step (.after (.name "i") true))
                  (.block [
                    .assign (.at (.at (.name "AboveNonzeroContext") (.name "plane")) (.between .plus (.paren (.between .right (.name "startX") (.num 2))) (.name "i"))) .is (.name "nonzero"),
                    .assign (.at (.at (.name "LeftNonzeroContext") (.name "plane")) (.between .plus (.paren (.between .right (.name "startY") (.num 2))) (.name "i"))) .is (.name "nonzero")]),
                .step (.after (.name "blockIdx") true)])])])]

/-- Vp9 6.4.22. -/
def get_uv_tx_size : Function where
  name := "get_uv_tx_size"
  «section» := "6.4.22"
  parameters := []
  body := [
    .branch (.between .lt (.name "MiSize") (.name "BLOCK_8X8"))
      (.give (some (.name "TX_4X4"))) .skip,
    .give (some (.call "Min" [.name "tx_size", .at (.name "max_txsize_lookup") (.call "get_plane_block_size" [.name "MiSize", .num 1])]))]

/-- Vp9 6.4.23. -/
def get_plane_block_size : Function where
  name := "get_plane_block_size"
  «section» := "6.4.23"
  parameters := ["subsize", "plane"]
  body := [
    .assign (.name "subx") .is (.choice (.between .gt (.name "plane") (.num 0)) (.name "subsampling_x") (.num 0)),
    .assign (.name "suby") .is (.choice (.between .gt (.name "plane") (.num 0)) (.name "subsampling_y") (.num 0)),
    .give (some (.at (.at (.at (.name "ss_size_lookup") (.name "subsize")) (.name "subx")) (.name "suby")))]

/-- Vp9 6.4.23. -/
def ss_size_lookup : Table where
  name := "ss_size_lookup"
  «section» := "6.4.23"
  sizes := [.name "BLOCK_SIZES", .num 2, .num 2]
  values := .written (.list [.list [.list [.name "BLOCK_4X4", .name "BLOCK_INVALID"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID"]], .list [.list [.name "BLOCK_4X8", .name "BLOCK_4X4"], .list [.name "BLOCK_INVALID", .name "BLOCK_INVALID"]], .list [.list [.name "BLOCK_8X4", .name "BLOCK_INVALID"], .list [.name "BLOCK_4X4", .name "BLOCK_INVALID"]], .list [.list [.name "BLOCK_8X8", .name "BLOCK_8X4"], .list [.name "BLOCK_4X8", .name "BLOCK_4X4"]], .list [.list [.name "BLOCK_8X16", .name "BLOCK_8X8"], .list [.name "BLOCK_INVALID", .name "BLOCK_4X8"]], .list [.list [.name "BLOCK_16X8", .name "BLOCK_INVALID"], .list [.name "BLOCK_8X8", .name "BLOCK_8X4"]], .list [.list [.name "BLOCK_16X16", .name "BLOCK_16X8"], .list [.name "BLOCK_8X16", .name "BLOCK_8X8"]], .list [.list [.name "BLOCK_16X32", .name "BLOCK_16X16"], .list [.name "BLOCK_INVALID", .name "BLOCK_8X16"]], .list [.list [.name "BLOCK_32X16", .name "BLOCK_INVALID"], .list [.name "BLOCK_16X16", .name "BLOCK_16X8"]], .list [.list [.name "BLOCK_32X32", .name "BLOCK_32X16"], .list [.name "BLOCK_16X32", .name "BLOCK_16X16"]], .list [.list [.name "BLOCK_32X64", .name "BLOCK_32X32"], .list [.name "BLOCK_INVALID", .name "BLOCK_16X32"]], .list [.list [.name "BLOCK_64X32", .name "BLOCK_INVALID"], .list [.name "BLOCK_32X32", .name "BLOCK_32X16"]], .list [.list [.name "BLOCK_64X64", .name "BLOCK_64X32"], .list [.name "BLOCK_32X64", .name "BLOCK_32X32"]]])

/-- Vp9 6.4.24. -/
def tokens : Function where
  name := "tokens"
  «section» := "6.4.24"
  parameters := ["plane", "startX", "startY", "txSz", "blockIdx"]
  body := [
    .assign (.name "segEob") .is (.between .left (.num 16) (.paren (.between .left (.name "txSz") (.num 1)))),
    .assign (.name "scan") .is (.call "get_scan" [.name "plane", .name "txSz", .name "blockIdx"]),
    .assign (.name "checkEob") .is (.num 1),
    .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.name "segEob")) (.step (.after (.name "c") true))
      (.block [
        .assign (.name "pos") .is (.at (.name "scan") (.name "c")),
        .assign (.name "band") .is (.choice (.paren (.between .eq (.name "txSz") (.name "TX_4X4"))) (.at (.name "coefband_4x4") (.name "c")) (.at (.name "coefband_8x8plus") (.name "c"))),
        .branch (.name "checkEob")
          (.block [
            .read (.name "more_coefs") (some (.call "S" [])),
            .branch (.between .eq (.name "more_coefs") (.num 0))
              (.leave) .skip]) .skip,
        .read (.name "token") (some (.call "S" [])),
        .assign (.at (.name "TokenCache") (.name "pos")) .is (.at (.name "energy_class") (.name "token")),
        .branch (.between .eq (.name "token") (.name "ZERO_TOKEN"))
          (.block [
            .assign (.at (.name "Tokens") (.name "pos")) .is (.num 0),
            .assign (.name "checkEob") .is (.num 0)])
          (.block [
            .assign (.name "coef") .is (.call "read_coef" [.name "token"]),
            .read (.name "sign_bit") (some (.call "read_literal" [.num 1])),
            .assign (.at (.name "Tokens") (.name "pos")) .is (.choice (.name "sign_bit") (.before .minus (.name "coef")) (.name "coef")),
            .assign (.name "checkEob") .is (.num 1)])]),
    .assign (.name "nonzero") .is (.between .gt (.name "c") (.num 0)),
    .assign (.name "EobTotal") .plus (.name "nonzero"),
    .forLoop (.assign (.name "i") .is (.name "c")) (.between .lt (.name "i") (.name "segEob")) (.step (.after (.name "i") true))
      (.assign (.at (.name "Tokens") (.at (.name "scan") (.name "i"))) .is (.num 0)),
    .give (some (.name "nonzero"))]

/-- Vp9 6.4.25. -/
def get_scan : Function where
  name := "get_scan"
  «section» := "6.4.25"
  parameters := ["plane", "txSz", "blockIdx"]
  body := [
    .branch (.between .or (.between .gt (.name "plane") (.num 0)) (.between .eq (.name "txSz") (.name "TX_32X32")))
      (.block [
        .assign (.name "TxType") .is (.name "DCT_DCT")])
      (.branch (.between .eq (.name "txSz") (.name "TX_4X4"))
        (.block [
          .branch (.between .or (.name "Lossless") (.name "is_inter"))
            (.assign (.name "TxType") .is (.name "DCT_DCT"))
            (.assign (.name "TxType") .is (.at (.name "mode2txfm_map") (.choice (.between .lt (.name "MiSize") (.name "BLOCK_8X8")) (.at (.name "sub_modes") (.name "blockIdx")) (.name "y_mode"))))])
        (.block [
          .assign (.name "TxType") .is (.at (.name "mode2txfm_map") (.name "y_mode"))])),
    .branch (.between .eq (.name "txSz") (.name "TX_4X4"))
      (.block [
        .branch (.between .eq (.name "TxType") (.name "ADST_DCT"))
          (.assign (.name "scan") .is (.name "row_scan_4x4"))
          (.branch (.between .eq (.name "TxType") (.name "DCT_ADST"))
            (.assign (.name "scan") .is (.name "col_scan_4x4"))
            (.assign (.name "scan") .is (.name "default_scan_4x4")))])
      (.branch (.between .eq (.name "txSz") (.name "TX_8X8"))
        (.block [
          .branch (.between .eq (.name "TxType") (.name "ADST_DCT"))
            (.assign (.name "scan") .is (.name "row_scan_8x8"))
            (.branch (.between .eq (.name "TxType") (.name "DCT_ADST"))
              (.assign (.name "scan") .is (.name "col_scan_8x8"))
              (.assign (.name "scan") .is (.name "default_scan_8x8")))])
        (.branch (.between .eq (.name "txSz") (.name "TX_16X16"))
          (.block [
            .branch (.between .eq (.name "TxType") (.name "ADST_DCT"))
              (.assign (.name "scan") .is (.name "row_scan_16x16"))
              (.branch (.between .eq (.name "TxType") (.name "DCT_ADST"))
                (.assign (.name "scan") .is (.name "col_scan_16x16"))
                (.assign (.name "scan") .is (.name "default_scan_16x16")))])
          (.block [
            .assign (.name "scan") .is (.name "default_scan_32x32")]))),
    .give (some (.name "scan"))]

/-- Vp9 6.4.26. -/
def read_coef : Function where
  name := "read_coef"
  «section» := "6.4.26"
  parameters := ["token"]
  body := [
    .assign (.name "cat") .is (.at (.at (.name "extra_bits") (.name "token")) (.num 0)),
    .assign (.name "numExtra") .is (.at (.at (.name "extra_bits") (.name "token")) (.num 1)),
    .assign (.name "coef") .is (.at (.at (.name "extra_bits") (.name "token")) (.num 2)),
    .branch (.between .eq (.name "token") (.name "DCT_VAL_CATEGORY6"))
      (.block [
        .forLoop (.assign (.name "e") .is (.num 0)) (.between .lt (.name "e") (.between .minus (.name "BitDepth") (.num 8))) (.step (.after (.name "e") true))
          (.block [
            .read (.name "high_bit") (some (.call "read_bool" [.num 255])),
            .assign (.name "coef") .plus (.between .left (.name "high_bit") (.paren (.between .minus (.between .plus (.num 5) (.name "BitDepth")) (.name "e"))))])]) .skip,
    .forLoop (.assign (.name "e") .is (.num 0)) (.between .lt (.name "e") (.name "numExtra")) (.step (.after (.name "e") true))
      (.block [
        .read (.name "coef_bit") (some (.call "read_bool" [.at (.at (.name "cat_probs") (.name "cat")) (.name "e")])),
        .assign (.name "coef") .plus (.between .left (.name "coef_bit") (.paren (.between .minus (.between .minus (.name "numExtra") (.num 1)) (.name "e"))))]),
    .give (some (.name "coef"))]

/-- Vp9 6.4.26. -/
def extra_bits : Table where
  name := "extra_bits"
  «section» := "6.4.26"
  sizes := [.num 11, .num 3]
  values := .numbers [11, 3] 7 (0) [
    0x431c191850a4c204160c18704082810210000060000200000800000000]

/-- Vp9 6.4.26. -/
def cat_probs : Table where
  name := "cat_probs"
  «section» := "6.4.26"
  sizes := [.num 7, .num 14]
  values := .written (.list [.list [.num 0], .list [.num 159], .list [.num 165, .num 145], .list [.num 173, .num 148, .num 140], .list [.num 176, .num 155, .num 140, .num 135], .list [.num 180, .num 157, .num 141, .num 134, .num 130], .list [.num 254, .num 254, .num 254, .num 252, .num 249, .num 243, .num 230, .num 196, .num 177, .num 153, .num 140, .num 133, .num 130, .num 129]])

end Codecs.Vp9
