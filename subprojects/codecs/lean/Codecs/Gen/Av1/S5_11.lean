-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 5.11 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 5.11.1. -/
def tile_group_obu : Function where
  name := "tile_group_obu"
  «section» := "5.11.1"
  parameters := ["sz"]
  body := [
    .assign (.name "NumTiles") .is (.between .times (.name "TileCols") (.name "TileRows")),
    .assign (.name "startBitPos") .is (.call "get_position" []),
    .assign (.name "tile_start_and_end_present_flag") .is (.num 0),
    .branch (.between .gt (.name "NumTiles") (.num 1))
      (.read (.name "tile_start_and_end_present_flag") (some (.call "f" [.num 1]))) .skip,
    .branch (.between .or (.between .eq (.name "NumTiles") (.num 1)) (.before .not (.name "tile_start_and_end_present_flag")))
      (.block [
        .assign (.name "tg_start") .is (.num 0),
        .assign (.name "tg_end") .is (.between .minus (.name "NumTiles") (.num 1))])
      (.block [
        .assign (.name "tileBits") .is (.between .plus (.name "TileColsLog2") (.name "TileRowsLog2")),
        .read (.name "tg_start") (some (.call "f" [.name "tileBits"])),
        .read (.name "tg_end") (some (.call "f" [.name "tileBits"]))]),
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

/-- Av1 5.11.2. -/
def decode_tile : Function where
  name := "decode_tile"
  «section» := "5.11.2"
  parameters := []
  body := [
    .step (.call "clear_above_context" []),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "FRAME_LF_COUNT")) (.step (.after (.name "i") true))
      (.assign (.at (.name "DeltaLF") (.name "i")) .is (.num 0)),
    .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.name "NumPlanes")) (.step (.after (.name "plane") true))
      (.block [
        .forLoop (.assign (.name "pass") .is (.num 0)) (.between .lt (.name "pass") (.num 2)) (.step (.after (.name "pass") true))
          (.block [
            .assign (.at (.at (.name "RefSgrXqd") (.name "plane")) (.name "pass")) .is (.at (.name "Sgrproj_Xqd_Mid") (.name "pass")),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "WIENER_COEFFS")) (.step (.after (.name "i") true))
              (.block [
                .assign (.at (.at (.at (.name "RefLrWiener") (.name "plane")) (.name "pass")) (.name "i")) .is (.at (.name "Wiener_Taps_Mid") (.name "i"))])])]),
    .assign (.name "sbSize") .is (.choice (.name "use_128x128_superblock") (.name "BLOCK_128X128") (.name "BLOCK_64X64")),
    .assign (.name "sbSize4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "sbSize")),
    .forLoop (.assign (.name "r") .is (.name "MiRowStart")) (.between .lt (.name "r") (.name "MiRowEnd")) (.assign (.name "r") .plus (.name "sbSize4"))
      (.block [
        .step (.call "clear_left_context" []),
        .forLoop (.assign (.name "c") .is (.name "MiColStart")) (.between .lt (.name "c") (.name "MiColEnd")) (.assign (.name "c") .plus (.name "sbSize4"))
          (.block [
            .assign (.name "ReadDeltas") .is (.name "delta_q_present"),
            .step (.call "clear_cdef" [.name "r", .name "c"]),
            .step (.call "clear_block_decoded_flags" [.name "r", .name "c", .name "sbSize4"]),
            .step (.call "read_lr" [.name "r", .name "c", .name "sbSize"]),
            .step (.call "decode_partition" [.name "r", .name "c", .name "sbSize"])])])]

/-- Av1 5.11.2. -/
def Wiener_Taps_Mid : Table where
  name := "Wiener_Taps_Mid"
  «section» := "5.11.2"
  sizes := [.num 3]
  values := .numbers [3] 5 (-7) [
    0x580a]

/-- Av1 5.11.2. -/
def Sgrproj_Xqd_Mid : Table where
  name := "Sgrproj_Xqd_Mid"
  «section» := "5.11.2"
  sizes := [.num 2]
  values := .numbers [2] 6 (-32) [
    0xfc0]

/-- Av1 5.11.3. -/
def clear_block_decoded_flags : Function where
  name := "clear_block_decoded_flags"
  «section» := "5.11.3"
  parameters := ["r", "c", "sbSize4"]
  body := [
    .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.name "NumPlanes")) (.step (.after (.name "plane") true))
      (.block [
        .assign (.name "subX") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_x") (.num 0)),
        .assign (.name "subY") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_y") (.num 0)),
        .assign (.name "sbWidth4") .is (.between .right (.paren (.between .minus (.name "MiColEnd") (.name "c"))) (.name "subX")),
        .assign (.name "sbHeight4") .is (.between .right (.paren (.between .minus (.name "MiRowEnd") (.name "r"))) (.name "subY")),
        .forLoop (.assign (.name "y") .is (.before .minus (.num 1))) (.between .le (.name "y") (.paren (.between .right (.name "sbSize4") (.name "subY")))) (.step (.after (.name "y") true))
          (.forLoop (.assign (.name "x") .is (.before .minus (.num 1))) (.between .le (.name "x") (.paren (.between .right (.name "sbSize4") (.name "subX")))) (.step (.after (.name "x") true))
            (.block [
              .branch (.between .and (.between .lt (.name "y") (.num 0)) (.between .lt (.name "x") (.name "sbWidth4")))
                (.assign (.at (.at (.at (.name "BlockDecoded") (.name "plane")) (.name "y")) (.name "x")) .is (.num 1))
                (.branch (.between .and (.between .lt (.name "x") (.num 0)) (.between .lt (.name "y") (.name "sbHeight4")))
                  (.assign (.at (.at (.at (.name "BlockDecoded") (.name "plane")) (.name "y")) (.name "x")) .is (.num 1))
                  (.assign (.at (.at (.at (.name "BlockDecoded") (.name "plane")) (.name "y")) (.name "x")) .is (.num 0)))])),
        .assign (.at (.at (.at (.name "BlockDecoded") (.name "plane")) (.between .right (.name "sbSize4") (.name "subY"))) (.before .minus (.num 1))) .is (.num 0)])]

/-- Av1 5.11.4. -/
def decode_partition : Function where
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

/-- Av1 5.11.5. -/
def decode_block : Function where
  name := "decode_block"
  «section» := "5.11.5"
  parameters := ["r", "c", "subSize"]
  body := [
    .assign (.name "MiRow") .is (.name "r"),
    .assign (.name "MiCol") .is (.name "c"),
    .assign (.name "MiSize") .is (.name "subSize"),
    .assign (.name "bw4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "subSize")),
    .assign (.name "bh4") .is (.at (.name "Num_4x4_Blocks_High") (.name "subSize")),
    .branch (.between .and (.between .and (.between .eq (.name "bh4") (.num 1)) (.name "subsampling_y")) (.between .eq (.paren (.between .bitAnd (.name "MiRow") (.num 1))) (.num 0)))
      (.assign (.name "HasChroma") .is (.num 0))
      (.branch (.between .and (.between .and (.between .eq (.name "bw4") (.num 1)) (.name "subsampling_x")) (.between .eq (.paren (.between .bitAnd (.name "MiCol") (.num 1))) (.num 0)))
        (.assign (.name "HasChroma") .is (.num 0))
        (.assign (.name "HasChroma") .is (.between .gt (.name "NumPlanes") (.num 1)))),
    .assign (.name "AvailU") .is (.call "is_inside" [.between .minus (.name "r") (.num 1), .name "c"]),
    .assign (.name "AvailL") .is (.call "is_inside" [.name "r", .between .minus (.name "c") (.num 1)]),
    .assign (.name "AvailUChroma") .is (.name "AvailU"),
    .assign (.name "AvailLChroma") .is (.name "AvailL"),
    .branch (.name "HasChroma")
      (.block [
        .branch (.between .and (.name "subsampling_y") (.between .eq (.name "bh4") (.num 1)))
          (.assign (.name "AvailUChroma") .is (.call "is_inside" [.between .minus (.name "r") (.num 2), .name "c"])) .skip,
        .branch (.between .and (.name "subsampling_x") (.between .eq (.name "bw4") (.num 1)))
          (.assign (.name "AvailLChroma") .is (.call "is_inside" [.name "r", .between .minus (.name "c") (.num 2)])) .skip])
      (.block [
        .assign (.name "AvailUChroma") .is (.num 0),
        .assign (.name "AvailLChroma") .is (.num 0)]),
    .step (.call "mode_info" []),
    .step (.call "palette_tokens" []),
    .step (.call "read_block_tx_size" []),
    .branch (.name "skip")
      (.step (.call "reset_block_context" [.name "bw4", .name "bh4"])) .skip,
    .assign (.name "isCompound") .is (.between .gt (.at (.name "RefFrame") (.num 1)) (.name "INTRA_FRAME")),
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "bh4")) (.step (.after (.name "y") true))
      (.block [
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "bw4")) (.step (.after (.name "x") true))
          (.block [
            .assign (.at (.at (.name "YModes") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "YMode"),
            .branch (.between .and (.between .eq (.at (.name "RefFrame") (.num 0)) (.name "INTRA_FRAME")) (.name "HasChroma"))
              (.assign (.at (.at (.name "UVModes") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "UVMode")) .skip,
            .forLoop (.assign (.name "refList") .is (.num 0)) (.between .lt (.name "refList") (.num 2)) (.step (.after (.name "refList") true))
              (.assign (.at (.at (.at (.name "RefFrames") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) (.name "refList")) .is (.at (.name "RefFrame") (.name "refList"))),
            .branch (.name "is_inter")
              (.block [
                .branch (.before .not (.name "use_intrabc"))
                  (.block [
                    .assign (.at (.at (.name "CompGroupIdxs") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "comp_group_idx"),
                    .assign (.at (.at (.name "CompoundIdxs") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "compound_idx")]) .skip,
                .forLoop (.assign (.name "dir") .is (.num 0)) (.between .lt (.name "dir") (.num 2)) (.step (.after (.name "dir") true))
                  (.block [
                    .assign (.at (.at (.at (.name "InterpFilters") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) (.name "dir")) .is (.at (.name "interp_filter") (.name "dir"))]),
                .forLoop (.assign (.name "refList") .is (.num 0)) (.between .lt (.name "refList") (.between .plus (.num 1) (.name "isCompound"))) (.step (.after (.name "refList") true))
                  (.block [
                    .assign (.at (.at (.at (.name "Mvs") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) (.name "refList")) .is (.at (.name "Mv") (.name "refList"))])]) .skip])]),
    .step (.call "compute_prediction" []),
    .step (.call "residual" []),
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "bh4")) (.step (.after (.name "y") true))
      (.block [
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "bw4")) (.step (.after (.name "x") true))
          (.block [
            .assign (.at (.at (.name "IsInters") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "is_inter"),
            .assign (.at (.at (.name "SkipModes") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "skip_mode"),
            .assign (.at (.at (.name "Skips") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "skip"),
            .assign (.at (.at (.name "TxSizes") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "TxSize"),
            .assign (.at (.at (.name "MiSizes") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "MiSize"),
            .assign (.at (.at (.name "SegmentIds") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "segment_id"),
            .assign (.at (.at (.at (.name "PaletteSizes") (.num 0)) (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "PaletteSizeY"),
            .assign (.at (.at (.at (.name "PaletteSizes") (.num 1)) (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) .is (.name "PaletteSizeUV"),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PaletteSizeY")) (.step (.after (.name "i") true))
              (.assign (.at (.at (.at (.at (.name "PaletteColors") (.num 0)) (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) (.name "i")) .is (.at (.name "palette_colors_y") (.name "i"))),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PaletteSizeUV")) (.step (.after (.name "i") true))
              (.assign (.at (.at (.at (.at (.name "PaletteColors") (.num 1)) (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) (.name "i")) .is (.at (.name "palette_colors_u") (.name "i"))),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "FRAME_LF_COUNT")) (.step (.after (.name "i") true))
              (.assign (.at (.at (.at (.name "DeltaLFs") (.between .plus (.name "r") (.name "y"))) (.between .plus (.name "c") (.name "x"))) (.name "i")) .is (.at (.name "DeltaLF") (.name "i")))])])]

/-- Av1 5.11.5. -/
def reset_block_context : Function where
  name := "reset_block_context"
  «section» := "5.11.5"
  parameters := ["bw4", "bh4"]
  body := [
    .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.between .plus (.num 1) (.between .times (.num 2) (.name "HasChroma")))) (.step (.after (.name "plane") true))
      (.block [
        .assign (.name "subX") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_x") (.num 0)),
        .assign (.name "subY") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_y") (.num 0)),
        .forLoop (.assign (.name "i") .is (.between .right (.name "MiCol") (.name "subX"))) (.between .lt (.name "i") (.paren (.between .right (.paren (.between .plus (.name "MiCol") (.name "bw4"))) (.name "subX")))) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.at (.name "AboveLevelContext") (.name "plane")) (.name "i")) .is (.num 0),
            .assign (.at (.at (.name "AboveDcContext") (.name "plane")) (.name "i")) .is (.num 0)]),
        .forLoop (.assign (.name "i") .is (.between .right (.name "MiRow") (.name "subY"))) (.between .lt (.name "i") (.paren (.between .right (.paren (.between .plus (.name "MiRow") (.name "bh4"))) (.name "subY")))) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.at (.name "LeftLevelContext") (.name "plane")) (.name "i")) .is (.num 0),
            .assign (.at (.at (.name "LeftDcContext") (.name "plane")) (.name "i")) .is (.num 0)])])]

/-- Av1 5.11.6. -/
def mode_info : Function where
  name := "mode_info"
  «section» := "5.11.6"
  parameters := []
  body := [
    .branch (.name "FrameIsIntra")
      (.step (.call "intra_frame_mode_info" []))
      (.step (.call "inter_frame_mode_info" []))]

/-- Av1 5.11.7. -/
def intra_frame_mode_info : Function where
  name := "intra_frame_mode_info"
  «section» := "5.11.7"
  parameters := []
  body := [
    .assign (.name "skip") .is (.num 0),
    .branch (.name "SegIdPreSkip")
      (.step (.call "intra_segment_id" [])) .skip,
    .assign (.name "skip_mode") .is (.num 0),
    .step (.call "read_skip" []),
    .branch (.before .not (.name "SegIdPreSkip"))
      (.step (.call "intra_segment_id" [])) .skip,
    .step (.call "read_cdef" []),
    .step (.call "read_delta_qindex" []),
    .step (.call "read_delta_lf" []),
    .assign (.name "ReadDeltas") .is (.num 0),
    .assign (.at (.name "RefFrame") (.num 0)) .is (.name "INTRA_FRAME"),
    .assign (.at (.name "RefFrame") (.num 1)) .is (.name "NONE"),
    .branch (.name "allow_intrabc")
      (.block [
        .read (.name "use_intrabc") (some (.call "S" []))])
      (.block [
        .assign (.name "use_intrabc") .is (.num 0)]),
    .branch (.name "use_intrabc")
      (.block [
        .assign (.name "is_inter") .is (.num 1),
        .assign (.name "YMode") .is (.name "DC_PRED"),
        .assign (.name "UVMode") .is (.name "DC_PRED"),
        .assign (.name "motion_mode") .is (.name "SIMPLE"),
        .assign (.name "compound_type") .is (.name "COMPOUND_AVERAGE"),
        .assign (.name "PaletteSizeY") .is (.num 0),
        .assign (.name "PaletteSizeUV") .is (.num 0),
        .assign (.at (.name "interp_filter") (.num 0)) .is (.name "BILINEAR"),
        .assign (.at (.name "interp_filter") (.num 1)) .is (.name "BILINEAR"),
        .step (.call "find_mv_stack" [.num 0]),
        .step (.call "assign_mv" [.num 0])])
      (.block [
        .assign (.name "is_inter") .is (.num 0),
        .read (.name "intra_frame_y_mode") (some (.call "S" [])),
        .assign (.name "YMode") .is (.name "intra_frame_y_mode"),
        .step (.call "intra_angle_info_y" []),
        .branch (.name "HasChroma")
          (.block [
            .read (.name "uv_mode") (some (.call "S" [])),
            .assign (.name "UVMode") .is (.name "uv_mode"),
            .branch (.between .eq (.name "UVMode") (.name "UV_CFL_PRED"))
              (.block [
                .step (.call "read_cfl_alphas" [])]) .skip,
            .step (.call "intra_angle_info_uv" [])]) .skip,
        .assign (.name "PaletteSizeY") .is (.num 0),
        .assign (.name "PaletteSizeUV") .is (.num 0),
        .branch (.between .and (.between .and (.between .and (.between .ge (.name "MiSize") (.name "BLOCK_8X8")) (.between .le (.at (.name "Block_Width") (.name "MiSize")) (.num 64))) (.between .le (.at (.name "Block_Height") (.name "MiSize")) (.num 64))) (.name "allow_screen_content_tools"))
          (.block [
            .step (.call "palette_mode_info" [])]) .skip,
        .step (.call "filter_intra_mode_info" [])])]

/-- Av1 5.11.8. -/
def intra_segment_id : Function where
  name := "intra_segment_id"
  «section» := "5.11.8"
  parameters := []
  body := [
    .branch (.name "segmentation_enabled")
      (.step (.call "read_segment_id" []))
      (.assign (.name "segment_id") .is (.num 0)),
    .assign (.name "Lossless") .is (.at (.name "LosslessArray") (.name "segment_id"))]

/-- Av1 5.11.9. -/
def read_segment_id : Function where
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
        .assign (.name "segment_id") .is (.call "neg_deinterleave" [.name "segment_id", .name "pred", .between .plus (.name "LastActiveSegId") (.num 1)])])]

/-- Av1 5.11.9. -/
def neg_deinterleave : Function where
  name := "neg_deinterleave"
  «section» := "5.11.9"
  parameters := ["diff", "ref", "max"]
  body := [
    .branch (.before .not (.name "ref"))
      (.give (some (.name "diff"))) .skip,
    .branch (.between .ge (.name "ref") (.paren (.between .minus (.name "max") (.num 1))))
      (.give (some (.between .minus (.between .minus (.name "max") (.name "diff")) (.num 1)))) .skip,
    .branch (.between .lt (.between .times (.num 2) (.name "ref")) (.name "max"))
      (.block [
        .branch (.between .le (.name "diff") (.between .times (.num 2) (.name "ref")))
          (.block [
            .branch (.between .bitAnd (.name "diff") (.num 1))
              (.give (some (.between .plus (.name "ref") (.paren (.between .right (.paren (.between .plus (.name "diff") (.num 1))) (.num 1))))))
              (.give (some (.between .minus (.name "ref") (.paren (.between .right (.name "diff") (.num 1))))))]) .skip,
        .give (some (.name "diff"))])
      (.block [
        .branch (.between .le (.name "diff") (.between .times (.num 2) (.paren (.between .minus (.between .minus (.name "max") (.name "ref")) (.num 1)))))
          (.block [
            .branch (.between .bitAnd (.name "diff") (.num 1))
              (.give (some (.between .plus (.name "ref") (.paren (.between .right (.paren (.between .plus (.name "diff") (.num 1))) (.num 1))))))
              (.give (some (.between .minus (.name "ref") (.paren (.between .right (.name "diff") (.num 1))))))]) .skip,
        .give (some (.between .minus (.name "max") (.paren (.between .plus (.name "diff") (.num 1)))))])]

/-- Av1 5.11.10. -/
def read_skip_mode : Function where
  name := "read_skip_mode"
  «section» := "5.11.10"
  parameters := []
  body := [
    .branch (.between .or (.between .or (.between .or (.between .or (.between .or (.call "seg_feature_active" [.name "SEG_LVL_SKIP"]) (.call "seg_feature_active" [.name "SEG_LVL_REF_FRAME"])) (.call "seg_feature_active" [.name "SEG_LVL_GLOBALMV"])) (.before .not (.name "skip_mode_present"))) (.between .lt (.at (.name "Block_Width") (.name "MiSize")) (.num 8))) (.between .lt (.at (.name "Block_Height") (.name "MiSize")) (.num 8)))
      (.block [
        .assign (.name "skip_mode") .is (.num 0)])
      (.block [
        .read (.name "skip_mode") (some (.call "S" []))])]

/-- Av1 5.11.11. -/
def read_skip : Function where
  name := "read_skip"
  «section» := "5.11.11"
  parameters := []
  body := [
    .branch (.between .and (.name "SegIdPreSkip") (.call "seg_feature_active" [.name "SEG_LVL_SKIP"]))
      (.block [
        .assign (.name "skip") .is (.num 1)])
      (.block [
        .read (.name "skip") (some (.call "S" []))])]

/-- Av1 5.11.12. -/
def read_delta_qindex : Function where
  name := "read_delta_qindex"
  «section» := "5.11.12"
  parameters := []
  body := [
    .assign (.name "sbSize") .is (.choice (.name "use_128x128_superblock") (.name "BLOCK_128X128") (.name "BLOCK_64X64")),
    .branch (.between .and (.between .eq (.name "MiSize") (.name "sbSize")) (.name "skip"))
      (.give none) .skip,
    .branch (.name "ReadDeltas")
      (.block [
        .read (.name "delta_q_abs") (some (.call "S" [])),
        .branch (.between .eq (.name "delta_q_abs") (.name "DELTA_Q_SMALL"))
          (.block [
            .read (.name "delta_q_rem_bits") (some (.call "L" [.num 3])),
            .step (.after (.name "delta_q_rem_bits") true),
            .read (.name "delta_q_abs_bits") (some (.call "L" [.name "delta_q_rem_bits"])),
            .assign (.name "delta_q_abs") .is (.between .plus (.between .plus (.name "delta_q_abs_bits") (.paren (.between .left (.num 1) (.name "delta_q_rem_bits")))) (.num 1))]) .skip,
        .branch (.name "delta_q_abs")
          (.block [
            .read (.name "delta_q_sign_bit") (some (.call "L" [.num 1])),
            .assign (.name "reducedDeltaQIndex") .is (.choice (.name "delta_q_sign_bit") (.before .minus (.name "delta_q_abs")) (.name "delta_q_abs")),
            .assign (.name "CurrentQIndex") .is (.call "Clip3" [.num 1, .num 255, .between .plus (.name "CurrentQIndex") (.paren (.between .left (.name "reducedDeltaQIndex") (.name "delta_q_res")))])]) .skip]) .skip]

/-- Av1 5.11.13. -/
def read_delta_lf : Function where
  name := "read_delta_lf"
  «section» := "5.11.13"
  parameters := []
  body := [
    .assign (.name "sbSize") .is (.choice (.name "use_128x128_superblock") (.name "BLOCK_128X128") (.name "BLOCK_64X64")),
    .branch (.between .and (.between .eq (.name "MiSize") (.name "sbSize")) (.name "skip"))
      (.give none) .skip,
    .branch (.between .and (.name "ReadDeltas") (.name "delta_lf_present"))
      (.block [
        .assign (.name "frameLfCount") .is (.num 1),
        .branch (.name "delta_lf_multi")
          (.block [
            .assign (.name "frameLfCount") .is (.choice (.paren (.between .gt (.name "NumPlanes") (.num 1))) (.name "FRAME_LF_COUNT") (.paren (.between .minus (.name "FRAME_LF_COUNT") (.num 2))))]) .skip,
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "frameLfCount")) (.step (.after (.name "i") true))
          (.block [
            .read (.name "delta_lf_abs") (some (.call "S" [])),
            .branch (.between .eq (.name "delta_lf_abs") (.name "DELTA_LF_SMALL"))
              (.block [
                .read (.name "delta_lf_rem_bits") (some (.call "L" [.num 3])),
                .assign (.name "n") .is (.between .plus (.name "delta_lf_rem_bits") (.num 1)),
                .read (.name "delta_lf_abs_bits") (some (.call "L" [.name "n"])),
                .assign (.name "deltaLfAbs") .is (.between .plus (.between .plus (.name "delta_lf_abs_bits") (.paren (.between .left (.num 1) (.name "n")))) (.num 1))])
              (.block [
                .assign (.name "deltaLfAbs") .is (.name "delta_lf_abs")]),
            .branch (.name "deltaLfAbs")
              (.block [
                .read (.name "delta_lf_sign_bit") (some (.call "L" [.num 1])),
                .assign (.name "reducedDeltaLfLevel") .is (.choice (.name "delta_lf_sign_bit") (.before .minus (.name "deltaLfAbs")) (.name "deltaLfAbs")),
                .assign (.at (.name "DeltaLF") (.name "i")) .is (.call "Clip3" [.before .minus (.name "MAX_LOOP_FILTER"), .name "MAX_LOOP_FILTER", .between .plus (.at (.name "DeltaLF") (.name "i")) (.paren (.between .left (.name "reducedDeltaLfLevel") (.name "delta_lf_res")))])]) .skip])]) .skip]

/-- Av1 5.11.14. -/
def seg_feature_active_idx : Function where
  name := "seg_feature_active_idx"
  «section» := "5.11.14"
  parameters := ["idx", "feature"]
  body := [
    .give (some (.between .and (.name "segmentation_enabled") (.at (.at (.name "FeatureEnabled") (.name "idx")) (.name "feature"))))]

/-- Av1 5.11.14. -/
def seg_feature_active : Function where
  name := "seg_feature_active"
  «section» := "5.11.14"
  parameters := ["feature"]
  body := [
    .give (some (.call "seg_feature_active_idx" [.name "segment_id", .name "feature"]))]

/-- Av1 5.11.15. -/
def read_tx_size : Function where
  name := "read_tx_size"
  «section» := "5.11.15"
  parameters := ["allowSelect"]
  body := [
    .branch (.name "Lossless")
      (.block [
        .assign (.name "TxSize") .is (.name "TX_4X4"),
        .give none]) .skip,
    .assign (.name "maxRectTxSize") .is (.at (.name "Max_Tx_Size_Rect") (.name "MiSize")),
    .assign (.name "maxTxDepth") .is (.at (.name "Max_Tx_Depth") (.name "MiSize")),
    .assign (.name "TxSize") .is (.name "maxRectTxSize"),
    .branch (.between .and (.between .and (.between .gt (.name "MiSize") (.name "BLOCK_4X4")) (.name "allowSelect")) (.between .eq (.name "TxMode") (.name "TX_MODE_SELECT")))
      (.block [
        .read (.name "tx_depth") (some (.call "S" [])),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "tx_depth")) (.step (.after (.name "i") true))
          (.assign (.name "TxSize") .is (.at (.name "Split_Tx_Size") (.name "TxSize")))]) .skip]

/-- Av1 5.11.15. -/
def Max_Tx_Depth : Table where
  name := "Max_Tx_Depth"
  «section» := "5.11.15"
  sizes := [.name "BLOCK_SIZES"]
  values := .numbers [22] 3 (0) [
    0x246d292491b692248]

/-- Av1 5.11.16. -/
def read_block_tx_size : Function where
  name := "read_block_tx_size"
  «section» := "5.11.16"
  parameters := []
  body := [
    .assign (.name "bw4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize")),
    .assign (.name "bh4") .is (.at (.name "Num_4x4_Blocks_High") (.name "MiSize")),
    .branch (.between .and (.between .and (.between .and (.between .and (.between .eq (.name "TxMode") (.name "TX_MODE_SELECT")) (.between .gt (.name "MiSize") (.name "BLOCK_4X4"))) (.name "is_inter")) (.before .not (.name "skip"))) (.before .not (.name "Lossless")))
      (.block [
        .assign (.name "maxTxSz") .is (.at (.name "Max_Tx_Size_Rect") (.name "MiSize")),
        .assign (.name "txW4") .is (.between .over (.at (.name "Tx_Width") (.name "maxTxSz")) (.name "MI_SIZE")),
        .assign (.name "txH4") .is (.between .over (.at (.name "Tx_Height") (.name "maxTxSz")) (.name "MI_SIZE")),
        .forLoop (.assign (.name "row") .is (.name "MiRow")) (.between .lt (.name "row") (.between .plus (.name "MiRow") (.name "bh4"))) (.assign (.name "row") .plus (.name "txH4"))
          (.forLoop (.assign (.name "col") .is (.name "MiCol")) (.between .lt (.name "col") (.between .plus (.name "MiCol") (.name "bw4"))) (.assign (.name "col") .plus (.name "txW4"))
            (.step (.call "read_var_tx_size" [.name "row", .name "col", .name "maxTxSz", .num 0])))])
      (.block [
        .step (.call "read_tx_size" [.between .or (.before .not (.name "skip")) (.before .not (.name "is_inter"))]),
        .forLoop (.assign (.name "row") .is (.name "MiRow")) (.between .lt (.name "row") (.between .plus (.name "MiRow") (.name "bh4"))) (.step (.after (.name "row") true))
          (.forLoop (.assign (.name "col") .is (.name "MiCol")) (.between .lt (.name "col") (.between .plus (.name "MiCol") (.name "bw4"))) (.step (.after (.name "col") true))
            (.assign (.at (.at (.name "InterTxSizes") (.name "row")) (.name "col")) .is (.name "TxSize")))])]

/-- Av1 5.11.17. -/
def read_var_tx_size : Function where
  name := "read_var_tx_size"
  «section» := "5.11.17"
  parameters := ["row", "col", "txSz", "depth"]
  body := [
    .branch (.between .or (.between .ge (.name "row") (.name "MiRows")) (.between .ge (.name "col") (.name "MiCols")))
      (.give none) .skip,
    .branch (.between .or (.between .eq (.name "txSz") (.name "TX_4X4")) (.between .eq (.name "depth") (.name "MAX_VARTX_DEPTH")))
      (.block [
        .assign (.name "txfm_split") .is (.num 0)])
      (.block [
        .read (.name "txfm_split") (some (.call "S" []))]),
    .assign (.name "w4") .is (.between .over (.at (.name "Tx_Width") (.name "txSz")) (.name "MI_SIZE")),
    .assign (.name "h4") .is (.between .over (.at (.name "Tx_Height") (.name "txSz")) (.name "MI_SIZE")),
    .branch (.name "txfm_split")
      (.block [
        .assign (.name "subTxSz") .is (.at (.name "Split_Tx_Size") (.name "txSz")),
        .assign (.name "stepW") .is (.between .over (.at (.name "Tx_Width") (.name "subTxSz")) (.name "MI_SIZE")),
        .assign (.name "stepH") .is (.between .over (.at (.name "Tx_Height") (.name "subTxSz")) (.name "MI_SIZE")),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h4")) (.assign (.name "i") .plus (.name "stepH"))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w4")) (.assign (.name "j") .plus (.name "stepW"))
            (.step (.call "read_var_tx_size" [.between .plus (.name "row") (.name "i"), .between .plus (.name "col") (.name "j"), .name "subTxSz", .between .plus (.name "depth") (.num 1)])))])
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h4")) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w4")) (.step (.after (.name "j") true))
            (.assign (.at (.at (.name "InterTxSizes") (.between .plus (.name "row") (.name "i"))) (.between .plus (.name "col") (.name "j"))) .is (.name "txSz"))),
        .assign (.name "TxSize") .is (.name "txSz")])]

/-- Av1 5.11.18. -/
def inter_frame_mode_info : Function where
  name := "inter_frame_mode_info"
  «section» := "5.11.18"
  parameters := []
  body := [
    .assign (.name "use_intrabc") .is (.num 0),
    .assign (.at (.name "LeftRefFrame") (.num 0)) .is (.choice (.name "AvailL") (.at (.at (.at (.name "RefFrames") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.num 0)) (.name "INTRA_FRAME")),
    .assign (.at (.name "AboveRefFrame") (.num 0)) .is (.choice (.name "AvailU") (.at (.at (.at (.name "RefFrames") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.num 0)) (.name "INTRA_FRAME")),
    .assign (.at (.name "LeftRefFrame") (.num 1)) .is (.choice (.name "AvailL") (.at (.at (.at (.name "RefFrames") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.num 1)) (.name "NONE")),
    .assign (.at (.name "AboveRefFrame") (.num 1)) .is (.choice (.name "AvailU") (.at (.at (.at (.name "RefFrames") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.num 1)) (.name "NONE")),
    .assign (.name "LeftIntra") .is (.between .le (.at (.name "LeftRefFrame") (.num 0)) (.name "INTRA_FRAME")),
    .assign (.name "AboveIntra") .is (.between .le (.at (.name "AboveRefFrame") (.num 0)) (.name "INTRA_FRAME")),
    .assign (.name "LeftSingle") .is (.between .le (.at (.name "LeftRefFrame") (.num 1)) (.name "INTRA_FRAME")),
    .assign (.name "AboveSingle") .is (.between .le (.at (.name "AboveRefFrame") (.num 1)) (.name "INTRA_FRAME")),
    .assign (.name "skip") .is (.num 0),
    .step (.call "inter_segment_id" [.num 1]),
    .step (.call "read_skip_mode" []),
    .branch (.name "skip_mode")
      (.assign (.name "skip") .is (.num 1))
      (.step (.call "read_skip" [])),
    .branch (.before .not (.name "SegIdPreSkip"))
      (.step (.call "inter_segment_id" [.num 0])) .skip,
    .assign (.name "Lossless") .is (.at (.name "LosslessArray") (.name "segment_id")),
    .step (.call "read_cdef" []),
    .step (.call "read_delta_qindex" []),
    .step (.call "read_delta_lf" []),
    .assign (.name "ReadDeltas") .is (.num 0),
    .step (.call "read_is_inter" []),
    .branch (.name "is_inter")
      (.step (.call "inter_block_mode_info" []))
      (.step (.call "intra_block_mode_info" []))]

/-- Av1 5.11.19. -/
def inter_segment_id : Function where
  name := "inter_segment_id"
  «section» := "5.11.19"
  parameters := ["preSkip"]
  body := [
    .branch (.name "segmentation_enabled")
      (.block [
        .assign (.name "predictedSegmentId") .is (.call "get_segment_id" []),
        .branch (.name "segmentation_update_map")
          (.block [
            .branch (.between .and (.name "preSkip") (.before .not (.name "SegIdPreSkip")))
              (.block [
                .assign (.name "segment_id") .is (.num 0),
                .give none]) .skip,
            .branch (.before .not (.name "preSkip"))
              (.block [
                .branch (.name "skip")
                  (.block [
                    .assign (.name "seg_id_predicted") .is (.num 0),
                    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize"))) (.step (.after (.name "i") true))
                      (.assign (.at (.name "AboveSegPredContext") (.between .plus (.name "MiCol") (.name "i"))) .is (.name "seg_id_predicted")),
                    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.at (.name "Num_4x4_Blocks_High") (.name "MiSize"))) (.step (.after (.name "i") true))
                      (.assign (.at (.name "LeftSegPredContext") (.between .plus (.name "MiRow") (.name "i"))) .is (.name "seg_id_predicted")),
                    .step (.call "read_segment_id" []),
                    .give none]) .skip]) .skip,
            .branch (.between .eq (.name "segmentation_temporal_update") (.num 1))
              (.block [
                .read (.name "seg_id_predicted") (some (.call "S" [])),
                .branch (.name "seg_id_predicted")
                  (.assign (.name "segment_id") .is (.name "predictedSegmentId"))
                  (.step (.call "read_segment_id" [])),
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize"))) (.step (.after (.name "i") true))
                  (.assign (.at (.name "AboveSegPredContext") (.between .plus (.name "MiCol") (.name "i"))) .is (.name "seg_id_predicted")),
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.at (.name "Num_4x4_Blocks_High") (.name "MiSize"))) (.step (.after (.name "i") true))
                  (.assign (.at (.name "LeftSegPredContext") (.between .plus (.name "MiRow") (.name "i"))) .is (.name "seg_id_predicted"))])
              (.block [
                .step (.call "read_segment_id" [])])])
          (.block [
            .assign (.name "segment_id") .is (.name "predictedSegmentId")])])
      (.block [
        .assign (.name "segment_id") .is (.num 0)])]

/-- Av1 5.11.20. -/
def read_is_inter : Function where
  name := "read_is_inter"
  «section» := "5.11.20"
  parameters := []
  body := [
    .branch (.name "skip_mode")
      (.block [
        .assign (.name "is_inter") .is (.num 1)])
      (.branch (.call "seg_feature_active" [.name "SEG_LVL_REF_FRAME"])
        (.block [
          .assign (.name "is_inter") .is (.between .ne (.at (.at (.name "FeatureData") (.name "segment_id")) (.name "SEG_LVL_REF_FRAME")) (.name "INTRA_FRAME"))])
        (.branch (.call "seg_feature_active" [.name "SEG_LVL_GLOBALMV"])
          (.block [
            .assign (.name "is_inter") .is (.num 1)])
          (.block [
            .read (.name "is_inter") (some (.call "S" []))])))]

/-- Av1 5.11.21. -/
def get_segment_id : Function where
  name := "get_segment_id"
  «section» := "5.11.21"
  parameters := []
  body := [
    .assign (.name "bw4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize")),
    .assign (.name "bh4") .is (.at (.name "Num_4x4_Blocks_High") (.name "MiSize")),
    .assign (.name "xMis") .is (.call "Min" [.between .minus (.name "MiCols") (.name "MiCol"), .name "bw4"]),
    .assign (.name "yMis") .is (.call "Min" [.between .minus (.name "MiRows") (.name "MiRow"), .name "bh4"]),
    .assign (.name "seg") .is (.num 7),
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "yMis")) (.step (.after (.name "y") true))
      (.forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "xMis")) (.step (.after (.name "x") true))
        (.assign (.name "seg") .is (.call "Min" [.name "seg", .at (.at (.name "PrevSegmentIds") (.between .plus (.name "MiRow") (.name "y"))) (.between .plus (.name "MiCol") (.name "x"))]))),
    .give (some (.name "seg"))]

/-- Av1 5.11.22. -/
def intra_block_mode_info : Function where
  name := "intra_block_mode_info"
  «section» := "5.11.22"
  parameters := []
  body := [
    .assign (.at (.name "RefFrame") (.num 0)) .is (.name "INTRA_FRAME"),
    .assign (.at (.name "RefFrame") (.num 1)) .is (.name "NONE"),
    .read (.name "y_mode") (some (.call "S" [])),
    .assign (.name "YMode") .is (.name "y_mode"),
    .step (.call "intra_angle_info_y" []),
    .branch (.name "HasChroma")
      (.block [
        .read (.name "uv_mode") (some (.call "S" [])),
        .assign (.name "UVMode") .is (.name "uv_mode"),
        .branch (.between .eq (.name "UVMode") (.name "UV_CFL_PRED"))
          (.block [
            .step (.call "read_cfl_alphas" [])]) .skip,
        .step (.call "intra_angle_info_uv" [])]) .skip,
    .assign (.name "PaletteSizeY") .is (.num 0),
    .assign (.name "PaletteSizeUV") .is (.num 0),
    .branch (.between .and (.between .and (.between .and (.between .ge (.name "MiSize") (.name "BLOCK_8X8")) (.between .le (.at (.name "Block_Width") (.name "MiSize")) (.num 64))) (.between .le (.at (.name "Block_Height") (.name "MiSize")) (.num 64))) (.name "allow_screen_content_tools"))
      (.step (.call "palette_mode_info" [])) .skip,
    .step (.call "filter_intra_mode_info" [])]

/-- Av1 5.11.23. -/
def inter_block_mode_info : Function where
  name := "inter_block_mode_info"
  «section» := "5.11.23"
  parameters := []
  body := [
    .assign (.name "PaletteSizeY") .is (.num 0),
    .assign (.name "PaletteSizeUV") .is (.num 0),
    .step (.call "read_ref_frames" []),
    .assign (.name "isCompound") .is (.between .gt (.at (.name "RefFrame") (.num 1)) (.name "INTRA_FRAME")),
    .step (.call "find_mv_stack" [.name "isCompound"]),
    .branch (.name "skip_mode")
      (.block [
        .assign (.name "YMode") .is (.name "NEAREST_NEARESTMV")])
      (.branch (.between .or (.call "seg_feature_active" [.name "SEG_LVL_SKIP"]) (.call "seg_feature_active" [.name "SEG_LVL_GLOBALMV"]))
        (.block [
          .assign (.name "YMode") .is (.name "GLOBALMV")])
        (.branch (.name "isCompound")
          (.block [
            .read (.name "compound_mode") (some (.call "S" [])),
            .assign (.name "YMode") .is (.between .plus (.name "NEAREST_NEARESTMV") (.name "compound_mode"))])
          (.block [
            .read (.name "new_mv") (some (.call "S" [])),
            .branch (.between .eq (.name "new_mv") (.num 0))
              (.block [
                .assign (.name "YMode") .is (.name "NEWMV")])
              (.block [
                .read (.name "zero_mv") (some (.call "S" [])),
                .branch (.between .eq (.name "zero_mv") (.num 0))
                  (.block [
                    .assign (.name "YMode") .is (.name "GLOBALMV")])
                  (.block [
                    .read (.name "ref_mv") (some (.call "S" [])),
                    .assign (.name "YMode") .is (.choice (.paren (.between .eq (.name "ref_mv") (.num 0))) (.name "NEARESTMV") (.name "NEARMV"))])])]))),
    .assign (.name "RefMvIdx") .is (.num 0),
    .branch (.between .or (.between .eq (.name "YMode") (.name "NEWMV")) (.between .eq (.name "YMode") (.name "NEW_NEWMV")))
      (.block [
        .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.num 2)) (.step (.after (.name "idx") true))
          (.block [
            .branch (.between .gt (.name "NumMvFound") (.between .plus (.name "idx") (.num 1)))
              (.block [
                .read (.name "drl_mode") (some (.call "S" [])),
                .branch (.between .eq (.name "drl_mode") (.num 0))
                  (.block [
                    .assign (.name "RefMvIdx") .is (.name "idx"),
                    .leave]) .skip,
                .assign (.name "RefMvIdx") .is (.between .plus (.name "idx") (.num 1))]) .skip])])
      (.branch (.call "has_nearmv" [])
        (.block [
          .assign (.name "RefMvIdx") .is (.num 1),
          .forLoop (.assign (.name "idx") .is (.num 1)) (.between .lt (.name "idx") (.num 3)) (.step (.after (.name "idx") true))
            (.block [
              .branch (.between .gt (.name "NumMvFound") (.between .plus (.name "idx") (.num 1)))
                (.block [
                  .read (.name "drl_mode") (some (.call "S" [])),
                  .branch (.between .eq (.name "drl_mode") (.num 0))
                    (.block [
                      .assign (.name "RefMvIdx") .is (.name "idx"),
                      .leave]) .skip,
                  .assign (.name "RefMvIdx") .is (.between .plus (.name "idx") (.num 1))]) .skip])]) .skip),
    .step (.call "assign_mv" [.name "isCompound"]),
    .step (.call "read_interintra_mode" [.name "isCompound"]),
    .step (.call "read_motion_mode" [.name "isCompound"]),
    .step (.call "read_compound_type" [.name "isCompound"]),
    .branch (.between .eq (.name "interpolation_filter") (.name "SWITCHABLE"))
      (.block [
        .forLoop (.assign (.name "dir") .is (.num 0)) (.between .lt (.name "dir") (.paren (.choice (.name "enable_dual_filter") (.num 2) (.num 1)))) (.step (.after (.name "dir") true))
          (.block [
            .branch (.call "needs_interp_filter" [])
              (.block [
                .read (.at (.name "interp_filter") (.name "dir")) (some (.call "S" []))])
              (.block [
                .assign (.at (.name "interp_filter") (.name "dir")) .is (.name "EIGHTTAP")])]),
        .branch (.before .not (.name "enable_dual_filter"))
          (.assign (.at (.name "interp_filter") (.num 1)) .is (.at (.name "interp_filter") (.num 0))) .skip])
      (.block [
        .forLoop (.assign (.name "dir") .is (.num 0)) (.between .lt (.name "dir") (.num 2)) (.step (.after (.name "dir") true))
          (.assign (.at (.name "interp_filter") (.name "dir")) .is (.name "interpolation_filter"))])]

/-- Av1 5.11.23. -/
def has_nearmv : Function where
  name := "has_nearmv"
  «section» := "5.11.23"
  parameters := []
  body := [
    .give (some (.paren (.between .or (.between .or (.between .or (.between .eq (.name "YMode") (.name "NEARMV")) (.between .eq (.name "YMode") (.name "NEAR_NEARMV"))) (.between .eq (.name "YMode") (.name "NEAR_NEWMV"))) (.between .eq (.name "YMode") (.name "NEW_NEARMV")))))]

/-- Av1 5.11.23. -/
def needs_interp_filter : Function where
  name := "needs_interp_filter"
  «section» := "5.11.23"
  parameters := []
  body := [
    .assign (.name "large") .is (.paren (.between .ge (.call "Min" [.at (.name "Block_Width") (.name "MiSize"), .at (.name "Block_Height") (.name "MiSize")]) (.num 8))),
    .branch (.between .or (.name "skip_mode") (.between .eq (.name "motion_mode") (.name "LOCALWARP")))
      (.block [
        .give (some (.num 0))])
      (.branch (.between .and (.name "large") (.between .eq (.name "YMode") (.name "GLOBALMV")))
        (.block [
          .give (some (.between .eq (.at (.name "GmType") (.at (.name "RefFrame") (.num 0))) (.name "TRANSLATION")))])
        (.branch (.between .and (.name "large") (.between .eq (.name "YMode") (.name "GLOBAL_GLOBALMV")))
          (.block [
            .give (some (.between .or (.between .eq (.at (.name "GmType") (.at (.name "RefFrame") (.num 0))) (.name "TRANSLATION")) (.between .eq (.at (.name "GmType") (.at (.name "RefFrame") (.num 1))) (.name "TRANSLATION"))))])
          (.block [
            .give (some (.num 1))])))]

/-- Av1 5.11.24. -/
def filter_intra_mode_info : Function where
  name := "filter_intra_mode_info"
  «section» := "5.11.24"
  parameters := []
  body := [
    .assign (.name "use_filter_intra") .is (.num 0),
    .branch (.between .and (.between .and (.between .and (.name "enable_filter_intra") (.between .eq (.name "YMode") (.name "DC_PRED"))) (.between .eq (.name "PaletteSizeY") (.num 0))) (.between .le (.call "Max" [.at (.name "Block_Width") (.name "MiSize"), .at (.name "Block_Height") (.name "MiSize")]) (.num 32)))
      (.block [
        .read (.name "use_filter_intra") (some (.call "S" [])),
        .branch (.name "use_filter_intra")
          (.block [
            .read (.name "filter_intra_mode") (some (.call "S" []))]) .skip]) .skip]

/-- Av1 5.11.25. -/
def read_ref_frames : Function where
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
                .assign (.at (.name "RefFrame") (.num 1)) .is (.name "NONE")])])))]

/-- Av1 5.11.26. -/
def assign_mv : Function where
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
            .assign (.at (.name "Mv") (.name "i")) .is (.at (.name "PredMv") (.name "i"))])])]

/-- Av1 5.11.27. -/
def read_motion_mode : Function where
  name := "read_motion_mode"
  «section» := "5.11.27"
  parameters := ["isCompound"]
  body := [
    .branch (.name "skip_mode")
      (.block [
        .assign (.name "motion_mode") .is (.name "SIMPLE"),
        .give none]) .skip,
    .branch (.before .not (.name "is_motion_mode_switchable"))
      (.block [
        .assign (.name "motion_mode") .is (.name "SIMPLE"),
        .give none]) .skip,
    .branch (.between .lt (.call "Min" [.at (.name "Block_Width") (.name "MiSize"), .at (.name "Block_Height") (.name "MiSize")]) (.num 8))
      (.block [
        .assign (.name "motion_mode") .is (.name "SIMPLE"),
        .give none]) .skip,
    .branch (.between .and (.before .not (.name "force_integer_mv")) (.paren (.between .or (.between .eq (.name "YMode") (.name "GLOBALMV")) (.between .eq (.name "YMode") (.name "GLOBAL_GLOBALMV")))))
      (.block [
        .branch (.between .gt (.at (.name "GmType") (.at (.name "RefFrame") (.num 0))) (.name "TRANSLATION"))
          (.block [
            .assign (.name "motion_mode") .is (.name "SIMPLE"),
            .give none]) .skip]) .skip,
    .branch (.between .or (.between .or (.name "isCompound") (.between .eq (.at (.name "RefFrame") (.num 1)) (.name "INTRA_FRAME"))) (.before .not (.call "has_overlappable_candidates" [])))
      (.block [
        .assign (.name "motion_mode") .is (.name "SIMPLE"),
        .give none]) .skip,
    .step (.call "find_warp_samples" []),
    .branch (.between .or (.between .or (.between .or (.name "force_integer_mv") (.between .eq (.name "NumSamples") (.num 0))) (.before .not (.name "allow_warped_motion"))) (.call "is_scaled" [.at (.name "RefFrame") (.num 0)]))
      (.block [
        .read (.name "use_obmc") (some (.call "S" [])),
        .assign (.name "motion_mode") .is (.choice (.name "use_obmc") (.name "OBMC") (.name "SIMPLE"))])
      (.block [
        .read (.name "motion_mode") (some (.call "S" []))])]

/-- Av1 5.11.27. -/
def is_scaled : Function where
  name := "is_scaled"
  «section» := "5.11.27"
  parameters := ["refFrame"]
  body := [
    .assign (.name "refIdx") .is (.at (.name "ref_frame_idx") (.between .minus (.name "refFrame") (.name "LAST_FRAME"))),
    .assign (.name "xScale") .is (.between .over (.paren (.between .plus (.paren (.between .left (.at (.name "RefUpscaledWidth") (.name "refIdx")) (.name "REF_SCALE_SHIFT"))) (.paren (.between .over (.name "FrameWidth") (.num 2))))) (.name "FrameWidth")),
    .assign (.name "yScale") .is (.between .over (.paren (.between .plus (.paren (.between .left (.at (.name "RefFrameHeight") (.name "refIdx")) (.name "REF_SCALE_SHIFT"))) (.paren (.between .over (.name "FrameHeight") (.num 2))))) (.name "FrameHeight")),
    .assign (.name "noScale") .is (.between .left (.num 1) (.name "REF_SCALE_SHIFT")),
    .give (some (.between .or (.between .ne (.name "xScale") (.name "noScale")) (.between .ne (.name "yScale") (.name "noScale"))))]

/-- Av1 5.11.28. -/
def read_interintra_mode : Function where
  name := "read_interintra_mode"
  «section» := "5.11.28"
  parameters := ["isCompound"]
  body := [
    .branch (.between .and (.between .and (.between .and (.between .and (.before .not (.name "skip_mode")) (.name "enable_interintra_compound")) (.before .not (.name "isCompound"))) (.between .ge (.name "MiSize") (.name "BLOCK_8X8"))) (.between .le (.name "MiSize") (.name "BLOCK_32X32")))
      (.block [
        .read (.name "interintra") (some (.call "S" [])),
        .branch (.name "interintra")
          (.block [
            .read (.name "interintra_mode") (some (.call "S" [])),
            .assign (.at (.name "RefFrame") (.num 1)) .is (.name "INTRA_FRAME"),
            .assign (.name "AngleDeltaY") .is (.num 0),
            .assign (.name "AngleDeltaUV") .is (.num 0),
            .assign (.name "use_filter_intra") .is (.num 0),
            .read (.name "wedge_interintra") (some (.call "S" [])),
            .branch (.name "wedge_interintra")
              (.block [
                .read (.name "wedge_index") (some (.call "S" [])),
                .assign (.name "wedge_sign") .is (.num 0)]) .skip]) .skip])
      (.block [
        .assign (.name "interintra") .is (.num 0)])]

/-- Av1 5.11.29. -/
def read_compound_type : Function where
  name := "read_compound_type"
  «section» := "5.11.29"
  parameters := ["isCompound"]
  body := [
    .assign (.name "comp_group_idx") .is (.num 0),
    .assign (.name "compound_idx") .is (.num 1),
    .branch (.name "skip_mode")
      (.block [
        .assign (.name "compound_type") .is (.name "COMPOUND_AVERAGE"),
        .give none]) .skip,
    .branch (.name "isCompound")
      (.block [
        .assign (.name "n") .is (.at (.name "Wedge_Bits") (.name "MiSize")),
        .branch (.name "enable_masked_compound")
          (.block [
            .read (.name "comp_group_idx") (some (.call "S" []))]) .skip,
        .branch (.between .eq (.name "comp_group_idx") (.num 0))
          (.block [
            .branch (.name "enable_jnt_comp")
              (.block [
                .read (.name "compound_idx") (some (.call "S" [])),
                .assign (.name "compound_type") .is (.choice (.name "compound_idx") (.name "COMPOUND_AVERAGE") (.name "COMPOUND_DISTANCE"))])
              (.block [
                .assign (.name "compound_type") .is (.name "COMPOUND_AVERAGE")])])
          (.block [
            .branch (.between .eq (.name "n") (.num 0))
              (.block [
                .assign (.name "compound_type") .is (.name "COMPOUND_DIFFWTD")])
              (.block [
                .read (.name "compound_type") (some (.call "S" []))])]),
        .branch (.between .eq (.name "compound_type") (.name "COMPOUND_WEDGE"))
          (.block [
            .read (.name "wedge_index") (some (.call "S" [])),
            .read (.name "wedge_sign") (some (.call "L" [.num 1]))])
          (.branch (.between .eq (.name "compound_type") (.name "COMPOUND_DIFFWTD"))
            (.block [
              .read (.name "mask_type") (some (.call "L" [.num 1]))]) .skip)])
      (.block [
        .branch (.name "interintra")
          (.block [
            .assign (.name "compound_type") .is (.choice (.name "wedge_interintra") (.name "COMPOUND_WEDGE") (.name "COMPOUND_INTRA"))])
          (.block [
            .assign (.name "compound_type") .is (.name "COMPOUND_AVERAGE")])])]

/-- Av1 5.11.30. -/
def get_mode : Function where
  name := "get_mode"
  «section» := "5.11.30"
  parameters := ["refList"]
  body := [
    .branch (.between .eq (.name "refList") (.num 0))
      (.block [
        .branch (.between .lt (.name "YMode") (.name "NEAREST_NEARESTMV"))
          (.assign (.name "compMode") .is (.name "YMode"))
          (.branch (.between .or (.between .or (.between .eq (.name "YMode") (.name "NEW_NEWMV")) (.between .eq (.name "YMode") (.name "NEW_NEARESTMV"))) (.between .eq (.name "YMode") (.name "NEW_NEARMV")))
            (.assign (.name "compMode") .is (.name "NEWMV"))
            (.branch (.between .or (.between .eq (.name "YMode") (.name "NEAREST_NEARESTMV")) (.between .eq (.name "YMode") (.name "NEAREST_NEWMV")))
              (.assign (.name "compMode") .is (.name "NEARESTMV"))
              (.branch (.between .or (.between .eq (.name "YMode") (.name "NEAR_NEARMV")) (.between .eq (.name "YMode") (.name "NEAR_NEWMV")))
                (.assign (.name "compMode") .is (.name "NEARMV"))
                (.assign (.name "compMode") .is (.name "GLOBALMV")))))])
      (.block [
        .branch (.between .or (.between .or (.between .eq (.name "YMode") (.name "NEW_NEWMV")) (.between .eq (.name "YMode") (.name "NEAREST_NEWMV"))) (.between .eq (.name "YMode") (.name "NEAR_NEWMV")))
          (.assign (.name "compMode") .is (.name "NEWMV"))
          (.branch (.between .or (.between .eq (.name "YMode") (.name "NEAREST_NEARESTMV")) (.between .eq (.name "YMode") (.name "NEW_NEARESTMV")))
            (.assign (.name "compMode") .is (.name "NEARESTMV"))
            (.branch (.between .or (.between .eq (.name "YMode") (.name "NEAR_NEARMV")) (.between .eq (.name "YMode") (.name "NEW_NEARMV")))
              (.assign (.name "compMode") .is (.name "NEARMV"))
              (.assign (.name "compMode") .is (.name "GLOBALMV"))))]),
    .give (some (.name "compMode"))]

/-- Av1 5.11.31. -/
def read_mv : Function where
  name := "read_mv"
  «section» := "5.11.31"
  parameters := ["ref"]
  body := [
    .assign (.at (.name "diffMv") (.num 0)) .is (.num 0),
    .assign (.at (.name "diffMv") (.num 1)) .is (.num 0),
    .branch (.name "use_intrabc")
      (.block [
        .assign (.name "MvCtx") .is (.name "MV_INTRABC_CONTEXT")])
      (.block [
        .assign (.name "MvCtx") .is (.num 0)]),
    .read (.name "mv_joint") (some (.call "S" [])),
    .branch (.between .or (.between .eq (.name "mv_joint") (.name "MV_JOINT_HZVNZ")) (.between .eq (.name "mv_joint") (.name "MV_JOINT_HNZVNZ")))
      (.assign (.at (.name "diffMv") (.num 0)) .is (.call "read_mv_component" [.num 0])) .skip,
    .branch (.between .or (.between .eq (.name "mv_joint") (.name "MV_JOINT_HNZVZ")) (.between .eq (.name "mv_joint") (.name "MV_JOINT_HNZVNZ")))
      (.assign (.at (.name "diffMv") (.num 1)) .is (.call "read_mv_component" [.num 1])) .skip,
    .assign (.at (.at (.name "Mv") (.name "ref")) (.num 0)) .is (.between .plus (.at (.at (.name "PredMv") (.name "ref")) (.num 0)) (.at (.name "diffMv") (.num 0))),
    .assign (.at (.at (.name "Mv") (.name "ref")) (.num 1)) .is (.between .plus (.at (.at (.name "PredMv") (.name "ref")) (.num 1)) (.at (.name "diffMv") (.num 1)))]

/-- Av1 5.11.32. -/
def read_mv_component : Function where
  name := "read_mv_component"
  «section» := "5.11.32"
  parameters := ["comp"]
  body := [
    .read (.name "mv_sign") (some (.call "S" [])),
    .read (.name "mv_class") (some (.call "S" [])),
    .branch (.between .eq (.name "mv_class") (.name "MV_CLASS_0"))
      (.block [
        .read (.name "mv_class0_bit") (some (.call "S" [])),
        .branch (.name "force_integer_mv")
          (.assign (.name "mv_class0_fr") .is (.num 3))
          (.read (.name "mv_class0_fr") (some (.call "S" []))),
        .branch (.name "allow_high_precision_mv")
          (.read (.name "mv_class0_hp") (some (.call "S" [])))
          (.assign (.name "mv_class0_hp") .is (.num 1)),
        .assign (.name "mag") .is (.between .plus (.paren (.between .bitOr (.between .bitOr (.paren (.between .left (.name "mv_class0_bit") (.num 3))) (.paren (.between .left (.name "mv_class0_fr") (.num 1)))) (.name "mv_class0_hp"))) (.num 1))])
      (.block [
        .assign (.name "d") .is (.num 0),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "mv_class")) (.step (.after (.name "i") true))
          (.block [
            .read (.name "mv_bit") (some (.call "S" [])),
            .assign (.name "d") .bitOr (.between .left (.name "mv_bit") (.name "i"))]),
        .assign (.name "mag") .is (.between .left (.name "CLASS0_SIZE") (.paren (.between .plus (.name "mv_class") (.num 2)))),
        .branch (.name "force_integer_mv")
          (.assign (.name "mv_fr") .is (.num 3))
          (.read (.name "mv_fr") (some (.call "S" []))),
        .branch (.name "allow_high_precision_mv")
          (.read (.name "mv_hp") (some (.call "S" [])))
          (.assign (.name "mv_hp") .is (.num 1)),
        .assign (.name "mag") .plus (.between .plus (.paren (.between .bitOr (.between .bitOr (.paren (.between .left (.name "d") (.num 3))) (.paren (.between .left (.name "mv_fr") (.num 1)))) (.name "mv_hp"))) (.num 1))]),
    .give (some (.choice (.name "mv_sign") (.before .minus (.name "mag")) (.name "mag")))]

/-- Av1 5.11.33. -/
def compute_prediction : Function where
  name := "compute_prediction"
  «section» := "5.11.33"
  parameters := []
  body := [
    .assign (.name "sbMask") .is (.choice (.name "use_128x128_superblock") (.num 31) (.num 15)),
    .assign (.name "subBlockMiRow") .is (.between .bitAnd (.name "MiRow") (.name "sbMask")),
    .assign (.name "subBlockMiCol") .is (.between .bitAnd (.name "MiCol") (.name "sbMask")),
    .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.between .plus (.num 1) (.between .times (.name "HasChroma") (.num 2)))) (.step (.after (.name "plane") true))
      (.block [
        .assign (.name "planeSz") .is (.call "get_plane_residual_size" [.name "MiSize", .name "plane"]),
        .assign (.name "num4x4W") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "planeSz")),
        .assign (.name "num4x4H") .is (.at (.name "Num_4x4_Blocks_High") (.name "planeSz")),
        .assign (.name "log2W") .is (.between .plus (.name "MI_SIZE_LOG2") (.at (.name "Mi_Width_Log2") (.name "planeSz"))),
        .assign (.name "log2H") .is (.between .plus (.name "MI_SIZE_LOG2") (.at (.name "Mi_Height_Log2") (.name "planeSz"))),
        .assign (.name "subX") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_x") (.num 0)),
        .assign (.name "subY") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_y") (.num 0)),
        .assign (.name "baseX") .is (.between .times (.paren (.between .right (.name "MiCol") (.name "subX"))) (.name "MI_SIZE")),
        .assign (.name "baseY") .is (.between .times (.paren (.between .right (.name "MiRow") (.name "subY"))) (.name "MI_SIZE")),
        .assign (.name "candRow") .is (.between .left (.paren (.between .right (.name "MiRow") (.name "subY"))) (.name "subY")),
        .assign (.name "candCol") .is (.between .left (.paren (.between .right (.name "MiCol") (.name "subX"))) (.name "subX")),
        .assign (.name "IsInterIntra") .is (.paren (.between .and (.name "is_inter") (.between .eq (.at (.name "RefFrame") (.num 1)) (.name "INTRA_FRAME")))),
        .branch (.name "IsInterIntra")
          (.block [
            .branch (.between .eq (.name "interintra_mode") (.name "II_DC_PRED"))
              (.assign (.name "mode") .is (.name "DC_PRED"))
              (.branch (.between .eq (.name "interintra_mode") (.name "II_V_PRED"))
                (.assign (.name "mode") .is (.name "V_PRED"))
                (.branch (.between .eq (.name "interintra_mode") (.name "II_H_PRED"))
                  (.assign (.name "mode") .is (.name "H_PRED"))
                  (.assign (.name "mode") .is (.name "SMOOTH_PRED")))),
            .step (.call "predict_intra" [.name "plane", .name "baseX", .name "baseY", .choice (.between .eq (.name "plane") (.num 0)) (.name "AvailL") (.name "AvailLChroma"), .choice (.between .eq (.name "plane") (.num 0)) (.name "AvailU") (.name "AvailUChroma"), .at (.at (.at (.name "BlockDecoded") (.name "plane")) (.between .minus (.paren (.between .right (.name "subBlockMiRow") (.name "subY"))) (.num 1))) (.between .plus (.paren (.between .right (.name "subBlockMiCol") (.name "subX"))) (.name "num4x4W")), .at (.at (.at (.name "BlockDecoded") (.name "plane")) (.between .plus (.paren (.between .right (.name "subBlockMiRow") (.name "subY"))) (.name "num4x4H"))) (.between .minus (.paren (.between .right (.name "subBlockMiCol") (.name "subX"))) (.num 1)), .name "mode", .name "log2W", .name "log2H"])]) .skip,
        .branch (.name "is_inter")
          (.block [
            .assign (.name "predW") .is (.between .right (.at (.name "Block_Width") (.name "MiSize")) (.name "subX")),
            .assign (.name "predH") .is (.between .right (.at (.name "Block_Height") (.name "MiSize")) (.name "subY")),
            .assign (.name "someUseIntra") .is (.num 0),
            .forLoop (.assign (.name "r") .is (.num 0)) (.between .lt (.name "r") (.paren (.between .left (.name "num4x4H") (.name "subY")))) (.step (.after (.name "r") true))
              (.forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.paren (.between .left (.name "num4x4W") (.name "subX")))) (.step (.after (.name "c") true))
                (.branch (.between .eq (.at (.at (.at (.name "RefFrames") (.between .plus (.name "candRow") (.name "r"))) (.between .plus (.name "candCol") (.name "c"))) (.num 0)) (.name "INTRA_FRAME"))
                  (.assign (.name "someUseIntra") .is (.num 1)) .skip)),
            .branch (.name "someUseIntra")
              (.block [
                .assign (.name "predW") .is (.between .times (.name "num4x4W") (.num 4)),
                .assign (.name "predH") .is (.between .times (.name "num4x4H") (.num 4)),
                .assign (.name "candRow") .is (.name "MiRow"),
                .assign (.name "candCol") .is (.name "MiCol")]) .skip,
            .assign (.name "r") .is (.num 0),
            .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.between .times (.name "num4x4H") (.num 4))) (.assign (.name "y") .plus (.name "predH"))
              (.block [
                .assign (.name "c") .is (.num 0),
                .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.between .times (.name "num4x4W") (.num 4))) (.assign (.name "x") .plus (.name "predW"))
                  (.block [
                    .step (.call "predict_inter" [.name "plane", .between .plus (.name "baseX") (.name "x"), .between .plus (.name "baseY") (.name "y"), .name "predW", .name "predH", .between .plus (.name "candRow") (.name "r"), .between .plus (.name "candCol") (.name "c")]),
                    .step (.after (.name "c") true)]),
                .step (.after (.name "r") true)])]) .skip])]

/-- Av1 5.11.34. -/
def residual : Function where
  name := "residual"
  «section» := "5.11.34"
  parameters := []
  body := [
    .assign (.name "sbMask") .is (.choice (.name "use_128x128_superblock") (.num 31) (.num 15)),
    .assign (.name "widthChunks") .is (.call "Max" [.num 1, .between .right (.at (.name "Block_Width") (.name "MiSize")) (.num 6)]),
    .assign (.name "heightChunks") .is (.call "Max" [.num 1, .between .right (.at (.name "Block_Height") (.name "MiSize")) (.num 6)]),
    .assign (.name "miSizeChunk") .is (.choice (.paren (.between .or (.between .gt (.name "widthChunks") (.num 1)) (.between .gt (.name "heightChunks") (.num 1)))) (.name "BLOCK_64X64") (.name "MiSize")),
    .forLoop (.assign (.name "chunkY") .is (.num 0)) (.between .lt (.name "chunkY") (.name "heightChunks")) (.step (.after (.name "chunkY") true))
      (.block [
        .forLoop (.assign (.name "chunkX") .is (.num 0)) (.between .lt (.name "chunkX") (.name "widthChunks")) (.step (.after (.name "chunkX") true))
          (.block [
            .assign (.name "miRowChunk") .is (.between .plus (.name "MiRow") (.paren (.between .left (.name "chunkY") (.num 4)))),
            .assign (.name "miColChunk") .is (.between .plus (.name "MiCol") (.paren (.between .left (.name "chunkX") (.num 4)))),
            .assign (.name "subBlockMiRow") .is (.between .bitAnd (.name "miRowChunk") (.name "sbMask")),
            .assign (.name "subBlockMiCol") .is (.between .bitAnd (.name "miColChunk") (.name "sbMask")),
            .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.between .plus (.num 1) (.between .times (.name "HasChroma") (.num 2)))) (.step (.after (.name "plane") true))
              (.block [
                .assign (.name "txSz") .is (.choice (.name "Lossless") (.name "TX_4X4") (.call "get_tx_size" [.name "plane", .name "TxSize"])),
                .assign (.name "stepX") .is (.between .right (.at (.name "Tx_Width") (.name "txSz")) (.num 2)),
                .assign (.name "stepY") .is (.between .right (.at (.name "Tx_Height") (.name "txSz")) (.num 2)),
                .assign (.name "planeSz") .is (.call "get_plane_residual_size" [.name "miSizeChunk", .name "plane"]),
                .assign (.name "num4x4W") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "planeSz")),
                .assign (.name "num4x4H") .is (.at (.name "Num_4x4_Blocks_High") (.name "planeSz")),
                .assign (.name "subX") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_x") (.num 0)),
                .assign (.name "subY") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_y") (.num 0)),
                .assign (.name "baseX") .is (.between .times (.paren (.between .right (.name "miColChunk") (.name "subX"))) (.name "MI_SIZE")),
                .assign (.name "baseY") .is (.between .times (.paren (.between .right (.name "miRowChunk") (.name "subY"))) (.name "MI_SIZE")),
                .branch (.between .and (.between .and (.name "is_inter") (.before .not (.name "Lossless"))) (.before .not (.name "plane")))
                  (.block [
                    .step (.call "transform_tree" [.name "baseX", .name "baseY", .between .times (.name "num4x4W") (.num 4), .between .times (.name "num4x4H") (.num 4)])])
                  (.block [
                    .assign (.name "baseXBlock") .is (.between .times (.paren (.between .right (.name "MiCol") (.name "subX"))) (.name "MI_SIZE")),
                    .assign (.name "baseYBlock") .is (.between .times (.paren (.between .right (.name "MiRow") (.name "subY"))) (.name "MI_SIZE")),
                    .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "num4x4H")) (.assign (.name "y") .plus (.name "stepY"))
                      (.forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "num4x4W")) (.assign (.name "x") .plus (.name "stepX"))
                        (.step (.call "transform_block" [.name "plane", .name "baseXBlock", .name "baseYBlock", .name "txSz", .between .plus (.name "x") (.paren (.between .right (.paren (.between .left (.name "chunkX") (.num 4))) (.name "subX"))), .between .plus (.name "y") (.paren (.between .right (.paren (.between .left (.name "chunkY") (.num 4))) (.name "subY")))])))])])])])]

/-- Av1 5.11.35. -/
def transform_block : Function where
  name := "transform_block"
  «section» := "5.11.35"
  parameters := ["plane", "baseX", "baseY", "txSz", "x", "y"]
  body := [
    .assign (.name "startX") .is (.between .plus (.name "baseX") (.between .times (.num 4) (.name "x"))),
    .assign (.name "startY") .is (.between .plus (.name "baseY") (.between .times (.num 4) (.name "y"))),
    .assign (.name "subX") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_x") (.num 0)),
    .assign (.name "subY") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_y") (.num 0)),
    .assign (.name "row") .is (.between .right (.paren (.between .left (.name "startY") (.name "subY"))) (.name "MI_SIZE_LOG2")),
    .assign (.name "col") .is (.between .right (.paren (.between .left (.name "startX") (.name "subX"))) (.name "MI_SIZE_LOG2")),
    .assign (.name "sbMask") .is (.choice (.name "use_128x128_superblock") (.num 31) (.num 15)),
    .assign (.name "subBlockMiRow") .is (.between .bitAnd (.name "row") (.name "sbMask")),
    .assign (.name "subBlockMiCol") .is (.between .bitAnd (.name "col") (.name "sbMask")),
    .assign (.name "stepX") .is (.between .right (.at (.name "Tx_Width") (.name "txSz")) (.name "MI_SIZE_LOG2")),
    .assign (.name "stepY") .is (.between .right (.at (.name "Tx_Height") (.name "txSz")) (.name "MI_SIZE_LOG2")),
    .assign (.name "maxX") .is (.between .right (.paren (.between .times (.name "MiCols") (.name "MI_SIZE"))) (.name "subX")),
    .assign (.name "maxY") .is (.between .right (.paren (.between .times (.name "MiRows") (.name "MI_SIZE"))) (.name "subY")),
    .branch (.between .or (.between .ge (.name "startX") (.name "maxX")) (.between .ge (.name "startY") (.name "maxY")))
      (.block [
        .give none]) .skip,
    .branch (.before .not (.name "is_inter"))
      (.block [
        .branch (.between .or (.paren (.between .and (.paren (.between .eq (.name "plane") (.num 0))) (.name "PaletteSizeY"))) (.paren (.between .and (.paren (.between .ne (.name "plane") (.num 0))) (.name "PaletteSizeUV"))))
          (.block [
            .step (.call "predict_palette" [.name "plane", .name "startX", .name "startY", .name "x", .name "y", .name "txSz"])])
          (.block [
            .assign (.name "isCfl") .is (.paren (.between .and (.between .gt (.name "plane") (.num 0)) (.between .eq (.name "UVMode") (.name "UV_CFL_PRED")))),
            .branch (.between .eq (.name "plane") (.num 0))
              (.block [
                .assign (.name "mode") .is (.name "YMode")])
              (.block [
                .assign (.name "mode") .is (.choice (.paren (.name "isCfl")) (.name "DC_PRED") (.name "UVMode"))]),
            .assign (.name "log2W") .is (.at (.name "Tx_Width_Log2") (.name "txSz")),
            .assign (.name "log2H") .is (.at (.name "Tx_Height_Log2") (.name "txSz")),
            .step (.call "predict_intra" [.name "plane", .name "startX", .name "startY", .between .or (.paren (.choice (.between .eq (.name "plane") (.num 0)) (.name "AvailL") (.name "AvailLChroma"))) (.between .gt (.name "x") (.num 0)), .between .or (.paren (.choice (.between .eq (.name "plane") (.num 0)) (.name "AvailU") (.name "AvailUChroma"))) (.between .gt (.name "y") (.num 0)), .at (.at (.at (.name "BlockDecoded") (.name "plane")) (.between .minus (.paren (.between .right (.name "subBlockMiRow") (.name "subY"))) (.num 1))) (.between .plus (.paren (.between .right (.name "subBlockMiCol") (.name "subX"))) (.name "stepX")), .at (.at (.at (.name "BlockDecoded") (.name "plane")) (.between .plus (.paren (.between .right (.name "subBlockMiRow") (.name "subY"))) (.name "stepY"))) (.between .minus (.paren (.between .right (.name "subBlockMiCol") (.name "subX"))) (.num 1)), .name "mode", .name "log2W", .name "log2H"]),
            .branch (.name "isCfl")
              (.block [
                .step (.call "predict_chroma_from_luma" [.name "plane", .name "startX", .name "startY", .name "txSz"])]) .skip]),
        .branch (.between .eq (.name "plane") (.num 0))
          (.block [
            .assign (.name "MaxLumaW") .is (.between .plus (.name "startX") (.between .times (.name "stepX") (.num 4))),
            .assign (.name "MaxLumaH") .is (.between .plus (.name "startY") (.between .times (.name "stepY") (.num 4)))]) .skip]) .skip,
    .branch (.before .not (.name "skip"))
      (.block [
        .assign (.name "eob") .is (.call "coeffs" [.name "plane", .name "startX", .name "startY", .name "txSz"]),
        .branch (.between .gt (.name "eob") (.num 0))
          (.step (.call "reconstruct" [.name "plane", .name "startX", .name "startY", .name "txSz"])) .skip]) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "stepY")) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "stepX")) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.at (.name "LoopfilterTxSizes") (.name "plane")) (.between .plus (.paren (.between .right (.name "row") (.name "subY"))) (.name "i"))) (.between .plus (.paren (.between .right (.name "col") (.name "subX"))) (.name "j"))) .is (.name "txSz"),
            .assign (.at (.at (.at (.name "BlockDecoded") (.name "plane")) (.between .plus (.paren (.between .right (.name "subBlockMiRow") (.name "subY"))) (.name "i"))) (.between .plus (.paren (.between .right (.name "subBlockMiCol") (.name "subX"))) (.name "j"))) .is (.num 1)])])]

/-- Av1 5.11.36. -/
def transform_tree : Function where
  name := "transform_tree"
  «section» := "5.11.36"
  parameters := ["startX", "startY", "w", "h"]
  body := [
    .assign (.name "maxX") .is (.between .times (.name "MiCols") (.name "MI_SIZE")),
    .assign (.name "maxY") .is (.between .times (.name "MiRows") (.name "MI_SIZE")),
    .branch (.between .or (.between .ge (.name "startX") (.name "maxX")) (.between .ge (.name "startY") (.name "maxY")))
      (.block [
        .give none]) .skip,
    .assign (.name "row") .is (.between .right (.name "startY") (.name "MI_SIZE_LOG2")),
    .assign (.name "col") .is (.between .right (.name "startX") (.name "MI_SIZE_LOG2")),
    .assign (.name "lumaTxSz") .is (.at (.at (.name "InterTxSizes") (.name "row")) (.name "col")),
    .assign (.name "lumaW") .is (.at (.name "Tx_Width") (.name "lumaTxSz")),
    .assign (.name "lumaH") .is (.at (.name "Tx_Height") (.name "lumaTxSz")),
    .branch (.between .and (.between .le (.name "w") (.name "lumaW")) (.between .le (.name "h") (.name "lumaH")))
      (.block [
        .assign (.name "txSz") .is (.call "find_tx_size" [.name "w", .name "h"]),
        .step (.call "transform_block" [.num 0, .name "startX", .name "startY", .name "txSz", .num 0, .num 0])])
      (.block [
        .branch (.between .gt (.name "w") (.name "h"))
          (.block [
            .step (.call "transform_tree" [.name "startX", .name "startY", .between .over (.name "w") (.num 2), .name "h"]),
            .step (.call "transform_tree" [.between .plus (.name "startX") (.between .over (.name "w") (.num 2)), .name "startY", .between .over (.name "w") (.num 2), .name "h"])])
          (.branch (.between .lt (.name "w") (.name "h"))
            (.block [
              .step (.call "transform_tree" [.name "startX", .name "startY", .name "w", .between .over (.name "h") (.num 2)]),
              .step (.call "transform_tree" [.name "startX", .between .plus (.name "startY") (.between .over (.name "h") (.num 2)), .name "w", .between .over (.name "h") (.num 2)])])
            (.block [
              .step (.call "transform_tree" [.name "startX", .name "startY", .between .over (.name "w") (.num 2), .between .over (.name "h") (.num 2)]),
              .step (.call "transform_tree" [.between .plus (.name "startX") (.between .over (.name "w") (.num 2)), .name "startY", .between .over (.name "w") (.num 2), .between .over (.name "h") (.num 2)]),
              .step (.call "transform_tree" [.name "startX", .between .plus (.name "startY") (.between .over (.name "h") (.num 2)), .between .over (.name "w") (.num 2), .between .over (.name "h") (.num 2)]),
              .step (.call "transform_tree" [.between .plus (.name "startX") (.between .over (.name "w") (.num 2)), .between .plus (.name "startY") (.between .over (.name "h") (.num 2)), .between .over (.name "w") (.num 2), .between .over (.name "h") (.num 2)])]))])]

/-- Av1 5.11.36. -/
def find_tx_size : Function where
  name := "find_tx_size"
  «section» := "5.11.36"
  parameters := ["w", "h"]
  body := [
    .forLoop (.assign (.name "txSz") .is (.num 0)) (.between .lt (.name "txSz") (.name "TX_SIZES_ALL")) (.step (.after (.name "txSz") true))
      (.branch (.between .and (.between .eq (.at (.name "Tx_Width") (.name "txSz")) (.name "w")) (.between .eq (.at (.name "Tx_Height") (.name "txSz")) (.name "h")))
        (.leave) .skip),
    .give (some (.name "txSz"))]

/-- Av1 5.11.37. -/
def get_tx_size : Function where
  name := "get_tx_size"
  «section» := "5.11.37"
  parameters := ["plane", "txSz"]
  body := [
    .branch (.between .eq (.name "plane") (.num 0))
      (.give (some (.name "txSz"))) .skip,
    .assign (.name "uvTx") .is (.at (.name "Max_Tx_Size_Rect") (.call "get_plane_residual_size" [.name "MiSize", .name "plane"])),
    .branch (.between .or (.between .eq (.at (.name "Tx_Width") (.name "uvTx")) (.num 64)) (.between .eq (.at (.name "Tx_Height") (.name "uvTx")) (.num 64)))
      (.block [
        .branch (.between .eq (.at (.name "Tx_Width") (.name "uvTx")) (.num 16))
          (.block [
            .give (some (.name "TX_16X32"))]) .skip,
        .branch (.between .eq (.at (.name "Tx_Height") (.name "uvTx")) (.num 16))
          (.block [
            .give (some (.name "TX_32X16"))]) .skip,
        .give (some (.name "TX_32X32"))]) .skip,
    .give (some (.name "uvTx"))]

/-- Av1 5.11.38. -/
def get_plane_residual_size : Function where
  name := "get_plane_residual_size"
  «section» := "5.11.38"
  parameters := ["subsize", "plane"]
  body := [
    .assign (.name "subx") .is (.choice (.between .gt (.name "plane") (.num 0)) (.name "subsampling_x") (.num 0)),
    .assign (.name "suby") .is (.choice (.between .gt (.name "plane") (.num 0)) (.name "subsampling_y") (.num 0)),
    .give (some (.at (.at (.at (.name "Subsampled_Size") (.name "subsize")) (.name "subx")) (.name "suby")))]

/-- Av1 5.11.38. -/
def Subsampled_Size : Table where
  name := "Subsampled_Size"
  «section» := "5.11.38"
  sizes := [.name "BLOCK_SIZES", .num 2, .num 2]
  values := .written (.list [.list [.list [.name "BLOCK_4X4", .name "BLOCK_4X4"], .list [.name "BLOCK_4X4", .name "BLOCK_4X4"]], .list [.list [.name "BLOCK_4X8", .name "BLOCK_4X4"], .list [.name "BLOCK_INVALID", .name "BLOCK_4X4"]], .list [.list [.name "BLOCK_8X4", .name "BLOCK_INVALID"], .list [.name "BLOCK_4X4", .name "BLOCK_4X4"]], .list [.list [.name "BLOCK_8X8", .name "BLOCK_8X4"], .list [.name "BLOCK_4X8", .name "BLOCK_4X4"]], .list [.list [.name "BLOCK_8X16", .name "BLOCK_8X8"], .list [.name "BLOCK_INVALID", .name "BLOCK_4X8"]], .list [.list [.name "BLOCK_16X8", .name "BLOCK_INVALID"], .list [.name "BLOCK_8X8", .name "BLOCK_8X4"]], .list [.list [.name "BLOCK_16X16", .name "BLOCK_16X8"], .list [.name "BLOCK_8X16", .name "BLOCK_8X8"]], .list [.list [.name "BLOCK_16X32", .name "BLOCK_16X16"], .list [.name "BLOCK_INVALID", .name "BLOCK_8X16"]], .list [.list [.name "BLOCK_32X16", .name "BLOCK_INVALID"], .list [.name "BLOCK_16X16", .name "BLOCK_16X8"]], .list [.list [.name "BLOCK_32X32", .name "BLOCK_32X16"], .list [.name "BLOCK_16X32", .name "BLOCK_16X16"]], .list [.list [.name "BLOCK_32X64", .name "BLOCK_32X32"], .list [.name "BLOCK_INVALID", .name "BLOCK_16X32"]], .list [.list [.name "BLOCK_64X32", .name "BLOCK_INVALID"], .list [.name "BLOCK_32X32", .name "BLOCK_32X16"]], .list [.list [.name "BLOCK_64X64", .name "BLOCK_64X32"], .list [.name "BLOCK_32X64", .name "BLOCK_32X32"]], .list [.list [.name "BLOCK_64X128", .name "BLOCK_64X64"], .list [.name "BLOCK_INVALID", .name "BLOCK_32X64"]], .list [.list [.name "BLOCK_128X64", .name "BLOCK_INVALID"], .list [.name "BLOCK_64X64", .name "BLOCK_64X32"]], .list [.list [.name "BLOCK_128X128", .name "BLOCK_128X64"], .list [.name "BLOCK_64X128", .name "BLOCK_64X64"]], .list [.list [.name "BLOCK_4X16", .name "BLOCK_4X8"], .list [.name "BLOCK_INVALID", .name "BLOCK_4X8"]], .list [.list [.name "BLOCK_16X4", .name "BLOCK_INVALID"], .list [.name "BLOCK_8X4", .name "BLOCK_8X4"]], .list [.list [.name "BLOCK_8X32", .name "BLOCK_8X16"], .list [.name "BLOCK_INVALID", .name "BLOCK_4X16"]], .list [.list [.name "BLOCK_32X8", .name "BLOCK_INVALID"], .list [.name "BLOCK_16X8", .name "BLOCK_16X4"]], .list [.list [.name "BLOCK_16X64", .name "BLOCK_16X32"], .list [.name "BLOCK_INVALID", .name "BLOCK_8X32"]], .list [.list [.name "BLOCK_64X16", .name "BLOCK_INVALID"], .list [.name "BLOCK_32X16", .name "BLOCK_32X8"]]])

/-- Av1 5.11.39. -/
def coeffs : Function where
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
                    .read (.name "golomb_length_bit") (some (.call "L" [.num 1]))])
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

/-- Av1 5.11.40. -/
def compute_tx_type : Function where
  name := "compute_tx_type"
  «section» := "5.11.40"
  parameters := ["plane", "txSz", "blockX", "blockY"]
  body := [
    .assign (.name "txSzSqrUp") .is (.at (.name "Tx_Size_Sqr_Up") (.name "txSz")),
    .branch (.between .or (.name "Lossless") (.between .gt (.name "txSzSqrUp") (.name "TX_32X32")))
      (.give (some (.name "DCT_DCT"))) .skip,
    .assign (.name "txSet") .is (.call "get_tx_set" [.name "txSz"]),
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .give (some (.at (.at (.name "TxTypes") (.name "blockY")) (.name "blockX")))]) .skip,
    .branch (.name "is_inter")
      (.block [
        .assign (.name "x4") .is (.call "Max" [.name "MiCol", .between .left (.name "blockX") (.name "subsampling_x")]),
        .assign (.name "y4") .is (.call "Max" [.name "MiRow", .between .left (.name "blockY") (.name "subsampling_y")]),
        .assign (.name "txType") .is (.at (.at (.name "TxTypes") (.name "y4")) (.name "x4")),
        .branch (.before .not (.call "is_tx_type_in_set" [.name "txSet", .name "txType"]))
          (.give (some (.name "DCT_DCT"))) .skip,
        .give (some (.name "txType"))]) .skip,
    .assign (.name "txType") .is (.at (.name "Mode_To_Txfm") (.name "UVMode")),
    .branch (.before .not (.call "is_tx_type_in_set" [.name "txSet", .name "txType"]))
      (.give (some (.name "DCT_DCT"))) .skip,
    .give (some (.name "txType"))]

/-- Av1 5.11.40. -/
def is_tx_type_in_set : Function where
  name := "is_tx_type_in_set"
  «section» := "5.11.40"
  parameters := ["txSet", "txType"]
  body := [
    .give (some (.choice (.name "is_inter") (.at (.at (.name "Tx_Type_In_Set_Inter") (.name "txSet")) (.name "txType")) (.at (.at (.name "Tx_Type_In_Set_Intra") (.name "txSet")) (.name "txType"))))]

/-- Av1 5.11.40. -/
def Tx_Type_In_Set_Intra : Table where
  name := "Tx_Type_In_Set_Intra"
  «section» := "5.11.40"
  sizes := [.name "TX_SET_TYPES_INTRA", .name "TX_TYPES"]
  values := .numbers [3, 16] 1 (0) [
    0x20f0e0f0001]

/-- Av1 5.11.40. -/
def Tx_Type_In_Set_Inter : Table where
  name := "Tx_Type_In_Set_Inter"
  «section» := "5.11.40"
  sizes := [.name "TX_SET_TYPES_INTER", .name "TX_TYPES"]
  values := .numbers [4, 16] 1 (0) [
    0x2010fffffff0001]

/-- Av1 5.11.41. -/
def get_mrow_scan : Function where
  name := "get_mrow_scan"
  «section» := "5.11.41"
  parameters := ["txSz"]
  body := [
    .branch (.between .eq (.name "txSz") (.name "TX_4X4"))
      (.give (some (.name "Mrow_Scan_4x4")))
      (.branch (.between .eq (.name "txSz") (.name "TX_4X8"))
        (.give (some (.name "Mrow_Scan_4x8")))
        (.branch (.between .eq (.name "txSz") (.name "TX_8X4"))
          (.give (some (.name "Mrow_Scan_8x4")))
          (.branch (.between .eq (.name "txSz") (.name "TX_8X8"))
            (.give (some (.name "Mrow_Scan_8x8")))
            (.branch (.between .eq (.name "txSz") (.name "TX_8X16"))
              (.give (some (.name "Mrow_Scan_8x16")))
              (.branch (.between .eq (.name "txSz") (.name "TX_16X8"))
                (.give (some (.name "Mrow_Scan_16x8")))
                (.branch (.between .eq (.name "txSz") (.name "TX_16X16"))
                  (.give (some (.name "Mrow_Scan_16x16")))
                  (.branch (.between .eq (.name "txSz") (.name "TX_4X16"))
                    (.give (some (.name "Mrow_Scan_4x16"))) .skip))))))),
    .give (some (.name "Mrow_Scan_16x4"))]

/-- Av1 5.11.41. -/
def get_mcol_scan : Function where
  name := "get_mcol_scan"
  «section» := "5.11.41"
  parameters := ["txSz"]
  body := [
    .branch (.between .eq (.name "txSz") (.name "TX_4X4"))
      (.give (some (.name "Mcol_Scan_4x4")))
      (.branch (.between .eq (.name "txSz") (.name "TX_4X8"))
        (.give (some (.name "Mcol_Scan_4x8")))
        (.branch (.between .eq (.name "txSz") (.name "TX_8X4"))
          (.give (some (.name "Mcol_Scan_8x4")))
          (.branch (.between .eq (.name "txSz") (.name "TX_8X8"))
            (.give (some (.name "Mcol_Scan_8x8")))
            (.branch (.between .eq (.name "txSz") (.name "TX_8X16"))
              (.give (some (.name "Mcol_Scan_8x16")))
              (.branch (.between .eq (.name "txSz") (.name "TX_16X8"))
                (.give (some (.name "Mcol_Scan_16x8")))
                (.branch (.between .eq (.name "txSz") (.name "TX_16X16"))
                  (.give (some (.name "Mcol_Scan_16x16")))
                  (.branch (.between .eq (.name "txSz") (.name "TX_4X16"))
                    (.give (some (.name "Mcol_Scan_4x16"))) .skip))))))),
    .give (some (.name "Mcol_Scan_16x4"))]

/-- Av1 5.11.41. -/
def get_default_scan : Function where
  name := "get_default_scan"
  «section» := "5.11.41"
  parameters := ["txSz"]
  body := [
    .branch (.between .eq (.name "txSz") (.name "TX_4X4"))
      (.give (some (.name "Default_Scan_4x4")))
      (.branch (.between .eq (.name "txSz") (.name "TX_4X8"))
        (.give (some (.name "Default_Scan_4x8")))
        (.branch (.between .eq (.name "txSz") (.name "TX_8X4"))
          (.give (some (.name "Default_Scan_8x4")))
          (.branch (.between .eq (.name "txSz") (.name "TX_8X8"))
            (.give (some (.name "Default_Scan_8x8")))
            (.branch (.between .eq (.name "txSz") (.name "TX_8X16"))
              (.give (some (.name "Default_Scan_8x16")))
              (.branch (.between .eq (.name "txSz") (.name "TX_16X8"))
                (.give (some (.name "Default_Scan_16x8")))
                (.branch (.between .eq (.name "txSz") (.name "TX_16X16"))
                  (.give (some (.name "Default_Scan_16x16")))
                  (.branch (.between .eq (.name "txSz") (.name "TX_16X32"))
                    (.give (some (.name "Default_Scan_16x32")))
                    (.branch (.between .eq (.name "txSz") (.name "TX_32X16"))
                      (.give (some (.name "Default_Scan_32x16")))
                      (.branch (.between .eq (.name "txSz") (.name "TX_4X16"))
                        (.give (some (.name "Default_Scan_4x16")))
                        (.branch (.between .eq (.name "txSz") (.name "TX_16X4"))
                          (.give (some (.name "Default_Scan_16x4")))
                          (.branch (.between .eq (.name "txSz") (.name "TX_8X32"))
                            (.give (some (.name "Default_Scan_8x32")))
                            (.branch (.between .eq (.name "txSz") (.name "TX_32X8"))
                              (.give (some (.name "Default_Scan_32x8"))) .skip)))))))))))),
    .give (some (.name "Default_Scan_32x32"))]

/-- Av1 5.11.41. -/
def get_scan : Function where
  name := "get_scan"
  «section» := "5.11.41"
  parameters := ["txSz"]
  body := [
    .branch (.between .eq (.name "txSz") (.name "TX_16X64"))
      (.block [
        .give (some (.name "Default_Scan_16x32"))]) .skip,
    .branch (.between .eq (.name "txSz") (.name "TX_64X16"))
      (.block [
        .give (some (.name "Default_Scan_32x16"))]) .skip,
    .branch (.between .eq (.at (.name "Tx_Size_Sqr_Up") (.name "txSz")) (.name "TX_64X64"))
      (.block [
        .give (some (.name "Default_Scan_32x32"))]) .skip,
    .branch (.between .eq (.name "PlaneTxType") (.name "IDTX"))
      (.block [
        .give (some (.call "get_default_scan" [.name "txSz"]))]) .skip,
    .assign (.name "preferRow") .is (.paren (.between .or (.between .or (.between .eq (.name "PlaneTxType") (.name "V_DCT")) (.between .eq (.name "PlaneTxType") (.name "V_ADST"))) (.between .eq (.name "PlaneTxType") (.name "V_FLIPADST")))),
    .assign (.name "preferCol") .is (.paren (.between .or (.between .or (.between .eq (.name "PlaneTxType") (.name "H_DCT")) (.between .eq (.name "PlaneTxType") (.name "H_ADST"))) (.between .eq (.name "PlaneTxType") (.name "H_FLIPADST")))),
    .branch (.name "preferRow")
      (.block [
        .give (some (.call "get_mrow_scan" [.name "txSz"]))])
      (.branch (.name "preferCol")
        (.block [
          .give (some (.call "get_mcol_scan" [.name "txSz"]))]) .skip),
    .give (some (.call "get_default_scan" [.name "txSz"]))]

/-- Av1 5.11.42. -/
def intra_angle_info_y : Function where
  name := "intra_angle_info_y"
  «section» := "5.11.42"
  parameters := []
  body := [
    .assign (.name "AngleDeltaY") .is (.num 0),
    .branch (.between .ge (.name "MiSize") (.name "BLOCK_8X8"))
      (.block [
        .branch (.call "is_directional_mode" [.name "YMode"])
          (.block [
            .read (.name "angle_delta_y") (some (.call "S" [])),
            .assign (.name "AngleDeltaY") .is (.between .minus (.name "angle_delta_y") (.name "MAX_ANGLE_DELTA"))]) .skip]) .skip]

/-- Av1 5.11.43. -/
def intra_angle_info_uv : Function where
  name := "intra_angle_info_uv"
  «section» := "5.11.43"
  parameters := []
  body := [
    .assign (.name "AngleDeltaUV") .is (.num 0),
    .branch (.between .ge (.name "MiSize") (.name "BLOCK_8X8"))
      (.block [
        .branch (.call "is_directional_mode" [.name "UVMode"])
          (.block [
            .read (.name "angle_delta_uv") (some (.call "S" [])),
            .assign (.name "AngleDeltaUV") .is (.between .minus (.name "angle_delta_uv") (.name "MAX_ANGLE_DELTA"))]) .skip]) .skip]

/-- Av1 5.11.44. -/
def is_directional_mode : Function where
  name := "is_directional_mode"
  «section» := "5.11.44"
  parameters := ["mode"]
  body := [
    .branch (.between .and (.paren (.between .ge (.name "mode") (.name "V_PRED"))) (.paren (.between .le (.name "mode") (.name "D67_PRED"))))
      (.block [
        .give (some (.num 1))]) .skip,
    .give (some (.num 0))]

/-- Av1 5.11.45. -/
def read_cfl_alphas : Function where
  name := "read_cfl_alphas"
  «section» := "5.11.45"
  parameters := []
  body := [
    .read (.name "cfl_alpha_signs") (some (.call "S" [])),
    .assign (.name "signU") .is (.between .over (.paren (.between .plus (.name "cfl_alpha_signs") (.num 1))) (.num 3)),
    .assign (.name "signV") .is (.between .mod (.paren (.between .plus (.name "cfl_alpha_signs") (.num 1))) (.num 3)),
    .branch (.between .ne (.name "signU") (.name "CFL_SIGN_ZERO"))
      (.block [
        .read (.name "cfl_alpha_u") (some (.call "S" [])),
        .assign (.name "CflAlphaU") .is (.between .plus (.num 1) (.name "cfl_alpha_u")),
        .branch (.between .eq (.name "signU") (.name "CFL_SIGN_NEG"))
          (.assign (.name "CflAlphaU") .is (.before .minus (.name "CflAlphaU"))) .skip])
      (.block [
        .assign (.name "CflAlphaU") .is (.num 0)]),
    .branch (.between .ne (.name "signV") (.name "CFL_SIGN_ZERO"))
      (.block [
        .read (.name "cfl_alpha_v") (some (.call "S" [])),
        .assign (.name "CflAlphaV") .is (.between .plus (.num 1) (.name "cfl_alpha_v")),
        .branch (.between .eq (.name "signV") (.name "CFL_SIGN_NEG"))
          (.assign (.name "CflAlphaV") .is (.before .minus (.name "CflAlphaV"))) .skip])
      (.block [
        .assign (.name "CflAlphaV") .is (.num 0)])]

/-- Av1 5.11.46. -/
def palette_mode_info : Function where
  name := "palette_mode_info"
  «section» := "5.11.46"
  parameters := []
  body := [
    .assign (.name "bsizeCtx") .is (.between .minus (.between .plus (.at (.name "Mi_Width_Log2") (.name "MiSize")) (.at (.name "Mi_Height_Log2") (.name "MiSize"))) (.num 2)),
    .branch (.between .eq (.name "YMode") (.name "DC_PRED"))
      (.block [
        .read (.name "has_palette_y") (some (.call "S" [])),
        .branch (.name "has_palette_y")
          (.block [
            .read (.name "palette_size_y_minus_2") (some (.call "S" [])),
            .assign (.name "PaletteSizeY") .is (.between .plus (.name "palette_size_y_minus_2") (.num 2)),
            .assign (.name "cacheN") .is (.call "get_palette_cache" [.num 0]),
            .assign (.name "idx") .is (.num 0),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .and (.between .lt (.name "i") (.name "cacheN")) (.between .lt (.name "idx") (.name "PaletteSizeY"))) (.step (.after (.name "i") true))
              (.block [
                .read (.name "use_palette_color_cache_y") (some (.call "L" [.num 1])),
                .branch (.name "use_palette_color_cache_y")
                  (.block [
                    .assign (.at (.name "palette_colors_y") (.name "idx")) .is (.at (.name "PaletteCache") (.name "i")),
                    .step (.after (.name "idx") true)]) .skip]),
            .branch (.between .lt (.name "idx") (.name "PaletteSizeY"))
              (.block [
                .read (.at (.name "palette_colors_y") (.name "idx")) (some (.call "L" [.name "BitDepth"])),
                .step (.after (.name "idx") true)]) .skip,
            .branch (.between .lt (.name "idx") (.name "PaletteSizeY"))
              (.block [
                .assign (.name "minBits") .is (.between .minus (.name "BitDepth") (.num 3)),
                .read (.name "palette_num_extra_bits_y") (some (.call "L" [.num 2])),
                .assign (.name "paletteBits") .is (.between .plus (.name "minBits") (.name "palette_num_extra_bits_y"))]) .skip,
            .whileLoop (.between .lt (.name "idx") (.name "PaletteSizeY"))
              (.block [
                .read (.name "palette_delta_y") (some (.call "L" [.name "paletteBits"])),
                .step (.after (.name "palette_delta_y") true),
                .assign (.at (.name "palette_colors_y") (.name "idx")) .is (.call "Clip1" [.between .plus (.at (.name "palette_colors_y") (.between .minus (.name "idx") (.num 1))) (.name "palette_delta_y")]),
                .assign (.name "range") .is (.between .minus (.between .minus (.paren (.between .left (.num 1) (.name "BitDepth"))) (.at (.name "palette_colors_y") (.name "idx"))) (.num 1)),
                .assign (.name "paletteBits") .is (.call "Min" [.name "paletteBits", .call "CeilLog2" [.name "range"]]),
                .step (.after (.name "idx") true)]),
            .step (.call "sort" [.name "palette_colors_y", .num 0, .between .minus (.name "PaletteSizeY") (.num 1)])]) .skip]) .skip,
    .branch (.between .and (.name "HasChroma") (.between .eq (.name "UVMode") (.name "DC_PRED")))
      (.block [
        .read (.name "has_palette_uv") (some (.call "S" [])),
        .branch (.name "has_palette_uv")
          (.block [
            .read (.name "palette_size_uv_minus_2") (some (.call "S" [])),
            .assign (.name "PaletteSizeUV") .is (.between .plus (.name "palette_size_uv_minus_2") (.num 2)),
            .assign (.name "cacheN") .is (.call "get_palette_cache" [.num 1]),
            .assign (.name "idx") .is (.num 0),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .and (.between .lt (.name "i") (.name "cacheN")) (.between .lt (.name "idx") (.name "PaletteSizeUV"))) (.step (.after (.name "i") true))
              (.block [
                .read (.name "use_palette_color_cache_u") (some (.call "L" [.num 1])),
                .branch (.name "use_palette_color_cache_u")
                  (.block [
                    .assign (.at (.name "palette_colors_u") (.name "idx")) .is (.at (.name "PaletteCache") (.name "i")),
                    .step (.after (.name "idx") true)]) .skip]),
            .branch (.between .lt (.name "idx") (.name "PaletteSizeUV"))
              (.block [
                .read (.at (.name "palette_colors_u") (.name "idx")) (some (.call "L" [.name "BitDepth"])),
                .step (.after (.name "idx") true)]) .skip,
            .branch (.between .lt (.name "idx") (.name "PaletteSizeUV"))
              (.block [
                .assign (.name "minBits") .is (.between .minus (.name "BitDepth") (.num 3)),
                .read (.name "palette_num_extra_bits_u") (some (.call "L" [.num 2])),
                .assign (.name "paletteBits") .is (.between .plus (.name "minBits") (.name "palette_num_extra_bits_u"))]) .skip,
            .whileLoop (.between .lt (.name "idx") (.name "PaletteSizeUV"))
              (.block [
                .read (.name "palette_delta_u") (some (.call "L" [.name "paletteBits"])),
                .assign (.at (.name "palette_colors_u") (.name "idx")) .is (.call "Clip1" [.between .plus (.at (.name "palette_colors_u") (.between .minus (.name "idx") (.num 1))) (.name "palette_delta_u")]),
                .assign (.name "range") .is (.between .minus (.paren (.between .left (.num 1) (.name "BitDepth"))) (.at (.name "palette_colors_u") (.name "idx"))),
                .assign (.name "paletteBits") .is (.call "Min" [.name "paletteBits", .call "CeilLog2" [.name "range"]]),
                .step (.after (.name "idx") true)]),
            .step (.call "sort" [.name "palette_colors_u", .num 0, .between .minus (.name "PaletteSizeUV") (.num 1)]),
            .read (.name "delta_encode_palette_colors_v") (some (.call "L" [.num 1])),
            .branch (.name "delta_encode_palette_colors_v")
              (.block [
                .assign (.name "minBits") .is (.between .minus (.name "BitDepth") (.num 4)),
                .assign (.name "maxVal") .is (.between .left (.num 1) (.name "BitDepth")),
                .read (.name "palette_num_extra_bits_v") (some (.call "L" [.num 2])),
                .assign (.name "paletteBits") .is (.between .plus (.name "minBits") (.name "palette_num_extra_bits_v")),
                .read (.at (.name "palette_colors_v") (.num 0)) (some (.call "L" [.name "BitDepth"])),
                .forLoop (.assign (.name "idx") .is (.num 1)) (.between .lt (.name "idx") (.name "PaletteSizeUV")) (.step (.after (.name "idx") true))
                  (.block [
                    .read (.name "palette_delta_v") (some (.call "L" [.name "paletteBits"])),
                    .branch (.name "palette_delta_v")
                      (.block [
                        .read (.name "palette_delta_sign_bit_v") (some (.call "L" [.num 1])),
                        .branch (.name "palette_delta_sign_bit_v")
                          (.block [
                            .assign (.name "palette_delta_v") .is (.before .minus (.name "palette_delta_v"))]) .skip]) .skip,
                    .assign (.name "val") .is (.between .plus (.at (.name "palette_colors_v") (.between .minus (.name "idx") (.num 1))) (.name "palette_delta_v")),
                    .branch (.between .lt (.name "val") (.num 0))
                      (.assign (.name "val") .plus (.name "maxVal")) .skip,
                    .branch (.between .ge (.name "val") (.name "maxVal"))
                      (.assign (.name "val") .minus (.name "maxVal")) .skip,
                    .assign (.at (.name "palette_colors_v") (.name "idx")) .is (.call "Clip1" [.name "val"])])])
              (.block [
                .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.name "PaletteSizeUV")) (.step (.after (.name "idx") true))
                  (.block [
                    .read (.at (.name "palette_colors_v") (.name "idx")) (some (.call "L" [.name "BitDepth"]))])])]) .skip]) .skip]

/-- Av1 5.11.46. -/
def get_palette_cache : Function where
  name := "get_palette_cache"
  «section» := "5.11.46"
  parameters := ["plane"]
  body := [
    .assign (.name "aboveN") .is (.num 0),
    .branch (.between .mod (.paren (.between .times (.name "MiRow") (.name "MI_SIZE"))) (.num 64))
      (.block [
        .assign (.name "aboveN") .is (.at (.at (.at (.name "PaletteSizes") (.name "plane")) (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol"))]) .skip,
    .assign (.name "leftN") .is (.num 0),
    .branch (.name "AvailL")
      (.block [
        .assign (.name "leftN") .is (.at (.at (.at (.name "PaletteSizes") (.name "plane")) (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1)))]) .skip,
    .assign (.name "aboveIdx") .is (.num 0),
    .assign (.name "leftIdx") .is (.num 0),
    .assign (.name "n") .is (.num 0),
    .whileLoop (.between .and (.between .lt (.name "aboveIdx") (.name "aboveN")) (.between .lt (.name "leftIdx") (.name "leftN")))
      (.block [
        .assign (.name "aboveC") .is (.at (.at (.at (.at (.name "PaletteColors") (.name "plane")) (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.name "aboveIdx")),
        .assign (.name "leftC") .is (.at (.at (.at (.at (.name "PaletteColors") (.name "plane")) (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.name "leftIdx")),
        .branch (.between .lt (.name "leftC") (.name "aboveC"))
          (.block [
            .branch (.between .or (.between .eq (.name "n") (.num 0)) (.between .ne (.name "leftC") (.at (.name "PaletteCache") (.between .minus (.name "n") (.num 1)))))
              (.block [
                .assign (.at (.name "PaletteCache") (.name "n")) .is (.name "leftC"),
                .step (.after (.name "n") true)]) .skip,
            .step (.after (.name "leftIdx") true)])
          (.block [
            .branch (.between .or (.between .eq (.name "n") (.num 0)) (.between .ne (.name "aboveC") (.at (.name "PaletteCache") (.between .minus (.name "n") (.num 1)))))
              (.block [
                .assign (.at (.name "PaletteCache") (.name "n")) .is (.name "aboveC"),
                .step (.after (.name "n") true)]) .skip,
            .step (.after (.name "aboveIdx") true),
            .branch (.between .eq (.name "leftC") (.name "aboveC"))
              (.block [
                .step (.after (.name "leftIdx") true)]) .skip])]),
    .whileLoop (.between .lt (.name "aboveIdx") (.name "aboveN"))
      (.block [
        .assign (.name "val") .is (.at (.at (.at (.at (.name "PaletteColors") (.name "plane")) (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")) (.name "aboveIdx")),
        .step (.after (.name "aboveIdx") true),
        .branch (.between .or (.between .eq (.name "n") (.num 0)) (.between .ne (.name "val") (.at (.name "PaletteCache") (.between .minus (.name "n") (.num 1)))))
          (.block [
            .assign (.at (.name "PaletteCache") (.name "n")) .is (.name "val"),
            .step (.after (.name "n") true)]) .skip]),
    .whileLoop (.between .lt (.name "leftIdx") (.name "leftN"))
      (.block [
        .assign (.name "val") .is (.at (.at (.at (.at (.name "PaletteColors") (.name "plane")) (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))) (.name "leftIdx")),
        .step (.after (.name "leftIdx") true),
        .branch (.between .or (.between .eq (.name "n") (.num 0)) (.between .ne (.name "val") (.at (.name "PaletteCache") (.between .minus (.name "n") (.num 1)))))
          (.block [
            .assign (.at (.name "PaletteCache") (.name "n")) .is (.name "val"),
            .step (.after (.name "n") true)]) .skip]),
    .give (some (.name "n"))]

/-- Av1 5.11.47. -/
def transform_type : Function where
  name := "transform_type"
  «section» := "5.11.47"
  parameters := ["x4", "y4", "txSz"]
  body := [
    .assign (.name "set") .is (.call "get_tx_set" [.name "txSz"]),
    .branch (.between .and (.between .gt (.name "set") (.num 0)) (.between .gt (.paren (.choice (.name "segmentation_enabled") (.call "get_qindex" [.num 1, .name "segment_id"]) (.name "base_q_idx"))) (.num 0)))
      (.block [
        .branch (.name "is_inter")
          (.block [
            .read (.name "inter_tx_type") (some (.call "S" [])),
            .branch (.between .eq (.name "set") (.name "TX_SET_INTER_1"))
              (.assign (.name "TxType") .is (.at (.name "Tx_Type_Inter_Inv_Set1") (.name "inter_tx_type")))
              (.branch (.between .eq (.name "set") (.name "TX_SET_INTER_2"))
                (.assign (.name "TxType") .is (.at (.name "Tx_Type_Inter_Inv_Set2") (.name "inter_tx_type")))
                (.assign (.name "TxType") .is (.at (.name "Tx_Type_Inter_Inv_Set3") (.name "inter_tx_type"))))])
          (.block [
            .read (.name "intra_tx_type") (some (.call "S" [])),
            .branch (.between .eq (.name "set") (.name "TX_SET_INTRA_1"))
              (.assign (.name "TxType") .is (.at (.name "Tx_Type_Intra_Inv_Set1") (.name "intra_tx_type")))
              (.assign (.name "TxType") .is (.at (.name "Tx_Type_Intra_Inv_Set2") (.name "intra_tx_type")))])])
      (.block [
        .assign (.name "TxType") .is (.name "DCT_DCT")]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.paren (.between .right (.at (.name "Tx_Width") (.name "txSz")) (.num 2)))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.paren (.between .right (.at (.name "Tx_Height") (.name "txSz")) (.num 2)))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "TxTypes") (.between .plus (.name "y4") (.name "j"))) (.between .plus (.name "x4") (.name "i"))) .is (.name "TxType")])])]

/-- Av1 5.11.47. -/
def Tx_Type_Intra_Inv_Set1 : Table where
  name := "Tx_Type_Intra_Inv_Set1"
  «section» := "5.11.47"
  sizes := [.num 7]
  values := .written (.list [.name "IDTX", .name "DCT_DCT", .name "V_DCT", .name "H_DCT", .name "ADST_ADST", .name "ADST_DCT", .name "DCT_ADST"])

/-- Av1 5.11.47. -/
def Tx_Type_Intra_Inv_Set2 : Table where
  name := "Tx_Type_Intra_Inv_Set2"
  «section» := "5.11.47"
  sizes := [.num 5]
  values := .written (.list [.name "IDTX", .name "DCT_DCT", .name "ADST_ADST", .name "ADST_DCT", .name "DCT_ADST"])

/-- Av1 5.11.47. -/
def Tx_Type_Inter_Inv_Set1 : Table where
  name := "Tx_Type_Inter_Inv_Set1"
  «section» := "5.11.47"
  sizes := [.num 16]
  values := .written (.list [.name "IDTX", .name "V_DCT", .name "H_DCT", .name "V_ADST", .name "H_ADST", .name "V_FLIPADST", .name "H_FLIPADST", .name "DCT_DCT", .name "ADST_DCT", .name "DCT_ADST", .name "FLIPADST_DCT", .name "DCT_FLIPADST", .name "ADST_ADST", .name "FLIPADST_FLIPADST", .name "ADST_FLIPADST", .name "FLIPADST_ADST"])

/-- Av1 5.11.47. -/
def Tx_Type_Inter_Inv_Set2 : Table where
  name := "Tx_Type_Inter_Inv_Set2"
  «section» := "5.11.47"
  sizes := [.num 12]
  values := .written (.list [.name "IDTX", .name "V_DCT", .name "H_DCT", .name "DCT_DCT", .name "ADST_DCT", .name "DCT_ADST", .name "FLIPADST_DCT", .name "DCT_FLIPADST", .name "ADST_ADST", .name "FLIPADST_FLIPADST", .name "ADST_FLIPADST", .name "FLIPADST_ADST"])

/-- Av1 5.11.47. -/
def Tx_Type_Inter_Inv_Set3 : Table where
  name := "Tx_Type_Inter_Inv_Set3"
  «section» := "5.11.47"
  sizes := [.num 2]
  values := .written (.list [.name "IDTX", .name "DCT_DCT"])

/-- Av1 5.11.48. -/
def get_tx_set : Function where
  name := "get_tx_set"
  «section» := "5.11.48"
  parameters := ["txSz"]
  body := [
    .assign (.name "txSzSqr") .is (.at (.name "Tx_Size_Sqr") (.name "txSz")),
    .assign (.name "txSzSqrUp") .is (.at (.name "Tx_Size_Sqr_Up") (.name "txSz")),
    .branch (.between .gt (.name "txSzSqrUp") (.name "TX_32X32"))
      (.give (some (.name "TX_SET_DCTONLY"))) .skip,
    .branch (.name "is_inter")
      (.block [
        .branch (.between .or (.name "reduced_tx_set") (.between .eq (.name "txSzSqrUp") (.name "TX_32X32")))
          (.give (some (.name "TX_SET_INTER_3")))
          (.branch (.between .eq (.name "txSzSqr") (.name "TX_16X16"))
            (.give (some (.name "TX_SET_INTER_2"))) .skip),
        .give (some (.name "TX_SET_INTER_1"))])
      (.block [
        .branch (.between .eq (.name "txSzSqrUp") (.name "TX_32X32"))
          (.give (some (.name "TX_SET_DCTONLY")))
          (.branch (.name "reduced_tx_set")
            (.give (some (.name "TX_SET_INTRA_2")))
            (.branch (.between .eq (.name "txSzSqr") (.name "TX_16X16"))
              (.give (some (.name "TX_SET_INTRA_2"))) .skip)),
        .give (some (.name "TX_SET_INTRA_1"))])]

/-- Av1 5.11.49. -/
def palette_tokens : Function where
  name := "palette_tokens"
  «section» := "5.11.49"
  parameters := []
  body := [
    .assign (.name "blockHeight") .is (.at (.name "Block_Height") (.name "MiSize")),
    .assign (.name "blockWidth") .is (.at (.name "Block_Width") (.name "MiSize")),
    .assign (.name "onscreenHeight") .is (.call "Min" [.name "blockHeight", .between .times (.paren (.between .minus (.name "MiRows") (.name "MiRow"))) (.name "MI_SIZE")]),
    .assign (.name "onscreenWidth") .is (.call "Min" [.name "blockWidth", .between .times (.paren (.between .minus (.name "MiCols") (.name "MiCol"))) (.name "MI_SIZE")]),
    .branch (.name "PaletteSizeY")
      (.block [
        .read (.name "color_index_map_y") (some (.call "NS" [.name "PaletteSizeY"])),
        .assign (.at (.at (.name "ColorMapY") (.num 0)) (.num 0)) .is (.name "color_index_map_y"),
        .forLoop (.assign (.name "i") .is (.num 1)) (.between .lt (.name "i") (.between .minus (.between .plus (.name "onscreenHeight") (.name "onscreenWidth")) (.num 1))) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.call "Min" [.name "i", .between .minus (.name "onscreenWidth") (.num 1)])) (.between .ge (.name "j") (.call "Max" [.num 0, .between .plus (.between .minus (.name "i") (.name "onscreenHeight")) (.num 1)])) (.step (.after (.name "j") false))
              (.block [
                .step (.call "get_palette_color_context" [.name "ColorMapY", .paren (.between .minus (.name "i") (.name "j")), .name "j", .name "PaletteSizeY"]),
                .read (.name "palette_color_idx_y") (some (.call "S" [])),
                .assign (.at (.at (.name "ColorMapY") (.between .minus (.name "i") (.name "j"))) (.name "j")) .is (.at (.name "ColorOrder") (.name "palette_color_idx_y"))])]),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "onscreenHeight")) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.name "onscreenWidth")) (.between .lt (.name "j") (.name "blockWidth")) (.step (.after (.name "j") true))
              (.block [
                .assign (.at (.at (.name "ColorMapY") (.name "i")) (.name "j")) .is (.at (.at (.name "ColorMapY") (.name "i")) (.between .minus (.name "onscreenWidth") (.num 1)))])]),
        .forLoop (.assign (.name "i") .is (.name "onscreenHeight")) (.between .lt (.name "i") (.name "blockHeight")) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "blockWidth")) (.step (.after (.name "j") true))
              (.block [
                .assign (.at (.at (.name "ColorMapY") (.name "i")) (.name "j")) .is (.at (.at (.name "ColorMapY") (.between .minus (.name "onscreenHeight") (.num 1))) (.name "j"))])])]) .skip,
    .branch (.name "PaletteSizeUV")
      (.block [
        .read (.name "color_index_map_uv") (some (.call "NS" [.name "PaletteSizeUV"])),
        .assign (.at (.at (.name "ColorMapUV") (.num 0)) (.num 0)) .is (.name "color_index_map_uv"),
        .assign (.name "blockHeight") .is (.between .right (.name "blockHeight") (.name "subsampling_y")),
        .assign (.name "blockWidth") .is (.between .right (.name "blockWidth") (.name "subsampling_x")),
        .assign (.name "onscreenHeight") .is (.between .right (.name "onscreenHeight") (.name "subsampling_y")),
        .assign (.name "onscreenWidth") .is (.between .right (.name "onscreenWidth") (.name "subsampling_x")),
        .branch (.between .lt (.name "blockWidth") (.num 4))
          (.block [
            .assign (.name "blockWidth") .plus (.num 2),
            .assign (.name "onscreenWidth") .plus (.num 2)]) .skip,
        .branch (.between .lt (.name "blockHeight") (.num 4))
          (.block [
            .assign (.name "blockHeight") .plus (.num 2),
            .assign (.name "onscreenHeight") .plus (.num 2)]) .skip,
        .forLoop (.assign (.name "i") .is (.num 1)) (.between .lt (.name "i") (.between .minus (.between .plus (.name "onscreenHeight") (.name "onscreenWidth")) (.num 1))) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.call "Min" [.name "i", .between .minus (.name "onscreenWidth") (.num 1)])) (.between .ge (.name "j") (.call "Max" [.num 0, .between .plus (.between .minus (.name "i") (.name "onscreenHeight")) (.num 1)])) (.step (.after (.name "j") false))
              (.block [
                .step (.call "get_palette_color_context" [.name "ColorMapUV", .paren (.between .minus (.name "i") (.name "j")), .name "j", .name "PaletteSizeUV"]),
                .read (.name "palette_color_idx_uv") (some (.call "S" [])),
                .assign (.at (.at (.name "ColorMapUV") (.between .minus (.name "i") (.name "j"))) (.name "j")) .is (.at (.name "ColorOrder") (.name "palette_color_idx_uv"))])]),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "onscreenHeight")) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.name "onscreenWidth")) (.between .lt (.name "j") (.name "blockWidth")) (.step (.after (.name "j") true))
              (.block [
                .assign (.at (.at (.name "ColorMapUV") (.name "i")) (.name "j")) .is (.at (.at (.name "ColorMapUV") (.name "i")) (.between .minus (.name "onscreenWidth") (.num 1)))])]),
        .forLoop (.assign (.name "i") .is (.name "onscreenHeight")) (.between .lt (.name "i") (.name "blockHeight")) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "blockWidth")) (.step (.after (.name "j") true))
              (.block [
                .assign (.at (.at (.name "ColorMapUV") (.name "i")) (.name "j")) .is (.at (.at (.name "ColorMapUV") (.between .minus (.name "onscreenHeight") (.num 1))) (.name "j"))])])]) .skip]

/-- Av1 5.11.50. -/
def get_palette_color_context : Function where
  name := "get_palette_color_context"
  «section» := "5.11.50"
  parameters := ["colorMap", "r", "c", "n"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PALETTE_COLORS")) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "scores") (.name "i")) .is (.num 0),
        .assign (.at (.name "ColorOrder") (.name "i")) .is (.name "i")]),
    .branch (.between .gt (.name "c") (.num 0))
      (.block [
        .assign (.name "neighbor") .is (.at (.at (.name "colorMap") (.name "r")) (.between .minus (.name "c") (.num 1))),
        .assign (.at (.name "scores") (.name "neighbor")) .plus (.num 2)]) .skip,
    .branch (.between .and (.paren (.between .gt (.name "r") (.num 0))) (.paren (.between .gt (.name "c") (.num 0))))
      (.block [
        .assign (.name "neighbor") .is (.at (.at (.name "colorMap") (.between .minus (.name "r") (.num 1))) (.between .minus (.name "c") (.num 1))),
        .assign (.at (.name "scores") (.name "neighbor")) .plus (.num 1)]) .skip,
    .branch (.between .gt (.name "r") (.num 0))
      (.block [
        .assign (.name "neighbor") .is (.at (.at (.name "colorMap") (.between .minus (.name "r") (.num 1))) (.name "c")),
        .assign (.at (.name "scores") (.name "neighbor")) .plus (.num 2)]) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PALETTE_NUM_NEIGHBORS")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "maxScore") .is (.at (.name "scores") (.name "i")),
        .assign (.name "maxIdx") .is (.name "i"),
        .forLoop (.assign (.name "j") .is (.between .plus (.name "i") (.num 1))) (.between .lt (.name "j") (.name "n")) (.step (.after (.name "j") true))
          (.block [
            .branch (.between .gt (.at (.name "scores") (.name "j")) (.name "maxScore"))
              (.block [
                .assign (.name "maxScore") .is (.at (.name "scores") (.name "j")),
                .assign (.name "maxIdx") .is (.name "j")]) .skip]),
        .branch (.between .ne (.name "maxIdx") (.name "i"))
          (.block [
            .assign (.name "maxScore") .is (.at (.name "scores") (.name "maxIdx")),
            .assign (.name "maxColorOrder") .is (.at (.name "ColorOrder") (.name "maxIdx")),
            .forLoop (.assign (.name "k") .is (.name "maxIdx")) (.between .gt (.name "k") (.name "i")) (.step (.after (.name "k") false))
              (.block [
                .assign (.at (.name "scores") (.name "k")) .is (.at (.name "scores") (.between .minus (.name "k") (.num 1))),
                .assign (.at (.name "ColorOrder") (.name "k")) .is (.at (.name "ColorOrder") (.between .minus (.name "k") (.num 1)))]),
            .assign (.at (.name "scores") (.name "i")) .is (.name "maxScore"),
            .assign (.at (.name "ColorOrder") (.name "i")) .is (.name "maxColorOrder")]) .skip]),
    .assign (.name "ColorContextHash") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "PALETTE_NUM_NEIGHBORS")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "ColorContextHash") .plus (.between .times (.at (.name "scores") (.name "i")) (.at (.name "Palette_Color_Hash_Multipliers") (.name "i")))])]

/-- Av1 5.11.51. -/
def is_inside : Function where
  name := "is_inside"
  «section» := "5.11.51"
  parameters := ["candidateR", "candidateC"]
  body := [
    .give (some (.paren (.between .and (.between .and (.between .and (.between .ge (.name "candidateC") (.name "MiColStart")) (.between .lt (.name "candidateC") (.name "MiColEnd"))) (.between .ge (.name "candidateR") (.name "MiRowStart"))) (.between .lt (.name "candidateR") (.name "MiRowEnd")))))]

/-- Av1 5.11.52. -/
def is_inside_filter_region : Function where
  name := "is_inside_filter_region"
  «section» := "5.11.52"
  parameters := ["candidateR", "candidateC"]
  body := [
    .assign (.name "colStart") .is (.num 0),
    .assign (.name "colEnd") .is (.name "MiCols"),
    .assign (.name "rowStart") .is (.num 0),
    .assign (.name "rowEnd") .is (.name "MiRows"),
    .give (some (.paren (.between .and (.between .and (.between .and (.between .ge (.name "candidateC") (.name "colStart")) (.between .lt (.name "candidateC") (.name "colEnd"))) (.between .ge (.name "candidateR") (.name "rowStart"))) (.between .lt (.name "candidateR") (.name "rowEnd")))))]

/-- Av1 5.11.53. -/
def clamp_mv_row : Function where
  name := "clamp_mv_row"
  «section» := "5.11.53"
  parameters := ["mvec", "border"]
  body := [
    .assign (.name "bh4") .is (.at (.name "Num_4x4_Blocks_High") (.name "MiSize")),
    .assign (.name "mbToTopEdge") .is (.before .minus (.paren (.between .times (.paren (.between .times (.name "MiRow") (.name "MI_SIZE"))) (.num 8)))),
    .assign (.name "mbToBottomEdge") .is (.between .times (.paren (.between .times (.paren (.between .minus (.between .minus (.name "MiRows") (.name "bh4")) (.name "MiRow"))) (.name "MI_SIZE"))) (.num 8)),
    .give (some (.call "Clip3" [.between .minus (.name "mbToTopEdge") (.name "border"), .between .plus (.name "mbToBottomEdge") (.name "border"), .name "mvec"]))]

/-- Av1 5.11.54. -/
def clamp_mv_col : Function where
  name := "clamp_mv_col"
  «section» := "5.11.54"
  parameters := ["mvec", "border"]
  body := [
    .assign (.name "bw4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize")),
    .assign (.name "mbToLeftEdge") .is (.before .minus (.paren (.between .times (.paren (.between .times (.name "MiCol") (.name "MI_SIZE"))) (.num 8)))),
    .assign (.name "mbToRightEdge") .is (.between .times (.paren (.between .times (.paren (.between .minus (.between .minus (.name "MiCols") (.name "bw4")) (.name "MiCol"))) (.name "MI_SIZE"))) (.num 8)),
    .give (some (.call "Clip3" [.between .minus (.name "mbToLeftEdge") (.name "border"), .between .plus (.name "mbToRightEdge") (.name "border"), .name "mvec"]))]

/-- Av1 5.11.55. -/
def clear_cdef : Function where
  name := "clear_cdef"
  «section» := "5.11.55"
  parameters := ["r", "c"]
  body := [
    .assign (.at (.at (.name "cdef_idx") (.name "r")) (.name "c")) .is (.before .minus (.num 1)),
    .branch (.name "use_128x128_superblock")
      (.block [
        .assign (.name "cdefSize4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "BLOCK_64X64")),
        .assign (.at (.at (.name "cdef_idx") (.name "r")) (.between .plus (.name "c") (.name "cdefSize4"))) .is (.before .minus (.num 1)),
        .assign (.at (.at (.name "cdef_idx") (.between .plus (.name "r") (.name "cdefSize4"))) (.name "c")) .is (.before .minus (.num 1)),
        .assign (.at (.at (.name "cdef_idx") (.between .plus (.name "r") (.name "cdefSize4"))) (.between .plus (.name "c") (.name "cdefSize4"))) .is (.before .minus (.num 1))]) .skip]

/-- Av1 5.11.56. -/
def read_cdef : Function where
  name := "read_cdef"
  «section» := "5.11.56"
  parameters := []
  body := [
    .branch (.between .or (.between .or (.between .or (.name "skip") (.name "CodedLossless")) (.before .not (.name "enable_cdef"))) (.name "allow_intrabc"))
      (.block [
        .give none]) .skip,
    .assign (.name "cdefSize4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "BLOCK_64X64")),
    .assign (.name "cdefMask4") .is (.before .flip (.paren (.between .minus (.name "cdefSize4") (.num 1)))),
    .assign (.name "r") .is (.between .bitAnd (.name "MiRow") (.name "cdefMask4")),
    .assign (.name "c") .is (.between .bitAnd (.name "MiCol") (.name "cdefMask4")),
    .branch (.between .eq (.at (.at (.name "cdef_idx") (.name "r")) (.name "c")) (.before .minus (.num 1)))
      (.block [
        .read (.at (.at (.name "cdef_idx") (.name "r")) (.name "c")) (some (.call "L" [.name "cdef_bits"])),
        .assign (.name "w4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize")),
        .assign (.name "h4") .is (.at (.name "Num_4x4_Blocks_High") (.name "MiSize")),
        .forLoop (.assign (.name "i") .is (.name "r")) (.between .lt (.name "i") (.between .plus (.name "r") (.name "h4"))) (.assign (.name "i") .plus (.name "cdefSize4"))
          (.block [
            .forLoop (.assign (.name "j") .is (.name "c")) (.between .lt (.name "j") (.between .plus (.name "c") (.name "w4"))) (.assign (.name "j") .plus (.name "cdefSize4"))
              (.block [
                .assign (.at (.at (.name "cdef_idx") (.name "i")) (.name "j")) .is (.at (.at (.name "cdef_idx") (.name "r")) (.name "c"))])])]) .skip]

/-- Av1 5.11.57. -/
def read_lr : Function where
  name := "read_lr"
  «section» := "5.11.57"
  parameters := ["r", "c", "bSize"]
  body := [
    .branch (.name "allow_intrabc")
      (.block [
        .give none]) .skip,
    .assign (.name "w") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "bSize")),
    .assign (.name "h") .is (.at (.name "Num_4x4_Blocks_High") (.name "bSize")),
    .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.name "NumPlanes")) (.step (.after (.name "plane") true))
      (.block [
        .branch (.between .ne (.at (.name "FrameRestorationType") (.name "plane")) (.name "RESTORE_NONE"))
          (.block [
            .assign (.name "subX") .is (.choice (.paren (.between .eq (.name "plane") (.num 0))) (.num 0) (.name "subsampling_x")),
            .assign (.name "subY") .is (.choice (.paren (.between .eq (.name "plane") (.num 0))) (.num 0) (.name "subsampling_y")),
            .assign (.name "unitSize") .is (.at (.name "LoopRestorationSize") (.name "plane")),
            .assign (.name "unitRows") .is (.call "count_units_in_frame" [.name "unitSize", .call "Round2" [.name "FrameHeight", .name "subY"]]),
            .assign (.name "unitCols") .is (.call "count_units_in_frame" [.name "unitSize", .call "Round2" [.name "UpscaledWidth", .name "subX"]]),
            .assign (.name "unitRowStart") .is (.between .over (.paren (.between .minus (.between .plus (.between .times (.name "r") (.paren (.between .right (.name "MI_SIZE") (.name "subY")))) (.name "unitSize")) (.num 1))) (.name "unitSize")),
            .assign (.name "unitRowEnd") .is (.call "Min" [.name "unitRows", .between .over (.paren (.between .minus (.between .plus (.between .times (.paren (.between .plus (.name "r") (.name "h"))) (.paren (.between .right (.name "MI_SIZE") (.name "subY")))) (.name "unitSize")) (.num 1))) (.name "unitSize")]),
            .branch (.name "use_superres")
              (.block [
                .assign (.name "numerator") .is (.between .times (.paren (.between .right (.name "MI_SIZE") (.name "subX"))) (.name "SuperresDenom")),
                .assign (.name "denominator") .is (.between .times (.name "unitSize") (.name "SUPERRES_NUM"))])
              (.block [
                .assign (.name "numerator") .is (.between .right (.name "MI_SIZE") (.name "subX")),
                .assign (.name "denominator") .is (.name "unitSize")]),
            .assign (.name "unitColStart") .is (.between .over (.paren (.between .minus (.between .plus (.between .times (.name "c") (.name "numerator")) (.name "denominator")) (.num 1))) (.name "denominator")),
            .assign (.name "unitColEnd") .is (.call "Min" [.name "unitCols", .between .over (.paren (.between .minus (.between .plus (.between .times (.paren (.between .plus (.name "c") (.name "w"))) (.name "numerator")) (.name "denominator")) (.num 1))) (.name "denominator")]),
            .forLoop (.assign (.name "unitRow") .is (.name "unitRowStart")) (.between .lt (.name "unitRow") (.name "unitRowEnd")) (.step (.after (.name "unitRow") true))
              (.block [
                .forLoop (.assign (.name "unitCol") .is (.name "unitColStart")) (.between .lt (.name "unitCol") (.name "unitColEnd")) (.step (.after (.name "unitCol") true))
                  (.block [
                    .step (.call "read_lr_unit" [.name "plane", .name "unitRow", .name "unitCol"])])])]) .skip])]

/-- Av1 5.11.57. -/
def count_units_in_frame : Function where
  name := "count_units_in_frame"
  «section» := "5.11.57"
  parameters := ["unitSize", "frameSize"]
  body := [
    .give (some (.call "Max" [.between .over (.paren (.between .plus (.name "frameSize") (.paren (.between .right (.name "unitSize") (.num 1))))) (.name "unitSize"), .num 1]))]

/-- Av1 5.11.58. -/
def read_lr_unit : Function where
  name := "read_lr_unit"
  «section» := "5.11.58"
  parameters := ["plane", "unitRow", "unitCol"]
  body := [
    .branch (.between .eq (.at (.name "FrameRestorationType") (.name "plane")) (.name "RESTORE_WIENER"))
      (.block [
        .read (.name "use_wiener") (some (.call "S" [])),
        .assign (.name "restoration_type") .is (.choice (.name "use_wiener") (.name "RESTORE_WIENER") (.name "RESTORE_NONE"))])
      (.branch (.between .eq (.at (.name "FrameRestorationType") (.name "plane")) (.name "RESTORE_SGRPROJ"))
        (.block [
          .read (.name "use_sgrproj") (some (.call "S" [])),
          .assign (.name "restoration_type") .is (.choice (.name "use_sgrproj") (.name "RESTORE_SGRPROJ") (.name "RESTORE_NONE"))])
        (.block [
          .read (.name "restoration_type") (some (.call "S" []))])),
    .assign (.at (.at (.at (.name "LrType") (.name "plane")) (.name "unitRow")) (.name "unitCol")) .is (.name "restoration_type"),
    .branch (.between .eq (.name "restoration_type") (.name "RESTORE_WIENER"))
      (.block [
        .forLoop (.assign (.name "pass") .is (.num 0)) (.between .lt (.name "pass") (.num 2)) (.step (.after (.name "pass") true))
          (.block [
            .branch (.name "plane")
              (.block [
                .assign (.name "firstCoeff") .is (.num 1),
                .assign (.at (.at (.at (.at (.at (.name "LrWiener") (.name "plane")) (.name "unitRow")) (.name "unitCol")) (.name "pass")) (.num 0)) .is (.num 0)])
              (.block [
                .assign (.name "firstCoeff") .is (.num 0)]),
            .forLoop (.assign (.name "j") .is (.name "firstCoeff")) (.between .lt (.name "j") (.num 3)) (.step (.after (.name "j") true))
              (.block [
                .assign (.name "min") .is (.at (.name "Wiener_Taps_Min") (.name "j")),
                .assign (.name "max") .is (.at (.name "Wiener_Taps_Max") (.name "j")),
                .assign (.name "k") .is (.at (.name "Wiener_Taps_K") (.name "j")),
                .assign (.name "v") .is (.call "decode_signed_subexp_with_ref_bool" [.name "min", .between .plus (.name "max") (.num 1), .name "k", .at (.at (.at (.name "RefLrWiener") (.name "plane")) (.name "pass")) (.name "j")]),
                .assign (.at (.at (.at (.at (.at (.name "LrWiener") (.name "plane")) (.name "unitRow")) (.name "unitCol")) (.name "pass")) (.name "j")) .is (.name "v"),
                .assign (.at (.at (.at (.name "RefLrWiener") (.name "plane")) (.name "pass")) (.name "j")) .is (.name "v")])])])
      (.branch (.between .eq (.name "restoration_type") (.name "RESTORE_SGRPROJ"))
        (.block [
          .read (.name "lr_sgr_set") (some (.call "L" [.name "SGRPROJ_PARAMS_BITS"])),
          .assign (.at (.at (.at (.name "LrSgrSet") (.name "plane")) (.name "unitRow")) (.name "unitCol")) .is (.name "lr_sgr_set"),
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
            (.block [
              .assign (.name "radius") .is (.at (.at (.name "Sgr_Params") (.name "lr_sgr_set")) (.between .times (.name "i") (.num 2))),
              .assign (.name "min") .is (.at (.name "Sgrproj_Xqd_Min") (.name "i")),
              .assign (.name "max") .is (.at (.name "Sgrproj_Xqd_Max") (.name "i")),
              .branch (.name "radius")
                (.block [
                  .assign (.name "v") .is (.call "decode_signed_subexp_with_ref_bool" [.name "min", .between .plus (.name "max") (.num 1), .name "SGRPROJ_PRJ_SUBEXP_K", .at (.at (.name "RefSgrXqd") (.name "plane")) (.name "i")])])
                (.block [
                  .assign (.name "v") .is (.num 0),
                  .branch (.between .eq (.name "i") (.num 1))
                    (.block [
                      .assign (.name "v") .is (.call "Clip3" [.name "min", .name "max", .between .minus (.paren (.between .left (.num 1) (.name "SGRPROJ_PRJ_BITS"))) (.at (.at (.name "RefSgrXqd") (.name "plane")) (.num 0))])]) .skip]),
              .assign (.at (.at (.at (.at (.name "LrSgrXqd") (.name "plane")) (.name "unitRow")) (.name "unitCol")) (.name "i")) .is (.name "v"),
              .assign (.at (.at (.name "RefSgrXqd") (.name "plane")) (.name "i")) .is (.name "v")])]) .skip)]

/-- Av1 5.11.58. -/
def Wiener_Taps_Min : Table where
  name := "Wiener_Taps_Min"
  «section» := "5.11.58"
  sizes := [.num 3]
  values := .numbers [3] 5 (-23) [
    0x1812]

/-- Av1 5.11.58. -/
def Wiener_Taps_Max : Table where
  name := "Wiener_Taps_Max"
  «section» := "5.11.58"
  sizes := [.num 3]
  values := .numbers [3] 6 (8) [
    0x26002]

/-- Av1 5.11.58. -/
def Wiener_Taps_K : Table where
  name := "Wiener_Taps_K"
  «section» := "5.11.58"
  sizes := [.num 3]
  values := .numbers [3] 2 (1) [
    0x24]

/-- Av1 5.11.58. -/
def Sgrproj_Xqd_Min : Table where
  name := "Sgrproj_Xqd_Min"
  «section» := "5.11.58"
  sizes := [.num 2]
  values := .numbers [2] 7 (-96) [
    0x2000]

/-- Av1 5.11.58. -/
def Sgrproj_Xqd_Max : Table where
  name := "Sgrproj_Xqd_Max"
  «section» := "5.11.58"
  sizes := [.num 2]
  values := .numbers [2] 7 (31) [
    0x2000]

/-- Av1 5.11.58. -/
def decode_signed_subexp_with_ref_bool : Function where
  name := "decode_signed_subexp_with_ref_bool"
  «section» := "5.11.58"
  parameters := ["low", "high", "k", "r"]
  body := [
    .assign (.name "x") .is (.call "decode_unsigned_subexp_with_ref_bool" [.between .minus (.name "high") (.name "low"), .name "k", .between .minus (.name "r") (.name "low")]),
    .give (some (.between .plus (.name "x") (.name "low")))]

/-- Av1 5.11.58. -/
def decode_unsigned_subexp_with_ref_bool : Function where
  name := "decode_unsigned_subexp_with_ref_bool"
  «section» := "5.11.58"
  parameters := ["mx", "k", "r"]
  body := [
    .assign (.name "v") .is (.call "decode_subexp_bool" [.name "mx", .name "k"]),
    .branch (.between .le (.paren (.between .left (.name "r") (.num 1))) (.name "mx"))
      (.block [
        .give (some (.call "inverse_recenter" [.name "r", .name "v"]))])
      (.block [
        .give (some (.between .minus (.between .minus (.name "mx") (.num 1)) (.call "inverse_recenter" [.between .minus (.between .minus (.name "mx") (.num 1)) (.name "r"), .name "v"])))])]

/-- Av1 5.11.58. -/
def decode_subexp_bool : Function where
  name := "decode_subexp_bool"
  «section» := "5.11.58"
  parameters := ["numSyms", "k"]
  body := [
    .assign (.name "i") .is (.num 0),
    .assign (.name "mk") .is (.num 0),
    .whileLoop (.num 1)
      (.block [
        .assign (.name "b2") .is (.choice (.name "i") (.between .minus (.between .plus (.name "k") (.name "i")) (.num 1)) (.name "k")),
        .assign (.name "a") .is (.between .left (.num 1) (.name "b2")),
        .branch (.between .le (.name "numSyms") (.between .plus (.name "mk") (.between .times (.num 3) (.name "a"))))
          (.block [
            .read (.name "subexp_unif_bools") (some (.call "NS" [.between .minus (.name "numSyms") (.name "mk")])),
            .give (some (.between .plus (.name "subexp_unif_bools") (.name "mk")))])
          (.block [
            .read (.name "subexp_more_bools") (some (.call "L" [.num 1])),
            .branch (.name "subexp_more_bools")
              (.block [
                .step (.after (.name "i") true),
                .assign (.name "mk") .plus (.name "a")])
              (.block [
                .read (.name "subexp_bools") (some (.call "L" [.name "b2"])),
                .give (some (.between .plus (.name "subexp_bools") (.name "mk")))])])])]

/-- Av1 5.11.46, from its words. -/
def sort : Function where
  name := "sort"
  «section» := "5.11.46"
  parameters := ["arr", "i1", "i2"]
  body := [
    .forLoop (.assign (.name "i") .is (.between .plus (.name "i1") (.num 1))) (.between .le (.name "i") (.name "i2")) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.name "i")) (.between .and (.between .gt (.name "j") (.name "i1")) (.between .gt (.at (.name "arr") (.between .minus (.name "j") (.num 1))) (.at (.name "arr") (.name "j")))) (.step (.after (.name "j") false))
          (.block [
            .assign (.name "other") .is (.at (.name "arr") (.between .minus (.name "j") (.num 1))),
            .assign (.at (.name "arr") (.between .minus (.name "j") (.num 1))) .is (.at (.name "arr") (.name "j")),
            .assign (.at (.name "arr") (.name "j")) .is (.name "other")])])]

end Codecs.Av1
