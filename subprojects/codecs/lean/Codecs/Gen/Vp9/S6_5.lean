-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 6.5 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 6.5.1. -/
def find_mv_refs : Function where
  name := "find_mv_refs"
  «section» := "6.5.1"
  parameters := ["refFrame", "block"]
  body := [
    .assign (.name "RefMvCount") .is (.num 0),
    .assign (.name "differentRefFound") .is (.num 0),
    .assign (.name "contextCounter") .is (.num 0),
    .assign (.at (.name "RefListMv") (.num 0)) .is (.name "ZeroMv"),
    .assign (.at (.name "RefListMv") (.num 1)) .is (.name "ZeroMv"),
    .assign (.name "mv_ref_search") .is (.at (.name "mv_ref_blocks") (.name "MiSize")),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "candidateR") .is (.between .plus (.name "MiRow") (.at (.at (.name "mv_ref_search") (.name "i")) (.num 0))),
        .assign (.name "candidateC") .is (.between .plus (.name "MiCol") (.at (.at (.name "mv_ref_search") (.name "i")) (.num 1))),
        .branch (.call "is_inside" [.name "candidateR", .name "candidateC"])
          (.block [
            .assign (.name "differentRefFound") .is (.num 1),
            .assign (.name "contextCounter") .plus (.at (.name "mode_2_counter") (.at (.at (.name "YModes") (.name "candidateR")) (.name "candidateC"))),
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
              (.block [
                .branch (.between .eq (.at (.at (.at (.name "RefFrames") (.name "candidateR")) (.name "candidateC")) (.name "j")) (.name "refFrame"))
                  (.block [
                    .step (.call "get_sub_block_mv" [.name "candidateR", .name "candidateC", .name "j", .at (.at (.name "mv_ref_search") (.name "i")) (.num 1), .name "block"]),
                    .step (.call "add_mv_ref_list" [.name "j"]),
                    .leave]) .skip])]) .skip]),
    .forLoop (.assign (.name "i") .is (.num 2)) (.between .lt (.name "i") (.name "MVREF_NEIGHBOURS")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "candidateR") .is (.between .plus (.name "MiRow") (.at (.at (.name "mv_ref_search") (.name "i")) (.num 0))),
        .assign (.name "candidateC") .is (.between .plus (.name "MiCol") (.at (.at (.name "mv_ref_search") (.name "i")) (.num 1))),
        .branch (.call "is_inside" [.name "candidateR", .name "candidateC"])
          (.block [
            .assign (.name "differentRefFound") .is (.num 1),
            .step (.call "if_same_ref_frame_add_mv" [.name "candidateR", .name "candidateC", .name "refFrame", .num 0])]) .skip]),
    .branch (.name "UsePrevFrameMvs")
      (.block [
        .step (.call "if_same_ref_frame_add_mv" [.name "MiRow", .name "MiCol", .name "refFrame", .num 1])]) .skip,
    .branch (.name "differentRefFound")
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "MVREF_NEIGHBOURS")) (.step (.after (.name "i") true))
          (.block [
            .assign (.name "candidateR") .is (.between .plus (.name "MiRow") (.at (.at (.name "mv_ref_search") (.name "i")) (.num 0))),
            .assign (.name "candidateC") .is (.between .plus (.name "MiCol") (.at (.at (.name "mv_ref_search") (.name "i")) (.num 1))),
            .branch (.call "is_inside" [.name "candidateR", .name "candidateC"])
              (.block [
                .step (.call "if_diff_ref_frame_add_mv" [.name "candidateR", .name "candidateC", .name "refFrame", .num 0])]) .skip])]) .skip,
    .branch (.name "UsePrevFrameMvs")
      (.block [
        .step (.call "if_diff_ref_frame_add_mv" [.name "MiRow", .name "MiCol", .name "refFrame", .num 1])]) .skip,
    .assign (.at (.name "ModeContext") (.name "refFrame")) .is (.at (.name "counter_to_context") (.name "contextCounter")),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "MAX_MV_REF_CANDIDATES")) (.step (.after (.name "i") true))
      (.step (.call "clamp_mv_ref" [.name "i"]))]

/-- Vp9 6.5.1. -/
def mv_ref_blocks : Table where
  name := "mv_ref_blocks"
  «section» := "6.5.1"
  sizes := [.name "BLOCK_SIZES", .name "MVREF_NEIGHBOURS", .num 2]
  values := .numbers [13, 8, 2] 4 (-3) [
    0x1112211331222332111221133122233211122113312223321112211331222332,
    0x30034222253223000330222442233221121331224223321221311322243223,
    0x5203302225722332253003225227322300033022255224420003302422522332,
    0x9223322227722662]

/-- Vp9 6.5.1. -/
def mode_2_counter : Table where
  name := "mode_2_counter"
  «section» := "6.5.1"
  sizes := [.name "MB_MODE_COUNT"]
  values := .numbers [14] 4 (0) [
    0x13009999999999]

/-- Vp9 6.5.1. -/
def counter_to_context : Table where
  name := "counter_to_context"
  «section» := "6.5.1"
  sizes := [.num 19]
  values := .written (.list [.name "BOTH_PREDICTED", .name "NEW_PLUS_NON_INTRA", .name "BOTH_NEW", .name "ZERO_PLUS_PREDICTED", .name "NEW_PLUS_NON_INTRA", .name "INVALID_CASE", .name "BOTH_ZERO", .name "INVALID_CASE", .name "INVALID_CASE", .name "INTRA_PLUS_NON_INTRA", .name "INTRA_PLUS_NON_INTRA", .name "INVALID_CASE", .name "INTRA_PLUS_NON_INTRA", .name "INVALID_CASE", .name "INVALID_CASE", .name "INVALID_CASE", .name "INVALID_CASE", .name "INVALID_CASE", .name "BOTH_INTRA"])

/-- Vp9 6.5.2. -/
def is_inside : Function where
  name := "is_inside"
  «section» := "6.5.2"
  parameters := ["candidateR", "candidateC"]
  body := [
    .give (some (.paren (.between .and (.between .and (.between .and (.between .ge (.name "candidateR") (.num 0)) (.between .lt (.name "candidateR") (.name "MiRows"))) (.between .ge (.name "candidateC") (.name "MiColStart"))) (.between .lt (.name "candidateC") (.name "MiColEnd")))))]

/-- Vp9 6.5.3. -/
def clamp_mv_ref : Function where
  name := "clamp_mv_ref"
  «section» := "6.5.3"
  parameters := ["i"]
  body := [
    .assign (.at (.at (.name "RefListMv") (.name "i")) (.num 0)) .is (.call "clamp_mv_row" [.at (.at (.name "RefListMv") (.name "i")) (.num 0), .name "MV_BORDER"]),
    .assign (.at (.at (.name "RefListMv") (.name "i")) (.num 1)) .is (.call "clamp_mv_col" [.at (.at (.name "RefListMv") (.name "i")) (.num 1), .name "MV_BORDER"])]

/-- Vp9 6.5.4. -/
def clamp_mv_row : Function where
  name := "clamp_mv_row"
  «section» := "6.5.4"
  parameters := ["mvec", "border"]
  body := [
    .assign (.name "bh") .is (.at (.name "num_8x8_blocks_high_lookup") (.name "MiSize")),
    .assign (.name "mbToTopEdge") .is (.before .minus (.paren (.between .times (.paren (.between .times (.name "MiRow") (.name "MI_SIZE"))) (.num 8)))),
    .assign (.name "mbToBottomEdge") .is (.between .times (.paren (.between .times (.paren (.between .minus (.between .minus (.name "MiRows") (.name "bh")) (.name "MiRow"))) (.name "MI_SIZE"))) (.num 8)),
    .give (some (.call "Clip3" [.between .minus (.name "mbToTopEdge") (.name "border"), .between .plus (.name "mbToBottomEdge") (.name "border"), .name "mvec"]))]

/-- Vp9 6.5.5. -/
def clamp_mv_col : Function where
  name := "clamp_mv_col"
  «section» := "6.5.5"
  parameters := ["mvec", "border"]
  body := [
    .assign (.name "bw") .is (.at (.name "num_8x8_blocks_wide_lookup") (.name "MiSize")),
    .assign (.name "mbToLeftEdge") .is (.before .minus (.paren (.between .times (.paren (.between .times (.name "MiCol") (.name "MI_SIZE"))) (.num 8)))),
    .assign (.name "mbToRightEdge") .is (.between .times (.paren (.between .times (.paren (.between .minus (.between .minus (.name "MiCols") (.name "bw")) (.name "MiCol"))) (.name "MI_SIZE"))) (.num 8)),
    .give (some (.call "Clip3" [.between .minus (.name "mbToLeftEdge") (.name "border"), .between .plus (.name "mbToRightEdge") (.name "border"), .name "mvec"]))]

/-- Vp9 6.5.6. -/
def add_mv_ref_list : Function where
  name := "add_mv_ref_list"
  «section» := "6.5.6"
  parameters := ["refList"]
  body := [
    .branch (.between .ge (.name "RefMvCount") (.num 2))
      (.give none) .skip,
    .branch (.between .gt (.name "RefMvCount") (.num 0))
      (.block [
        .branch (.between .eq (.at (.name "CandidateMv") (.name "refList")) (.at (.name "RefListMv") (.num 0)))
          (.give none) .skip]) .skip,
    .assign (.at (.name "RefListMv") (.name "RefMvCount")) .is (.at (.name "CandidateMv") (.name "refList")),
    .step (.after (.name "RefMvCount") true)]

/-- Vp9 6.5.7. -/
def if_same_ref_frame_add_mv : Function where
  name := "if_same_ref_frame_add_mv"
  «section» := "6.5.7"
  parameters := ["candidateR", "candidateC", "refFrame", "usePrev"]
  body := [
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
      (.block [
        .step (.call "get_block_mv" [.name "candidateR", .name "candidateC", .name "j", .name "usePrev"]),
        .branch (.between .eq (.at (.name "CandidateFrame") (.name "j")) (.name "refFrame"))
          (.block [
            .step (.call "add_mv_ref_list" [.name "j"]),
            .give none]) .skip])]

/-- Vp9 6.5.8. -/
def if_diff_ref_frame_add_mv : Function where
  name := "if_diff_ref_frame_add_mv"
  «section» := "6.5.8"
  parameters := ["candidateR", "candidateC", "refFrame", "usePrev"]
  body := [
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
      (.step (.call "get_block_mv" [.name "candidateR", .name "candidateC", .name "j", .name "usePrev"])),
    .assign (.name "mvsSame") .is (.paren (.between .eq (.at (.name "CandidateMv") (.num 0)) (.at (.name "CandidateMv") (.num 1)))),
    .branch (.between .and (.between .gt (.at (.name "CandidateFrame") (.num 0)) (.name "INTRA_FRAME")) (.between .ne (.at (.name "CandidateFrame") (.num 0)) (.name "refFrame")))
      (.block [
        .step (.call "scale_mv" [.num 0, .name "refFrame"]),
        .step (.call "add_mv_ref_list" [.num 0])]) .skip,
    .branch (.between .and (.between .and (.between .gt (.at (.name "CandidateFrame") (.num 1)) (.name "INTRA_FRAME")) (.between .ne (.at (.name "CandidateFrame") (.num 1)) (.name "refFrame"))) (.before .not (.name "mvsSame")))
      (.block [
        .step (.call "scale_mv" [.num 1, .name "refFrame"]),
        .step (.call "add_mv_ref_list" [.num 1])]) .skip]

/-- Vp9 6.5.9. -/
def scale_mv : Function where
  name := "scale_mv"
  «section» := "6.5.9"
  parameters := ["refList", "refFrame"]
  body := [
    .assign (.name "candFrame") .is (.at (.name "CandidateFrame") (.name "refList")),
    .branch (.between .ne (.at (.name "ref_frame_sign_bias") (.name "candFrame")) (.at (.name "ref_frame_sign_bias") (.name "refFrame")))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
        (.assign (.at (.at (.name "CandidateMv") (.name "refList")) (.name "j")) .times (.before .minus (.num 1)))) .skip]

/-- Vp9 6.5.10. -/
def get_block_mv : Function where
  name := "get_block_mv"
  «section» := "6.5.10"
  parameters := ["candidateR", "candidateC", "refList", "usePrev"]
  body := [
    .branch (.name "usePrev")
      (.block [
        .assign (.at (.name "CandidateMv") (.name "refList")) .is (.at (.at (.at (.name "PrevMvs") (.name "candidateR")) (.name "candidateC")) (.name "refList")),
        .assign (.at (.name "CandidateFrame") (.name "refList")) .is (.at (.at (.at (.name "PrevRefFrames") (.name "candidateR")) (.name "candidateC")) (.name "refList"))])
      (.block [
        .assign (.at (.name "CandidateMv") (.name "refList")) .is (.at (.at (.at (.name "Mvs") (.name "candidateR")) (.name "candidateC")) (.name "refList")),
        .assign (.at (.name "CandidateFrame") (.name "refList")) .is (.at (.at (.at (.name "RefFrames") (.name "candidateR")) (.name "candidateC")) (.name "refList"))])]

/-- Vp9 6.5.11. -/
def get_sub_block_mv : Function where
  name := "get_sub_block_mv"
  «section» := "6.5.11"
  parameters := ["candidateR", "candidateC", "refList", "deltaCol", "block"]
  body := [
    .assign (.name "idx") .is (.choice (.paren (.between .ge (.name "block") (.num 0))) (.at (.at (.name "idx_n_column_to_subblock") (.name "block")) (.between .eq (.name "deltaCol") (.num 0))) (.num 3)),
    .assign (.at (.name "CandidateMv") (.name "refList")) .is (.at (.at (.at (.at (.name "SubMvs") (.name "candidateR")) (.name "candidateC")) (.name "refList")) (.name "idx"))]

/-- Vp9 6.5.11. -/
def idx_n_column_to_subblock : Table where
  name := "idx_n_column_to_subblock"
  «section» := "6.5.11"
  sizes := [.num 4, .num 2]
  values := .numbers [4, 2] 2 (1) [
    0xa684]

/-- Vp9 6.5.12. -/
def find_best_ref_mvs : Function where
  name := "find_best_ref_mvs"
  «section» := "6.5.12"
  parameters := ["refList"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "MAX_MV_REF_CANDIDATES")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "deltaRow") .is (.at (.at (.name "RefListMv") (.name "i")) (.num 0)),
        .assign (.name "deltaCol") .is (.at (.at (.name "RefListMv") (.name "i")) (.num 1)),
        .branch (.between .or (.before .not (.name "allow_high_precision_mv")) (.before .not (.call "use_mv_hp" [.at (.name "RefListMv") (.name "i")])))
          (.block [
            .branch (.between .bitAnd (.name "deltaRow") (.num 1))
              (.assign (.name "deltaRow") .plus (.paren (.choice (.between .gt (.name "deltaRow") (.num 0)) (.before .minus (.num 1)) (.num 1)))) .skip,
            .branch (.between .bitAnd (.name "deltaCol") (.num 1))
              (.assign (.name "deltaCol") .plus (.paren (.choice (.between .gt (.name "deltaCol") (.num 0)) (.before .minus (.num 1)) (.num 1)))) .skip]) .skip,
        .assign (.at (.at (.name "RefListMv") (.name "i")) (.num 0)) .is (.call "clamp_mv_row" [.name "deltaRow", .between .left (.paren (.between .minus (.name "BORDERINPIXELS") (.name "INTERP_EXTEND"))) (.num 3)]),
        .assign (.at (.at (.name "RefListMv") (.name "i")) (.num 1)) .is (.call "clamp_mv_col" [.name "deltaCol", .between .left (.paren (.between .minus (.name "BORDERINPIXELS") (.name "INTERP_EXTEND"))) (.num 3)])]),
    .assign (.at (.name "NearestMv") (.name "refList")) .is (.at (.name "RefListMv") (.num 0)),
    .assign (.at (.name "NearMv") (.name "refList")) .is (.at (.name "RefListMv") (.num 1)),
    .assign (.at (.name "BestMv") (.name "refList")) .is (.at (.name "RefListMv") (.num 0))]

/-- Vp9 6.5.13. -/
def use_mv_hp : Function where
  name := "use_mv_hp"
  «section» := "6.5.13"
  parameters := ["deltaMv"]
  body := [
    .give (some (.paren (.between .and (.between .lt (.paren (.between .right (.call "Abs" [.at (.name "deltaMv") (.num 0)]) (.num 3))) (.name "COMPANDED_MVREF_THRESH")) (.between .lt (.paren (.between .right (.call "Abs" [.at (.name "deltaMv") (.num 1)]) (.num 3))) (.name "COMPANDED_MVREF_THRESH")))))]

/-- Vp9 6.5.14. -/
def append_sub8x8_mvs : Function where
  name := "append_sub8x8_mvs"
  «section» := "6.5.14"
  parameters := ["block", "refList"]
  body := [
    .step (.call "find_mv_refs" [.at (.name "ref_frame") (.name "refList"), .name "block"]),
    .assign (.name "dst") .is (.num 0),
    .branch (.between .eq (.name "block") (.num 0))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
          (.assign (.at (.name "sub8x8Mvs") (.after (.name "dst") true)) .is (.at (.name "RefListMv") (.name "i")))])
      (.branch (.between .le (.name "block") (.num 2))
        (.block [
          .assign (.at (.name "sub8x8Mvs") (.after (.name "dst") true)) .is (.at (.at (.name "BlockMvs") (.name "refList")) (.num 0))])
        (.block [
          .assign (.at (.name "sub8x8Mvs") (.after (.name "dst") true)) .is (.at (.at (.name "BlockMvs") (.name "refList")) (.num 2)),
          .forLoop (.assign (.name "idx") .is (.num 1)) (.between .and (.between .ge (.name "idx") (.num 0)) (.between .lt (.name "dst") (.num 2))) (.step (.after (.name "idx") false))
            (.branch (.between .ne (.at (.at (.name "BlockMvs") (.name "refList")) (.name "idx")) (.at (.name "sub8x8Mvs") (.num 0)))
              (.assign (.at (.name "sub8x8Mvs") (.after (.name "dst") true)) .is (.at (.at (.name "BlockMvs") (.name "refList")) (.name "idx"))) .skip)])),
    .forLoop (.assign (.name "n") .is (.num 0)) (.between .and (.between .lt (.name "n") (.num 2)) (.between .lt (.name "dst") (.num 2))) (.step (.after (.name "n") true))
      (.branch (.between .ne (.at (.name "RefListMv") (.name "n")) (.at (.name "sub8x8Mvs") (.num 0)))
        (.assign (.at (.name "sub8x8Mvs") (.after (.name "dst") true)) .is (.at (.name "RefListMv") (.name "n"))) .skip),
    .branch (.between .lt (.name "dst") (.num 2))
      (.assign (.at (.name "sub8x8Mvs") (.after (.name "dst") true)) .is (.name "ZeroMv")) .skip,
    .assign (.at (.name "NearestMv") (.name "refList")) .is (.at (.name "sub8x8Mvs") (.num 0)),
    .assign (.at (.name "NearMv") (.name "refList")) .is (.at (.name "sub8x8Mvs") (.num 1))]

end Codecs.Vp9
