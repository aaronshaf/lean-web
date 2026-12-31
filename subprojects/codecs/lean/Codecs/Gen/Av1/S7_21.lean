-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.21 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.21, from its words. -/
def load_loop_filter_params : Function where
  name := "load_loop_filter_params"
  «section» := "7.21"
  parameters := ["i"]
  body := [
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "TOTAL_REFS_PER_FRAME") (.num 1))) (.step (.after (.name "j") true))
      (.assign (.at (.name "loop_filter_ref_deltas") (.name "j")) .is (.at (.at (.name "Area_loop_filter_ref_deltas") (.name "i")) (.name "j"))),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
      (.assign (.at (.name "loop_filter_mode_deltas") (.name "j")) .is (.at (.at (.name "Area_loop_filter_mode_deltas") (.name "i")) (.name "j")))]

/-- Av1 7.21, from its words. -/
def load_segmentation_params : Function where
  name := "load_segmentation_params"
  «section» := "7.21"
  parameters := ["i"]
  body := [
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "MAX_SEGMENTS") (.num 1))) (.step (.after (.name "j") true))
      (.block [
        .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.between .minus (.name "SEG_LVL_MAX") (.num 1))) (.step (.after (.name "k") true))
          (.block [
            .assign (.at (.at (.name "FeatureEnabled") (.name "j")) (.name "k")) .is (.at (.at (.at (.name "Area_FeatureEnabled") (.name "i")) (.name "j")) (.name "k")),
            .assign (.at (.at (.name "FeatureData") (.name "j")) (.name "k")) .is (.at (.at (.at (.name "Area_FeatureData") (.name "i")) (.name "j")) (.name "k"))])])]

/-- Av1 7.21, from its words. -/
def process_7_21 : Function where
  name := "process_7_21"
  «section» := "7.21"
  parameters := []
  body := [
    .assign (.name "current_frame_id") .is (.at (.name "RefFrameId") (.name "frame_to_show_map_idx")),
    .assign (.name "UpscaledWidth") .is (.at (.name "RefUpscaledWidth") (.name "frame_to_show_map_idx")),
    .assign (.name "FrameWidth") .is (.at (.name "RefFrameWidth") (.name "frame_to_show_map_idx")),
    .assign (.name "FrameHeight") .is (.at (.name "RefFrameHeight") (.name "frame_to_show_map_idx")),
    .assign (.name "RenderWidth") .is (.at (.name "RefRenderWidth") (.name "frame_to_show_map_idx")),
    .assign (.name "RenderHeight") .is (.at (.name "RefRenderHeight") (.name "frame_to_show_map_idx")),
    .assign (.name "MiCols") .is (.at (.name "RefMiCols") (.name "frame_to_show_map_idx")),
    .assign (.name "MiRows") .is (.at (.name "RefMiRows") (.name "frame_to_show_map_idx")),
    .assign (.name "subsampling_x") .is (.at (.name "RefSubsamplingX") (.name "frame_to_show_map_idx")),
    .assign (.name "subsampling_y") .is (.at (.name "RefSubsamplingY") (.name "frame_to_show_map_idx")),
    .assign (.name "BitDepth") .is (.at (.name "RefBitDepth") (.name "frame_to_show_map_idx")),
    .assign (.name "OrderHint") .is (.at (.name "RefOrderHint") (.name "frame_to_show_map_idx")),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "REFS_PER_FRAME") (.num 1))) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.name "OrderHints") (.between .plus (.name "j") (.name "LAST_FRAME"))) .is (.at (.at (.name "SavedOrderHints") (.name "frame_to_show_map_idx")) (.between .plus (.name "j") (.name "LAST_FRAME")))]),
    .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "UpscaledWidth") (.num 1))) (.step (.after (.name "x") true))
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.name "FrameHeight") (.num 1))) (.step (.after (.name "y") true))
          (.block [
            .assign (.at (.at (.at (.name "LrFrame") (.num 0)) (.name "y")) (.name "x")) .is (.at (.at (.at (.at (.name "FrameStore") (.name "frame_to_show_map_idx")) (.num 0)) (.name "y")) (.name "x"))])]),
    .forLoop (.assign (.name "plane") .is (.num 1)) (.between .le (.name "plane") (.num 2)) (.step (.after (.name "plane") true))
      (.block [
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "UpscaledWidth") (.name "subsampling_x"))) (.name "subsampling_x"))) (.num 1))) (.step (.after (.name "x") true))
          (.block [
            .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "FrameHeight") (.name "subsampling_y"))) (.name "subsampling_y"))) (.num 1))) (.step (.after (.name "y") true))
              (.block [
                .assign (.at (.at (.at (.name "LrFrame") (.name "plane")) (.name "y")) (.name "x")) .is (.at (.at (.at (.at (.name "FrameStore") (.name "frame_to_show_map_idx")) (.name "plane")) (.name "y")) (.name "x"))])])]),
    .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
      (.block [
        .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
          (.block [
            .assign (.at (.at (.name "MfRefFrames") (.name "row")) (.name "col")) .is (.at (.at (.at (.name "SavedRefFrames") (.name "frame_to_show_map_idx")) (.name "row")) (.name "col"))])]),
    .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
      (.block [
        .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
          (.block [
            .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
              (.block [
                .assign (.at (.at (.at (.name "MfMvs") (.name "row")) (.name "col")) (.name "comp")) .is (.at (.at (.at (.at (.name "SavedMvs") (.name "frame_to_show_map_idx")) (.name "row")) (.name "col")) (.name "comp"))])])]),
    .forLoop (.assign (.name "ref") .is (.name "LAST_FRAME")) (.between .le (.name "ref") (.name "ALTREF_FRAME")) (.step (.after (.name "ref") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 5)) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "gm_params") (.name "ref")) (.name "j")) .is (.at (.at (.at (.name "SavedGmParams") (.name "frame_to_show_map_idx")) (.name "ref")) (.name "j"))])]),
    .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
      (.block [
        .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
          (.block [
            .assign (.at (.at (.name "SegmentIds") (.name "row")) (.name "col")) .is (.at (.at (.at (.name "SavedSegmentIds") (.name "frame_to_show_map_idx")) (.name "row")) (.name "col"))])]),
    .step (.call "load_cdfs" [.name "frame_to_show_map_idx"]),
    .branch (.between .eq (.name "film_grain_params_present") (.num 1))
      (.block [
        .step (.call "load_grain_params" [.name "frame_to_show_map_idx"])]) .skip,
    .step (.call "load_loop_filter_params" [.name "frame_to_show_map_idx"]),
    .step (.call "load_segmentation_params" [.name "frame_to_show_map_idx"])]

end Codecs.Av1
