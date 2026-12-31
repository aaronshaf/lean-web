-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.4 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.4, from its words. -/
def process_7_4 : Function where
  name := "process_7_4"
  «section» := "7.4"
  parameters := []
  body := [
    .branch (.between .eq (.name "show_existing_frame") (.num 0))
      (.block [
        .branch (.between .or (.paren (.between .ne (.at (.name "loop_filter_level") (.num 0)) (.num 0))) (.paren (.between .ne (.at (.name "loop_filter_level") (.num 1)) (.num 0))))
          (.block [
            .invoke "process_7_14_1" [] []]) .skip,
        .invoke "process_7_15" [] [],
        .invoke "process_7_16" [.name "CdefFrame"] [{ name := none, to := .name "UpscaledCdefFrame", merged := false }],
        .invoke "process_7_16" [.name "CurrFrame"] [{ name := none, to := .name "UpscaledCurrFrame", merged := false }],
        .invoke "process_7_17" [] [],
        .invoke "process_7_19" [] [],
        .branch (.between .and (.between .eq (.name "segmentation_enabled") (.num 1)) (.between .eq (.name "segmentation_update_map") (.num 0)))
          (.block [
            .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
              (.block [
                .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
                  (.block [
                    .assign (.at (.at (.name "SegmentIds") (.name "row")) (.name "col")) .is (.at (.at (.name "PrevSegmentIds") (.name "row")) (.name "col"))])])]) .skip])
      (.branch (.between .eq (.name "frame_type") (.name "KEY_FRAME"))
        (.block [
          .invoke "process_7_21" [] []]) .skip),
    .invoke "process_7_20" [] [],
    .branch (.between .or (.paren (.between .eq (.name "show_frame") (.num 1))) (.paren (.between .eq (.name "show_existing_frame") (.num 1))))
      (.block [
        .invoke "process_7_18_1" [] []]) .skip,
    .forget (.name "RefFrames")]

end Codecs.Av1
