-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 8.1 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 8.1, from its words. -/
def process_8_1 : Function where
  name := "process_8_1"
  «section» := "8.1"
  parameters := []
  body := [
    .step (.call "frame" [.name "Frame_Size"]),
    .branch (.between .ne (.name "loop_filter_level") (.num 0))
      (.block [
        .invoke "process_8_8" [] []]) .skip,
    .branch (.between .and (.between .and (.between .eq (.name "show_existing_frame") (.num 0)) (.between .eq (.name "segmentation_enabled") (.num 1))) (.between .eq (.name "segmentation_update_map") (.num 1)))
      (.block [
        .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
          (.block [
            .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
              (.block [
                .assign (.at (.at (.name "PrevSegmentIds") (.name "row")) (.name "col")) .is (.at (.at (.name "SegmentIds") (.name "row")) (.name "col"))])])]) .skip,
    .invoke "process_8_9" [] [],
    .invoke "process_8_10" [] []]

end Codecs.Vp9
