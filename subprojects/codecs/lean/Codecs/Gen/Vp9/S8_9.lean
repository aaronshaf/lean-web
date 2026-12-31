-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 8.9 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 8.9, from its words. -/
def process_8_9 : Function where
  name := "process_8_9"
  «section» := "8.9"
  parameters := []
  body := [
    .branch (.between .eq (.name "show_existing_frame") (.num 1))
      (.block [
        .assign (.name "w") .is (.at (.name "RefFrameWidth") (.name "frame_to_show_map_idx")),
        .assign (.name "h") .is (.at (.name "RefFrameHeight") (.name "frame_to_show_map_idx")),
        .assign (.name "subX") .is (.at (.name "RefSubsamplingX") (.name "frame_to_show_map_idx")),
        .assign (.name "subY") .is (.at (.name "RefSubsamplingY") (.name "frame_to_show_map_idx")),
        .step (.call "show" [.name "w", .name "h", .name "subX", .name "subY", .at (.name "RefBitDepth") (.name "frame_to_show_map_idx"), .name "color_space", .name "color_range", .at (.name "FrameStore") (.name "frame_to_show_map_idx")])])
      (.branch (.between .eq (.name "show_frame") (.num 1))
        (.block [
          .assign (.name "w") .is (.name "FrameWidth"),
          .assign (.name "h") .is (.name "FrameHeight"),
          .assign (.name "subX") .is (.name "subsampling_x"),
          .assign (.name "subY") .is (.name "subsampling_y"),
          .step (.call "show" [.name "w", .name "h", .name "subX", .name "subY", .name "BitDepth", .name "color_space", .name "color_range", .name "CurrFrame"])]) .skip)]

end Codecs.Vp9
