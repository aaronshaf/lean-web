-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section E.4 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 E.4.5. -/
def time_next_buffer_is_free : Function where
  name := "time_next_buffer_is_free"
  «section» := "E.4.5"
  parameters := ["i", "time"]
  body := [
    .branch (.between .eq (.name "i") (.num 0))
      (.block [
        .assign (.name "time") .is (.between .real (.name "decoder_buffer_delay") (.num 90000))]) .skip,
    .assign (.name "foundBuffer") .is (.num 0),
    .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "BUFFER_POOL_MAX_SIZE")) (.step (.after (.name "k") true))
      (.block [
        .branch (.between .eq (.at (.name "DecoderRefCount") (.name "k")) (.num 0))
          (.block [
            .branch (.between .eq (.at (.name "PlayerRefCount") (.name "k")) (.num 0))
              (.block [
                .assign (.at (.name "ScheduledRemovalResource") (.name "i")) .is (.name "time"),
                .give (some (.name "time"))]) .skip,
            .branch (.between .or (.before .not (.name "foundBuffer")) (.between .lt (.at (.name "PresentationTimes") (.name "k")) (.name "bufFreeTime")))
              (.block [
                .assign (.name "bufFreeTime") .is (.at (.name "PresentationTimes") (.name "k")),
                .assign (.name "foundBuffer") .is (.num 1)]) .skip]) .skip]),
    .assign (.at (.name "ScheduledRemovalResource") (.name "i")) .is (.name "bufFreeTime"),
    .give (some (.name "bufFreeTime"))]

/-- Av1 E.4.6. -/
def time_to_decode_frame : Function where
  name := "time_to_decode_frame"
  «section» := "E.4.6"
  parameters := []
  body := [
    .branch (.between .eq (.name "show_existing_frame") (.num 1))
      (.block [
        .assign (.name "lumaSamples") .is (.num 0)])
      (.branch (.between .or (.between .eq (.name "frame_type") (.name "KEY_FRAME")) (.between .eq (.name "frame_type") (.name "INTRA_ONLY")))
        (.block [
          .assign (.name "lumaSamples") .is (.between .times (.name "UpscaledWidth") (.name "FrameHeight"))])
        (.block [
          .branch (.name "spatial_layer_dimensions_present_flag")
            (.assign (.name "lumaSamples") .is (.between .times (.paren (.at (.name "spatial_layer_max_width") (.name "spatial_id"))) (.paren (.at (.name "spatial_layer_max_height") (.name "spatial_id")))))
            (.assign (.name "lumaSamples") .is (.between .times (.paren (.between .plus (.name "max_frame_width_minus_1") (.num 1))) (.paren (.between .plus (.name "max_frame_height_minus_1") (.num 1)))))])),
    .give (some (.between .real (.name "lumaSamples") (.name "MaxDecodeRate")))]

end Codecs.Av1
