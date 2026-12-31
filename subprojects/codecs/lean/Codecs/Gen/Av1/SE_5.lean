-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section E.5 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 E.5.1. -/
def free_buffer : Function where
  name := "free_buffer"
  «section» := "E.5.1"
  parameters := ["idx"]
  body := [
    .assign (.at (.name "DecoderRefCount") (.name "idx")) .is (.num 0),
    .assign (.at (.name "PlayerRefCount") (.name "idx")) .is (.num 0),
    .assign (.at (.name "PresentationTimes") (.name "idx")) .is (.before .minus (.num 1))]

/-- Av1 E.5.1. -/
def initialize_buffer_pool : Function where
  name := "initialize_buffer_pool"
  «section» := "E.5.1"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "BUFFER_POOL_MAX_SIZE")) (.step (.after (.name "i") true))
      (.step (.call "free_buffer" [.name "i"])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
      (.assign (.at (.name "VBI") (.name "i")) .is (.before .minus (.num 1)))]

/-- Av1 E.5.1. -/
def get_free_buffer : Function where
  name := "get_free_buffer"
  «section» := "E.5.1"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "BUFFER_POOL_MAX_SIZE")) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .and (.between .eq (.at (.name "DecoderRefCount") (.name "i")) (.num 0)) (.between .eq (.at (.name "PlayerRefCount") (.name "i")) (.num 0)))
          (.give (some (.name "i"))) .skip]),
    .give (some (.before .minus (.num 1)))]

/-- Av1 E.5.1. -/
def update_ref_buffers : Function where
  name := "update_ref_buffers"
  «section» := "E.5.1"
  parameters := ["idx", "refresh_frame_flags"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .bitAnd (.name "refresh_frame_flags") (.paren (.between .left (.num 1) (.name "i"))))
          (.block [
            .branch (.between .ne (.at (.name "VBI") (.name "i")) (.before .minus (.num 1)))
              (.step (.after (.at (.name "DecoderRefCount") (.at (.name "VBI") (.name "i"))) false)) .skip,
            .assign (.at (.name "VBI") (.name "i")) .is (.name "idx"),
            .step (.after (.at (.name "DecoderRefCount") (.name "idx")) true)]) .skip])]

/-- Av1 E.5.1. -/
def start_decode_at_removal_time : Function where
  name := "start_decode_at_removal_time"
  «section» := "E.5.1"
  parameters := ["removal"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "BUFFER_POOL_MAX_SIZE")) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .gt (.at (.name "PlayerRefCount") (.name "i")) (.num 0))
          (.block [
            .branch (.between .le (.at (.name "PresentationTimes") (.name "i")) (.name "removal"))
              (.block [
                .assign (.at (.name "PlayerRefCount") (.name "i")) .is (.num 0),
                .branch (.between .eq (.at (.name "DecoderRefCount") (.name "i")) (.num 0))
                  (.step (.call "free_buffer" [.name "i"])) .skip]) .skip]) .skip]),
    .give (some (.name "removal"))]

/-- Av1 E.5.1. -/
def frames_in_buffer_pool : Function where
  name := "frames_in_buffer_pool"
  «section» := "E.5.1"
  parameters := []
  body := [
    .assign (.name "framesInPool") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "BUFFER_POOL_MAX_SIZE")) (.step (.after (.name "i") true))
      (.branch (.between .or (.between .ne (.at (.name "DecoderRefCount") (.name "i")) (.num 0)) (.between .ne (.at (.name "PlayerRefCount") (.name "i")) (.num 0)))
        (.step (.after (.name "framesInPool") true)) .skip),
    .give (some (.name "framesInPool"))]

/-- Av1 E.5.1. -/
def get_next_frame : Function where
  name := "get_next_frame"
  «section» := "E.5.1"
  parameters := ["frameNum"]
  body := [
    .branch (.call "read_frame_header" [])
      (.block [
        .step (.after (.name "frameNum") true),
        .branch (.before .not (.name "show_existing_frame"))
          (.block [
            .step (.after (.name "DfgNum") true)]) .skip,
        .branch (.between .or (.name "show_frame") (.name "show_existing_frame"))
          (.block [
            .step (.after (.name "ShownFrameNum") true)]) .skip,
        .give (some (.name "frameNum"))])
      (.block [
        .give (some (.before .minus (.num 1)))])]

/-- Av1 E.5.2. -/
def decode_process : Function where
  name := "decode_process"
  «section» := "E.5.2"
  parameters := []
  body := [
    .step (.call "initialize_buffer_pool" []),
    .assign (.name "time") .is (.num 0),
    .assign (.name "frameNum") .is (.before .minus (.num 1)),
    .assign (.name "DfgNum") .is (.before .minus (.num 1)),
    .assign (.name "ShownFrameNum") .is (.before .minus (.num 1)),
    .assign (.name "cfbi") .is (.before .minus (.num 1)),
    .assign (.name "InitialPresentationDelay") .is (.num 0),
    .whileLoop (.between .ne (.paren (.set (.name "frameNum") (.call "get_next_frame" [.name "frameNum"]))) (.before .minus (.num 1)))
      (.block [
        .branch (.before .not (.name "show_existing_frame"))
          (.block [
            .branch (.name "UsingResourceAvailabilityMode")
              (.assign (.at (.name "Removal") (.name "DfgNum")) .is (.call "time_next_buffer_is_free" [.name "DfgNum", .name "time"])) .skip,
            .assign (.name "time") .is (.call "start_decode_at_removal_time" [.at (.name "Removal") (.name "DfgNum")]),
            .branch (.between .and (.between .eq (.name "show_frame") (.num 1)) (.between .gt (.name "time") (.at (.name "PresentationTime") (.name "ShownFrameNum"))))
              (.step (.call "bitstream_non_conformant" [.name "DECODE_BUFFER_AVAILABLE_LATE"])) .skip,
            .assign (.name "cfbi") .is (.call "get_free_buffer" []),
            .branch (.between .eq (.name "cfbi") (.before .minus (.num 1)))
              (.step (.call "bitstream_non_conformant" [.name "DECODE_FRAME_BUF_UNAVAILABLE"])) .skip,
            .assign (.name "time") .plus (.call "time_to_decode_frame" []),
            .step (.call "update_ref_buffers" [.name "cfbi", .name "refresh_frame_flags"]),
            .assign (.name "displayIdx") .is (.name "cfbi"),
            .branch (.between .and (.between .eq (.name "InitialPresentationDelay") (.num 0)) (.paren (.between .ge (.call "frames_in_buffer_pool" []) (.between .plus (.at (.name "initial_display_delay_minus_1") (.name "operatingPoint")) (.num 1)))))
              (.assign (.name "InitialPresentationDelay") .is (.name "time")) .skip])
          (.block [
            .assign (.name "displayIdx") .is (.at (.name "VBI") (.name "frame_to_show_map_idx")),
            .branch (.between .eq (.name "displayIdx") (.before .minus (.num 1)))
              (.step (.call "bitstream_non_conformant" [.name "DECODE_EXISTING_FRAME_BUF_EMPTY"])) .skip,
            .branch (.between .eq (.at (.name "RefFrameType") (.name "frame_to_show_map_idx")) (.name "KEY_FRAME"))
              (.step (.call "update_ref_buffers" [.name "displayIdx", .num 255])) .skip]),
        .branch (.between .and (.between .ne (.name "InitialPresentationDelay") (.num 0)) (.paren (.between .or (.between .eq (.name "show_existing_frame") (.num 1)) (.between .eq (.name "show_frame") (.num 1)))))
          (.block [
            .branch (.between .gt (.name "time") (.at (.name "PresentationTime") (.name "ShownFrameNum")))
              (.step (.call "bitstream_non_conformant" [.name "DISPLAY_FRAME_LATE"])) .skip,
            .assign (.at (.name "PresentationTimes") (.name "displayIdx")) .is (.at (.name "PresentationTime") (.name "ShownFrameNum")),
            .step (.after (.at (.name "PlayerRefCount") (.name "displayIdx")) true)]) .skip])]

end Codecs.Av1
