-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 6.1 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 6.1. -/
def frame : Function where
  name := "frame"
  «section» := "6.1"
  parameters := ["sz"]
  body := [
    .assign (.name "startBitPos") .is (.call "get_position" []),
    .step (.call "uncompressed_header" []),
    .step (.call "trailing_bits" []),
    .branch (.between .eq (.name "header_size_in_bytes") (.num 0))
      (.block [
        .whileLoop (.between .lt (.call "get_position" []) (.between .plus (.name "startBitPos") (.between .times (.num 8) (.name "sz"))))
          (.read (.name "padding_bit") (some (.call "f" [.num 1]))),
        .give none]) .skip,
    .step (.call "load_probs" [.name "frame_context_idx"]),
    .step (.call "load_probs2" [.name "frame_context_idx"]),
    .step (.call "clear_counts" []),
    .step (.call "init_bool" [.name "header_size_in_bytes"]),
    .step (.call "compressed_header" []),
    .step (.call "exit_bool" []),
    .assign (.name "endBitPos") .is (.call "get_position" []),
    .assign (.name "headerBytes") .is (.between .over (.paren (.between .minus (.name "endBitPos") (.name "startBitPos"))) (.num 8)),
    .step (.call "decode_tiles" [.between .minus (.name "sz") (.name "headerBytes")]),
    .step (.call "refresh_probs" [])]

/-- Vp9 6.1.1. -/
def trailing_bits : Function where
  name := "trailing_bits"
  «section» := "6.1.1"
  parameters := []
  body := [
    .whileLoop (.between .bitAnd (.call "get_position" []) (.num 7))
      (.read (.name "zero_bit") (some (.call "f" [.num 1])))]

/-- Vp9 6.1.2. -/
def refresh_probs : Function where
  name := "refresh_probs"
  «section» := "6.1.2"
  parameters := []
  body := [
    .branch (.between .and (.between .eq (.name "error_resilient_mode") (.num 0)) (.between .eq (.name "frame_parallel_decoding_mode") (.num 0)))
      (.block [
        .step (.call "load_probs" [.name "frame_context_idx"]),
        .step (.call "adapt_coef_probs" []),
        .branch (.between .eq (.name "FrameIsIntra") (.num 0))
          (.block [
            .step (.call "load_probs2" [.name "frame_context_idx"]),
            .step (.call "adapt_noncoef_probs" [])]) .skip]) .skip,
    .branch (.name "refresh_frame_context")
      (.step (.call "save_probs" [.name "frame_context_idx"])) .skip]

end Codecs.Vp9
