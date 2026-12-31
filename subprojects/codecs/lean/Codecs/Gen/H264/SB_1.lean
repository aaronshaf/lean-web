-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section B.1 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 B.1.1. -/
def byte_stream_nal_unit : Function where
  name := "byte_stream_nal_unit"
  «section» := "B.1.1"
  parameters := ["NumBytesInNALunit"]
  body := [
    .whileLoop (.between .and (.between .ne (.call "next_bits" [.num 24]) (.num 1)) (.between .ne (.call "next_bits" [.num 32]) (.num 1)))
      (.read (.name "leading_zero_8bits") (some (.call "read_bits" [.num 8]))),
    .branch (.between .ne (.call "next_bits" [.num 24]) (.num 1))
      (.read (.name "zero_byte") (some (.call "read_bits" [.num 8]))) .skip,
    .read (.name "start_code_prefix_one_3bytes") (some (.call "read_bits" [.num 24])),
    .step (.call "nal_unit" [.name "NumBytesInNALunit"]),
    .whileLoop (.between .and (.between .and (.call "more_data_in_byte_stream" []) (.between .ne (.call "next_bits" [.num 24]) (.num 1))) (.between .ne (.call "next_bits" [.num 32]) (.num 1)))
      (.read (.name "trailing_zero_8bits") (some (.call "read_bits" [.num 8])))]

end Codecs.H264
