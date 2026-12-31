-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 5.10 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 5.10. -/
def frame_obu : Function where
  name := "frame_obu"
  «section» := "5.10"
  parameters := ["sz"]
  body := [
    .assign (.name "startBitPos") .is (.call "get_position" []),
    .step (.call "frame_header_obu" []),
    .step (.call "byte_alignment" []),
    .assign (.name "endBitPos") .is (.call "get_position" []),
    .assign (.name "headerBytes") .is (.between .over (.paren (.between .minus (.name "endBitPos") (.name "startBitPos"))) (.num 8)),
    .assign (.name "sz") .minus (.name "headerBytes"),
    .step (.call "tile_group_obu" [.name "sz"])]

end Codecs.Av1
