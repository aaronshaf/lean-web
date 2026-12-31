-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section B.3 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 B.3, from its words. -/
def more_data_in_bitstream : Function where
  name := "more_data_in_bitstream"
  «section» := "B.3"
  parameters := []
  body := [
    .branch (.there (.call "bit_at" [.call "get_position" []]))
      (.give (some (.num 1))) .skip,
    .give (some (.num 0))]

end Codecs.Av1
