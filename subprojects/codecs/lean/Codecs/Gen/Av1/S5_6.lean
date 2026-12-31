-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 5.6 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 5.6. -/
def temporal_delimiter_obu : Function where
  name := "temporal_delimiter_obu"
  «section» := "5.6"
  parameters := []
  body := [
    .assign (.name "SeenFrameHeader") .is (.num 0)]

end Codecs.Av1
