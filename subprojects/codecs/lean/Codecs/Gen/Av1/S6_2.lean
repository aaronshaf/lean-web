-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 6.2 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 6.2.1, from its words. -/
def drop_obu : Function where
  name := "drop_obu"
  «section» := "6.2.1"
  parameters := []
  body := [
    .step (.call "advance" [.between .times (.name "obu_size") (.num 8)])]

end Codecs.Av1
