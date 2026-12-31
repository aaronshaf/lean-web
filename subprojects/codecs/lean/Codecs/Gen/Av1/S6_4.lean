-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 6.4 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 6.4.1, from its words. -/
def choose_operating_point : Function where
  name := "choose_operating_point"
  «section» := "6.4.1"
  parameters := []
  body := [
    .give (some (.call "Min" [.name "Operating_Point", .name "operating_points_cnt_minus_1"]))]

end Codecs.Av1
