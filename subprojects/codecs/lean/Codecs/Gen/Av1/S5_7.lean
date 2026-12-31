-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 5.7 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 5.7. -/
def padding_obu : Function where
  name := "padding_obu"
  «section» := "5.7"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "obu_padding_length")) (.step (.after (.name "i") true))
      (.read (.name "obu_padding_byte") (some (.call "f" [.num 8])))]

end Codecs.Av1
