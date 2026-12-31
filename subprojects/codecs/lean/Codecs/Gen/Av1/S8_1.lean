-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 8.1 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 8.1, from its words. -/
def process_8_1 : Function where
  name := "process_8_1"
  «section» := "8.1"
  parameters := ["n"]
  body := [
    .assign (.name "x") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "n")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "x") .is (.between .plus (.between .times (.num 2) (.name "x")) (.call "read_bit" []))])]

end Codecs.Av1
