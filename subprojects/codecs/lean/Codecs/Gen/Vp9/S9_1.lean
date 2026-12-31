-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 9.1 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 9.1, from its words. -/
def process_9_1 : Function where
  name := "process_9_1"
  «section» := "9.1"
  parameters := ["n"]
  body := [
    .assign (.name "x") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "n")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "x") .is (.between .plus (.between .times (.num 2) (.name "x")) (.call "read_bit" []))]),
    .give (some (.name "x"))]

end Codecs.Vp9
