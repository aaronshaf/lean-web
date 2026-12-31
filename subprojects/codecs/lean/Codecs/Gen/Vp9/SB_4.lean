-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section B.4 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 B.4, from its words. -/
def is_superframe : Function where
  name := "is_superframe"
  «section» := "B.4"
  parameters := ["sz"]
  body := [
    .assign (.name "Is_Superframe") .is (.num 0),
    .assign (.name "last") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
      (.assign (.name "last") .is (.between .plus (.between .times (.num 2) (.name "last")) (.call "bit_at" [.between .plus (.between .plus (.call "get_position" []) (.between .times (.num 8) (.paren (.between .minus (.name "sz") (.num 1))))) (.name "i")]))),
    .branch (.between .ne (.paren (.between .right (.name "last") (.num 5))) (.num 6))
      (.give (some (.num 0))) .skip,
    .assign (.name "NumFrames") .is (.between .plus (.paren (.between .bitAnd (.name "last") (.num 7))) (.num 1)),
    .assign (.name "SzBytes") .is (.between .plus (.paren (.between .bitAnd (.paren (.between .right (.name "last") (.num 3))) (.num 3))) (.num 1)),
    .assign (.name "size") .is (.between .plus (.num 2) (.between .times (.name "NumFrames") (.name "SzBytes"))),
    .branch (.between .gt (.name "size") (.name "sz"))
      (.give (some (.num 0))) .skip,
    .assign (.name "first") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
      (.assign (.name "first") .is (.between .plus (.between .times (.num 2) (.name "first")) (.call "bit_at" [.between .plus (.between .plus (.call "get_position" []) (.between .times (.num 8) (.paren (.between .minus (.name "sz") (.name "size"))))) (.name "i")]))),
    .assign (.name "Is_Superframe") .is (.between .eq (.name "first") (.name "last")),
    .give (some (.name "Is_Superframe"))]

end Codecs.Vp9
