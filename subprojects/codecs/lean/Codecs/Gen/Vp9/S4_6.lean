-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 4.6 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 4.6, from its words. -/
def Clip3 : Function where
  name := "Clip3"
  «section» := "4.6"
  parameters := ["x", "y", "z"]
  body := [
    .give (some (.choice (.between .lt (.name "z") (.name "x")) (.name "x") (.choice (.between .gt (.name "z") (.name "y")) (.name "y") (.name "z"))))]

/-- Vp9 4.6, from its words. -/
def Clip1 : Function where
  name := "Clip1"
  «section» := "4.6"
  parameters := ["x"]
  body := [
    .give (some (.call "Clip3" [.num 0, .between .minus (.paren (.between .left (.num 1) (.name "BitDepth"))) (.num 1), .name "x"]))]

/-- Vp9 4.6, from its words. -/
def Round2 : Function where
  name := "Round2"
  «section» := "4.6"
  parameters := ["x", "n"]
  body := [
    .give (some (.between .right (.paren (.between .plus (.name "x") (.paren (.between .left (.num 1) (.paren (.between .minus (.name "n") (.num 1))))))) (.name "n")))]

end Codecs.Vp9
