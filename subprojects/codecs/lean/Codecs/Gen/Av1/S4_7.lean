-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 4.7 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 4.7. -/
def Round2 : Function where
  name := "Round2"
  «section» := "4.7"
  parameters := ["x", "n"]
  body := [
    .branch (.between .eq (.name "n") (.num 0))
      (.give (some (.name "x"))) .skip,
    .give (some (.between .right (.paren (.between .plus (.name "x") (.paren (.between .left (.num 1) (.paren (.between .minus (.name "n") (.num 1))))))) (.name "n")))]

/-- Av1 4.7. -/
def FloorLog2 : Function where
  name := "FloorLog2"
  «section» := "4.7"
  parameters := ["x"]
  body := [
    .assign (.name "s") .is (.num 0),
    .whileLoop (.between .ne (.name "x") (.num 0))
      (.block [
        .assign (.name "x") .is (.between .right (.name "x") (.num 1)),
        .step (.after (.name "s") true)]),
    .give (some (.between .minus (.name "s") (.num 1)))]

/-- Av1 4.7. -/
def CeilLog2 : Function where
  name := "CeilLog2"
  «section» := "4.7"
  parameters := ["x"]
  body := [
    .branch (.between .lt (.name "x") (.num 2))
      (.give (some (.num 0))) .skip,
    .assign (.name "i") .is (.num 1),
    .assign (.name "p") .is (.num 2),
    .whileLoop (.between .lt (.name "p") (.name "x"))
      (.block [
        .step (.after (.name "i") true),
        .assign (.name "p") .is (.between .left (.name "p") (.num 1))]),
    .give (some (.name "i"))]

/-- Av1 4.7, from its words. -/
def Clip3 : Function where
  name := "Clip3"
  «section» := "4.7"
  parameters := ["x", "y", "z"]
  body := [
    .branch (.between .lt (.name "z") (.name "x"))
      (.give (some (.name "x")))
      (.branch (.between .gt (.name "z") (.name "y"))
        (.give (some (.name "y")))
        (.give (some (.name "z"))))]

/-- Av1 4.7, from its words. -/
def Clip1 : Function where
  name := "Clip1"
  «section» := "4.7"
  parameters := ["x"]
  body := [
    .give (some (.call "Clip3" [.num 0, .between .minus (.paren (.between .left (.num 1) (.name "BitDepth"))) (.num 1), .name "x"]))]

/-- Av1 4.7, from its words. -/
def Round2Signed : Function where
  name := "Round2Signed"
  «section» := "4.7"
  parameters := ["x", "n"]
  body := [
    .branch (.between .ge (.name "x") (.num 0))
      (.give (some (.call "Round2" [.name "x", .name "n"])))
      (.give (some (.before .minus (.call "Round2" [.before .minus (.name "x"), .name "n"]))))]

end Codecs.Av1
