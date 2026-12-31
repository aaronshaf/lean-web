-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 8.7 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 8.7.1.1. -/
def brev : Function where
  name := "brev"
  «section» := "8.7.1.1"
  parameters := ["numBits", "x"]
  body := [
    .assign (.name "t") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "numBits")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "bit") .is (.between .bitAnd (.paren (.between .right (.name "x") (.name "i"))) (.num 1)),
        .assign (.name "t") .plus (.between .left (.name "bit") (.paren (.between .minus (.between .minus (.name "numBits") (.num 1)) (.name "i"))))]),
    .give (some (.name "t"))]

/-- Vp9 8.7.1.1. -/
def cos64_lookup : Table where
  name := "cos64_lookup"
  «section» := "8.7.1.1"
  sizes := [.num 33]
  values := .numbers [33] 15 (0) [
    0x64819184b20c7c1f1a4a50ac8187e36ba78ad073a38e4c40a26957dad415ed8c5e59b435376dcae1c5cedbb217884f4fdf0abec57e9efec5ff64000]

/-- Vp9 8.7.1.1, from its words. -/
def B : Function where
  name := "B"
  «section» := "8.7.1.1"
  parameters := ["a", "b", "angle", "case3"]
  body := [
    .branch (.between .eq (.name "case3") (.num 0))
      (.block [
        .assign (.name "x") .is (.between .minus (.between .times (.at (.name "T") (.name "a")) (.call "cos64" [.name "angle"])) (.between .times (.at (.name "T") (.name "b")) (.call "sin64" [.name "angle"]))),
        .assign (.name "y") .is (.between .plus (.between .times (.at (.name "T") (.name "a")) (.call "sin64" [.name "angle"])) (.between .times (.at (.name "T") (.name "b")) (.call "cos64" [.name "angle"]))),
        .assign (.at (.name "T") (.name "a")) .is (.call "Round2" [.name "x", .num 14]),
        .assign (.at (.name "T") (.name "b")) .is (.call "Round2" [.name "y", .num 14])]) .skip,
    .branch (.between .eq (.name "case3") (.num 1))
      (.block [
        .step (.call "B" [.name "a", .name "b", .name "angle", .num 0]),
        .assign (.name "exchanged") .is (.at (.name "T") (.name "a")),
        .assign (.at (.name "T") (.name "a")) .is (.at (.name "T") (.name "b")),
        .assign (.at (.name "T") (.name "b")) .is (.name "exchanged")]) .skip]

/-- Vp9 8.7.1.1, from its words. -/
def cos64 : Function where
  name := "cos64"
  «section» := "8.7.1.1"
  parameters := ["angle"]
  body := [
    .assign (.name "angle2") .is (.between .bitAnd (.name "angle") (.num 127)),
    .branch (.between .and (.between .ge (.name "angle2") (.num 0)) (.between .le (.name "angle2") (.num 32)))
      (.block [
        .give (some (.at (.name "cos64_lookup") (.name "angle2")))]) .skip,
    .branch (.between .and (.between .gt (.name "angle2") (.num 32)) (.between .le (.name "angle2") (.num 64)))
      (.block [
        .give (some (.between .times (.at (.name "cos64_lookup") (.between .minus (.num 64) (.name "angle2"))) (.before .minus (.num 1))))]) .skip,
    .branch (.between .and (.between .gt (.name "angle2") (.num 64)) (.between .le (.name "angle2") (.num 96)))
      (.block [
        .give (some (.between .times (.at (.name "cos64_lookup") (.between .minus (.name "angle2") (.num 64))) (.before .minus (.num 1))))])
      (.block [
        .give (some (.at (.name "cos64_lookup") (.between .minus (.num 128) (.name "angle2"))))])]

/-- Vp9 8.7.1.1, from its words. -/
def sin64 : Function where
  name := "sin64"
  «section» := "8.7.1.1"
  parameters := ["angle"]
  body := [
    .give (some (.call "cos64" [.between .minus (.name "angle") (.num 32)]))]

/-- Vp9 8.7.1.1, from its words. -/
def H : Function where
  name := "H"
  «section» := "8.7.1.1"
  parameters := ["a", "b", "case2"]
  body := [
    .branch (.between .eq (.name "case2") (.num 0))
      (.block [
        .assign (.name "x") .is (.at (.name "T") (.name "a")),
        .assign (.name "y") .is (.at (.name "T") (.name "b")),
        .assign (.at (.name "T") (.name "a")) .is (.between .plus (.name "x") (.name "y")),
        .assign (.at (.name "T") (.name "b")) .is (.between .minus (.name "x") (.name "y"))]) .skip,
    .branch (.between .eq (.name "case2") (.num 1))
      (.block [
        .step (.call "H" [.name "b", .name "a", .num 0])]) .skip]

/-- Vp9 8.7.1.1, from its words. -/
def SB : Function where
  name := "SB"
  «section» := "8.7.1.1"
  parameters := ["a", "b", "angle", "case3"]
  body := [
    .branch (.between .eq (.name "case3") (.num 0))
      (.block [
        .assign (.at (.name "S") (.name "a")) .is (.between .minus (.between .times (.at (.name "T") (.name "a")) (.call "cos64" [.name "angle"])) (.between .times (.at (.name "T") (.name "b")) (.call "sin64" [.name "angle"]))),
        .assign (.at (.name "S") (.name "b")) .is (.between .plus (.between .times (.at (.name "T") (.name "a")) (.call "sin64" [.name "angle"])) (.between .times (.at (.name "T") (.name "b")) (.call "cos64" [.name "angle"])))]) .skip,
    .branch (.between .eq (.name "case3") (.num 1))
      (.block [
        .step (.call "SB" [.name "a", .name "b", .name "angle", .num 0]),
        .assign (.name "exchanged") .is (.at (.name "S") (.name "a")),
        .assign (.at (.name "S") (.name "a")) .is (.at (.name "S") (.name "b")),
        .assign (.at (.name "S") (.name "b")) .is (.name "exchanged")]) .skip]

/-- Vp9 8.7.1.1, from its words. -/
def SH : Function where
  name := "SH"
  «section» := "8.7.1.1"
  parameters := ["a", "b"]
  body := [
    .assign (.at (.name "T") (.name "a")) .is (.call "Round2" [.between .plus (.at (.name "S") (.name "a")) (.at (.name "S") (.name "b")), .num 14]),
    .assign (.at (.name "T") (.name "b")) .is (.call "Round2" [.between .minus (.at (.name "S") (.name "a")) (.at (.name "S") (.name "b")), .num 14])]

/-- Vp9 8.7, from its words. -/
def process_8_7 : Function where
  name := "process_8_7"
  «section» := "8.7"
  parameters := []
  body := []

/-- Vp9 8.7.1.2, from its words. -/
def process_8_7_1_2 : Function where
  name := "process_8_7_1_2"
  «section» := "8.7.1.2"
  parameters := ["n"]
  body := [
    .assign (.name "copyT") .is (.name "T"),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.paren (.between .left (.num 1) (.name "n"))) (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "T") (.name "i")) .is (.at (.name "copyT") (.call "brev" [.name "n", .name "i"]))])]

/-- Vp9 8.7.1.3, from its words. -/
def process_8_7_1_3 : Function where
  name := "process_8_7_1_3"
  «section» := "8.7.1.3"
  parameters := ["n"]
  body := [
    .assign (.name "n0") .is (.between .left (.num 1) (.name "n")),
    .assign (.name "n1") .is (.between .left (.num 1) (.paren (.between .minus (.name "n") (.num 1)))),
    .assign (.name "n2") .is (.between .left (.num 1) (.paren (.between .minus (.name "n") (.num 2)))),
    .assign (.name "n3") .is (.between .left (.num 1) (.paren (.between .minus (.name "n") (.num 3)))),
    .branch (.between .eq (.name "n") (.num 2))
      (.step (.call "B" [.num 0, .num 1, .num 16, .num 1]))
      (.step (.call "process_8_7_1_3" [.between .minus (.name "n") (.num 1)])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n2") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .step (.call "B" [.between .plus (.name "n1") (.name "i"), .between .minus (.between .minus (.name "n0") (.num 1)) (.name "i"), .between .minus (.num 32) (.call "brev" [.num 5, .between .plus (.name "n1") (.name "i")]), .num 0])]),
    .branch (.between .ge (.name "n") (.num 3))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n3") (.num 1)))) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
              (.block [
                .step (.call "H" [.between .plus (.between .plus (.name "n1") (.between .times (.num 4) (.name "i"))) (.between .times (.num 2) (.name "j")), .between .plus (.between .plus (.between .plus (.name "n1") (.num 1)) (.between .times (.num 4) (.name "i"))) (.between .times (.num 2) (.name "j")), .name "j"])])])]) .skip,
    .branch (.between .eq (.name "n") (.num 5))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
              (.block [
                .step (.call "B" [.between .minus (.between .minus (.between .plus (.between .minus (.name "n0") (.name "n")) (.num 3)) (.between .times (.name "n2") (.name "j"))) (.between .times (.num 4) (.name "i")), .between .plus (.between .plus (.between .minus (.between .plus (.name "n1") (.name "n")) (.num 4)) (.between .times (.name "n2") (.name "j"))) (.between .times (.num 4) (.name "i")), .between .plus (.between .minus (.num 28) (.between .times (.num 16) (.name "i"))) (.between .times (.num 56) (.name "j")), .num 1])])]),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
              (.block [
                .step (.call "H" [.between .plus (.between .plus (.name "n1") (.between .times (.name "n3") (.name "j"))) (.name "i"), .between .minus (.between .plus (.between .minus (.between .plus (.name "n1") (.name "n2")) (.num 5)) (.between .times (.name "n3") (.name "j"))) (.name "i"), .between .bitAnd (.name "j") (.num 1)])])])]) .skip,
    .branch (.between .ge (.name "n") (.num 4))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .eq (.name "n") (.num 5)))) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
              (.block [
                .step (.call "B" [.between .minus (.between .minus (.between .plus (.between .minus (.name "n0") (.name "n")) (.num 2)) (.name "i")) (.between .times (.name "n2") (.name "j")), .between .plus (.between .plus (.between .minus (.between .plus (.name "n1") (.name "n")) (.num 3)) (.name "i")) (.between .times (.name "n2") (.name "j")), .between .plus (.num 24) (.between .times (.num 48) (.name "j")), .num 1])])]),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.between .times (.num 2) (.name "n")) (.num 7))) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
            (.step (.call "H" [.between .plus (.between .plus (.name "n1") (.between .times (.name "n2") (.name "j"))) (.name "i"), .between .minus (.between .plus (.between .minus (.between .plus (.name "n1") (.name "n2")) (.num 1)) (.between .times (.name "n2") (.name "j"))) (.name "i"), .between .bitAnd (.name "j") (.num 1)])))]) .skip,
    .branch (.between .ge (.name "n") (.num 3))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n3") (.num 1)))) (.step (.after (.name "i") true))
          (.block [
            .step (.call "B" [.between .minus (.between .minus (.between .minus (.name "n0") (.name "n3")) (.num 1)) (.name "i"), .between .plus (.between .plus (.name "n1") (.name "n3")) (.name "i"), .num 16, .num 1])])]) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n1") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .step (.call "H" [.name "i", .between .minus (.between .minus (.name "n0") (.num 1)) (.name "i"), .num 0])])]

/-- Vp9 8.7.1.4, from its words. -/
def process_8_7_1_4 : Function where
  name := "process_8_7_1_4"
  «section» := "8.7.1.4"
  parameters := ["n"]
  body := [
    .assign (.name "n0") .is (.between .left (.num 1) (.name "n")),
    .assign (.name "n1") .is (.between .left (.num 1) (.paren (.between .minus (.name "n") (.num 1)))),
    .assign (.name "copyT") .is (.name "T"),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n1") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "T") (.between .times (.num 2) (.name "i"))) .is (.at (.name "copyT") (.between .minus (.between .minus (.name "n0") (.num 1)) (.between .times (.num 2) (.name "i"))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n1") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "T") (.between .plus (.between .times (.num 2) (.name "i")) (.num 1))) .is (.at (.name "copyT") (.between .times (.num 2) (.name "i")))])]

/-- Vp9 8.7.1.5, from its words. -/
def process_8_7_1_5 : Function where
  name := "process_8_7_1_5"
  «section» := "8.7.1.5"
  parameters := ["n"]
  body := [
    .assign (.name "copyT") .is (.name "T"),
    .branch (.between .eq (.name "n") (.num 4))
      (.block [
        .forLoop (.assign (.name "a") .is (.num 0)) (.between .le (.name "a") (.num 1)) (.step (.after (.name "a") true))
          (.forLoop (.assign (.name "b") .is (.num 0)) (.between .le (.name "b") (.num 1)) (.step (.after (.name "b") true))
            (.forLoop (.assign (.name "c") .is (.num 0)) (.between .le (.name "c") (.num 1)) (.step (.after (.name "c") true))
              (.forLoop (.assign (.name "d") .is (.num 0)) (.between .le (.name "d") (.num 1)) (.step (.after (.name "d") true))
                (.assign (.at (.name "T") (.between .plus (.between .plus (.between .plus (.between .times (.num 8) (.name "a")) (.between .times (.num 4) (.name "b"))) (.between .times (.num 2) (.name "c"))) (.name "d"))) .is (.at (.name "copyT") (.between .plus (.between .plus (.between .plus (.between .times (.num 8) (.paren (.between .bitXor (.name "d") (.name "c")))) (.between .times (.num 4) (.paren (.between .bitXor (.name "c") (.name "b"))))) (.between .times (.num 2) (.paren (.between .bitXor (.name "b") (.name "a"))))) (.name "a")))))))])
      (.block [
        .forLoop (.assign (.name "a") .is (.num 0)) (.between .le (.name "a") (.num 1)) (.step (.after (.name "a") true))
          (.forLoop (.assign (.name "b") .is (.num 0)) (.between .le (.name "b") (.num 1)) (.step (.after (.name "b") true))
            (.forLoop (.assign (.name "c") .is (.num 0)) (.between .le (.name "c") (.num 1)) (.step (.after (.name "c") true))
              (.assign (.at (.name "T") (.between .plus (.between .plus (.between .times (.num 4) (.name "a")) (.between .times (.num 2) (.name "b"))) (.name "c"))) .is (.at (.name "copyT") (.between .plus (.between .plus (.between .times (.num 4) (.paren (.between .bitXor (.name "c") (.name "b")))) (.between .times (.num 2) (.paren (.between .bitXor (.name "b") (.name "a"))))) (.name "a"))))))])]

/-- Vp9 8.7.1.6, from its words. -/
def process_8_7_1_6 : Function where
  name := "process_8_7_1_6"
  «section» := "8.7.1.6"
  parameters := []
  body := [
    .assign (.name "s0") .is (.between .times (.name "SINPI_1_9") (.at (.name "T") (.num 0))),
    .assign (.name "s1") .is (.between .times (.name "SINPI_2_9") (.at (.name "T") (.num 0))),
    .assign (.name "s2") .is (.between .times (.name "SINPI_3_9") (.at (.name "T") (.num 1))),
    .assign (.name "s3") .is (.between .times (.name "SINPI_4_9") (.at (.name "T") (.num 2))),
    .assign (.name "s4") .is (.between .times (.name "SINPI_1_9") (.at (.name "T") (.num 2))),
    .assign (.name "s5") .is (.between .times (.name "SINPI_2_9") (.at (.name "T") (.num 3))),
    .assign (.name "s6") .is (.between .times (.name "SINPI_4_9") (.at (.name "T") (.num 3))),
    .assign (.name "v") .is (.between .plus (.between .minus (.at (.name "T") (.num 0)) (.at (.name "T") (.num 2))) (.at (.name "T") (.num 3))),
    .assign (.name "s7") .is (.between .times (.name "SINPI_3_9") (.name "v")),
    .assign (.name "x0") .is (.between .plus (.between .plus (.name "s0") (.name "s3")) (.name "s5")),
    .assign (.name "x1") .is (.between .minus (.between .minus (.name "s1") (.name "s4")) (.name "s6")),
    .assign (.name "x2") .is (.name "s7"),
    .assign (.name "x3") .is (.name "s2"),
    .assign (.name "s0") .is (.between .plus (.name "x0") (.name "x3")),
    .assign (.name "s1") .is (.between .plus (.name "x1") (.name "x3")),
    .assign (.name "s2") .is (.name "x2"),
    .assign (.name "s3") .is (.between .minus (.between .plus (.name "x0") (.name "x1")) (.name "x3")),
    .assign (.at (.name "T") (.num 0)) .is (.call "Round2" [.name "s0", .num 14]),
    .assign (.at (.name "T") (.num 1)) .is (.call "Round2" [.name "s1", .num 14]),
    .assign (.at (.name "T") (.num 2)) .is (.call "Round2" [.name "s2", .num 14]),
    .assign (.at (.name "T") (.num 3)) .is (.call "Round2" [.name "s3", .num 14])]

/-- Vp9 8.7.1.7, from its words. -/
def process_8_7_1_7 : Function where
  name := "process_8_7_1_7"
  «section» := "8.7.1.7"
  parameters := []
  body := [
    .invoke "process_8_7_1_4" [.num 3] [],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SB" [.between .times (.num 2) (.name "i"), .between .plus (.num 1) (.between .times (.num 2) (.name "i")), .between .minus (.num 30) (.between .times (.num 8) (.name "i")), .num 1])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SH" [.name "i", .between .plus (.num 4) (.name "i")])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SB" [.between .plus (.num 4) (.between .times (.num 3) (.name "i")), .between .plus (.num 5) (.name "i"), .between .minus (.num 24) (.between .times (.num 16) (.name "i")), .num 1])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SH" [.between .plus (.num 4) (.name "i"), .between .plus (.num 6) (.name "i")])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "H" [.name "i", .between .plus (.num 2) (.name "i"), .num 0])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "B" [.between .plus (.num 2) (.between .times (.num 4) (.name "i")), .between .plus (.num 3) (.between .times (.num 4) (.name "i")), .num 16, .num 1])]),
    .invoke "process_8_7_1_5" [.num 3] [],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "T") (.between .plus (.num 1) (.between .times (.num 2) (.name "i")))) .is (.before .minus (.at (.name "T") (.between .plus (.num 1) (.between .times (.num 2) (.name "i")))))])]

/-- Vp9 8.7.1.8, from its words. -/
def process_8_7_1_8 : Function where
  name := "process_8_7_1_8"
  «section» := "8.7.1.8"
  parameters := []
  body := [
    .invoke "process_8_7_1_4" [.num 4] [],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SB" [.between .times (.num 2) (.name "i"), .between .plus (.num 1) (.between .times (.num 2) (.name "i")), .between .minus (.num 31) (.between .times (.num 4) (.name "i")), .num 1])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SH" [.name "i", .between .plus (.num 8) (.name "i")])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SB" [.between .plus (.num 8) (.between .times (.num 2) (.name "i")), .between .plus (.num 9) (.between .times (.num 2) (.name "i")), .between .minus (.num 28) (.between .times (.num 16) (.name "i")), .num 1])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "SH" [.between .plus (.num 8) (.name "i"), .between .plus (.num 12) (.name "i")])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "H" [.name "i", .between .plus (.num 4) (.name "i"), .num 0])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
          (.block [
            .step (.call "SB" [.between .plus (.between .plus (.num 4) (.between .times (.num 8) (.name "i"))) (.between .times (.num 3) (.name "j")), .between .plus (.between .plus (.num 5) (.between .times (.num 8) (.name "i"))) (.name "j"), .between .minus (.num 24) (.between .times (.num 16) (.name "j")), .num 1])])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
          (.block [
            .step (.call "SH" [.between .plus (.between .plus (.num 4) (.between .times (.num 8) (.name "j"))) (.name "i"), .between .plus (.between .plus (.num 6) (.between .times (.num 8) (.name "j"))) (.name "i")])])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
          (.block [
            .step (.call "H" [.between .plus (.between .times (.num 8) (.name "j")) (.name "i"), .between .plus (.between .plus (.num 2) (.between .times (.num 8) (.name "j"))) (.name "i"), .num 0])])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
          (.block [
            .step (.call "B" [.between .plus (.between .plus (.num 2) (.between .times (.num 4) (.name "j"))) (.between .times (.num 8) (.name "i")), .between .plus (.between .plus (.num 3) (.between .times (.num 4) (.name "j"))) (.between .times (.num 8) (.name "i")), .between .plus (.num 48) (.between .times (.num 64) (.paren (.between .bitXor (.name "i") (.name "j")))), .num 0])])]),
    .invoke "process_8_7_1_5" [.num 4] [],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.name "T") (.between .plus (.between .plus (.num 1) (.between .times (.num 12) (.name "j"))) (.between .times (.num 2) (.name "i")))) .is (.before .minus (.at (.name "T") (.between .plus (.between .plus (.num 1) (.between .times (.num 12) (.name "j"))) (.between .times (.num 2) (.name "i")))))])])]

/-- Vp9 8.7.1.9, from its words. -/
def process_8_7_1_9 : Function where
  name := "process_8_7_1_9"
  «section» := "8.7.1.9"
  parameters := ["n"]
  body := [
    .branch (.between .eq (.name "n") (.num 2))
      (.block [
        .invoke "process_8_7_1_6" [] []])
      (.branch (.between .eq (.name "n") (.num 3))
        (.block [
          .invoke "process_8_7_1_7" [] []])
        (.block [
          .invoke "process_8_7_1_8" [] []]))]

/-- Vp9 8.7.1.10, from its words. -/
def process_8_7_1_10 : Function where
  name := "process_8_7_1_10"
  «section» := "8.7.1.10"
  parameters := ["shift"]
  body := [
    .assign (.name "a") .is (.between .right (.at (.name "T") (.num 0)) (.name "shift")),
    .assign (.name "c") .is (.between .right (.at (.name "T") (.num 1)) (.name "shift")),
    .assign (.name "d") .is (.between .right (.at (.name "T") (.num 2)) (.name "shift")),
    .assign (.name "b") .is (.between .right (.at (.name "T") (.num 3)) (.name "shift")),
    .assign (.name "a") .plus (.name "c"),
    .assign (.name "d") .minus (.name "b"),
    .assign (.name "e") .is (.between .right (.paren (.between .minus (.name "a") (.name "d"))) (.num 1)),
    .assign (.name "b") .is (.between .minus (.name "e") (.name "b")),
    .assign (.name "c") .is (.between .minus (.name "e") (.name "c")),
    .assign (.name "a") .minus (.name "b"),
    .assign (.name "d") .plus (.name "c"),
    .assign (.at (.name "T") (.num 0)) .is (.name "a"),
    .assign (.at (.name "T") (.num 1)) .is (.name "b"),
    .assign (.at (.name "T") (.num 2)) .is (.name "c"),
    .assign (.at (.name "T") (.num 3)) .is (.name "d")]

/-- Vp9 8.7.2, from its words. -/
def process_8_7_2 : Function where
  name := "process_8_7_2"
  «section» := "8.7.2"
  parameters := ["n"]
  body := [
    .assign (.name "n0") .is (.between .left (.num 1) (.name "n")),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.name "T") (.name "j")) .is (.at (.at (.name "Dequant") (.name "i")) (.name "j"))]),
        .branch (.between .eq (.name "Lossless") (.num 1))
          (.block [
            .invoke "process_8_7_1_10" [.num 2] []])
          (.branch (.between .or (.paren (.between .eq (.name "TxType") (.name "DCT_DCT"))) (.paren (.between .eq (.name "TxType") (.name "ADST_DCT"))))
            (.block [
              .invoke "process_8_7_1_2" [.name "n"] [],
              .invoke "process_8_7_1_3" [.name "n"] []])
            (.block [
              .invoke "process_8_7_1_9" [.name "n"] []])),
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "Dequant") (.name "i")) (.name "j")) .is (.at (.name "T") (.name "j"))])]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "j") true))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.name "T") (.name "i")) .is (.at (.at (.name "Dequant") (.name "i")) (.name "j"))]),
        .branch (.between .eq (.name "Lossless") (.num 1))
          (.block [
            .invoke "process_8_7_1_10" [.num 0] []])
          (.branch (.between .or (.paren (.between .eq (.name "TxType") (.name "DCT_DCT"))) (.paren (.between .eq (.name "TxType") (.name "DCT_ADST"))))
            (.block [
              .invoke "process_8_7_1_2" [.name "n"] [],
              .invoke "process_8_7_1_3" [.name "n"] []])
            (.block [
              .invoke "process_8_7_1_9" [.name "n"] []])),
        .branch (.between .eq (.name "Lossless") (.num 1))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "i") true))
              (.block [
                .assign (.at (.at (.name "Dequant") (.name "i")) (.name "j")) .is (.at (.name "T") (.name "i"))])])
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "i") true))
              (.block [
                .assign (.at (.at (.name "Dequant") (.name "i")) (.name "j")) .is (.call "Round2" [.at (.name "T") (.name "i"), .call "Min" [.num 6, .between .plus (.name "n") (.num 2)]])])])])]

end Codecs.Vp9
