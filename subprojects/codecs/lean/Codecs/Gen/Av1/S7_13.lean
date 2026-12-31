-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.13 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.13.2.1. -/
def brev : Function where
  name := "brev"
  «section» := "7.13.2.1"
  parameters := ["numBits", "x"]
  body := [
    .assign (.name "t") .is (.num 0),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "numBits")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "bit") .is (.between .bitAnd (.paren (.between .right (.name "x") (.name "i"))) (.num 1)),
        .assign (.name "t") .plus (.between .left (.name "bit") (.paren (.between .minus (.between .minus (.name "numBits") (.num 1)) (.name "i"))))]),
    .give (some (.name "t"))]

/-- Av1 7.13.2.1. -/
def Cos128_Lookup : Table where
  name := "Cos128_Lookup"
  «section» := "7.13.2.1"
  sizes := [.num 65]
  values := .numbers [65] 13 (0) [
    0x32832425a1910fa896457831f1c08f8c8884a52829590b8461f33e1b5ce6478b3f1a0e911e8e449ba6213b0a26539aafd610b505cbaf6d83cc5e64eb369a2ad4e6c2b6e5bd8e1c725b9ddd42ec87773c45e62f507b63e15f38fb17e23f51fc2fec7fabfedfff000,
    0x0]

/-- Av1 7.13.3. -/
def Transform_Row_Shift : Table where
  name := "Transform_Row_Shift"
  «section» := "7.13.3"
  sizes := [.name "TX_SIZES_ALL"]
  values := .numbers [19] 2 (0) [
    0x2a955542a4]

/-- Av1 7.13.2.1, from its words. -/
def B : Function where
  name := "B"
  «section» := "7.13.2.1"
  parameters := ["a", "b", "angle", "case3", "r"]
  body := [
    .branch (.between .eq (.name "case3") (.num 0))
      (.block [
        .assign (.name "x") .is (.between .minus (.between .times (.at (.name "T") (.name "a")) (.call "cos128" [.name "angle"])) (.between .times (.at (.name "T") (.name "b")) (.call "sin128" [.name "angle"]))),
        .assign (.name "y") .is (.between .plus (.between .times (.at (.name "T") (.name "a")) (.call "sin128" [.name "angle"])) (.between .times (.at (.name "T") (.name "b")) (.call "cos128" [.name "angle"]))),
        .assign (.at (.name "T") (.name "a")) .is (.call "Round2" [.name "x", .num 12]),
        .assign (.at (.name "T") (.name "b")) .is (.call "Round2" [.name "y", .num 12])]) .skip,
    .branch (.between .eq (.name "case3") (.num 1))
      (.block [
        .step (.call "B" [.name "a", .name "b", .name "angle", .num 0, .name "r"]),
        .assign (.name "exchanged") .is (.at (.name "T") (.name "a")),
        .assign (.at (.name "T") (.name "a")) .is (.at (.name "T") (.name "b")),
        .assign (.at (.name "T") (.name "b")) .is (.name "exchanged")]) .skip]

/-- Av1 7.13.2.1, from its words. -/
def cos128 : Function where
  name := "cos128"
  «section» := "7.13.2.1"
  parameters := ["angle"]
  body := [
    .assign (.name "angle2") .is (.between .bitAnd (.name "angle") (.num 255)),
    .branch (.between .and (.between .ge (.name "angle2") (.num 0)) (.between .le (.name "angle2") (.num 64)))
      (.block [
        .give (some (.at (.name "Cos128_Lookup") (.name "angle2")))]) .skip,
    .branch (.between .and (.between .gt (.name "angle2") (.num 64)) (.between .le (.name "angle2") (.num 128)))
      (.block [
        .give (some (.between .times (.at (.name "Cos128_Lookup") (.between .minus (.num 128) (.name "angle2"))) (.before .minus (.num 1))))]) .skip,
    .branch (.between .and (.between .gt (.name "angle2") (.num 128)) (.between .le (.name "angle2") (.num 192)))
      (.block [
        .give (some (.between .times (.at (.name "Cos128_Lookup") (.between .minus (.name "angle2") (.num 128))) (.before .minus (.num 1))))])
      (.block [
        .give (some (.at (.name "Cos128_Lookup") (.between .minus (.num 256) (.name "angle2"))))])]

/-- Av1 7.13.2.1, from its words. -/
def sin128 : Function where
  name := "sin128"
  «section» := "7.13.2.1"
  parameters := ["angle"]
  body := [
    .give (some (.call "cos128" [.between .minus (.name "angle") (.num 64)]))]

/-- Av1 7.13.2.1, from its words. -/
def H : Function where
  name := "H"
  «section» := "7.13.2.1"
  parameters := ["a", "b", "case2", "r"]
  body := [
    .branch (.between .eq (.name "case2") (.num 0))
      (.block [
        .assign (.name "x") .is (.at (.name "T") (.name "a")),
        .assign (.name "y") .is (.at (.name "T") (.name "b")),
        .assign (.at (.name "T") (.name "a")) .is (.call "Clip3" [.before .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "r") (.num 1))))), .between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "r") (.num 1))))) (.num 1), .between .plus (.name "x") (.name "y")]),
        .assign (.at (.name "T") (.name "b")) .is (.call "Clip3" [.before .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "r") (.num 1))))), .between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "r") (.num 1))))) (.num 1), .between .minus (.name "x") (.name "y")])]) .skip,
    .branch (.between .eq (.name "case2") (.num 1))
      (.block [
        .step (.call "H" [.name "b", .name "a", .num 0, .name "r"])]) .skip]

/-- Av1 7.13.2.2, from its words. -/
def process_7_13_2_2 : Function where
  name := "process_7_13_2_2"
  «section» := "7.13.2.2"
  parameters := ["n"]
  body := [
    .assign (.name "copyT") .is (.name "T"),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.paren (.between .left (.num 1) (.name "n"))) (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "T") (.name "i")) .is (.at (.name "copyT") (.call "brev" [.name "n", .name "i"]))])]

/-- Av1 7.13.2.3, from its words. -/
def process_7_13_2_3 : Function where
  name := "process_7_13_2_3"
  «section» := "7.13.2.3"
  parameters := ["n", "r"]
  body := [
    .invoke "process_7_13_2_2" [.name "n"] [],
    .branch (.between .eq (.name "n") (.num 6))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 15)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "B" [.between .plus (.num 32) (.name "i"), .between .minus (.num 63) (.name "i"), .between .minus (.num 63) (.between .times (.num 4) (.call "brev" [.num 4, .name "i"])), .num 0, .name "r"])])]) .skip,
    .branch (.between .ge (.name "n") (.num 5))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "B" [.between .plus (.num 16) (.name "i"), .between .minus (.num 31) (.name "i"), .between .plus (.num 6) (.paren (.between .left (.call "brev" [.num 3, .between .minus (.num 7) (.name "i")]) (.num 3))), .num 0, .name "r"])])]) .skip,
    .branch (.between .eq (.name "n") (.num 6))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 15)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "H" [.between .plus (.num 32) (.between .times (.name "i") (.num 2)), .between .plus (.num 33) (.between .times (.name "i") (.num 2)), .between .bitAnd (.name "i") (.num 1), .name "r"])])]) .skip,
    .branch (.between .ge (.name "n") (.num 4))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "B" [.between .plus (.num 8) (.name "i"), .between .minus (.num 15) (.name "i"), .between .plus (.num 12) (.paren (.between .left (.call "brev" [.num 2, .between .minus (.num 3) (.name "i")]) (.num 4))), .num 0, .name "r"])])]) .skip,
    .branch (.between .ge (.name "n") (.num 5))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "H" [.between .plus (.num 16) (.between .times (.num 2) (.name "i")), .between .plus (.num 17) (.between .times (.num 2) (.name "i")), .between .bitAnd (.name "i") (.num 1), .name "r"])])]) .skip,
    .branch (.between .eq (.name "n") (.num 6))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
              (.block [
                .step (.call "B" [.between .minus (.between .minus (.num 62) (.between .times (.name "i") (.num 4))) (.name "j"), .between .plus (.between .plus (.num 33) (.between .times (.name "i") (.num 4))) (.name "j"), .between .plus (.between .minus (.num 60) (.between .times (.num 16) (.call "brev" [.num 2, .name "i"]))) (.between .times (.num 64) (.name "j")), .num 1, .name "r"])])])]) .skip,
    .branch (.between .ge (.name "n") (.num 3))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "B" [.between .plus (.num 4) (.name "i"), .between .minus (.num 7) (.name "i"), .between .minus (.num 56) (.between .times (.num 32) (.name "i")), .num 0, .name "r"])])]) .skip,
    .branch (.between .ge (.name "n") (.num 4))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "H" [.between .plus (.num 8) (.between .times (.num 2) (.name "i")), .between .plus (.num 9) (.between .times (.num 2) (.name "i")), .between .bitAnd (.name "i") (.num 1), .name "r"])])]) .skip,
    .branch (.between .ge (.name "n") (.num 5))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
              (.block [
                .step (.call "B" [.between .minus (.between .minus (.num 30) (.between .times (.num 4) (.name "i"))) (.name "j"), .between .plus (.between .plus (.num 17) (.between .times (.num 4) (.name "i"))) (.name "j"), .between .plus (.between .plus (.num 24) (.paren (.between .left (.name "j") (.num 6)))) (.paren (.between .left (.paren (.between .minus (.num 1) (.name "i"))) (.num 5))), .num 1, .name "r"])])])]) .skip,
    .branch (.between .eq (.name "n") (.num 6))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
              (.block [
                .step (.call "H" [.between .plus (.between .plus (.num 32) (.between .times (.name "i") (.num 4))) (.name "j"), .between .minus (.between .plus (.num 35) (.between .times (.name "i") (.num 4))) (.name "j"), .between .bitAnd (.name "i") (.num 1), .name "r"])])])]) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "B" [.between .times (.num 2) (.name "i"), .between .plus (.between .times (.num 2) (.name "i")) (.num 1), .between .plus (.num 32) (.between .times (.num 16) (.name "i")), .between .minus (.num 1) (.name "i"), .name "r"])]),
    .branch (.between .ge (.name "n") (.num 3))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "H" [.between .plus (.num 4) (.between .times (.num 2) (.name "i")), .between .plus (.num 5) (.between .times (.num 2) (.name "i")), .name "i", .name "r"])])]) .skip,
    .branch (.between .ge (.name "n") (.num 4))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "B" [.between .minus (.num 14) (.name "i"), .between .plus (.num 9) (.name "i"), .between .plus (.num 48) (.between .times (.num 64) (.name "i")), .num 1, .name "r"])])]) .skip,
    .branch (.between .ge (.name "n") (.num 5))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
              (.block [
                .step (.call "H" [.between .plus (.between .plus (.num 16) (.between .times (.num 4) (.name "i"))) (.name "j"), .between .minus (.between .plus (.num 19) (.between .times (.num 4) (.name "i"))) (.name "j"), .between .bitAnd (.name "i") (.num 1), .name "r"])])])]) .skip,
    .branch (.between .eq (.name "n") (.num 6))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
              (.block [
                .step (.call "B" [.between .minus (.between .minus (.num 61) (.between .times (.name "i") (.num 8))) (.name "j"), .between .plus (.between .plus (.num 34) (.between .times (.name "i") (.num 8))) (.name "j"), .between .plus (.between .minus (.num 56) (.between .times (.name "i") (.num 32))) (.between .times (.paren (.between .right (.name "j") (.num 1))) (.num 64)), .num 1, .name "r"])])])]) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "H" [.name "i", .between .minus (.num 3) (.name "i"), .num 0, .name "r"])]),
    .branch (.between .ge (.name "n") (.num 3))
      (.block [
        .step (.call "B" [.num 6, .num 5, .num 32, .num 1, .name "r"])]) .skip,
    .branch (.between .ge (.name "n") (.num 4))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
              (.block [
                .step (.call "H" [.between .plus (.between .plus (.num 8) (.between .times (.num 4) (.name "i"))) (.name "j"), .between .minus (.between .plus (.num 11) (.between .times (.num 4) (.name "i"))) (.name "j"), .name "i", .name "r"])])])]) .skip,
    .branch (.between .ge (.name "n") (.num 5))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "B" [.between .minus (.num 29) (.name "i"), .between .plus (.num 18) (.name "i"), .between .plus (.num 48) (.between .times (.paren (.between .right (.name "i") (.num 1))) (.num 64)), .num 1, .name "r"])])]) .skip,
    .branch (.between .eq (.name "n") (.num 6))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
              (.block [
                .step (.call "H" [.between .plus (.between .plus (.num 32) (.between .times (.num 8) (.name "i"))) (.name "j"), .between .minus (.between .plus (.num 39) (.between .times (.num 8) (.name "i"))) (.name "j"), .between .bitAnd (.name "i") (.num 1), .name "r"])])])]) .skip,
    .branch (.between .ge (.name "n") (.num 3))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "H" [.name "i", .between .minus (.num 7) (.name "i"), .num 0, .name "r"])])]) .skip,
    .branch (.between .ge (.name "n") (.num 4))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "B" [.between .minus (.num 13) (.name "i"), .between .plus (.num 10) (.name "i"), .num 32, .num 1, .name "r"])])]) .skip,
    .branch (.between .ge (.name "n") (.num 5))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
              (.block [
                .step (.call "H" [.between .plus (.between .plus (.num 16) (.between .times (.name "i") (.num 8))) (.name "j"), .between .minus (.between .plus (.num 23) (.between .times (.name "i") (.num 8))) (.name "j"), .name "i", .name "r"])])])]) .skip,
    .branch (.between .eq (.name "n") (.num 6))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "B" [.between .minus (.num 59) (.name "i"), .between .plus (.num 36) (.name "i"), .choice (.between .lt (.name "i") (.num 4)) (.num 48) (.num 112), .num 1, .name "r"])])]) .skip,
    .branch (.between .ge (.name "n") (.num 4))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "H" [.name "i", .between .minus (.num 15) (.name "i"), .num 0, .name "r"])])]) .skip,
    .branch (.between .ge (.name "n") (.num 5))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "B" [.between .minus (.num 27) (.name "i"), .between .plus (.num 20) (.name "i"), .num 32, .num 1, .name "r"])])]) .skip,
    .branch (.between .eq (.name "n") (.num 6))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "H" [.between .plus (.num 32) (.name "i"), .between .minus (.num 47) (.name "i"), .num 0, .name "r"]),
            .step (.call "H" [.between .plus (.num 48) (.name "i"), .between .minus (.num 63) (.name "i"), .num 1, .name "r"])])]) .skip,
    .branch (.between .ge (.name "n") (.num 5))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 15)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "H" [.name "i", .between .minus (.num 31) (.name "i"), .num 0, .name "r"])])]) .skip,
    .branch (.between .eq (.name "n") (.num 6))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "B" [.between .minus (.num 55) (.name "i"), .between .plus (.num 40) (.name "i"), .num 32, .num 1, .name "r"])])]) .skip,
    .branch (.between .eq (.name "n") (.num 6))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 31)) (.step (.after (.name "i") true))
          (.block [
            .step (.call "H" [.name "i", .between .minus (.num 63) (.name "i"), .num 0, .name "r"])])]) .skip]

/-- Av1 7.13.2.4, from its words. -/
def process_7_13_2_4 : Function where
  name := "process_7_13_2_4"
  «section» := "7.13.2.4"
  parameters := ["n"]
  body := [
    .assign (.name "n0") .is (.between .left (.num 1) (.name "n")),
    .assign (.name "copyT") .is (.name "T"),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "idx") .is (.choice (.paren (.between .bitAnd (.name "i") (.num 1))) (.paren (.between .minus (.name "i") (.num 1))) (.paren (.between .minus (.between .minus (.name "n0") (.name "i")) (.num 1)))),
        .assign (.at (.name "T") (.name "i")) .is (.at (.name "copyT") (.name "idx"))])]

/-- Av1 7.13.2.5, from its words. -/
def process_7_13_2_5 : Function where
  name := "process_7_13_2_5"
  «section» := "7.13.2.5"
  parameters := ["n"]
  body := [
    .assign (.name "n0") .is (.between .left (.num 1) (.name "n")),
    .assign (.name "copyT") .is (.name "T"),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "n0") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "a") .is (.paren (.between .bitAnd (.paren (.between .right (.name "i") (.num 3))) (.num 1))),
        .assign (.name "b") .is (.between .bitXor (.paren (.between .bitAnd (.paren (.between .right (.name "i") (.num 2))) (.num 1))) (.paren (.between .bitAnd (.paren (.between .right (.name "i") (.num 3))) (.num 1)))),
        .assign (.name "c") .is (.between .bitXor (.paren (.between .bitAnd (.paren (.between .right (.name "i") (.num 1))) (.num 1))) (.paren (.between .bitAnd (.paren (.between .right (.name "i") (.num 2))) (.num 1)))),
        .assign (.name "d") .is (.between .bitXor (.paren (.between .bitAnd (.name "i") (.num 1))) (.paren (.between .bitAnd (.paren (.between .right (.name "i") (.num 1))) (.num 1)))),
        .assign (.name "idx") .is (.between .right (.paren (.between .bitOr (.between .bitOr (.between .bitOr (.paren (.between .left (.name "d") (.num 3))) (.paren (.between .left (.name "c") (.num 2)))) (.paren (.between .left (.name "b") (.num 1)))) (.name "a"))) (.paren (.between .minus (.num 4) (.name "n")))),
        .assign (.at (.name "T") (.name "i")) .is (.choice (.paren (.between .bitAnd (.name "i") (.num 1))) (.paren (.before .minus (.at (.name "copyT") (.name "idx")))) (.at (.name "copyT") (.name "idx")))])]

/-- Av1 7.13.2.6, from its words. -/
def process_7_13_2_6 : Function where
  name := "process_7_13_2_6"
  «section» := "7.13.2.6"
  parameters := ["r"]
  body := [
    .assign (.at (.name "s") (.num 0)) .is (.between .times (.name "SINPI_1_9") (.at (.name "T") (.num 0))),
    .assign (.at (.name "s") (.num 1)) .is (.between .times (.name "SINPI_2_9") (.at (.name "T") (.num 0))),
    .assign (.at (.name "s") (.num 2)) .is (.between .times (.name "SINPI_3_9") (.at (.name "T") (.num 1))),
    .assign (.at (.name "s") (.num 3)) .is (.between .times (.name "SINPI_4_9") (.at (.name "T") (.num 2))),
    .assign (.at (.name "s") (.num 4)) .is (.between .times (.name "SINPI_1_9") (.at (.name "T") (.num 2))),
    .assign (.at (.name "s") (.num 5)) .is (.between .times (.name "SINPI_2_9") (.at (.name "T") (.num 3))),
    .assign (.at (.name "s") (.num 6)) .is (.between .times (.name "SINPI_4_9") (.at (.name "T") (.num 3))),
    .assign (.name "a7") .is (.between .minus (.at (.name "T") (.num 0)) (.at (.name "T") (.num 2))),
    .assign (.name "b7") .is (.between .plus (.name "a7") (.at (.name "T") (.num 3))),
    .assign (.at (.name "s") (.num 0)) .is (.between .plus (.at (.name "s") (.num 0)) (.at (.name "s") (.num 3))),
    .assign (.at (.name "s") (.num 1)) .is (.between .minus (.at (.name "s") (.num 1)) (.at (.name "s") (.num 4))),
    .assign (.at (.name "s") (.num 3)) .is (.at (.name "s") (.num 2)),
    .assign (.at (.name "s") (.num 2)) .is (.between .times (.name "SINPI_3_9") (.name "b7")),
    .assign (.at (.name "s") (.num 0)) .is (.between .plus (.at (.name "s") (.num 0)) (.at (.name "s") (.num 5))),
    .assign (.at (.name "s") (.num 1)) .is (.between .minus (.at (.name "s") (.num 1)) (.at (.name "s") (.num 6))),
    .assign (.at (.name "x") (.num 0)) .is (.between .plus (.at (.name "s") (.num 0)) (.at (.name "s") (.num 3))),
    .assign (.at (.name "x") (.num 1)) .is (.between .plus (.at (.name "s") (.num 1)) (.at (.name "s") (.num 3))),
    .assign (.at (.name "x") (.num 2)) .is (.at (.name "s") (.num 2)),
    .assign (.at (.name "x") (.num 3)) .is (.between .plus (.at (.name "s") (.num 0)) (.at (.name "s") (.num 1))),
    .assign (.at (.name "x") (.num 3)) .is (.between .minus (.at (.name "x") (.num 3)) (.at (.name "s") (.num 3))),
    .assign (.at (.name "T") (.num 0)) .is (.call "Round2" [.at (.name "x") (.num 0), .num 12]),
    .assign (.at (.name "T") (.num 1)) .is (.call "Round2" [.at (.name "x") (.num 1), .num 12]),
    .assign (.at (.name "T") (.num 2)) .is (.call "Round2" [.at (.name "x") (.num 2), .num 12]),
    .assign (.at (.name "T") (.num 3)) .is (.call "Round2" [.at (.name "x") (.num 3), .num 12])]

/-- Av1 7.13.2.7, from its words. -/
def process_7_13_2_7 : Function where
  name := "process_7_13_2_7"
  «section» := "7.13.2.7"
  parameters := ["r"]
  body := [
    .invoke "process_7_13_2_4" [.num 3] [],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "B" [.between .times (.num 2) (.name "i"), .between .plus (.between .times (.num 2) (.name "i")) (.num 1), .between .minus (.num 60) (.between .times (.num 16) (.name "i")), .num 1, .name "r"])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "H" [.name "i", .between .plus (.num 4) (.name "i"), .num 0, .name "r"])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "B" [.between .plus (.num 4) (.between .times (.num 3) (.name "i")), .between .plus (.num 5) (.name "i"), .between .minus (.num 48) (.between .times (.num 32) (.name "i")), .num 1, .name "r"])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
          (.block [
            .step (.call "H" [.between .plus (.between .times (.num 4) (.name "j")) (.name "i"), .between .plus (.between .plus (.num 2) (.between .times (.num 4) (.name "j"))) (.name "i"), .num 0, .name "r"])])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "B" [.between .plus (.num 2) (.between .times (.num 4) (.name "i")), .between .plus (.num 3) (.between .times (.num 4) (.name "i")), .num 32, .num 1, .name "r"])]),
    .invoke "process_7_13_2_5" [.num 3] []]

/-- Av1 7.13.2.8, from its words. -/
def process_7_13_2_8 : Function where
  name := "process_7_13_2_8"
  «section» := "7.13.2.8"
  parameters := ["r"]
  body := [
    .invoke "process_7_13_2_4" [.num 4] [],
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "B" [.between .times (.num 2) (.name "i"), .between .plus (.between .times (.num 2) (.name "i")) (.num 1), .between .minus (.num 62) (.between .times (.num 8) (.name "i")), .num 1, .name "r"])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "H" [.name "i", .between .plus (.num 8) (.name "i"), .num 0, .name "r"])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "B" [.between .plus (.num 8) (.between .times (.num 2) (.name "i")), .between .plus (.num 9) (.between .times (.num 2) (.name "i")), .between .minus (.num 56) (.between .times (.num 32) (.name "i")), .num 1, .name "r"]),
        .step (.call "B" [.between .plus (.num 13) (.between .times (.num 2) (.name "i")), .between .plus (.num 12) (.between .times (.num 2) (.name "i")), .between .plus (.num 8) (.between .times (.num 32) (.name "i")), .num 1, .name "r"])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
          (.block [
            .step (.call "H" [.between .plus (.between .times (.num 8) (.name "j")) (.name "i"), .between .plus (.between .plus (.num 4) (.between .times (.num 8) (.name "j"))) (.name "i"), .num 0, .name "r"])])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
          (.block [
            .step (.call "B" [.between .plus (.between .plus (.num 4) (.between .times (.num 8) (.name "j"))) (.between .times (.num 3) (.name "i")), .between .plus (.between .plus (.num 5) (.between .times (.num 8) (.name "j"))) (.name "i"), .between .minus (.num 48) (.between .times (.num 32) (.name "i")), .num 1, .name "r"])])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
          (.block [
            .step (.call "H" [.between .plus (.between .times (.num 4) (.name "j")) (.name "i"), .between .plus (.between .plus (.num 2) (.between .times (.num 4) (.name "j"))) (.name "i"), .num 0, .name "r"])])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .step (.call "B" [.between .plus (.num 2) (.between .times (.num 4) (.name "i")), .between .plus (.num 3) (.between .times (.num 4) (.name "i")), .num 32, .num 1, .name "r"])]),
    .invoke "process_7_13_2_5" [.num 4] []]

/-- Av1 7.13.2.9, from its words. -/
def process_7_13_2_9 : Function where
  name := "process_7_13_2_9"
  «section» := "7.13.2.9"
  parameters := ["n", "r"]
  body := [
    .branch (.between .eq (.name "n") (.num 2))
      (.block [
        .invoke "process_7_13_2_6" [.name "r"] []])
      (.branch (.between .eq (.name "n") (.num 3))
        (.block [
          .invoke "process_7_13_2_7" [.name "r"] []])
        (.block [
          .invoke "process_7_13_2_8" [.name "r"] []]))]

/-- Av1 7.13.2.10, from its words. -/
def process_7_13_2_10 : Function where
  name := "process_7_13_2_10"
  «section» := "7.13.2.10"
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

/-- Av1 7.13.2.11, from its words. -/
def process_7_13_2_11 : Function where
  name := "process_7_13_2_11"
  «section» := "7.13.2.11"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "T") (.name "i")) .is (.call "Round2" [.between .times (.at (.name "T") (.name "i")) (.num 5793), .num 12])])]

/-- Av1 7.13.2.12, from its words. -/
def process_7_13_2_12 : Function where
  name := "process_7_13_2_12"
  «section» := "7.13.2.12"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "T") (.name "i")) .is (.between .times (.at (.name "T") (.name "i")) (.num 2))])]

/-- Av1 7.13.2.13, from its words. -/
def process_7_13_2_13 : Function where
  name := "process_7_13_2_13"
  «section» := "7.13.2.13"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 15)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "T") (.name "i")) .is (.call "Round2" [.between .times (.at (.name "T") (.name "i")) (.num 11586), .num 12])])]

/-- Av1 7.13.2.14, from its words. -/
def process_7_13_2_14 : Function where
  name := "process_7_13_2_14"
  «section» := "7.13.2.14"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 31)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "T") (.name "i")) .is (.between .times (.at (.name "T") (.name "i")) (.num 4))])]

/-- Av1 7.13.2.15, from its words. -/
def process_7_13_2_15 : Function where
  name := "process_7_13_2_15"
  «section» := "7.13.2.15"
  parameters := ["n"]
  body := [
    .branch (.between .eq (.name "n") (.num 2))
      (.block [
        .invoke "process_7_13_2_11" [] []])
      (.branch (.between .eq (.name "n") (.num 3))
        (.block [
          .invoke "process_7_13_2_12" [] []])
        (.branch (.between .eq (.name "n") (.num 4))
          (.block [
            .invoke "process_7_13_2_13" [] []])
          (.block [
            .invoke "process_7_13_2_14" [] []])))]

/-- Av1 7.13.3, from its words. -/
def process_7_13_3 : Function where
  name := "process_7_13_3"
  «section» := "7.13.3"
  parameters := ["txSz"]
  body := [
    .assign (.name "log2W") .is (.at (.name "Tx_Width_Log2") (.name "txSz")),
    .assign (.name "log2H") .is (.at (.name "Tx_Height_Log2") (.name "txSz")),
    .assign (.name "w") .is (.between .left (.num 1) (.name "log2W")),
    .assign (.name "h") .is (.between .left (.num 1) (.name "log2H")),
    .assign (.name "rowShift") .is (.choice (.name "Lossless") (.num 0) (.at (.name "Transform_Row_Shift") (.name "txSz"))),
    .assign (.name "colShift") .is (.choice (.name "Lossless") (.num 0) (.num 4)),
    .assign (.name "rowClampRange") .is (.between .plus (.name "BitDepth") (.num 8)),
    .assign (.name "colClampRange") .is (.call "Max" [.between .plus (.name "BitDepth") (.num 6), .num 16]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "h") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "w") (.num 1)))) (.step (.after (.name "j") true))
          (.block [
            .branch (.between .and (.between .lt (.name "i") (.num 32)) (.between .lt (.name "j") (.num 32)))
              (.block [
                .assign (.at (.name "T") (.name "j")) .is (.at (.at (.name "Dequant") (.name "i")) (.name "j"))])
              (.block [
                .assign (.at (.name "T") (.name "j")) .is (.num 0)])]),
        .branch (.between .eq (.call "Abs" [.between .minus (.name "log2W") (.name "log2H")]) (.num 1))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "w") (.num 1)))) (.step (.after (.name "j") true))
              (.block [
                .assign (.at (.name "T") (.name "j")) .is (.call "Round2" [.between .times (.at (.name "T") (.name "j")) (.num 2896), .num 12])])]) .skip,
        .branch (.between .eq (.name "Lossless") (.num 1))
          (.block [
            .invoke "process_7_13_2_10" [.num 2] []])
          (.branch (.paren (.between .or (.between .or (.between .or (.between .eq (.name "PlaneTxType") (.name "DCT_DCT")) (.between .eq (.name "PlaneTxType") (.name "ADST_DCT"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_DCT"))) (.between .eq (.name "PlaneTxType") (.name "H_DCT"))))
            (.block [
              .invoke "process_7_13_2_3" [.name "log2W", .name "rowClampRange"] []])
            (.branch (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "PlaneTxType") (.name "DCT_ADST")) (.between .eq (.name "PlaneTxType") (.name "ADST_ADST"))) (.between .eq (.name "PlaneTxType") (.name "DCT_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "ADST_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_ADST"))) (.between .eq (.name "PlaneTxType") (.name "H_ADST"))) (.between .eq (.name "PlaneTxType") (.name "H_FLIPADST"))))
              (.block [
                .invoke "process_7_13_2_9" [.name "log2W", .name "rowClampRange"] []])
              (.block [
                .invoke "process_7_13_2_15" [.name "log2W"] []]))),
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "w") (.num 1)))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "Residual") (.name "i")) (.name "j")) .is (.call "Round2" [.at (.name "T") (.name "j"), .name "rowShift"])])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "h") (.num 1)))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "w") (.num 1)))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.name "Residual") (.name "i")) (.name "j")) .is (.call "Clip3" [.before .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "colClampRange") (.num 1))))), .between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "colClampRange") (.num 1))))) (.num 1), .at (.at (.name "Residual") (.name "i")) (.name "j")])])]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.paren (.between .minus (.name "w") (.num 1)))) (.step (.after (.name "j") true))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "h") (.num 1)))) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.name "T") (.name "i")) .is (.at (.at (.name "Residual") (.name "i")) (.name "j"))]),
        .branch (.between .eq (.name "Lossless") (.num 1))
          (.block [
            .invoke "process_7_13_2_10" [.num 0] []])
          (.branch (.paren (.between .or (.between .or (.between .or (.between .eq (.name "PlaneTxType") (.name "DCT_DCT")) (.between .eq (.name "PlaneTxType") (.name "DCT_ADST"))) (.between .eq (.name "PlaneTxType") (.name "DCT_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "V_DCT"))))
            (.block [
              .invoke "process_7_13_2_3" [.name "log2H", .name "colClampRange"] []])
            (.branch (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "PlaneTxType") (.name "ADST_DCT")) (.between .eq (.name "PlaneTxType") (.name "ADST_ADST"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_DCT"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "ADST_FLIPADST"))) (.between .eq (.name "PlaneTxType") (.name "FLIPADST_ADST"))) (.between .eq (.name "PlaneTxType") (.name "V_ADST"))) (.between .eq (.name "PlaneTxType") (.name "V_FLIPADST"))))
              (.block [
                .invoke "process_7_13_2_9" [.name "log2H", .name "colClampRange"] []])
              (.block [
                .invoke "process_7_13_2_15" [.name "log2H"] []]))),
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.paren (.between .minus (.name "h") (.num 1)))) (.step (.after (.name "i") true))
          (.block [
            .assign (.at (.at (.name "Residual") (.name "i")) (.name "j")) .is (.call "Round2" [.at (.name "T") (.name "i"), .name "colShift"])])])]

end Codecs.Av1
