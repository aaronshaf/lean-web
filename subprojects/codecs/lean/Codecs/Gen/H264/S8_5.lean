-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8.5 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8.5.9. -/
def LevelScale4x4 : Function where
  name := "LevelScale4x4"
  «section» := "8.5.9"
  parameters := ["m", "i", "j"]
  body := [
    .give (some (.between .times (.call "weightScale4x4" [.name "i", .name "j"]) (.call "normAdjust4x4" [.name "m", .name "i", .name "j"])))]

/-- H264 8.5.9. -/
def LevelScale8x8 : Function where
  name := "LevelScale8x8"
  «section» := "8.5.9"
  parameters := ["m", "i", "j"]
  body := [
    .give (some (.between .times (.call "weightScale8x8" [.name "i", .name "j"]) (.call "normAdjust8x8" [.name "m", .name "i", .name "j"])))]

/-- H264 8.5, from its words. -/
def process_8_5 : Function where
  name := "process_8_5"
  «section» := "8.5"
  parameters := []
  body := [
    .step (.call "section 8.5, 4" []),
    .step (.call "section 8.5, 8" [])]

/-- H264 8.5.1, from its words. -/
def process_8_5_1 : Function where
  name := "process_8_5_1"
  «section» := "8.5.1"
  parameters := []
  body := [
    .step (.call "section 8.5.1, 1" []),
    .step (.call "section 8.5.1, 2" [])]

/-- H264 8.5.2, from its words. -/
def process_8_5_2 : Function where
  name := "process_8_5_2"
  «section» := "8.5.2"
  parameters := []
  body := [
    .step (.call "section 8.5.2, 1" [])]

/-- H264 8.5.3, from its words. -/
def process_8_5_3 : Function where
  name := "process_8_5_3"
  «section» := "8.5.3"
  parameters := []
  body := [
    .step (.call "section 8.5.3, 1" []),
    .step (.call "section 8.5.3, 2" []),
    .step (.call "section 8.5.3, 3" [])]

/-- H264 8.5.4, from its words. -/
def process_8_5_4 : Function where
  name := "process_8_5_4"
  «section» := "8.5.4"
  parameters := []
  body := [
    .step (.call "section 8.5.4, 1" []),
    .step (.call "section 8.5.4, 3" []),
    .step (.call "section 8.5.4, 4" []),
    .step (.call "section 8.5.4, 5" []),
    .step (.call "section 8.5.4, 6" []),
    .step (.call "section 8.5.4, 7" [])]

/-- H264 8.5.5, from its words. -/
def process_8_5_5 : Function where
  name := "process_8_5_5"
  «section» := "8.5.5"
  parameters := []
  body := [
    .step (.call "section 8.5.5, 3" []),
    .step (.call "section 8.5.5, 5" []),
    .step (.call "section 8.5.5, 6" [])]

/-- H264 8.5.6, from its words. -/
def process_8_5_6 : Function where
  name := "process_8_5_6"
  «section» := "8.5.6"
  parameters := []
  body := [
    .step (.call "section 8.5.6, 5" []),
    .step (.call "section 8.5.6, 8" []),
    .step (.call "section 8.5.6, table 13" [])]

/-- H264 8.5.7, from its words. -/
def process_8_5_7 : Function where
  name := "process_8_5_7"
  «section» := "8.5.7"
  parameters := []
  body := [
    .step (.call "section 8.5.7, 5" []),
    .step (.call "section 8.5.7, 8" []),
    .step (.call "section 8.5.7, table 13" []),
    .step (.call "section 8.5.7, table 15" []),
    .step (.call "section 8.5.7, table 17" []),
    .step (.call "section 8.5.7, table 19" [])]

/-- H264 8.5.8, from its words. -/
def process_8_5_8 : Function where
  name := "process_8_5_8"
  «section» := "8.5.8"
  parameters := []
  body := [
    .step (.call "section 8.5.8, 2" []),
    .step (.call "section 8.5.8, 3" []),
    .step (.call "section 8.5.8, 6" []),
    .step (.call "section 8.5.8, 9" []),
    .step (.call "section 8.5.8, 11" []),
    .step (.call "section 8.5.8, 13" []),
    .assign (.name "qP_I") .is (.call "Clip3" [.before .minus (.name "QpBdOffset_C"), .num 51, .between .plus (.name "QP_Y") (.name "qP_Offset")]),
    .assign (.name "QPprime_C") .is (.between .plus (.name "QP_C") (.name "QpBdOffset_C")),
    .step (.call "section 8.5.8, table 19" []),
    .step (.call "section 8.5.8, 20" [])]

/-- H264 8.5.9, from its words. -/
def process_8_5_9 : Function where
  name := "process_8_5_9"
  «section» := "8.5.9"
  parameters := []
  body := [
    .step (.call "section 8.5.9, 2" []),
    .step (.call "section 8.5.9, 3" []),
    .step (.call "section 8.5.9, 5" []),
    .step (.call "section 8.5.9, 6" []),
    .branch (.between .eq (.name "separate_colour_plane_flag") (.num 1))
      (.block [
        .assign (.name "iYCbCr") .is (.name "colour_plane_id")])
      (.block [
        .step (.call "section 8.5.9, 10" []),
        .step (.call "section 8.5.9, 11" []),
        .step (.call "section 8.5.9, 12" [])]),
    .step (.call "section 8.5.9, 13" []),
    .step (.call "section 8.5.9, 23" [])]

/-- H264 8.5.10, from its words. -/
def process_8_5_10 : Function where
  name := "process_8_5_10"
  «section» := "8.5.10"
  parameters := []
  body := [
    .step (.call "section 8.5.10, 2" []),
    .step (.call "section 8.5.10, 3" []),
    .step (.call "section 8.5.10, 4" []),
    .branch (.between .eq (.name "TransformBypassModeFlag") (.num 1))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "dcY") (.name "i")) (.name "j")) .is (.at (.at (.name "c") (.name "i")) (.name "j"))]))]) .skip,
    .step (.call "section 8.5.10, 8" []),
    .step (.call "section 8.5.10, 12" []),
    .branch (.between .ge (.name "qP") (.num 36))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "dcY") (.name "i")) (.name "j")) .is (.between .left (.paren (.between .times (.at (.at (.name "f") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "qP") (.num 6), .num 0, .num 0]))) (.paren (.between .minus (.between .over (.name "qP") (.num 6)) (.num 6))))]))])
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "dcY") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .plus (.between .times (.at (.at (.name "f") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "qP") (.num 6), .num 0, .num 0])) (.paren (.between .left (.num 1) (.paren (.between .minus (.num 5) (.between .over (.name "qP") (.num 6)))))))) (.paren (.between .minus (.num 6) (.between .over (.name "qP") (.num 6)))))]))]),
    .step (.call "section 8.5.10, 18" [])]

/-- H264 8.5.11, from its words. -/
def process_8_5_11 : Function where
  name := "process_8_5_11"
  «section» := "8.5.11"
  parameters := ["values"]
  body := [
    .step (.call "section 8.5.11, 1" []),
    .step (.call "section 8.5.11, 3" []),
    .step (.call "section 8.5.11, 4" []),
    .branch (.between .eq (.name "TransformBypassModeFlag") (.num 1))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.paren (.between .over (.name "MbWidthC") (.num 4))) (.num 1))) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.paren (.between .over (.name "MbHeightC") (.num 4))) (.num 1))) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "dcC") (.name "i")) (.name "j")) .is (.at (.at (.name "c") (.name "i")) (.name "j"))]))])
      (.block [
        .step (.call "section 8.5.11, 9" []),
        .step (.call "section 8.5.11, 11" [])])]

/-- H264 8.5.11.1, from its words. -/
def process_8_5_11_1 : Function where
  name := "process_8_5_11_1"
  «section» := "8.5.11.1"
  parameters := []
  body := [
    .step (.call "section 8.5.11.1, 1" []),
    .step (.call "section 8.5.11.1, 2" []),
    .branch (.between .eq (.name "ChromaArrayType") (.num 1))
      (.block [])
      (.block [])]

/-- H264 8.5.11.2, from its words. -/
def process_8_5_11_2 : Function where
  name := "process_8_5_11_2"
  «section» := "8.5.11.2"
  parameters := []
  body := [
    .step (.call "section 8.5.11.2, 2" []),
    .step (.call "section 8.5.11.2, 3" []),
    .step (.call "section 8.5.11.2, 5" []),
    .branch (.between .eq (.name "ChromaArrayType") (.num 1))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "dcC") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .left (.paren (.between .times (.at (.at (.name "f") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "qP") (.num 6), .num 0, .num 0]))) (.paren (.between .over (.name "qP") (.num 6))))) (.num 5))]))])
      (.block [
        .assign (.name "qP_DC") .is (.between .plus (.name "qP") (.num 3)),
        .branch (.between .ge (.name "qP_DC") (.num 36))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.name "dcC") (.name "i")) (.name "j")) .is (.paren (.between .left (.paren (.between .times (.at (.at (.name "f") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "qP") (.num 6), .num 0, .num 0]))) (.between .minus (.paren (.between .over (.name "qP") (.num 6))) (.num 6))))]))])
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
              (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
                (.block [
                  .assign (.at (.at (.name "dcC") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .plus (.between .times (.at (.at (.name "f") (.name "i")) (.name "j")) (.call "LevelScale4x4" [.between .mod (.name "qP_DC") (.num 6), .num 0, .num 0])) (.paren (.between .left (.num 1) (.paren (.between .minus (.num 5) (.between .over (.name "qP_DC") (.num 6)))))))) (.paren (.between .minus (.num 6) (.between .over (.name "qP_DC") (.num 6)))))]))])])]

/-- H264 8.5.12, from its words. -/
def process_8_5_12 : Function where
  name := "process_8_5_12"
  «section» := "8.5.12"
  parameters := ["c"]
  body := [
    .step (.call "section 8.5.12, 2" []),
    .step (.call "section 8.5.12, 4" []),
    .step (.call "section 8.5.12, 5" []),
    .step (.call "section 8.5.12, 7" []),
    .step (.call "section 8.5.12, 8" []),
    .step (.call "section 8.5.12, 10" []),
    .assign (.name "qP") .is (.name "QPprime_Y"),
    .step (.call "section 8.5.12, 12" []),
    .assign (.name "qP") .is (.name "QS_Y"),
    .step (.call "section 8.5.12, 14" []),
    .assign (.name "qP") .is (.name "QPprime_C"),
    .step (.call "section 8.5.12, 16" []),
    .assign (.name "qP") .is (.name "QS_C"),
    .branch (.between .eq (.name "TransformBypassModeFlag") (.num 1))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "r") (.name "i")) (.name "j")) .is (.at (.at (.name "c") (.name "i")) (.name "j"))]))])
      (.block [
        .step (.call "section 8.5.12, 22" []),
        .step (.call "section 8.5.12, 24" [])])]

/-- H264 8.5.12.1, from its words. -/
def process_8_5_12_1 : Function where
  name := "process_8_5_12_1"
  «section» := "8.5.12.1"
  parameters := []
  body := [
    .step (.call "section 8.5.12.1, 2" []),
    .step (.call "section 8.5.12.1, 3" []),
    .step (.call "section 8.5.12.1, 5" []),
    .step (.call "section 8.5.12.1, 7" []),
    .step (.call "section 8.5.12.1, 13" []),
    .step (.call "section 8.5.12.1, 18" [])]

/-- H264 8.5.12.2, from its words. -/
def process_8_5_12_2 : Function where
  name := "process_8_5_12_2"
  «section» := "8.5.12.2"
  parameters := []
  body := [
    .step (.call "section 8.5.12.2, 2" []),
    .step (.call "section 8.5.12.2, 3" []),
    .step (.call "section 8.5.12.2, 5" []),
    .step (.call "section 8.5.12.2, 7" []),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 0)) .is (.between .plus (.at (.at (.name "d") (.name "i")) (.num 0)) (.at (.at (.name "d") (.name "i")) (.num 2)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 1)) .is (.between .minus (.at (.at (.name "d") (.name "i")) (.num 0)) (.at (.at (.name "d") (.name "i")) (.num 2)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 2)) .is (.between .minus (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 1)) (.num 1))) (.at (.at (.name "d") (.name "i")) (.num 3)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 3)) .is (.between .plus (.at (.at (.name "d") (.name "i")) (.num 1)) (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 3)) (.num 1))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 0)) .is (.between .plus (.at (.at (.name "e") (.name "i")) (.num 0)) (.at (.at (.name "e") (.name "i")) (.num 3)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 1)) .is (.between .plus (.at (.at (.name "e") (.name "i")) (.num 1)) (.at (.at (.name "e") (.name "i")) (.num 2)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 2)) .is (.between .minus (.at (.at (.name "e") (.name "i")) (.num 1)) (.at (.at (.name "e") (.name "i")) (.num 2)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 3)) .is (.between .minus (.at (.at (.name "e") (.name "i")) (.num 0)) (.at (.at (.name "e") (.name "i")) (.num 3)))]),
    .step (.call "section 8.5.12.2, 20" []),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "g") (.num 0)) (.name "j")) .is (.between .plus (.at (.at (.name "f") (.num 0)) (.name "j")) (.at (.at (.name "f") (.num 2)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "g") (.num 1)) (.name "j")) .is (.between .minus (.at (.at (.name "f") (.num 0)) (.name "j")) (.at (.at (.name "f") (.num 2)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "g") (.num 2)) (.name "j")) .is (.between .minus (.paren (.between .right (.at (.at (.name "f") (.num 1)) (.name "j")) (.num 1))) (.at (.at (.name "f") (.num 3)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "g") (.num 3)) (.name "j")) .is (.between .plus (.at (.at (.name "f") (.num 1)) (.name "j")) (.paren (.between .right (.at (.at (.name "f") (.num 3)) (.name "j")) (.num 1))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 0)) (.name "j")) .is (.between .plus (.at (.at (.name "g") (.num 0)) (.name "j")) (.at (.at (.name "g") (.num 3)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 1)) (.name "j")) .is (.between .plus (.at (.at (.name "g") (.num 1)) (.name "j")) (.at (.at (.name "g") (.num 2)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 2)) (.name "j")) .is (.between .minus (.at (.at (.name "g") (.num 1)) (.name "j")) (.at (.at (.name "g") (.num 2)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 3)) (.name "j")) .is (.between .minus (.at (.at (.name "g") (.num 0)) (.name "j")) (.at (.at (.name "g") (.num 3)) (.name "j")))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "r") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .plus (.at (.at (.name "h") (.name "i")) (.name "j")) (.paren (.between .left (.num 1) (.paren (.num 5)))))) (.num 6))]))]

/-- H264 8.5.13, from its words. -/
def process_8_5_13 : Function where
  name := "process_8_5_13"
  «section» := "8.5.13"
  parameters := ["c"]
  body := [
    .step (.call "section 8.5.13, 3" []),
    .step (.call "section 8.5.13, 5" []),
    .step (.call "section 8.5.13, 6" []),
    .branch (.between .eq (.name "TransformBypassModeFlag") (.num 1))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "r") (.name "i")) (.name "j")) .is (.at (.at (.name "c") (.name "i")) (.name "j"))]))])
      (.block [
        .step (.call "section 8.5.13, 12" []),
        .step (.call "section 8.5.13, 14" [])])]

/-- H264 8.5.13.1, from its words. -/
def process_8_5_13_1 : Function where
  name := "process_8_5_13_1"
  «section» := "8.5.13.1"
  parameters := []
  body := [
    .step (.call "section 8.5.13.1, 2" []),
    .step (.call "section 8.5.13.1, 3" []),
    .step (.call "section 8.5.13.1, 5" []),
    .branch (.between .ge (.name "qP") (.num 36))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "d") (.name "i")) (.name "j")) .is (.between .left (.paren (.between .times (.at (.at (.name "c") (.name "i")) (.name "j")) (.call "LevelScale8x8" [.between .mod (.name "qP") (.num 6), .name "i", .name "j"]))) (.paren (.between .minus (.between .over (.name "qP") (.num 6)) (.num 6))))]))])
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "d") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .plus (.between .times (.at (.at (.name "c") (.name "i")) (.name "j")) (.call "LevelScale8x8" [.between .mod (.name "qP") (.num 6), .name "i", .name "j"])) (.paren (.between .left (.num 1) (.paren (.between .minus (.num 5) (.between .over (.name "qP") (.num 6)))))))) (.paren (.between .minus (.num 6) (.between .over (.name "qP") (.num 6)))))]))]),
    .step (.call "section 8.5.13.1, 11" [])]

/-- H264 8.5.13.2, from its words. -/
def process_8_5_13_2 : Function where
  name := "process_8_5_13_2"
  «section» := "8.5.13.2"
  parameters := []
  body := [
    .step (.call "section 8.5.13.2, 2" []),
    .step (.call "section 8.5.13.2, 3" []),
    .step (.call "section 8.5.13.2, 4" []),
    .step (.call "section 8.5.13.2, 5" []),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 0)) .is (.between .plus (.at (.at (.name "d") (.name "i")) (.num 0)) (.at (.at (.name "d") (.name "i")) (.num 4)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 1)) .is (.between .minus (.between .minus (.between .plus (.before .minus (.at (.at (.name "d") (.name "i")) (.num 3))) (.at (.at (.name "d") (.name "i")) (.num 5))) (.at (.at (.name "d") (.name "i")) (.num 7))) (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 7)) (.num 1))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 2)) .is (.between .minus (.at (.at (.name "d") (.name "i")) (.num 0)) (.at (.at (.name "d") (.name "i")) (.num 4)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 3)) .is (.between .minus (.between .minus (.between .plus (.at (.at (.name "d") (.name "i")) (.num 1)) (.at (.at (.name "d") (.name "i")) (.num 7))) (.at (.at (.name "d") (.name "i")) (.num 3))) (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 3)) (.num 1))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 4)) .is (.between .minus (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 2)) (.num 1))) (.at (.at (.name "d") (.name "i")) (.num 6)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 5)) .is (.between .plus (.between .plus (.between .plus (.before .minus (.at (.at (.name "d") (.name "i")) (.num 1))) (.at (.at (.name "d") (.name "i")) (.num 7))) (.at (.at (.name "d") (.name "i")) (.num 5))) (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 5)) (.num 1))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 6)) .is (.between .plus (.at (.at (.name "d") (.name "i")) (.num 2)) (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 6)) (.num 1))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "e") (.name "i")) (.num 7)) .is (.between .plus (.between .plus (.between .plus (.at (.at (.name "d") (.name "i")) (.num 3)) (.at (.at (.name "d") (.name "i")) (.num 5))) (.at (.at (.name "d") (.name "i")) (.num 1))) (.paren (.between .right (.at (.at (.name "d") (.name "i")) (.num 1)) (.num 1))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 0)) .is (.between .plus (.at (.at (.name "e") (.name "i")) (.num 0)) (.at (.at (.name "e") (.name "i")) (.num 6)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 1)) .is (.between .plus (.at (.at (.name "e") (.name "i")) (.num 1)) (.paren (.between .right (.at (.at (.name "e") (.name "i")) (.num 7)) (.num 2))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 2)) .is (.between .plus (.at (.at (.name "e") (.name "i")) (.num 2)) (.at (.at (.name "e") (.name "i")) (.num 4)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 3)) .is (.between .plus (.at (.at (.name "e") (.name "i")) (.num 3)) (.paren (.between .right (.at (.at (.name "e") (.name "i")) (.num 5)) (.num 2))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 4)) .is (.between .minus (.at (.at (.name "e") (.name "i")) (.num 2)) (.at (.at (.name "e") (.name "i")) (.num 4)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 5)) .is (.between .minus (.paren (.between .right (.at (.at (.name "e") (.name "i")) (.num 3)) (.num 2))) (.at (.at (.name "e") (.name "i")) (.num 5)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 6)) .is (.between .minus (.at (.at (.name "e") (.name "i")) (.num 0)) (.at (.at (.name "e") (.name "i")) (.num 6)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "f") (.name "i")) (.num 7)) .is (.between .minus (.at (.at (.name "e") (.name "i")) (.num 7)) (.paren (.between .right (.at (.at (.name "e") (.name "i")) (.num 1)) (.num 2))))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 0)) .is (.between .plus (.at (.at (.name "f") (.name "i")) (.num 0)) (.at (.at (.name "f") (.name "i")) (.num 7)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 1)) .is (.between .plus (.at (.at (.name "f") (.name "i")) (.num 2)) (.at (.at (.name "f") (.name "i")) (.num 5)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 2)) .is (.between .plus (.at (.at (.name "f") (.name "i")) (.num 4)) (.at (.at (.name "f") (.name "i")) (.num 3)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 3)) .is (.between .plus (.at (.at (.name "f") (.name "i")) (.num 6)) (.at (.at (.name "f") (.name "i")) (.num 1)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 4)) .is (.between .minus (.at (.at (.name "f") (.name "i")) (.num 6)) (.at (.at (.name "f") (.name "i")) (.num 1)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 5)) .is (.between .minus (.at (.at (.name "f") (.name "i")) (.num 4)) (.at (.at (.name "f") (.name "i")) (.num 3)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 6)) .is (.between .minus (.at (.at (.name "f") (.name "i")) (.num 2)) (.at (.at (.name "f") (.name "i")) (.num 5)))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.at (.name "g") (.name "i")) (.num 7)) .is (.between .minus (.at (.at (.name "f") (.name "i")) (.num 0)) (.at (.at (.name "f") (.name "i")) (.num 7)))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 0)) (.name "j")) .is (.between .plus (.at (.at (.name "g") (.num 0)) (.name "j")) (.at (.at (.name "g") (.num 4)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 1)) (.name "j")) .is (.between .minus (.between .minus (.between .plus (.before .minus (.at (.at (.name "g") (.num 3)) (.name "j"))) (.at (.at (.name "g") (.num 5)) (.name "j"))) (.at (.at (.name "g") (.num 7)) (.name "j"))) (.paren (.between .right (.at (.at (.name "g") (.num 7)) (.name "j")) (.num 1))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 2)) (.name "j")) .is (.between .minus (.at (.at (.name "g") (.num 0)) (.name "j")) (.at (.at (.name "g") (.num 4)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 3)) (.name "j")) .is (.between .minus (.between .minus (.between .plus (.at (.at (.name "g") (.num 1)) (.name "j")) (.at (.at (.name "g") (.num 7)) (.name "j"))) (.at (.at (.name "g") (.num 3)) (.name "j"))) (.paren (.between .right (.at (.at (.name "g") (.num 3)) (.name "j")) (.num 1))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 4)) (.name "j")) .is (.between .minus (.paren (.between .right (.at (.at (.name "g") (.num 2)) (.name "j")) (.num 1))) (.at (.at (.name "g") (.num 6)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 5)) (.name "j")) .is (.between .plus (.between .plus (.between .plus (.before .minus (.at (.at (.name "g") (.num 1)) (.name "j"))) (.at (.at (.name "g") (.num 7)) (.name "j"))) (.at (.at (.name "g") (.num 5)) (.name "j"))) (.paren (.between .right (.at (.at (.name "g") (.num 5)) (.name "j")) (.num 1))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 6)) (.name "j")) .is (.between .plus (.at (.at (.name "g") (.num 2)) (.name "j")) (.paren (.between .right (.at (.at (.name "g") (.num 6)) (.name "j")) (.num 1))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "h") (.num 7)) (.name "j")) .is (.between .plus (.between .plus (.between .plus (.at (.at (.name "g") (.num 3)) (.name "j")) (.at (.at (.name "g") (.num 5)) (.name "j"))) (.at (.at (.name "g") (.num 1)) (.name "j"))) (.paren (.between .right (.at (.at (.name "g") (.num 1)) (.name "j")) (.num 1))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 0)) (.name "j")) .is (.between .plus (.at (.at (.name "h") (.num 0)) (.name "j")) (.at (.at (.name "h") (.num 6)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 1)) (.name "j")) .is (.between .plus (.at (.at (.name "h") (.num 1)) (.name "j")) (.paren (.between .right (.at (.at (.name "h") (.num 7)) (.name "j")) (.num 2))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 2)) (.name "j")) .is (.between .plus (.at (.at (.name "h") (.num 2)) (.name "j")) (.at (.at (.name "h") (.num 4)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 3)) (.name "j")) .is (.between .plus (.at (.at (.name "h") (.num 3)) (.name "j")) (.paren (.between .right (.at (.at (.name "h") (.num 5)) (.name "j")) (.num 2))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 4)) (.name "j")) .is (.between .minus (.at (.at (.name "h") (.num 2)) (.name "j")) (.at (.at (.name "h") (.num 4)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 5)) (.name "j")) .is (.between .minus (.paren (.between .right (.at (.at (.name "h") (.num 3)) (.name "j")) (.num 2))) (.at (.at (.name "h") (.num 5)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 6)) (.name "j")) .is (.between .minus (.at (.at (.name "h") (.num 0)) (.name "j")) (.at (.at (.name "h") (.num 6)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "k") (.num 7)) (.name "j")) .is (.between .minus (.at (.at (.name "h") (.num 7)) (.name "j")) (.paren (.between .right (.at (.at (.name "h") (.num 1)) (.name "j")) (.num 2))))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 0)) (.name "j")) .is (.between .plus (.at (.at (.name "k") (.num 0)) (.name "j")) (.at (.at (.name "k") (.num 7)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 1)) (.name "j")) .is (.between .plus (.at (.at (.name "k") (.num 2)) (.name "j")) (.at (.at (.name "k") (.num 5)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 2)) (.name "j")) .is (.between .plus (.at (.at (.name "k") (.num 4)) (.name "j")) (.at (.at (.name "k") (.num 3)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 3)) (.name "j")) .is (.between .plus (.at (.at (.name "k") (.num 6)) (.name "j")) (.at (.at (.name "k") (.num 1)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 4)) (.name "j")) .is (.between .minus (.at (.at (.name "k") (.num 6)) (.name "j")) (.at (.at (.name "k") (.num 1)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 5)) (.name "j")) .is (.between .minus (.at (.at (.name "k") (.num 4)) (.name "j")) (.at (.at (.name "k") (.num 3)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 6)) (.name "j")) .is (.between .minus (.at (.at (.name "k") (.num 2)) (.name "j")) (.at (.at (.name "k") (.num 5)) (.name "j")))]),
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "m") (.num 7)) (.name "j")) .is (.between .minus (.at (.at (.name "k") (.num 0)) (.name "j")) (.at (.at (.name "k") (.num 7)) (.name "j")))]),
    .step (.call "section 8.5.13.2, 63" []),
    .step (.call "section 8.5.13.2, 64" []),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 7)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "r") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .plus (.at (.at (.name "m") (.name "i")) (.name "j")) (.paren (.between .left (.num 1) (.paren (.num 5)))))) (.num 6))]))]

/-- H264 8.5.14, from its words. -/
def process_8_5_14 : Function where
  name := "process_8_5_14"
  «section» := "8.5.14"
  parameters := []
  body := [
    .step (.call "section 8.5.14, 2" []),
    .step (.call "section 8.5.14, 3" []),
    .step (.call "section 8.5.14, 4" []),
    .step (.call "section 8.5.14, 5" []),
    .step (.call "section 8.5.14, 17" [])]

/-- H264 8.5.15, from its words. -/
def process_8_5_15 : Function where
  name := "process_8_5_15"
  «section» := "8.5.15"
  parameters := []
  body := [
    .step (.call "section 8.5.15, 1" []),
    .step (.call "section 8.5.15, 4" []),
    .step (.call "section 8.5.15, 5" []),
    .step (.call "section 8.5.15, 6" []),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "nH") (.num 1))) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "nW") (.num 1))) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "f") (.name "i")) (.name "j")) .is (.at (.at (.name "r") (.name "i")) (.name "j"))])),
    .branch (.between .eq (.name "horPredFlag") (.num 0))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "nH") (.num 1))) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "nW") (.num 1))) (.step (.after (.name "j") true))
            (.block []))])
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "nH") (.num 1))) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "nW") (.num 1))) (.step (.after (.name "j") true))
            (.block []))])]

end Codecs.H264
