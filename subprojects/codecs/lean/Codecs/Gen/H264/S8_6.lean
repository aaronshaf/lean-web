-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8.6 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8.6, from its words. -/
def process_8_6 : Function where
  name := "process_8_6"
  «section» := "8.6"
  parameters := []
  body := [
    .step (.call "section 8.6, 1" []),
    .step (.call "section 8.6, 3" []),
    .step (.call "section 8.6, 12" []),
    .step (.call "section 8.6, 14" [])]

/-- H264 8.6.1, from its words. -/
def process_8_6_1 : Function where
  name := "process_8_6_1"
  «section» := "8.6.1"
  parameters := []
  body := [
    .step (.call "section 8.6.1, 1" []),
    .step (.call "section 8.6.1, 3" []),
    .step (.call "section 8.6.1, 4" [])]

/-- H264 8.6.1.1, from its words. -/
def process_8_6_1_1 : Function where
  name := "process_8_6_1_1"
  «section» := "8.6.1.1"
  parameters := []
  body := [
    .step (.call "section 8.6.1.1, 2" []),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "p") (.name "i")) (.name "j")) .is (.at (.at (.at (.name "pred") (.num 0)) (.between .plus (.name "x") (.name "j"))) (.between .plus (.name "y") (.name "i")))])),
    .step (.call "section 8.6.1.1, 8" []),
    .step (.call "section 8.6.1.1, 9" []),
    .step (.call "section 8.6.1.1, 20" []),
    .step (.call "section 8.6.1.1, 22" []),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "u") (.name "i")) (.name "j")) .is (.call "Clip1_Y" [.at (.at (.name "r") (.name "i")) (.name "j")])])),
    .step (.call "section 8.6.1.1, 25" [])]

/-- H264 8.6.1.2, from its words. -/
def process_8_6_1_2 : Function where
  name := "process_8_6_1_2"
  «section» := "8.6.1.2"
  parameters := []
  body := [
    .step (.call "section 8.6.1.2, 2" []),
    .step (.call "section 8.6.1.2, 5" []),
    .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 3)) (.step (.after (.name "k") true))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "dc_s") (.name "i")) (.name "j")) .is (.between .plus (.at (.at (.name "dc_p") (.name "i")) (.name "j")) (.paren (.between .right (.paren (.between .left (.paren (.between .times (.between .times (.at (.at (.name "ChromaDCLevel") (.name "iCbCr")) (.between .plus (.between .times (.name "j") (.num 2)) (.name "i"))) (.call "LevelScale4x4" [.between .mod (.name "QP_C") (.num 6), .num 0, .num 0])) (.at (.at (.name "A") (.num 0)) (.num 0)))) (.paren (.between .over (.name "QP_C") (.num 6))))) (.num 9))))]))]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "dc_r") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .times (.call "Sign" [.at (.at (.name "dc_s") (.name "i")) (.name "j")]) (.paren (.between .plus (.between .times (.call "Abs" [.at (.at (.name "dc_s") (.name "i")) (.name "j")]) (.call "LevelScale2" [.between .mod (.name "QS_C") (.num 6), .num 0, .num 0])) (.paren (.between .left (.num 1) (.paren (.between .plus (.num 15) (.between .over (.name "QS_C") (.num 6)))))))))) (.paren (.between .plus (.num 16) (.between .over (.name "QS_C") (.num 6)))))])),
    .step (.call "section 8.6.1.2, 40" []),
    .step (.call "section 8.6.1.2, piece 44" [])]

/-- H264 8.6.2, from its words. -/
def process_8_6_2 : Function where
  name := "process_8_6_2"
  «section» := "8.6.2"
  parameters := ["prediction", "residual", "transform", "coefficient", "levels", "sample", "pred"]
  body := [
    .step (.call "section 8.6.2, 1" [])]

/-- H264 8.6.2.1, from its words. -/
def process_8_6_2_1 : Function where
  name := "process_8_6_2_1"
  «section» := "8.6.2.1"
  parameters := []
  body := [
    .step (.call "section 8.6.2.1, 2" []),
    .step (.call "section 8.6.2.1, 5" []),
    .step (.call "section 8.6.2.1, piece 7" []),
    .step (.call "section 8.6.2.1, 8" []),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "u") (.name "i")) (.name "j")) .is (.call "Clip1_Y" [.at (.at (.name "r") (.name "i")) (.name "j")])])),
    .step (.call "section 8.6.2.1, 11" [])]

/-- H264 8.6.2.2, from its words. -/
def process_8_6_2_2 : Function where
  name := "process_8_6_2_2"
  «section» := "8.6.2.2"
  parameters := []
  body := [
    .step (.call "section 8.6.2.2, 2" []),
    .step (.call "section 8.6.2.2, 5" []),
    .step (.call "section 8.6.2.2, 27" []),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
        (.block [
          .assign (.at (.at (.name "dc_s") (.name "i")) (.name "j")) .is (.between .right (.paren (.between .times (.call "Sign" [.at (.at (.name "dc_p") (.name "i")) (.name "j")]) (.paren (.between .plus (.between .times (.call "Abs" [.at (.at (.name "dc_p") (.name "i")) (.name "j")]) (.call "LevelScale2" [.between .mod (.name "QS_C") (.num 6), .num 0, .num 0])) (.paren (.between .left (.num 1) (.paren (.between .plus (.num 15) (.between .over (.name "QS_C") (.num 6)))))))))) (.paren (.between .plus (.num 16) (.between .over (.name "QS_C") (.num 6)))))])),
    .forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 3)) (.step (.after (.name "k") true))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 1)) (.step (.after (.name "j") true))
            (.block [
              .assign (.at (.at (.name "dc_r") (.name "i")) (.name "j")) .is (.between .plus (.at (.at (.name "dc_s") (.name "i")) (.name "j")) (.at (.at (.name "ChromaDCLevel") (.name "iCbCr")) (.between .plus (.between .times (.name "j") (.num 2)) (.name "i"))))]))]),
    .step (.call "section 8.6.2.2, 33" []),
    .step (.call "section 8.6.2.2, 34" [])]

end Codecs.H264
