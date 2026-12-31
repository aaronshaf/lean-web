-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8.3 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8.3, from its words. -/
def process_8_3 : Function where
  name := "process_8_3"
  «section» := "8.3"
  parameters := []
  body := [
    .step (.call "section 8.3, 1" []),
    .step (.call "section 8.3, 4" []),
    .step (.call "section 8.3, 5" []),
    .step (.call "section 8.3, 6" []),
    .assign (.name "MvCnt") .is (.num 0),
    .step (.call "section 8.3, 9" []),
    .step (.call "section 8.3, 10" []),
    .step (.call "section 8.3, 18" [])]

/-- H264 8.3.1, from its words. -/
def process_8_3_1 : Function where
  name := "process_8_3_1"
  «section» := "8.3.1"
  parameters := []
  body := [
    .step (.call "section 8.3.1, 3" []),
    .step (.call "section 8.3.1, 5" []),
    .step (.call "section 8.3.1, 6" [])]

/-- H264 8.3.1.1, from its words. -/
def process_8_3_1_1 : Function where
  name := "process_8_3_1_1"
  «section» := "8.3.1.1"
  parameters := ["index"]
  body := [
    .step (.call "section 8.3.1.1, table 4" []),
    .step (.call "section 8.3.1.1, 7" []),
    .step (.call "section 8.3.1.1, 11" []),
    .step (.call "section 8.3.1.1, 12" []),
    .step (.call "section 8.3.1.1, 13" []),
    .step (.call "section 8.3.1.1, 14" []),
    .step (.call "section 8.3.1.1, 15" []),
    .step (.call "section 8.3.1.1, 16" []),
    .step (.call "section 8.3.1.1, 19" []),
    .step (.call "section 8.3.1.1, 20" []),
    .assign (.name "predIntra4x4PredMode") .is (.call "Min" [.at (.name "intraMxMPredModeN") (.num 0), .at (.name "intraMxMPredModeN") (.num 1)]),
    .branch (.at (.name "prev_intra4x4_pred_mode_flag") (.name "luma4x4BlkIdx"))
      (.assign (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) .is (.name "predIntra4x4PredMode"))
      (.branch (.between .lt (.at (.name "rem_intra4x4_pred_mode") (.name "luma4x4BlkIdx")) (.name "predIntra4x4PredMode"))
        (.assign (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) .is (.at (.name "rem_intra4x4_pred_mode") (.name "luma4x4BlkIdx")))
        (.assign (.at (.name "Intra4x4PredMode") (.name "luma4x4BlkIdx")) .is (.between .plus (.at (.name "rem_intra4x4_pred_mode") (.name "luma4x4BlkIdx")) (.num 1))))]

/-- H264 8.3.2, from its words. -/
def process_8_3_2 : Function where
  name := "process_8_3_2"
  «section» := "8.3.2"
  parameters := []
  body := [
    .step (.call "section 8.3.2, 3" []),
    .step (.call "section 8.3.2, 4" []),
    .step (.call "section 8.3.2, 6" []),
    .step (.call "section 8.3.2, 7" [])]

/-- H264 8.3.2.1, from its words. -/
def process_8_3_2_1 : Function where
  name := "process_8_3_2_1"
  «section» := "8.3.2.1"
  parameters := ["index"]
  body := [
    .step (.call "section 8.3.2.1, table 4" []),
    .step (.call "section 8.3.2.1, 6" []),
    .step (.call "section 8.3.2.1, 10" []),
    .step (.call "section 8.3.2.1, 15" []),
    .step (.call "section 8.3.2.1, 18" []),
    .step (.call "section 8.3.2.1, 19" []),
    .step (.call "section 8.3.2.1, 28" []),
    .assign (.name "predIntra8x8PredMode") .is (.call "Min" [.at (.name "intraMxMPredModeN") (.num 0), .at (.name "intraMxMPredModeN") (.num 1)]),
    .branch (.at (.name "prev_intra8x8_pred_mode_flag") (.name "luma8x8BlkIdx"))
      (.assign (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) .is (.name "predIntra8x8PredMode"))
      (.branch (.between .lt (.at (.name "rem_intra8x8_pred_mode") (.name "luma8x8BlkIdx")) (.name "predIntra8x8PredMode"))
        (.assign (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) .is (.at (.name "rem_intra8x8_pred_mode") (.name "luma8x8BlkIdx")))
        (.assign (.at (.name "Intra8x8PredMode") (.name "luma8x8BlkIdx")) .is (.between .plus (.at (.name "rem_intra8x8_pred_mode") (.name "luma8x8BlkIdx")) (.num 1))))]

/-- H264 8.3.2.2.1, from its words. -/
def process_8_3_2_2_1 : Function where
  name := "process_8_3_2_2_1"
  «section» := "8.3.2.2.1"
  parameters := ["y"]
  body := [
    .step (.call "section 8.3.2.2.1, 2" []),
    .step (.call "section 8.3.2.2.1, 3" []),
    .step (.call "section 8.3.2.2.1, 16" []),
    .step (.call "section 8.3.2.2.1, 26" [])]

/-- H264 8.3.3, from its words. -/
def process_8_3_3 : Function where
  name := "process_8_3_3"
  «section» := "8.3.3"
  parameters := []
  body := [
    .step (.call "section 8.3.3, 1" []),
    .step (.call "section 8.3.3, 4" []),
    .step (.call "section 8.3.3, 5" []),
    .step (.call "section 8.3.3, 21" []),
    .step (.call "section 8.3.3, table 23" []),
    .step (.call "section 8.3.3, 24" [])]

/-- H264 8.3.4, from its words. -/
def process_8_3_4 : Function where
  name := "process_8_3_4"
  «section» := "8.3.4"
  parameters := ["two"]
  body := [
    .step (.call "section 8.3.4, 1" []),
    .step (.call "section 8.3.4, 4" []),
    .step (.call "section 8.3.4, 6" []),
    .step (.call "section 8.3.4, 7" []),
    .step (.call "section 8.3.4, 8" []),
    .step (.call "section 8.3.4, 12" []),
    .step (.call "section 8.3.4, 30" []),
    .step (.call "section 8.3.4, table 32" []),
    .step (.call "section 8.3.4, 33" [])]

/-- H264 8.3.5, from its words. -/
def process_8_3_5 : Function where
  name := "process_8_3_5"
  «section» := "8.3.5"
  parameters := []
  body := [
    .step (.call "section 8.3.5, 3" []),
    .step (.call "section 8.3.5, 4" []),
    .step (.call "section 8.3.5, 5" []),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 256)) (.step (.after (.name "i") true))
      (.assign (.at (.at (.at (.name "Sprime") (.num 0)) (.between .plus (.name "xP") (.paren (.between .mod (.name "i") (.num 16))))) (.between .plus (.name "yP") (.between .times (.name "dy") (.paren (.between .over (.name "i") (.num 16)))))) .is (.at (.name "pcm_sample_luma") (.name "i"))),
    .step (.call "section 8.3.5, 8" [])]

end Codecs.H264
