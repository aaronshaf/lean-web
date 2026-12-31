-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.8 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.8. -/
def find_latest_backward : Function where
  name := "find_latest_backward"
  «section» := "7.8"
  parameters := []
  body := [
    .assign (.name "ref") .is (.before .minus (.num 1)),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "hint") .is (.at (.name "shiftedOrderHints") (.name "i")),
        .branch (.between .and (.between .and (.before .not (.at (.name "usedFrame") (.name "i"))) (.between .ge (.name "hint") (.name "curFrameHint"))) (.paren (.between .or (.between .lt (.name "ref") (.num 0)) (.between .ge (.name "hint") (.name "latestOrderHint")))))
          (.block [
            .assign (.name "ref") .is (.name "i"),
            .assign (.name "latestOrderHint") .is (.name "hint")]) .skip]),
    .give (some (.name "ref"))]

/-- Av1 7.8. -/
def find_earliest_backward : Function where
  name := "find_earliest_backward"
  «section» := "7.8"
  parameters := []
  body := [
    .assign (.name "ref") .is (.before .minus (.num 1)),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "hint") .is (.at (.name "shiftedOrderHints") (.name "i")),
        .branch (.between .and (.between .and (.before .not (.at (.name "usedFrame") (.name "i"))) (.between .ge (.name "hint") (.name "curFrameHint"))) (.paren (.between .or (.between .lt (.name "ref") (.num 0)) (.between .lt (.name "hint") (.name "earliestOrderHint")))))
          (.block [
            .assign (.name "ref") .is (.name "i"),
            .assign (.name "earliestOrderHint") .is (.name "hint")]) .skip]),
    .give (some (.name "ref"))]

/-- Av1 7.8. -/
def Ref_Frame_List : Table where
  name := "Ref_Frame_List"
  «section» := "7.8"
  sizes := [.between .minus (.name "REFS_PER_FRAME") (.num 2)]
  values := .written (.list [.name "LAST2_FRAME", .name "LAST3_FRAME", .name "BWDREF_FRAME", .name "ALTREF2_FRAME", .name "ALTREF_FRAME"])

/-- Av1 7.8. -/
def find_latest_forward : Function where
  name := "find_latest_forward"
  «section» := "7.8"
  parameters := []
  body := [
    .assign (.name "ref") .is (.before .minus (.num 1)),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "hint") .is (.at (.name "shiftedOrderHints") (.name "i")),
        .branch (.between .and (.between .and (.before .not (.at (.name "usedFrame") (.name "i"))) (.between .lt (.name "hint") (.name "curFrameHint"))) (.paren (.between .or (.between .lt (.name "ref") (.num 0)) (.between .ge (.name "hint") (.name "latestOrderHint")))))
          (.block [
            .assign (.name "ref") .is (.name "i"),
            .assign (.name "latestOrderHint") .is (.name "hint")]) .skip]),
    .give (some (.name "ref"))]

/-- Av1 7.8, from its words. -/
def process_7_8 : Function where
  name := "process_7_8"
  «section» := "7.8"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
      (.assign (.at (.name "ref_frame_idx") (.name "i")) .is (.before .minus (.num 1))),
    .assign (.at (.name "ref_frame_idx") (.between .minus (.name "LAST_FRAME") (.name "LAST_FRAME"))) .is (.name "last_frame_idx"),
    .assign (.at (.name "ref_frame_idx") (.between .minus (.name "GOLDEN_FRAME") (.name "LAST_FRAME"))) .is (.name "gold_frame_idx"),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
      (.assign (.at (.name "usedFrame") (.name "i")) .is (.num 0)),
    .assign (.at (.name "usedFrame") (.name "last_frame_idx")) .is (.num 1),
    .assign (.at (.name "usedFrame") (.name "gold_frame_idx")) .is (.num 1),
    .assign (.name "curFrameHint") .is (.between .left (.num 1) (.paren (.between .minus (.name "OrderHintBits") (.num 1)))),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
      (.assign (.at (.name "shiftedOrderHints") (.name "i")) .is (.between .plus (.name "curFrameHint") (.call "get_relative_dist" [.at (.name "RefOrderHint") (.name "i"), .name "OrderHint"]))),
    .assign (.name "lastOrderHint") .is (.at (.name "shiftedOrderHints") (.name "last_frame_idx")),
    .assign (.name "goldOrderHint") .is (.at (.name "shiftedOrderHints") (.name "gold_frame_idx")),
    .assign (.name "ref") .is (.call "find_latest_backward" []),
    .branch (.between .ge (.name "ref") (.num 0))
      (.block [
        .assign (.at (.name "ref_frame_idx") (.between .minus (.name "ALTREF_FRAME") (.name "LAST_FRAME"))) .is (.name "ref"),
        .assign (.at (.name "usedFrame") (.name "ref")) .is (.num 1)]) .skip,
    .assign (.name "ref") .is (.call "find_earliest_backward" []),
    .branch (.between .ge (.name "ref") (.num 0))
      (.block [
        .assign (.at (.name "ref_frame_idx") (.between .minus (.name "BWDREF_FRAME") (.name "LAST_FRAME"))) .is (.name "ref"),
        .assign (.at (.name "usedFrame") (.name "ref")) .is (.num 1)]) .skip,
    .assign (.name "ref") .is (.call "find_earliest_backward" []),
    .branch (.between .ge (.name "ref") (.num 0))
      (.block [
        .assign (.at (.name "ref_frame_idx") (.between .minus (.name "ALTREF2_FRAME") (.name "LAST_FRAME"))) .is (.name "ref"),
        .assign (.at (.name "usedFrame") (.name "ref")) .is (.num 1)]) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .minus (.name "REFS_PER_FRAME") (.num 2))) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "refFrame") .is (.at (.name "Ref_Frame_List") (.name "i")),
        .branch (.between .lt (.at (.name "ref_frame_idx") (.between .minus (.name "refFrame") (.name "LAST_FRAME"))) (.num 0))
          (.block [
            .assign (.name "ref") .is (.call "find_latest_forward" []),
            .branch (.between .ge (.name "ref") (.num 0))
              (.block [
                .assign (.at (.name "ref_frame_idx") (.between .minus (.name "refFrame") (.name "LAST_FRAME"))) .is (.name "ref"),
                .assign (.at (.name "usedFrame") (.name "ref")) .is (.num 1)]) .skip]) .skip]),
    .assign (.name "ref") .is (.before .minus (.num 1)),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NUM_REF_FRAMES")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "hint") .is (.at (.name "shiftedOrderHints") (.name "i")),
        .branch (.between .or (.between .lt (.name "ref") (.num 0)) (.between .lt (.name "hint") (.name "earliestOrderHint")))
          (.block [
            .assign (.name "ref") .is (.name "i"),
            .assign (.name "earliestOrderHint") .is (.name "hint")]) .skip]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "REFS_PER_FRAME")) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .lt (.at (.name "ref_frame_idx") (.name "i")) (.num 0))
          (.block [
            .assign (.at (.name "ref_frame_idx") (.name "i")) .is (.name "ref")]) .skip])]

end Codecs.Av1
