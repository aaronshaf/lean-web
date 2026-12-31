-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.9 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.9.3. -/
def Div_Mult : Table where
  name := "Div_Mult"
  «section» := "7.9.3"
  sizes := [.num 32]
  values := .numbers [32] 15 (0) [
    0x420088811a024904bc09d814782aa05900ba0186033306bc0e381e184000888124827605550ba2199838e080012482aa866610002aaa80020000000]

/-- Av1 7.9.4. -/
def project : Function where
  name := "project"
  «section» := "7.9.4"
  parameters := ["v8", "delta", "dstSign", "max8", "maxOff8"]
  body := [
    .assign (.name "base8") .is (.between .left (.paren (.between .right (.name "v8") (.num 3))) (.num 3)),
    .branch (.between .ge (.name "delta") (.num 0))
      (.block [
        .assign (.name "offset8") .is (.between .right (.name "delta") (.paren (.between .plus (.between .plus (.num 3) (.num 1)) (.name "MI_SIZE_LOG2"))))])
      (.block [
        .assign (.name "offset8") .is (.before .minus (.paren (.between .right (.paren (.before .minus (.name "delta"))) (.paren (.between .plus (.between .plus (.num 3) (.num 1)) (.name "MI_SIZE_LOG2"))))))]),
    .assign (.name "v8") .plus (.between .times (.name "dstSign") (.name "offset8")),
    .branch (.between .or (.between .or (.between .or (.between .lt (.name "v8") (.num 0)) (.between .ge (.name "v8") (.name "max8"))) (.between .lt (.name "v8") (.between .minus (.name "base8") (.name "maxOff8")))) (.between .ge (.name "v8") (.between .plus (.between .plus (.name "base8") (.num 8)) (.name "maxOff8"))))
      (.block [
        .assign (.name "posValid") .is (.num 0)]) .skip,
    .give (some (.name "v8"))]

/-- Av1 7.9.1, from its words. -/
def process_7_9_1 : Function where
  name := "process_7_9_1"
  «section» := "7.9.1"
  parameters := []
  body := [
    .assign (.name "w8") .is (.between .right (.name "MiCols") (.num 1)),
    .assign (.name "h8") .is (.between .right (.name "MiRows") (.num 1)),
    .forLoop (.assign (.name "ref") .is (.name "LAST_FRAME")) (.between .le (.name "ref") (.name "ALTREF_FRAME")) (.step (.after (.name "ref") true))
      (.forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "h8")) (.step (.after (.name "y") true))
        (.forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "w8")) (.step (.after (.name "x") true))
          (.forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 2)) (.step (.after (.name "j") true))
            (.assign (.at (.at (.at (.at (.name "MotionFieldMvs") (.name "ref")) (.name "y")) (.name "x")) (.name "j")) .is (.between .left (.before .minus (.num 1)) (.num 15)))))),
    .assign (.name "lastIdx") .is (.at (.name "ref_frame_idx") (.num 0)),
    .assign (.name "curGoldOrderHint") .is (.at (.name "OrderHints") (.name "GOLDEN_FRAME")),
    .assign (.name "lastAltOrderHint") .is (.at (.at (.name "SavedOrderHints") (.name "lastIdx")) (.name "ALTREF_FRAME")),
    .assign (.name "useLast") .is (.paren (.between .ne (.name "lastAltOrderHint") (.name "curGoldOrderHint"))),
    .branch (.between .eq (.name "useLast") (.num 1))
      (.block [
        .invoke "process_7_9_2" [.name "LAST_FRAME", .before .minus (.num 1)] []]) .skip,
    .assign (.name "refStamp") .is (.between .minus (.name "MFMV_STACK_SIZE") (.num 2)),
    .assign (.name "useBwd") .is (.between .gt (.call "get_relative_dist" [.at (.name "OrderHints") (.name "BWDREF_FRAME"), .name "OrderHint"]) (.num 0)),
    .branch (.between .eq (.name "useBwd") (.num 1))
      (.block [
        .invoke "process_7_9_2" [.name "BWDREF_FRAME", .num 1] [{ name := none, to := .name "projOutput", merged := false }],
        .branch (.between .eq (.name "projOutput") (.num 1))
          (.block [
            .assign (.name "refStamp") .is (.between .minus (.name "refStamp") (.num 1))]) .skip]) .skip,
    .assign (.name "useAlt2") .is (.between .gt (.call "get_relative_dist" [.at (.name "OrderHints") (.name "ALTREF2_FRAME"), .name "OrderHint"]) (.num 0)),
    .branch (.between .eq (.name "useAlt2") (.num 1))
      (.block [
        .invoke "process_7_9_2" [.name "ALTREF2_FRAME", .num 1] [{ name := none, to := .name "projOutput", merged := false }],
        .branch (.between .eq (.name "projOutput") (.num 1))
          (.block [
            .assign (.name "refStamp") .is (.between .minus (.name "refStamp") (.num 1))]) .skip]) .skip,
    .assign (.name "useAlt") .is (.between .gt (.call "get_relative_dist" [.at (.name "OrderHints") (.name "ALTREF_FRAME"), .name "OrderHint"]) (.num 0)),
    .branch (.between .and (.between .eq (.name "useAlt") (.num 1)) (.paren (.paren (.between .ge (.name "refStamp") (.num 0)))))
      (.block [
        .invoke "process_7_9_2" [.name "ALTREF_FRAME", .num 1] [{ name := none, to := .name "projOutput", merged := false }],
        .branch (.between .eq (.name "projOutput") (.num 1))
          (.block [
            .assign (.name "refStamp") .is (.between .minus (.name "refStamp") (.num 1))]) .skip]) .skip,
    .branch (.paren (.between .ge (.name "refStamp") (.num 0)))
      (.block [
        .invoke "process_7_9_2" [.name "LAST2_FRAME", .before .minus (.num 1)] []]) .skip]

/-- Av1 7.9.2, from its words. -/
def process_7_9_2 : Function where
  name := "process_7_9_2"
  «section» := "7.9.2"
  parameters := ["src", "dstSign"]
  body := [
    .assign (.name "srcIdx") .is (.at (.name "ref_frame_idx") (.between .minus (.name "src") (.name "LAST_FRAME"))),
    .assign (.name "w8") .is (.between .right (.name "MiCols") (.num 1)),
    .assign (.name "h8") .is (.between .right (.name "MiRows") (.num 1)),
    .branch (.between .or (.between .or (.paren (.between .ne (.at (.name "RefMiRows") (.name "srcIdx")) (.name "MiRows"))) (.paren (.between .ne (.at (.name "RefMiCols") (.name "srcIdx")) (.name "MiCols")))) (.paren (.paren (.between .or (.between .eq (.at (.name "RefFrameType") (.name "srcIdx")) (.name "INTRA_ONLY_FRAME")) (.between .eq (.at (.name "RefFrameType") (.name "srcIdx")) (.name "KEY_FRAME"))))))
      (.block [
        .give (some (.num 0))]) .skip,
    .forLoop (.assign (.name "y8") .is (.num 0)) (.between .lt (.name "y8") (.name "h8")) (.step (.after (.name "y8") true))
      (.block [
        .forLoop (.assign (.name "x8") .is (.num 0)) (.between .lt (.name "x8") (.name "w8")) (.step (.after (.name "x8") true))
          (.block [
            .assign (.name "row") .is (.between .plus (.between .times (.num 2) (.name "y8")) (.num 1)),
            .assign (.name "col") .is (.between .plus (.between .times (.num 2) (.name "x8")) (.num 1)),
            .assign (.name "srcRef") .is (.at (.at (.at (.name "SavedRefFrames") (.name "srcIdx")) (.name "row")) (.name "col")),
            .branch (.between .gt (.name "srcRef") (.name "INTRA_FRAME"))
              (.block [
                .assign (.name "refToCur") .is (.call "get_relative_dist" [.at (.name "OrderHints") (.name "src"), .name "OrderHint"]),
                .assign (.name "refOffset") .is (.call "get_relative_dist" [.at (.name "OrderHints") (.name "src"), .at (.at (.name "SavedOrderHints") (.name "srcIdx")) (.name "srcRef")]),
                .assign (.name "posValid") .is (.between .and (.between .and (.between .le (.call "Abs" [.name "refToCur"]) (.name "MAX_FRAME_DISTANCE")) (.between .le (.call "Abs" [.name "refOffset"]) (.name "MAX_FRAME_DISTANCE"))) (.between .gt (.name "refOffset") (.num 0))),
                .branch (.name "posValid")
                  (.block [
                    .assign (.name "mv") .is (.at (.at (.at (.name "SavedMvs") (.name "srcIdx")) (.name "row")) (.name "col")),
                    .assign (.name "projMv") .is (.call "get_mv_projection" [.name "mv", .between .times (.name "refToCur") (.name "dstSign"), .name "refOffset"]),
                    .assign (.name "posValid") .is (.call "get_block_position" [.name "x8", .name "y8", .name "dstSign", .name "projMv"]),
                    .branch (.name "posValid")
                      (.block [
                        .forLoop (.assign (.name "dst") .is (.name "LAST_FRAME")) (.between .le (.name "dst") (.name "ALTREF_FRAME")) (.step (.after (.name "dst") true))
                          (.block [
                            .assign (.name "refToDst") .is (.call "get_relative_dist" [.name "OrderHint", .at (.name "OrderHints") (.name "dst")]),
                            .assign (.name "projMv") .is (.call "get_mv_projection" [.name "mv", .name "refToDst", .name "refOffset"]),
                            .assign (.at (.at (.at (.name "MotionFieldMvs") (.name "dst")) (.name "PosY8")) (.name "PosX8")) .is (.name "projMv")])]) .skip]) .skip]) .skip])]),
    .give (some (.num 1))]

/-- Av1 7.9.3, from its words. -/
def process_7_9_3 : Function where
  name := "process_7_9_3"
  «section» := "7.9.3"
  parameters := ["mv", "numerator", "denominator"]
  body := [
    .assign (.name "clippedDenominator") .is (.call "Min" [.name "MAX_FRAME_DISTANCE", .name "denominator"]),
    .assign (.name "clippedNumerator") .is (.call "Clip3" [.before .minus (.name "MAX_FRAME_DISTANCE"), .name "MAX_FRAME_DISTANCE", .name "numerator"]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 2)) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "scaled") .is (.call "Round2Signed" [.between .times (.between .times (.at (.name "mv") (.name "i")) (.name "clippedNumerator")) (.at (.name "Div_Mult") (.name "clippedDenominator")), .num 14]),
        .assign (.at (.name "projMv") (.name "i")) .is (.call "Clip3" [.between .plus (.before .minus (.paren (.between .left (.num 1) (.num 14)))) (.num 1), .between .minus (.paren (.between .left (.num 1) (.num 14))) (.num 1), .name "scaled"])])]

/-- Av1 7.9.4, from its words. -/
def process_7_9_4 : Function where
  name := "process_7_9_4"
  «section» := "7.9.4"
  parameters := ["x8", "y8", "dstSign", "projMv"]
  body := [
    .assign (.name "posValid") .is (.num 1),
    .assign (.name "PosY8") .is (.call "project" [.name "y8", .at (.name "projMv") (.num 0), .name "dstSign", .between .right (.name "MiRows") (.num 1), .name "MAX_OFFSET_HEIGHT"]),
    .assign (.name "PosX8") .is (.call "project" [.name "x8", .at (.name "projMv") (.num 1), .name "dstSign", .between .right (.name "MiCols") (.num 1), .name "MAX_OFFSET_WIDTH"])]

end Codecs.Av1
