-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 8.8 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 8.8.5.2. -/
def filter4_clamp : Function where
  name := "filter4_clamp"
  «section» := "8.8.5.2"
  parameters := ["value"]
  body := [
    .give (some (.call "Clip3" [.before .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 1))))), .between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 1))))) (.num 1), .name "value"]))]

/-- Vp9 8.8, from its words. -/
def process_8_8 : Function where
  name := "process_8_8"
  «section» := "8.8"
  parameters := []
  body := [
    .invoke "process_8_8_1" [] [],
    .forLoop (.assign (.name "top") .is (.num 0)) (.between .le (.name "top") (.between .minus (.name "MiRows") (.num 1))) (.assign (.name "top") .plus (.num 8))
      (.forLoop (.assign (.name "side") .is (.num 0)) (.between .le (.name "side") (.between .minus (.name "MiCols") (.num 1))) (.assign (.name "side") .plus (.num 8))
        (.forLoop (.assign (.name "k") .is (.num 0)) (.between .le (.name "k") (.num 2)) (.step (.after (.name "k") true))
          (.forLoop (.assign (.name "way") .is (.num 0)) (.between .le (.name "way") (.num 1)) (.step (.after (.name "way") true))
            (.step (.call "process_8_8_2" [.name "k", .name "way", .name "top", .name "side"])))))]

/-- Vp9 8.8.1, from its words. -/
def process_8_8_1 : Function where
  name := "process_8_8_1"
  «section» := "8.8.1"
  parameters := []
  body := [
    .assign (.name "nShift") .is (.between .right (.name "loop_filter_level") (.num 5)),
    .forLoop (.assign (.name "segment_id") .is (.num 0)) (.between .le (.name "segment_id") (.between .minus (.name "MAX_SEGMENTS") (.num 1))) (.step (.after (.name "segment_id") true))
      (.block [
        .assign (.name "lvlSeg") .is (.name "loop_filter_level"),
        .branch (.between .eq (.call "seg_feature_active" [.name "SEG_LVL_ALT_L"]) (.num 1))
          (.block [
            .branch (.between .eq (.name "segmentation_abs_or_delta_update") (.num 1))
              (.block [
                .assign (.name "lvlSeg") .is (.at (.at (.name "FeatureData") (.name "segment_id")) (.name "SEG_LVL_ALT_L"))]) .skip,
            .branch (.between .eq (.name "segmentation_abs_or_delta_update") (.num 0))
              (.block [
                .assign (.name "lvlSeg") .is (.between .plus (.at (.at (.name "FeatureData") (.name "segment_id")) (.name "SEG_LVL_ALT_L")) (.name "loop_filter_level"))]) .skip,
            .assign (.name "lvlSeg") .is (.call "Clip3" [.num 0, .name "MAX_LOOP_FILTER", .name "lvlSeg"])]) .skip,
        .branch (.between .eq (.name "loop_filter_delta_enabled") (.num 0))
          (.block [
            .forLoop (.assign (.name "ref") .is (.name "INTRA_FRAME")) (.between .le (.name "ref") (.between .minus (.name "MAX_REF_FRAMES") (.num 1))) (.step (.after (.name "ref") true))
              (.block [
                .forLoop (.assign (.name "mode") .is (.num 0)) (.between .le (.name "mode") (.between .minus (.name "MAX_MODE_LF_DELTAS") (.num 1))) (.step (.after (.name "mode") true))
                  (.block [
                    .assign (.at (.at (.at (.name "LvlLookup") (.name "segment_id")) (.name "ref")) (.name "mode")) .is (.name "lvlSeg")])])]) .skip,
        .branch (.between .eq (.name "loop_filter_delta_enabled") (.num 1))
          (.block [
            .assign (.name "intraLvl") .is (.between .plus (.name "lvlSeg") (.paren (.between .left (.at (.name "loop_filter_ref_deltas") (.name "INTRA_FRAME")) (.name "nShift")))),
            .assign (.at (.at (.at (.name "LvlLookup") (.name "segment_id")) (.name "INTRA_FRAME")) (.num 0)) .is (.call "Clip3" [.num 0, .name "MAX_LOOP_FILTER", .name "intraLvl"]),
            .forLoop (.assign (.name "ref") .is (.name "LAST_FRAME")) (.between .lt (.name "ref") (.name "MAX_REF_FRAMES")) (.step (.after (.name "ref") true))
              (.block [
                .forLoop (.assign (.name "mode") .is (.num 0)) (.between .lt (.name "mode") (.name "MAX_MODE_LF_DELTAS")) (.step (.after (.name "mode") true))
                  (.block [
                    .assign (.name "interLvl") .is (.between .plus (.between .plus (.name "lvlSeg") (.paren (.between .left (.at (.name "loop_filter_ref_deltas") (.name "ref")) (.name "nShift")))) (.paren (.between .left (.at (.name "loop_filter_mode_deltas") (.name "mode")) (.name "nShift")))),
                    .assign (.at (.at (.at (.name "LvlLookup") (.name "segment_id")) (.name "ref")) (.name "mode")) .is (.call "Clip3" [.num 0, .name "MAX_LOOP_FILTER", .name "interLvl"])])])]) .skip])]

/-- Vp9 8.8.2, from its words. -/
def process_8_8_2 : Function where
  name := "process_8_8_2"
  «section» := "8.8.2"
  parameters := ["plane", "pass", "row", "col"]
  body := [
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "subX") .is (.num 0),
        .assign (.name "subY") .is (.num 0)])
      (.block [
        .assign (.name "subX") .is (.name "subsampling_x"),
        .assign (.name "subY") .is (.name "subsampling_y")]),
    .branch (.between .eq (.name "pass") (.num 0))
      (.block [
        .assign (.name "dx") .is (.num 1),
        .assign (.name "dy") .is (.num 0),
        .assign (.name "sub") .is (.name "subX"),
        .assign (.name "edgeLen") .is (.between .right (.num 64) (.name "subY"))])
      (.block [
        .assign (.name "dy") .is (.num 1),
        .assign (.name "dx") .is (.num 0),
        .assign (.name "sub") .is (.name "subY"),
        .assign (.name "edgeLen") .is (.between .right (.num 64) (.name "subX"))]),
    .forLoop (.assign (.name "edge") .is (.num 0)) (.between .le (.name "edge") (.between .minus (.paren (.between .right (.num 16) (.name "sub"))) (.num 1))) (.step (.after (.name "edge") true))
      (.forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "edgeLen") (.num 1))) (.step (.after (.name "i") true))
        (.block [
          .branch (.between .and (.between .lt (.paren (.choice (.between .eq (.name "pass") (.num 0)) (.between .plus (.between .times (.name "col") (.num 8)) (.between .times (.name "edge") (.paren (.between .left (.num 4) (.name "subX"))))) (.between .plus (.between .times (.name "col") (.num 8)) (.paren (.between .left (.name "i") (.name "subX")))))) (.between .times (.num 8) (.name "MiCols"))) (.between .lt (.paren (.choice (.between .eq (.name "pass") (.num 0)) (.between .plus (.between .times (.name "row") (.num 8)) (.paren (.between .left (.name "i") (.name "subY")))) (.between .plus (.between .times (.name "row") (.num 8)) (.between .times (.name "edge") (.paren (.between .left (.num 4) (.name "subY"))))))) (.between .times (.num 8) (.name "MiRows"))))
            (.block [
              .branch (.between .eq (.name "pass") (.num 0))
                (.block [
                  .assign (.name "x") .is (.between .plus (.between .times (.name "col") (.num 8)) (.between .times (.name "edge") (.paren (.between .left (.num 4) (.name "subX"))))),
                  .assign (.name "y") .is (.between .plus (.between .times (.name "row") (.num 8)) (.paren (.between .left (.name "i") (.name "subY"))))])
                (.block [
                  .assign (.name "x") .is (.between .plus (.between .times (.name "col") (.num 8)) (.paren (.between .left (.name "i") (.name "subX")))),
                  .assign (.name "y") .is (.between .plus (.between .times (.name "row") (.num 8)) (.between .times (.name "edge") (.paren (.between .left (.num 4) (.name "subY")))))]),
              .assign (.name "loopCol") .is (.between .left (.paren (.between .right (.paren (.between .right (.name "x") (.num 3))) (.name "subX"))) (.name "subX")),
              .assign (.name "loopRow") .is (.between .left (.paren (.between .right (.paren (.between .right (.name "y") (.num 3))) (.name "subY"))) (.name "subY")),
              .assign (.name "MiSize") .is (.at (.at (.name "MiSizes") (.name "loopRow")) (.name "loopCol")),
              .assign (.name "tx_size") .is (.at (.at (.name "TxSizes") (.name "loopRow")) (.name "loopCol")),
              .assign (.name "txSz") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.call "get_uv_tx_size" []) (.name "tx_size")),
              .branch (.between .eq (.name "sub") (.num 0))
                (.block [
                  .assign (.name "sbSize") .is (.name "MiSize")])
                (.block [
                  .assign (.name "sbSize") .is (.call "Max" [.name "BLOCK_16X16", .name "MiSize"])]),
              .assign (.name "skip") .is (.at (.at (.name "Skips") (.name "loopRow")) (.name "loopCol")),
              .assign (.name "isIntra") .is (.between .le (.at (.at (.at (.name "RefFrames") (.name "loopRow")) (.name "loopCol")) (.num 0)) (.name "INTRA_FRAME")),
              .branch (.between .and (.between .eq (.name "pass") (.num 0)) (.between .eq (.between .mod (.name "x") (.paren (.between .times (.num 8) (.at (.name "num_8x8_blocks_wide_lookup") (.name "sbSize"))))) (.num 0)))
                (.block [
                  .assign (.name "isBlockEdge") .is (.num 1)])
                (.branch (.between .and (.between .eq (.name "pass") (.num 1)) (.between .eq (.between .mod (.name "y") (.paren (.between .times (.num 8) (.at (.name "num_8x8_blocks_high_lookup") (.name "sbSize"))))) (.num 0)))
                  (.block [
                    .assign (.name "isBlockEdge") .is (.num 1)])
                  (.block [
                    .assign (.name "isBlockEdge") .is (.num 0)])),
              .branch (.between .and (.between .and (.between .and (.between .and (.between .eq (.name "pass") (.num 1)) (.between .eq (.name "subX") (.num 1))) (.paren (.between .bitAnd (.name "MiCols") (.num 1)))) (.paren (.between .bitAnd (.name "edge") (.num 1)))) (.between .ge (.paren (.between .plus (.name "x") (.num 8))) (.between .times (.name "MiCols") (.num 8))))
                (.assign (.name "isTxEdge") .is (.num 0))
                (.assign (.name "isTxEdge") .is (.between .eq (.between .mod (.name "edge") (.paren (.between .left (.num 1) (.name "txSz")))) (.num 0))),
              .branch (.between .eq (.between .mod (.name "edge") (.paren (.num 8))) (.num 0))
                (.block [
                  .assign (.name "is32Edge") .is (.num 1)])
                (.block [
                  .assign (.name "is32Edge") .is (.num 0)]),
              .branch (.between .ge (.name "x") (.between .times (.num 8) (.name "MiCols")))
                (.block [
                  .assign (.name "onScreen") .is (.num 0)])
                (.branch (.between .ge (.name "y") (.between .times (.num 8) (.name "MiRows")))
                  (.block [
                    .assign (.name "onScreen") .is (.num 0)])
                  (.branch (.between .and (.between .eq (.name "pass") (.num 0)) (.between .eq (.name "x") (.num 0)))
                    (.block [
                      .assign (.name "onScreen") .is (.num 0)])
                    (.branch (.between .and (.between .eq (.name "pass") (.num 1)) (.between .eq (.name "y") (.num 0)))
                      (.block [
                        .assign (.name "onScreen") .is (.num 0)])
                      (.block [
                        .assign (.name "onScreen") .is (.num 1)])))),
              .branch (.between .eq (.name "onScreen") (.num 0))
                (.block [
                  .assign (.name "applyFilter") .is (.num 0)])
                (.branch (.between .eq (.name "isBlockEdge") (.num 1))
                  (.block [
                    .assign (.name "applyFilter") .is (.num 1)])
                  (.branch (.between .and (.between .eq (.name "isTxEdge") (.num 1)) (.between .eq (.name "isIntra") (.num 1)))
                    (.block [
                      .assign (.name "applyFilter") .is (.num 1)])
                    (.branch (.between .and (.between .eq (.name "isTxEdge") (.num 1)) (.between .eq (.name "skip") (.num 0)))
                      (.block [
                        .assign (.name "applyFilter") .is (.num 1)])
                      (.block [
                        .assign (.name "applyFilter") .is (.num 0)])))),
              .invoke "process_8_8_3" [.name "txSz", .name "is32Edge", .name "pass", .name "x", .name "y", .name "subX", .name "subY"] [{ name := some "filterSize", to := .name "filterSize", merged := false }],
              .invoke "process_8_8_4" [.name "loopRow", .name "loopCol"] [{ name := some "lvl", to := .name "lvl", merged := false }, { name := some "limit", to := .name "limit", merged := false }, { name := some "blimit", to := .name "blimit", merged := false }, { name := some "thresh", to := .name "thresh", merged := false }],
              .branch (.between .and (.between .eq (.name "applyFilter") (.num 1)) (.between .gt (.name "lvl") (.num 0)))
                (.block [
                  .invoke "process_8_8_5" [.between .right (.name "x") (.name "subX"), .between .right (.name "y") (.name "subY"), .name "plane", .name "limit", .name "blimit", .name "thresh", .name "dx", .name "dy", .name "filterSize"] []]) .skip]) .skip]))]

/-- Vp9 8.8.3, from its words. -/
def process_8_8_3 : Function where
  name := "process_8_8_3"
  «section» := "8.8.3"
  parameters := ["txSz", "is32Edge", "pass", "x", "y", "subX", "subY"]
  body := [
    .branch (.between .and (.between .eq (.name "txSz") (.name "TX_4X4")) (.between .eq (.name "is32Edge") (.num 1)))
      (.block [
        .assign (.name "baseSize") .is (.name "TX_8X8")])
      (.block [
        .assign (.name "baseSize") .is (.call "Min" [.name "TX_16X16", .name "txSz"])]),
    .branch (.between .and (.between .and (.between .and (.between .eq (.name "pass") (.num 0)) (.between .eq (.name "subX") (.num 1))) (.between .eq (.name "baseSize") (.name "TX_16X16"))) (.between .eq (.between .right (.name "x") (.num 3)) (.between .minus (.name "MiCols") (.num 1))))
      (.block [
        .assign (.name "filterSize") .is (.name "TX_8X8")])
      (.branch (.between .and (.between .and (.between .and (.between .eq (.name "pass") (.num 1)) (.between .eq (.name "subY") (.num 1))) (.between .eq (.name "baseSize") (.name "TX_16X16"))) (.between .eq (.between .right (.name "y") (.num 3)) (.between .minus (.name "MiRows") (.num 1))))
        (.block [
          .assign (.name "filterSize") .is (.name "TX_8X8")])
        (.block [
          .assign (.name "filterSize") .is (.name "baseSize")]))]

/-- Vp9 8.8.4, from its words. -/
def process_8_8_4 : Function where
  name := "process_8_8_4"
  «section» := "8.8.4"
  parameters := ["loopRow", "loopCol"]
  body := [
    .assign (.name "segment") .is (.at (.at (.name "SegmentIds") (.name "loopRow")) (.name "loopCol")),
    .assign (.name "ref") .is (.at (.at (.at (.name "RefFrames") (.name "loopRow")) (.name "loopCol")) (.num 0)),
    .assign (.name "mode") .is (.at (.at (.name "YModes") (.name "loopRow")) (.name "loopCol")),
    .branch (.paren (.between .or (.between .or (.between .eq (.name "mode") (.name "NEARESTMV")) (.between .eq (.name "mode") (.name "NEARMV"))) (.between .eq (.name "mode") (.name "NEWMV"))))
      (.block [
        .assign (.name "modeType") .is (.num 1)])
      (.block [
        .assign (.name "modeType") .is (.num 0)]),
    .assign (.name "lvl") .is (.at (.at (.at (.name "LvlLookup") (.name "segment")) (.name "ref")) (.name "modeType")),
    .branch (.between .gt (.name "loop_filter_sharpness") (.num 4))
      (.block [
        .assign (.name "shift") .is (.num 2)])
      (.branch (.between .gt (.name "loop_filter_sharpness") (.num 0))
        (.block [
          .assign (.name "shift") .is (.num 1)])
        (.block [
          .assign (.name "shift") .is (.num 0)])),
    .branch (.between .gt (.name "loop_filter_sharpness") (.num 0))
      (.block [
        .assign (.name "limit") .is (.call "Clip3" [.num 1, .between .minus (.num 9) (.name "loop_filter_sharpness"), .between .right (.name "lvl") (.name "shift")])])
      (.block [
        .assign (.name "limit") .is (.call "Max" [.num 1, .between .right (.name "lvl") (.name "shift")])]),
    .assign (.name "blimit") .is (.between .plus (.between .times (.num 2) (.paren (.between .plus (.name "lvl") (.num 2)))) (.name "limit")),
    .assign (.name "thresh") .is (.between .right (.name "lvl") (.num 4))]

/-- Vp9 8.8.5, from its words. -/
def process_8_8_5 : Function where
  name := "process_8_8_5"
  «section» := "8.8.5"
  parameters := ["x", "y", "plane", "limit", "blimit", "thresh", "dx", "dy", "filterSize"]
  body := [
    .invoke "process_8_8_5_1" [.name "x", .name "y", .name "plane", .name "limit", .name "blimit", .name "thresh", .name "dx", .name "dy", .name "filterSize"] [{ name := some "hevMask", to := .name "hevMask", merged := false }, { name := some "filterMask", to := .name "filterMask", merged := false }, { name := some "flatMask", to := .name "flatMask", merged := false }, { name := some "flatMask2", to := .name "flatMask2", merged := false }],
    .branch (.between .eq (.name "filterMask") (.num 0))
      (.block [])
      (.branch (.between .or (.paren (.between .eq (.name "filterSize") (.name "TX_4X4"))) (.paren (.between .eq (.name "flatMask") (.num 0))))
        (.block [
          .invoke "process_8_8_5_2" [.name "hevMask", .name "x", .name "y", .name "plane", .name "limit", .name "blimit", .name "thresh", .name "dx", .name "dy"] []])
        (.branch (.between .or (.paren (.between .eq (.name "filterSize") (.name "TX_8X8"))) (.paren (.between .eq (.name "flatMask2") (.num 0))))
          (.block [
            .invoke "process_8_8_5_3" [.name "x", .name "y", .name "plane", .name "dx", .name "dy", .num 3] []])
          (.block [
            .invoke "process_8_8_5_3" [.name "x", .name "y", .name "plane", .name "dx", .name "dy", .num 4] []])))]

/-- Vp9 8.8.5.1, from its words. -/
def process_8_8_5_1 : Function where
  name := "process_8_8_5_1"
  «section» := "8.8.5.1"
  parameters := ["x", "y", "plane", "limit", "blimit", "thresh", "dx", "dy", "filterSize"]
  body := [
    .assign (.name "q0") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.name "y")) (.name "x")),
    .assign (.name "q1") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "dy"))) (.between .plus (.name "x") (.name "dx"))),
    .assign (.name "q2") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "dy") (.num 2)))) (.between .plus (.name "x") (.between .times (.name "dx") (.num 2)))),
    .assign (.name "q3") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "dy") (.num 3)))) (.between .plus (.name "x") (.between .times (.name "dx") (.num 3)))),
    .assign (.name "q4") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "dy") (.num 4)))) (.between .plus (.name "x") (.between .times (.name "dx") (.num 4)))),
    .assign (.name "q5") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "dy") (.num 5)))) (.between .plus (.name "x") (.between .times (.name "dx") (.num 5)))),
    .assign (.name "q6") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "dy") (.num 6)))) (.between .plus (.name "x") (.between .times (.name "dx") (.num 6)))),
    .assign (.name "q7") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "dy") (.num 7)))) (.between .plus (.name "x") (.between .times (.name "dx") (.num 7)))),
    .assign (.name "p0") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.name "dy"))) (.between .minus (.name "x") (.name "dx"))),
    .assign (.name "p1") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 2)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 2)))),
    .assign (.name "p2") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 3)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 3)))),
    .assign (.name "p3") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 4)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 4)))),
    .assign (.name "p4") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 5)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 5)))),
    .assign (.name "p5") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 6)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 6)))),
    .assign (.name "p6") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 7)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 7)))),
    .assign (.name "p7") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 8)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 8)))),
    .assign (.name "hevMask") .is (.num 0),
    .assign (.name "threshBd") .is (.between .left (.name "thresh") (.paren (.between .minus (.name "BitDepth") (.num 8)))),
    .assign (.name "hevMask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p1") (.name "p0")]) (.name "threshBd"))),
    .assign (.name "hevMask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q1") (.name "q0")]) (.name "threshBd"))),
    .assign (.name "limitBd") .is (.between .left (.name "limit") (.paren (.between .minus (.name "BitDepth") (.num 8)))),
    .assign (.name "blimitBd") .is (.between .left (.name "blimit") (.paren (.between .minus (.name "BitDepth") (.num 8)))),
    .assign (.name "mask") .is (.num 0),
    .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p3") (.name "p2")]) (.name "limitBd"))),
    .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p2") (.name "p1")]) (.name "limitBd"))),
    .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p1") (.name "p0")]) (.name "limitBd"))),
    .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q1") (.name "q0")]) (.name "limitBd"))),
    .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q2") (.name "q1")]) (.name "limitBd"))),
    .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q3") (.name "q2")]) (.name "limitBd"))),
    .assign (.name "mask") .bitOr (.paren (.between .gt (.between .plus (.between .times (.call "Abs" [.between .minus (.name "p0") (.name "q0")]) (.num 2)) (.between .over (.call "Abs" [.between .minus (.name "p1") (.name "q1")]) (.num 2))) (.name "blimitBd"))),
    .assign (.name "filterMask") .is (.paren (.between .eq (.name "mask") (.num 0))),
    .assign (.name "thresholdBd") .is (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 8)))),
    .branch (.between .ge (.name "filterSize") (.name "TX_8X8"))
      (.block [
        .assign (.name "mask") .is (.num 0),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p1") (.name "p0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q1") (.name "q0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p2") (.name "p0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q2") (.name "q0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p3") (.name "p0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q3") (.name "q0")]) (.name "thresholdBd"))),
        .assign (.name "flatMask") .is (.paren (.between .eq (.name "mask") (.num 0)))]) .skip,
    .assign (.name "thresholdBd") .is (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 8)))),
    .branch (.between .ge (.name "filterSize") (.name "TX_16X16"))
      (.block [
        .assign (.name "mask") .is (.num 0),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p7") (.name "p0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q7") (.name "q0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p6") (.name "p0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q6") (.name "q0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p5") (.name "p0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q5") (.name "q0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p4") (.name "p0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q4") (.name "q0")]) (.name "thresholdBd"))),
        .assign (.name "flatMask2") .is (.paren (.between .eq (.name "mask") (.num 0)))]) .skip]

/-- Vp9 8.8.5.2, from its words. -/
def process_8_8_5_2 : Function where
  name := "process_8_8_5_2"
  «section» := "8.8.5.2"
  parameters := ["hevMask", "x", "y", "plane", "limit", "blimit", "thresh", "dx", "dy"]
  body := [
    .assign (.name "q0") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.name "y")) (.name "x")),
    .assign (.name "q1") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "dy"))) (.between .plus (.name "x") (.name "dx"))),
    .assign (.name "p0") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.name "dy"))) (.between .minus (.name "x") (.name "dx"))),
    .assign (.name "p1") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 2)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 2)))),
    .assign (.name "ps1") .is (.between .minus (.name "p1") (.paren (.between .left (.num 128) (.paren (.between .minus (.name "BitDepth") (.num 8)))))),
    .assign (.name "ps0") .is (.between .minus (.name "p0") (.paren (.between .left (.num 128) (.paren (.between .minus (.name "BitDepth") (.num 8)))))),
    .assign (.name "qs0") .is (.between .minus (.name "q0") (.paren (.between .left (.num 128) (.paren (.between .minus (.name "BitDepth") (.num 8)))))),
    .assign (.name "qs1") .is (.between .minus (.name "q1") (.paren (.between .left (.num 128) (.paren (.between .minus (.name "BitDepth") (.num 8)))))),
    .assign (.name "filter") .is (.choice (.name "hevMask") (.call "filter4_clamp" [.between .minus (.name "ps1") (.name "qs1")]) (.num 0)),
    .assign (.name "filter") .is (.call "filter4_clamp" [.between .plus (.name "filter") (.between .times (.num 3) (.paren (.between .minus (.name "qs0") (.name "ps0"))))]),
    .assign (.name "filter1") .is (.between .right (.call "filter4_clamp" [.between .plus (.name "filter") (.num 4)]) (.num 3)),
    .assign (.name "filter2") .is (.between .right (.call "filter4_clamp" [.between .plus (.name "filter") (.num 3)]) (.num 3)),
    .assign (.name "oq0") .is (.between .plus (.call "filter4_clamp" [.between .minus (.name "qs0") (.name "filter1")]) (.paren (.between .left (.num 128) (.paren (.between .minus (.name "BitDepth") (.num 8)))))),
    .assign (.name "op0") .is (.between .plus (.call "filter4_clamp" [.between .plus (.name "ps0") (.name "filter2")]) (.paren (.between .left (.num 128) (.paren (.between .minus (.name "BitDepth") (.num 8)))))),
    .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.name "y")) (.name "x")) .is (.name "oq0"),
    .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.name "dy"))) (.between .minus (.name "x") (.name "dx"))) .is (.name "op0"),
    .branch (.before .not (.name "hevMask"))
      (.block [
        .assign (.name "filter") .is (.call "Round2" [.name "filter1", .num 1]),
        .assign (.name "oq1") .is (.between .plus (.call "filter4_clamp" [.between .minus (.name "qs1") (.name "filter")]) (.paren (.between .left (.num 128) (.paren (.between .minus (.name "BitDepth") (.num 8)))))),
        .assign (.name "op1") .is (.between .plus (.call "filter4_clamp" [.between .plus (.name "ps1") (.name "filter")]) (.paren (.between .left (.num 128) (.paren (.between .minus (.name "BitDepth") (.num 8)))))),
        .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "dy"))) (.between .plus (.name "x") (.name "dx"))) .is (.name "oq1"),
        .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 2)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 2)))) .is (.name "op1")]) .skip]

/-- Vp9 8.8.5.3, from its words. -/
def process_8_8_5_3 : Function where
  name := "process_8_8_5_3"
  «section» := "8.8.5.3"
  parameters := ["x", "y", "plane", "dx", "dy", "log2Size"]
  body := [
    .assign (.name "n") .is (.between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "log2Size") (.num 1))))) (.num 1)),
    .forLoop (.assign (.name "i") .is (.before .minus (.name "n"))) (.between .lt (.name "i") (.name "n")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "t") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "i") (.name "dy")))) (.between .plus (.name "x") (.between .times (.name "i") (.name "dx")))),
        .forLoop (.assign (.name "j") .is (.before .minus (.name "n"))) (.between .le (.name "j") (.name "n")) (.step (.after (.name "j") true))
          (.block [
            .assign (.name "p") .is (.call "Clip3" [.before .minus (.paren (.between .plus (.name "n") (.num 1))), .name "n", .between .plus (.name "i") (.name "j")]),
            .assign (.name "t") .plus (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "p") (.name "dy")))) (.between .plus (.name "x") (.between .times (.name "p") (.name "dx"))))]),
        .assign (.at (.name "F") (.name "i")) .is (.call "Round2" [.name "t", .name "log2Size"])]),
    .forLoop (.assign (.name "i") .is (.before .minus (.name "n"))) (.between .lt (.name "i") (.name "n")) (.step (.after (.name "i") true))
      (.assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "i") (.name "dy")))) (.between .plus (.name "x") (.between .times (.name "i") (.name "dx")))) .is (.at (.name "F") (.name "i")))]

end Codecs.Vp9
