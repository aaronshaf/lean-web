-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.14 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.14.6.3. -/
def filter4_clamp : Function where
  name := "filter4_clamp"
  «section» := "7.14.6.3"
  parameters := ["value"]
  body := [
    .give (some (.call "Clip3" [.before .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 1))))), .between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 1))))) (.num 1), .name "value"]))]

/-- Av1 7.14.1, from its words. -/
def process_7_14_1 : Function where
  name := "process_7_14_1"
  «section» := "7.14.1"
  parameters := []
  body := [
    .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.name "NumPlanes")) (.step (.after (.name "plane") true))
      (.block [
        .branch (.between .or (.between .eq (.name "plane") (.num 0)) (.at (.name "loop_filter_level") (.between .plus (.num 1) (.name "plane"))))
          (.block [
            .forLoop (.assign (.name "pass") .is (.num 0)) (.between .lt (.name "pass") (.num 2)) (.step (.after (.name "pass") true))
              (.block [
                .assign (.name "rowStep") .is (.choice (.paren (.between .eq (.name "plane") (.num 0))) (.num 1) (.paren (.between .left (.num 1) (.name "subsampling_y")))),
                .assign (.name "colStep") .is (.choice (.paren (.between .eq (.name "plane") (.num 0))) (.num 1) (.paren (.between .left (.num 1) (.name "subsampling_x")))),
                .forLoop (.assign (.name "row") .is (.num 0)) (.between .lt (.name "row") (.name "MiRows")) (.assign (.name "row") .plus (.name "rowStep"))
                  (.forLoop (.assign (.name "col") .is (.num 0)) (.between .lt (.name "col") (.name "MiCols")) (.assign (.name "col") .plus (.name "colStep"))
                    (.step (.call "loop_filter_edge" [.name "plane", .name "pass", .name "row", .name "col"])))])]) .skip])]

/-- Av1 7.14.2, from its words. -/
def process_7_14_2 : Function where
  name := "process_7_14_2"
  «section» := "7.14.2"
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
        .assign (.name "dy") .is (.num 0)])
      (.block [
        .assign (.name "dy") .is (.num 1),
        .assign (.name "dx") .is (.num 0)]),
    .assign (.name "x") .is (.between .times (.name "col") (.name "MI_SIZE")),
    .assign (.name "y") .is (.between .times (.name "row") (.name "MI_SIZE")),
    .assign (.name "row") .is (.paren (.between .bitOr (.name "row") (.name "subY"))),
    .assign (.name "col") .is (.paren (.between .bitOr (.name "col") (.name "subX"))),
    .branch (.between .ge (.name "x") (.name "FrameWidth"))
      (.block [
        .assign (.name "onScreen") .is (.num 0)])
      (.branch (.between .ge (.name "y") (.name "FrameHeight"))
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
        .give none]) .skip,
    .assign (.name "xP") .is (.between .right (.name "x") (.name "subX")),
    .assign (.name "yP") .is (.between .right (.name "y") (.name "subY")),
    .assign (.name "prevRow") .is (.between .minus (.name "row") (.paren (.between .left (.name "dy") (.name "subY")))),
    .assign (.name "prevCol") .is (.between .minus (.name "col") (.paren (.between .left (.name "dx") (.name "subX")))),
    .assign (.name "MiSize") .is (.at (.at (.name "MiSizes") (.name "row")) (.name "col")),
    .assign (.name "txSz") .is (.at (.at (.at (.name "LoopfilterTxSizes") (.name "plane")) (.between .right (.name "row") (.name "subY"))) (.between .right (.name "col") (.name "subX"))),
    .assign (.name "planeSize") .is (.call "get_plane_residual_size" [.name "MiSize", .name "plane"]),
    .assign (.name "skip") .is (.at (.at (.name "Skips") (.name "row")) (.name "col")),
    .assign (.name "isIntra") .is (.between .le (.at (.at (.at (.name "RefFrames") (.name "row")) (.name "col")) (.num 0)) (.name "INTRA_FRAME")),
    .assign (.name "prevTxSz") .is (.at (.at (.at (.name "LoopfilterTxSizes") (.name "plane")) (.between .right (.name "prevRow") (.name "subY"))) (.between .right (.name "prevCol") (.name "subX"))),
    .branch (.between .and (.between .eq (.name "pass") (.num 0)) (.between .eq (.between .mod (.name "xP") (.paren (.at (.name "Block_Width") (.name "planeSize")))) (.num 0)))
      (.block [
        .assign (.name "isBlockEdge") .is (.num 1)])
      (.branch (.between .and (.between .eq (.name "pass") (.num 1)) (.between .eq (.between .mod (.name "yP") (.paren (.at (.name "Block_Height") (.name "planeSize")))) (.num 0)))
        (.block [
          .assign (.name "isBlockEdge") .is (.num 1)])
        (.block [
          .assign (.name "isBlockEdge") .is (.num 0)])),
    .branch (.between .and (.between .eq (.name "pass") (.num 0)) (.between .eq (.between .mod (.name "xP") (.paren (.at (.name "Tx_Width") (.name "txSz")))) (.num 0)))
      (.block [
        .assign (.name "isTxEdge") .is (.num 1)])
      (.branch (.between .and (.between .eq (.name "pass") (.num 1)) (.between .eq (.between .mod (.name "yP") (.paren (.at (.name "Tx_Height") (.name "txSz")))) (.num 0)))
        (.block [
          .assign (.name "isTxEdge") .is (.num 1)])
        (.block [
          .assign (.name "isTxEdge") .is (.num 0)])),
    .branch (.between .eq (.name "isTxEdge") (.num 0))
      (.block [
        .assign (.name "applyFilter") .is (.num 0)])
      (.branch (.between .or (.between .or (.paren (.between .eq (.name "isBlockEdge") (.num 1))) (.paren (.between .eq (.name "skip") (.num 0)))) (.paren (.between .eq (.name "isIntra") (.num 1))))
        (.block [
          .assign (.name "applyFilter") .is (.num 1)])
        (.block [
          .assign (.name "applyFilter") .is (.num 0)])),
    .invoke "process_7_14_3" [.name "txSz", .name "prevTxSz", .name "pass", .name "plane"] [{ name := some "filterSize", to := .name "filterSize", merged := false }],
    .invoke "process_7_14_4" [.name "row", .name "col", .name "plane", .name "pass"] [{ name := some "lvl", to := .name "lvl", merged := false }, { name := some "limit", to := .name "limit", merged := false }, { name := some "blimit", to := .name "blimit", merged := false }, { name := some "thresh", to := .name "thresh", merged := false }],
    .branch (.between .eq (.name "lvl") (.num 0))
      (.block [
        .invoke "process_7_14_4" [.name "prevRow", .name "prevCol", .name "plane", .name "pass"] [{ name := some "lvl", to := .name "lvl", merged := false }, { name := some "limit", to := .name "limit", merged := false }, { name := some "blimit", to := .name "blimit", merged := false }, { name := some "thresh", to := .name "thresh", merged := false }]]) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "MI_SIZE") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .and (.between .eq (.name "applyFilter") (.num 1)) (.between .gt (.name "lvl") (.num 0)))
          (.block [
            .invoke "process_7_14_6_1" [.between .plus (.name "xP") (.between .times (.name "dy") (.name "i")), .between .plus (.name "yP") (.between .times (.name "dx") (.name "i")), .name "plane", .name "limit", .name "blimit", .name "thresh", .name "dx", .name "dy", .name "filterSize"] []]) .skip])]

/-- Av1 7.14.3, from its words. -/
def process_7_14_3 : Function where
  name := "process_7_14_3"
  «section» := "7.14.3"
  parameters := ["txSz", "prevTxSz", "pass", "plane"]
  body := [
    .branch (.between .eq (.name "pass") (.num 0))
      (.block [
        .assign (.name "baseSize") .is (.call "Min" [.at (.name "Tx_Width") (.name "prevTxSz"), .at (.name "Tx_Width") (.name "txSz")])])
      (.block [
        .assign (.name "baseSize") .is (.call "Min" [.at (.name "Tx_Height") (.name "prevTxSz"), .at (.name "Tx_Height") (.name "txSz")])]),
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "filterSize") .is (.call "Min" [.num 16, .name "baseSize"])])
      (.block [
        .assign (.name "filterSize") .is (.call "Min" [.num 8, .name "baseSize"])])]

/-- Av1 7.14.4, from its words. -/
def process_7_14_4 : Function where
  name := "process_7_14_4"
  «section» := "7.14.4"
  parameters := ["row", "col", "plane", "pass"]
  body := [
    .assign (.name "segment") .is (.at (.at (.name "SegmentIds") (.name "row")) (.name "col")),
    .assign (.name "ref") .is (.at (.at (.at (.name "RefFrames") (.name "row")) (.name "col")) (.num 0)),
    .assign (.name "mode") .is (.at (.at (.name "YModes") (.name "row")) (.name "col")),
    .branch (.between .and (.between .and (.between .ge (.name "mode") (.name "NEARESTMV")) (.between .ne (.name "mode") (.name "GLOBALMV"))) (.between .ne (.name "mode") (.name "GLOBAL_GLOBALMV")))
      (.block [
        .assign (.name "modeType") .is (.num 1)])
      (.block [
        .assign (.name "modeType") .is (.num 0)]),
    .branch (.between .eq (.name "delta_lf_multi") (.num 0))
      (.block [
        .assign (.name "deltaLF") .is (.at (.at (.at (.name "DeltaLFs") (.name "row")) (.name "col")) (.num 0))])
      (.block [
        .assign (.name "deltaLF") .is (.at (.at (.at (.name "DeltaLFs") (.name "row")) (.name "col")) (.choice (.paren (.between .eq (.name "plane") (.num 0))) (.name "pass") (.paren (.between .plus (.name "plane") (.num 1)))))]),
    .invoke "process_7_14_5" [.name "segment", .name "ref", .name "modeType", .name "deltaLF", .name "plane", .name "pass"] [{ name := none, to := .name "lvl", merged := false }],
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

/-- Av1 7.14.5, from its words. -/
def process_7_14_5 : Function where
  name := "process_7_14_5"
  «section» := "7.14.5"
  parameters := ["segment", "ref", "modeType", "deltaLF", "plane", "pass"]
  body := [
    .assign (.name "i") .is (.choice (.paren (.between .eq (.name "plane") (.num 0))) (.name "pass") (.paren (.between .plus (.name "plane") (.num 1)))),
    .assign (.name "baseFilterLevel") .is (.call "Clip3" [.num 0, .name "MAX_LOOP_FILTER", .between .plus (.name "deltaLF") (.at (.name "loop_filter_level") (.name "i"))]),
    .assign (.name "lvlSeg") .is (.name "baseFilterLevel"),
    .assign (.name "feature") .is (.between .plus (.name "SEG_LVL_ALT_LF_Y_V") (.name "i")),
    .branch (.between .eq (.call "seg_feature_active_idx" [.name "segment", .name "feature"]) (.num 1))
      (.block [
        .assign (.name "lvlSeg") .is (.between .plus (.at (.at (.name "FeatureData") (.name "segment")) (.name "feature")) (.name "lvlSeg")),
        .assign (.name "lvlSeg") .is (.call "Clip3" [.num 0, .name "MAX_LOOP_FILTER", .name "lvlSeg"])]) .skip,
    .branch (.between .eq (.name "loop_filter_delta_enabled") (.num 1))
      (.block [
        .assign (.name "nShift") .is (.between .right (.name "lvlSeg") (.num 5)),
        .branch (.between .eq (.name "ref") (.name "INTRA_FRAME"))
          (.block [
            .assign (.name "lvlSeg") .is (.between .plus (.name "lvlSeg") (.paren (.between .left (.at (.name "loop_filter_ref_deltas") (.name "INTRA_FRAME")) (.name "nShift"))))])
          (.branch (.between .ne (.name "ref") (.name "INTRA_FRAME"))
            (.block [
              .assign (.name "lvlSeg") .is (.between .plus (.between .plus (.name "lvlSeg") (.paren (.between .left (.at (.name "loop_filter_ref_deltas") (.name "ref")) (.name "nShift")))) (.paren (.between .left (.at (.name "loop_filter_mode_deltas") (.name "modeType")) (.name "nShift"))))]) .skip),
        .assign (.name "lvlSeg") .is (.call "Clip3" [.num 0, .name "MAX_LOOP_FILTER", .name "lvlSeg"])]) .skip,
    .give (some (.name "lvlSeg"))]

/-- Av1 7.14.6.1, from its words. -/
def process_7_14_6_1 : Function where
  name := "process_7_14_6_1"
  «section» := "7.14.6.1"
  parameters := ["x", "y", "plane", "limit", "blimit", "thresh", "dx", "dy", "filterSize"]
  body := [
    .invoke "process_7_14_6_2" [.name "x", .name "y", .name "plane", .name "limit", .name "blimit", .name "thresh", .name "dx", .name "dy", .name "filterSize"] [{ name := some "hevMask", to := .name "hevMask", merged := false }, { name := some "filterMask", to := .name "filterMask", merged := false }, { name := some "flatMask", to := .name "flatMask", merged := false }, { name := some "flatMask2", to := .name "flatMask2", merged := false }],
    .branch (.between .eq (.name "filterMask") (.num 0))
      (.block [])
      (.branch (.between .or (.paren (.between .eq (.name "filterSize") (.num 4))) (.paren (.between .eq (.name "flatMask") (.num 0))))
        (.block [
          .invoke "process_7_14_6_3" [.name "hevMask", .name "x", .name "y", .name "plane", .name "dx", .name "dy"] []])
        (.branch (.between .or (.paren (.between .eq (.name "filterSize") (.num 8))) (.paren (.between .eq (.name "flatMask2") (.num 0))))
          (.block [
            .invoke "process_7_14_6_4" [.name "x", .name "y", .name "plane", .name "dx", .name "dy", .num 3] []])
          (.block [
            .invoke "process_7_14_6_4" [.name "x", .name "y", .name "plane", .name "dx", .name "dy", .num 4] []])))]

/-- Av1 7.14.6.2, from its words. -/
def process_7_14_6_2 : Function where
  name := "process_7_14_6_2"
  «section» := "7.14.6.2"
  parameters := ["x", "y", "plane", "limit", "blimit", "thresh", "dx", "dy", "filterSize"]
  body := [
    .assign (.name "q0") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.name "y")) (.name "x")),
    .assign (.name "q1") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "dy"))) (.between .plus (.name "x") (.name "dx"))),
    .assign (.name "q2") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "dy") (.num 2)))) (.between .plus (.name "x") (.between .times (.name "dx") (.num 2)))),
    .assign (.name "q3") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "dy") (.num 3)))) (.between .plus (.name "x") (.between .times (.name "dx") (.num 3)))),
    .assign (.name "q4") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "dy") (.num 4)))) (.between .plus (.name "x") (.between .times (.name "dx") (.num 4)))),
    .assign (.name "q5") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "dy") (.num 5)))) (.between .plus (.name "x") (.between .times (.name "dx") (.num 5)))),
    .assign (.name "q6") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "dy") (.num 6)))) (.between .plus (.name "x") (.between .times (.name "dx") (.num 6)))),
    .assign (.name "p0") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.name "dy"))) (.between .minus (.name "x") (.name "dx"))),
    .assign (.name "p1") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 2)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 2)))),
    .assign (.name "p2") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 3)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 3)))),
    .assign (.name "p3") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 4)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 4)))),
    .assign (.name "p4") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 5)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 5)))),
    .assign (.name "p5") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 6)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 6)))),
    .assign (.name "p6") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.between .times (.name "dy") (.num 7)))) (.between .minus (.name "x") (.between .times (.name "dx") (.num 7)))),
    .assign (.name "hevMask") .is (.num 0),
    .assign (.name "threshBd") .is (.between .left (.name "thresh") (.paren (.between .minus (.name "BitDepth") (.num 8)))),
    .assign (.name "hevMask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p1") (.name "p0")]) (.name "threshBd"))),
    .assign (.name "hevMask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q1") (.name "q0")]) (.name "threshBd"))),
    .branch (.between .eq (.name "filterSize") (.num 4))
      (.block [
        .assign (.name "filterLen") .is (.num 4)])
      (.branch (.between .ne (.name "plane") (.num 0))
        (.block [
          .assign (.name "filterLen") .is (.num 6)])
        (.branch (.between .eq (.name "filterSize") (.num 8))
          (.block [
            .assign (.name "filterLen") .is (.num 8)])
          (.block [
            .assign (.name "filterLen") .is (.num 16)]))),
    .assign (.name "limitBd") .is (.between .left (.name "limit") (.paren (.between .minus (.name "BitDepth") (.num 8)))),
    .assign (.name "blimitBd") .is (.between .left (.name "blimit") (.paren (.between .minus (.name "BitDepth") (.num 8)))),
    .assign (.name "mask") .is (.num 0),
    .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p1") (.name "p0")]) (.name "limitBd"))),
    .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q1") (.name "q0")]) (.name "limitBd"))),
    .assign (.name "mask") .bitOr (.paren (.between .gt (.between .plus (.between .times (.call "Abs" [.between .minus (.name "p0") (.name "q0")]) (.num 2)) (.between .over (.call "Abs" [.between .minus (.name "p1") (.name "q1")]) (.num 2))) (.name "blimitBd"))),
    .branch (.between .ge (.name "filterLen") (.num 6))
      (.block [
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p2") (.name "p1")]) (.name "limitBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q2") (.name "q1")]) (.name "limitBd")))]) .skip,
    .branch (.between .ge (.name "filterLen") (.num 8))
      (.block [
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p3") (.name "p2")]) (.name "limitBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q3") (.name "q2")]) (.name "limitBd")))]) .skip,
    .assign (.name "filterMask") .is (.paren (.between .eq (.name "mask") (.num 0))),
    .assign (.name "thresholdBd") .is (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 8)))),
    .branch (.between .ge (.name "filterSize") (.num 8))
      (.block [
        .assign (.name "mask") .is (.num 0),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p1") (.name "p0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q1") (.name "q0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p2") (.name "p0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q2") (.name "q0")]) (.name "thresholdBd"))),
        .branch (.between .ge (.name "filterLen") (.num 8))
          (.block [
            .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p3") (.name "p0")]) (.name "thresholdBd"))),
            .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q3") (.name "q0")]) (.name "thresholdBd")))]) .skip,
        .assign (.name "flatMask") .is (.paren (.between .eq (.name "mask") (.num 0)))]) .skip,
    .assign (.name "thresholdBd") .is (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 8)))),
    .branch (.between .ge (.name "filterSize") (.num 16))
      (.block [
        .assign (.name "mask") .is (.num 0),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p6") (.name "p0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q6") (.name "q0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p5") (.name "p0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q5") (.name "q0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "p4") (.name "p0")]) (.name "thresholdBd"))),
        .assign (.name "mask") .bitOr (.paren (.between .gt (.call "Abs" [.between .minus (.name "q4") (.name "q0")]) (.name "thresholdBd"))),
        .assign (.name "flatMask2") .is (.paren (.between .eq (.name "mask") (.num 0)))]) .skip]

/-- Av1 7.14.6.3, from its words. -/
def process_7_14_6_3 : Function where
  name := "process_7_14_6_3"
  «section» := "7.14.6.3"
  parameters := ["hevMask", "x", "y", "plane", "dx", "dy"]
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

/-- Av1 7.14.6.4, from its words. -/
def process_7_14_6_4 : Function where
  name := "process_7_14_6_4"
  «section» := "7.14.6.4"
  parameters := ["x", "y", "plane", "dx", "dy", "log2Size"]
  body := [
    .branch (.between .eq (.name "log2Size") (.num 4))
      (.block [
        .assign (.name "n") .is (.num 6)])
      (.branch (.between .eq (.name "plane") (.num 0))
        (.block [
          .assign (.name "n") .is (.num 3)])
        (.block [
          .assign (.name "n") .is (.num 2)])),
    .branch (.between .and (.between .eq (.name "log2Size") (.num 3)) (.between .eq (.name "plane") (.num 0)))
      (.block [
        .assign (.name "n2") .is (.num 0)])
      (.block [
        .assign (.name "n2") .is (.num 1)]),
    .forLoop (.assign (.name "i") .is (.before .minus (.name "n"))) (.between .lt (.name "i") (.name "n")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "t") .is (.num 0),
        .forLoop (.assign (.name "j") .is (.before .minus (.name "n"))) (.between .le (.name "j") (.name "n")) (.step (.after (.name "j") true))
          (.block [
            .assign (.name "p") .is (.call "Clip3" [.before .minus (.paren (.between .plus (.name "n") (.num 1))), .name "n", .between .plus (.name "i") (.name "j")]),
            .assign (.name "tap") .is (.choice (.paren (.between .le (.call "Abs" [.name "j"]) (.name "n2"))) (.num 2) (.num 1)),
            .assign (.name "t") .plus (.between .times (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "p") (.name "dy")))) (.between .plus (.name "x") (.between .times (.name "p") (.name "dx")))) (.name "tap"))]),
        .assign (.at (.name "F") (.name "i")) .is (.call "Round2" [.name "t", .name "log2Size"])]),
    .forLoop (.assign (.name "i") .is (.before .minus (.name "n"))) (.between .lt (.name "i") (.name "n")) (.step (.after (.name "i") true))
      (.assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.between .times (.name "i") (.name "dy")))) (.between .plus (.name "x") (.between .times (.name "i") (.name "dx")))) .is (.at (.name "F") (.name "i")))]

end Codecs.Av1
