-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.17 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.17.3. -/
def Sgr_Params : Table where
  name := "Sgr_Params"
  «section» := "7.17.3"
  sizes := [.paren (.between .left (.num 1) (.name "SGRPROJ_PARAMS_BITS")), .num 4]
  values := .numbers [16, 4] 7 (0) [
    0x25820000f021c04000160400010040000a040001e062021c05c021a0568218052021604e821404c021204a8210049020c047820804602]

/-- Av1 7.17, from its words. -/
def process_7_17 : Function where
  name := "process_7_17"
  «section» := "7.17"
  parameters := []
  body := [
    .assign (.name "LrFrame") .is (.name "UpscaledCdefFrame"),
    .branch (.between .eq (.name "UsesLr") (.num 0))
      (.block [
        .give none])
      (.block [
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "FrameHeight")) (.assign (.name "y") .plus (.name "MI_SIZE"))
          (.block [
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "UpscaledWidth")) (.assign (.name "x") .plus (.name "MI_SIZE"))
              (.block [
                .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.name "NumPlanes")) (.step (.after (.name "plane") true))
                  (.block [
                    .branch (.between .ne (.at (.name "FrameRestorationType") (.name "plane")) (.name "RESTORE_NONE"))
                      (.block [
                        .assign (.name "row") .is (.between .right (.name "y") (.name "MI_SIZE_LOG2")),
                        .assign (.name "col") .is (.between .right (.name "x") (.name "MI_SIZE_LOG2")),
                        .step (.call "loop_restore_block" [.name "plane", .name "row", .name "col"])]) .skip])])])])]

/-- Av1 7.17.1, from its words. -/
def process_7_17_1 : Function where
  name := "process_7_17_1"
  «section» := "7.17.1"
  parameters := ["plane", "row", "col"]
  body := [
    .assign (.name "lumaY") .is (.between .times (.name "row") (.name "MI_SIZE")),
    .assign (.name "stripeNum") .is (.between .over (.paren (.between .plus (.name "lumaY") (.num 8))) (.num 64)),
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "subX") .is (.num 0),
        .assign (.name "subY") .is (.num 0)])
      (.block [
        .assign (.name "subX") .is (.name "subsampling_x"),
        .assign (.name "subY") .is (.name "subsampling_y")]),
    .assign (.name "StripeStartY") .is (.paren (.between .right (.paren (.between .plus (.before .minus (.num 8)) (.between .times (.name "stripeNum") (.num 64)))) (.name "subY"))),
    .assign (.name "StripeEndY") .is (.between .minus (.between .plus (.name "StripeStartY") (.paren (.between .right (.num 64) (.name "subY")))) (.num 1)),
    .assign (.name "unitSize") .is (.at (.name "LoopRestorationSize") (.name "plane")),
    .assign (.name "unitRows") .is (.call "count_units_in_frame" [.name "unitSize", .call "Round2" [.name "FrameHeight", .name "subY"]]),
    .assign (.name "unitCols") .is (.call "count_units_in_frame" [.name "unitSize", .call "Round2" [.name "UpscaledWidth", .name "subX"]]),
    .assign (.name "unitRow") .is (.call "Min" [.between .minus (.name "unitRows") (.num 1), .between .over (.paren (.between .right (.paren (.between .plus (.between .times (.name "row") (.name "MI_SIZE")) (.num 8))) (.name "subY"))) (.name "unitSize")]),
    .assign (.name "unitCol") .is (.call "Min" [.between .minus (.name "unitCols") (.num 1), .between .over (.paren (.between .right (.between .times (.name "col") (.name "MI_SIZE")) (.name "subX"))) (.name "unitSize")]),
    .assign (.name "PlaneEndX") .is (.between .minus (.call "Round2" [.name "UpscaledWidth", .name "subX"]) (.num 1)),
    .assign (.name "PlaneEndY") .is (.between .minus (.call "Round2" [.name "FrameHeight", .name "subY"]) (.num 1)),
    .assign (.name "x") .is (.paren (.between .right (.between .times (.name "col") (.name "MI_SIZE")) (.name "subX"))),
    .assign (.name "y") .is (.paren (.between .right (.between .times (.name "row") (.name "MI_SIZE")) (.name "subY"))),
    .assign (.name "w") .is (.call "Min" [.between .right (.name "MI_SIZE") (.name "subX"), .between .plus (.between .minus (.name "PlaneEndX") (.name "x")) (.num 1)]),
    .assign (.name "h") .is (.call "Min" [.between .right (.name "MI_SIZE") (.name "subY"), .between .plus (.between .minus (.name "PlaneEndY") (.name "y")) (.num 1)]),
    .assign (.name "rType") .is (.at (.at (.at (.name "LrType") (.name "plane")) (.name "unitRow")) (.name "unitCol")),
    .branch (.between .eq (.name "rType") (.name "RESTORE_WIENER"))
      (.block [
        .invoke "process_7_17_4" [.name "plane", .name "unitRow", .name "unitCol", .name "x", .name "y", .name "w", .name "h"] []])
      (.branch (.between .eq (.name "rType") (.name "RESTORE_SGRPROJ"))
        (.block [
          .invoke "process_7_17_2" [.name "plane", .name "unitRow", .name "unitCol", .name "x", .name "y", .name "w", .name "h"] []])
        (.block []))]

/-- Av1 7.17.2, from its words. -/
def process_7_17_2 : Function where
  name := "process_7_17_2"
  «section» := "7.17.2"
  parameters := ["plane", "unitRow", "unitCol", "x", "y", "w", "h"]
  body := [
    .assign (.name "set") .is (.at (.at (.at (.name "LrSgrSet") (.name "plane")) (.name "unitRow")) (.name "unitCol")),
    .assign (.name "pass") .is (.num 0),
    .invoke "process_7_17_3" [.name "plane", .name "x", .name "y", .name "w", .name "h", .name "set", .name "pass"] [{ name := some "F", to := .name "flt0", merged := false }],
    .assign (.name "pass") .is (.num 1),
    .invoke "process_7_17_3" [.name "plane", .name "x", .name "y", .name "w", .name "h", .name "set", .name "pass"] [{ name := some "F", to := .name "flt1", merged := false }],
    .assign (.name "w0") .is (.at (.at (.at (.at (.name "LrSgrXqd") (.name "plane")) (.name "unitRow")) (.name "unitCol")) (.num 0)),
    .assign (.name "w1") .is (.at (.at (.at (.at (.name "LrSgrXqd") (.name "plane")) (.name "unitRow")) (.name "unitCol")) (.num 1)),
    .assign (.name "w2") .is (.between .minus (.between .minus (.paren (.between .left (.num 1) (.name "SGRPROJ_PRJ_BITS"))) (.name "w0")) (.name "w1")),
    .assign (.name "r0") .is (.at (.at (.name "Sgr_Params") (.name "set")) (.num 0)),
    .assign (.name "r1") .is (.at (.at (.name "Sgr_Params") (.name "set")) (.num 2)),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h")) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w")) (.step (.after (.name "j") true))
          (.block [
            .assign (.name "u") .is (.between .left (.at (.at (.at (.name "UpscaledCdefFrame") (.name "plane")) (.between .plus (.name "y") (.name "i"))) (.between .plus (.name "x") (.name "j"))) (.name "SGRPROJ_RST_BITS")),
            .assign (.name "v") .is (.between .times (.name "w1") (.name "u")),
            .branch (.name "r0")
              (.assign (.name "v") .plus (.between .times (.name "w0") (.at (.at (.name "flt0") (.name "i")) (.name "j"))))
              (.assign (.name "v") .plus (.between .times (.name "w0") (.name "u"))),
            .branch (.name "r1")
              (.assign (.name "v") .plus (.between .times (.name "w2") (.at (.at (.name "flt1") (.name "i")) (.name "j"))))
              (.assign (.name "v") .plus (.between .times (.name "w2") (.name "u"))),
            .assign (.name "s") .is (.call "Round2" [.name "v", .between .plus (.name "SGRPROJ_RST_BITS") (.name "SGRPROJ_PRJ_BITS")]),
            .assign (.at (.at (.at (.name "LrFrame") (.name "plane")) (.between .plus (.name "y") (.name "i"))) (.between .plus (.name "x") (.name "j"))) .is (.call "Clip1" [.name "s"])])])]

/-- Av1 7.17.3, from its words. -/
def process_7_17_3 : Function where
  name := "process_7_17_3"
  «section» := "7.17.3"
  parameters := ["plane", "x", "y", "w", "h", "set", "pass"]
  body := [
    .assign (.name "r") .is (.at (.at (.name "Sgr_Params") (.name "set")) (.between .plus (.between .times (.name "pass") (.num 2)) (.num 0))),
    .branch (.between .eq (.name "r") (.num 0))
      (.block [
        .give none]) .skip,
    .assign (.name "eps") .is (.at (.at (.name "Sgr_Params") (.name "set")) (.between .plus (.between .times (.name "pass") (.num 2)) (.num 1))),
    .assign (.name "n") .is (.between .times (.paren (.between .plus (.between .times (.num 2) (.name "r")) (.num 1))) (.paren (.between .plus (.between .times (.num 2) (.name "r")) (.num 1)))),
    .assign (.name "n2e") .is (.between .times (.between .times (.name "n") (.name "n")) (.name "eps")),
    .assign (.name "s") .is (.paren (.between .over (.paren (.between .plus (.paren (.between .left (.num 1) (.name "SGRPROJ_MTABLE_BITS"))) (.between .over (.name "n2e") (.num 2)))) (.name "n2e"))),
    .forLoop (.assign (.name "i") .is (.before .minus (.num 1))) (.between .lt (.name "i") (.between .plus (.name "h") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.before .minus (.num 1))) (.between .lt (.name "j") (.between .plus (.name "w") (.num 1))) (.step (.after (.name "j") true))
          (.block [
            .assign (.name "a") .is (.num 0),
            .assign (.name "b") .is (.num 0),
            .forLoop (.assign (.name "dy") .is (.before .minus (.name "r"))) (.between .le (.name "dy") (.name "r")) (.step (.after (.name "dy") true))
              (.block [
                .forLoop (.assign (.name "dx") .is (.before .minus (.name "r"))) (.between .le (.name "dx") (.name "r")) (.step (.after (.name "dx") true))
                  (.block [
                    .assign (.name "c") .is (.call "get_source_sample" [.name "plane", .between .plus (.between .plus (.name "x") (.name "j")) (.name "dx"), .between .plus (.between .plus (.name "y") (.name "i")) (.name "dy")]),
                    .assign (.name "a") .plus (.between .times (.name "c") (.name "c")),
                    .assign (.name "b") .plus (.name "c")])]),
            .assign (.name "a") .is (.call "Round2" [.name "a", .between .times (.num 2) (.paren (.between .minus (.name "BitDepth") (.num 8)))]),
            .assign (.name "d") .is (.call "Round2" [.name "b", .between .minus (.name "BitDepth") (.num 8)]),
            .assign (.name "p") .is (.call "Max" [.num 0, .between .minus (.between .times (.name "a") (.name "n")) (.between .times (.name "d") (.name "d"))]),
            .assign (.name "z") .is (.call "Round2" [.between .times (.name "p") (.name "s"), .name "SGRPROJ_MTABLE_BITS"]),
            .branch (.between .ge (.name "z") (.num 255))
              (.assign (.name "a2") .is (.num 256))
              (.branch (.between .eq (.name "z") (.num 0))
                (.assign (.name "a2") .is (.num 1))
                (.assign (.name "a2") .is (.between .over (.paren (.between .plus (.paren (.between .left (.name "z") (.name "SGRPROJ_SGR_BITS"))) (.paren (.between .over (.name "z") (.num 2))))) (.paren (.between .plus (.name "z") (.num 1)))))),
            .assign (.name "oneOverN") .is (.between .over (.paren (.between .plus (.paren (.between .left (.num 1) (.name "SGRPROJ_RECIP_BITS"))) (.paren (.between .over (.name "n") (.num 2))))) (.name "n")),
            .assign (.name "b2") .is (.between .times (.between .times (.paren (.between .minus (.paren (.between .left (.num 1) (.name "SGRPROJ_SGR_BITS"))) (.name "a2"))) (.name "b")) (.name "oneOverN")),
            .assign (.at (.at (.name "A") (.name "i")) (.name "j")) .is (.name "a2"),
            .assign (.at (.at (.name "B") (.name "i")) (.name "j")) .is (.call "Round2" [.name "b2", .name "SGRPROJ_RECIP_BITS"])])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h")) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "shift") .is (.num 5),
        .branch (.between .and (.between .eq (.name "pass") (.num 0)) (.paren (.between .bitAnd (.name "i") (.num 1))))
          (.block [
            .assign (.name "shift") .is (.num 4)]) .skip,
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w")) (.step (.after (.name "j") true))
          (.block [
            .assign (.name "a") .is (.num 0),
            .assign (.name "b") .is (.num 0),
            .forLoop (.assign (.name "dy") .is (.before .minus (.num 1))) (.between .le (.name "dy") (.num 1)) (.step (.after (.name "dy") true))
              (.block [
                .forLoop (.assign (.name "dx") .is (.before .minus (.num 1))) (.between .le (.name "dx") (.num 1)) (.step (.after (.name "dx") true))
                  (.block [
                    .branch (.between .eq (.name "pass") (.num 0))
                      (.block [
                        .branch (.between .bitAnd (.paren (.between .plus (.name "i") (.name "dy"))) (.num 1))
                          (.block [
                            .assign (.name "weight") .is (.choice (.paren (.between .eq (.name "dx") (.num 0))) (.num 6) (.num 5))])
                          (.block [
                            .assign (.name "weight") .is (.num 0)])])
                      (.block [
                        .assign (.name "weight") .is (.choice (.paren (.between .or (.between .eq (.name "dx") (.num 0)) (.between .eq (.name "dy") (.num 0)))) (.num 4) (.num 3))]),
                    .assign (.name "a") .plus (.between .times (.name "weight") (.at (.at (.name "A") (.between .plus (.name "i") (.name "dy"))) (.between .plus (.name "j") (.name "dx")))),
                    .assign (.name "b") .plus (.between .times (.name "weight") (.at (.at (.name "B") (.between .plus (.name "i") (.name "dy"))) (.between .plus (.name "j") (.name "dx"))))])]),
            .assign (.name "v") .is (.between .plus (.between .times (.name "a") (.at (.at (.at (.name "UpscaledCdefFrame") (.name "plane")) (.between .plus (.name "y") (.name "i"))) (.between .plus (.name "x") (.name "j")))) (.name "b")),
            .assign (.at (.at (.name "F") (.name "i")) (.name "j")) .is (.call "Round2" [.name "v", .between .minus (.between .plus (.name "SGRPROJ_SGR_BITS") (.name "shift")) (.name "SGRPROJ_RST_BITS")])])])]

/-- Av1 7.17.4, from its words. -/
def process_7_17_4 : Function where
  name := "process_7_17_4"
  «section» := "7.17.4"
  parameters := ["plane", "unitRow", "unitCol", "x", "y", "w", "h"]
  body := [
    .invoke "process_7_11_3_2" [.num 0] [],
    .invoke "process_7_17_5" [.at (.at (.at (.at (.name "LrWiener") (.name "plane")) (.name "unitRow")) (.name "unitCol")) (.num 0)] [{ name := some "filter", to := .name "vfilter", merged := false }],
    .invoke "process_7_17_5" [.at (.at (.at (.at (.name "LrWiener") (.name "plane")) (.name "unitRow")) (.name "unitCol")) (.num 1)] [{ name := some "filter", to := .name "hfilter", merged := false }],
    .assign (.name "offset") .is (.paren (.between .left (.num 1) (.paren (.between .minus (.between .minus (.between .plus (.name "BitDepth") (.name "FILTER_BITS")) (.name "InterRound0")) (.num 1))))),
    .assign (.name "limit") .is (.between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.between .plus (.between .plus (.name "BitDepth") (.num 1)) (.name "FILTER_BITS")) (.name "InterRound0"))))) (.num 1)),
    .forLoop (.assign (.name "r") .is (.num 0)) (.between .lt (.name "r") (.between .plus (.name "h") (.num 6))) (.step (.after (.name "r") true))
      (.block [
        .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.name "w")) (.step (.after (.name "c") true))
          (.block [
            .assign (.name "s") .is (.num 0),
            .forLoop (.assign (.name "t") .is (.num 0)) (.between .lt (.name "t") (.num 7)) (.step (.after (.name "t") true))
              (.assign (.name "s") .plus (.between .times (.at (.name "hfilter") (.name "t")) (.call "get_source_sample" [.name "plane", .between .minus (.between .plus (.between .plus (.name "x") (.name "c")) (.name "t")) (.num 3), .between .minus (.between .plus (.name "y") (.name "r")) (.num 3)]))),
            .assign (.name "v") .is (.call "Round2" [.name "s", .name "InterRound0"]),
            .assign (.at (.at (.name "intermediate") (.name "r")) (.name "c")) .is (.call "Clip3" [.before .minus (.name "offset"), .between .minus (.name "limit") (.name "offset"), .name "v"])])]),
    .forLoop (.assign (.name "r") .is (.num 0)) (.between .lt (.name "r") (.name "h")) (.step (.after (.name "r") true))
      (.block [
        .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.name "w")) (.step (.after (.name "c") true))
          (.block [
            .assign (.name "s") .is (.num 0),
            .forLoop (.assign (.name "t") .is (.num 0)) (.between .lt (.name "t") (.num 7)) (.step (.after (.name "t") true))
              (.assign (.name "s") .plus (.between .times (.at (.name "vfilter") (.name "t")) (.at (.at (.name "intermediate") (.between .plus (.name "r") (.name "t"))) (.name "c")))),
            .assign (.name "v") .is (.call "Round2" [.name "s", .name "InterRound1"]),
            .assign (.at (.at (.at (.name "LrFrame") (.name "plane")) (.between .plus (.name "y") (.name "r"))) (.between .plus (.name "x") (.name "c"))) .is (.call "Clip1" [.name "v"])])])]

/-- Av1 7.17.5, from its words. -/
def process_7_17_5 : Function where
  name := "process_7_17_5"
  «section» := "7.17.5"
  parameters := ["coeff"]
  body := [
    .assign (.at (.name "filter") (.num 3)) .is (.num 128),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 3)) (.step (.after (.name "i") true))
      (.block [
        .assign (.name "c") .is (.at (.name "coeff") (.name "i")),
        .assign (.at (.name "filter") (.name "i")) .is (.name "c"),
        .assign (.at (.name "filter") (.between .minus (.num 6) (.name "i"))) .is (.name "c"),
        .assign (.at (.name "filter") (.num 3)) .minus (.between .times (.num 2) (.name "c"))])]

/-- Av1 7.17.6, from its words. -/
def process_7_17_6 : Function where
  name := "process_7_17_6"
  «section» := "7.17.6"
  parameters := ["plane", "x", "y"]
  body := [
    .assign (.name "x") .is (.call "Min" [.name "PlaneEndX", .name "x"]),
    .assign (.name "x") .is (.call "Max" [.num 0, .name "x"]),
    .assign (.name "y") .is (.call "Min" [.name "PlaneEndY", .name "y"]),
    .assign (.name "y") .is (.call "Max" [.num 0, .name "y"]),
    .branch (.between .lt (.name "y") (.name "StripeStartY"))
      (.block [
        .assign (.name "y") .is (.call "Max" [.between .minus (.name "StripeStartY") (.num 2), .name "y"]),
        .give (some (.at (.at (.at (.name "UpscaledCurrFrame") (.name "plane")) (.name "y")) (.name "x")))])
      (.branch (.between .gt (.name "y") (.name "StripeEndY"))
        (.block [
          .assign (.name "y") .is (.call "Min" [.between .plus (.name "StripeEndY") (.num 2), .name "y"]),
          .give (some (.at (.at (.at (.name "UpscaledCurrFrame") (.name "plane")) (.name "y")) (.name "x")))])
        (.block [
          .give (some (.at (.at (.at (.name "UpscaledCdefFrame") (.name "plane")) (.name "y")) (.name "x")))]))]

end Codecs.Av1
