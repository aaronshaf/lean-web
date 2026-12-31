-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.15 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.15.1. -/
def Cdef_Uv_Dir : Table where
  name := "Cdef_Uv_Dir"
  «section» := "7.15.1"
  sizes := [.num 2, .num 2, .num 8]
  values := .numbers [2, 2, 8] 3 (0) [
    0xfac688db58871a3491fac688]

/-- Av1 7.15.2. -/
def Div_Table : Table where
  name := "Div_Table"
  «section» := "7.15.2"
  sizes := [.num 9]
  values := .numbers [9] 10 (0) [
    0x691e08c2a0d2461a4d2000]

/-- Av1 7.15.3. -/
def Cdef_Pri_Taps : Table where
  name := "Cdef_Pri_Taps"
  «section» := "7.15.3"
  sizes := [.num 2, .num 2]
  values := .numbers [2, 2] 2 (2) [
    0x52]

/-- Av1 7.15.3. -/
def Cdef_Sec_Taps : Table where
  name := "Cdef_Sec_Taps"
  «section» := "7.15.3"
  sizes := [.num 2, .num 2]
  values := .numbers [2, 2] 1 (1) [
    0x5]

/-- Av1 7.15.3. -/
def constrain : Function where
  name := "constrain"
  «section» := "7.15.3"
  parameters := ["diff", "threshold", "damping"]
  body := [
    .branch (.before .not (.name "threshold"))
      (.give (some (.num 0))) .skip,
    .assign (.name "dampingAdj") .is (.call "Max" [.num 0, .between .minus (.name "damping") (.call "FloorLog2" [.name "threshold"])]),
    .assign (.name "sign") .is (.choice (.paren (.between .lt (.name "diff") (.num 0))) (.before .minus (.num 1)) (.num 1)),
    .give (some (.between .times (.name "sign") (.call "Clip3" [.num 0, .call "Abs" [.name "diff"], .between .minus (.name "threshold") (.paren (.between .right (.call "Abs" [.name "diff"]) (.name "dampingAdj")))])))]

/-- Av1 7.15.3. -/
def cdef_get_at : Function where
  name := "cdef_get_at"
  «section» := "7.15.3"
  parameters := ["plane", "x0", "y0", "i", "j", "dir", "k", "sign", "subX", "subY"]
  body := [
    .assign (.name "y") .is (.between .plus (.between .plus (.name "y0") (.name "i")) (.between .times (.name "sign") (.at (.at (.at (.name "Cdef_Directions") (.name "dir")) (.name "k")) (.num 0)))),
    .assign (.name "x") .is (.between .plus (.between .plus (.name "x0") (.name "j")) (.between .times (.name "sign") (.at (.at (.at (.name "Cdef_Directions") (.name "dir")) (.name "k")) (.num 1)))),
    .assign (.name "candidateR") .is (.between .right (.paren (.between .left (.name "y") (.name "subY"))) (.name "MI_SIZE_LOG2")),
    .assign (.name "candidateC") .is (.between .right (.paren (.between .left (.name "x") (.name "subX"))) (.name "MI_SIZE_LOG2")),
    .branch (.call "is_inside_filter_region" [.name "candidateR", .name "candidateC"])
      (.block [
        .assign (.name "CdefAvailable") .is (.num 1),
        .give (some (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.name "y")) (.name "x")))])
      (.block [
        .assign (.name "CdefAvailable") .is (.num 0),
        .give (some (.num 0))])]

/-- Av1 7.15.3. -/
def Cdef_Directions : Table where
  name := "Cdef_Directions"
  «section» := "7.15.3"
  sizes := [.num 8, .num 2, .num 2]
  values := .numbers [8, 2, 2] 3 (-2) [
    0x31351371391b8da89a85a819]

/-- Av1 7.15, from its words. -/
def process_7_15 : Function where
  name := "process_7_15"
  «section» := "7.15"
  parameters := []
  body := [
    .assign (.name "step4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "BLOCK_8X8")),
    .assign (.name "cdefSize4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "BLOCK_64X64")),
    .assign (.name "cdefMask4") .is (.before .flip (.paren (.between .minus (.name "cdefSize4") (.num 1)))),
    .forLoop (.assign (.name "r") .is (.num 0)) (.between .lt (.name "r") (.name "MiRows")) (.assign (.name "r") .plus (.name "step4"))
      (.block [
        .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.name "MiCols")) (.assign (.name "c") .plus (.name "step4"))
          (.block [
            .assign (.name "baseR") .is (.between .bitAnd (.name "r") (.name "cdefMask4")),
            .assign (.name "baseC") .is (.between .bitAnd (.name "c") (.name "cdefMask4")),
            .assign (.name "idx") .is (.at (.at (.name "cdef_idx") (.name "baseR")) (.name "baseC")),
            .step (.call "cdef_block" [.name "r", .name "c", .name "idx"])])])]

/-- Av1 7.15.1, from its words. -/
def process_7_15_1 : Function where
  name := "process_7_15_1"
  «section» := "7.15.1"
  parameters := ["r", "c", "idx"]
  body := [
    .assign (.name "startY") .is (.between .times (.name "r") (.name "MI_SIZE")),
    .assign (.name "endY") .is (.between .plus (.name "startY") (.between .times (.name "MI_SIZE") (.num 2))),
    .assign (.name "startX") .is (.between .times (.name "c") (.name "MI_SIZE")),
    .assign (.name "endX") .is (.between .plus (.name "startX") (.between .times (.name "MI_SIZE") (.num 2))),
    .forLoop (.assign (.name "y") .is (.name "startY")) (.between .lt (.name "y") (.name "endY")) (.step (.after (.name "y") true))
      (.block [
        .forLoop (.assign (.name "x") .is (.name "startX")) (.between .lt (.name "x") (.name "endX")) (.step (.after (.name "x") true))
          (.block [
            .assign (.at (.at (.at (.name "CdefFrame") (.num 0)) (.name "y")) (.name "x")) .is (.at (.at (.at (.name "CurrFrame") (.num 0)) (.name "y")) (.name "x"))])]),
    .branch (.between .gt (.name "NumPlanes") (.num 1))
      (.block [
        .assign (.name "startY") .right (.name "subsampling_y"),
        .assign (.name "endY") .right (.name "subsampling_y"),
        .assign (.name "startX") .right (.name "subsampling_x"),
        .assign (.name "endX") .right (.name "subsampling_x"),
        .forLoop (.assign (.name "y") .is (.name "startY")) (.between .lt (.name "y") (.name "endY")) (.step (.after (.name "y") true))
          (.block [
            .forLoop (.assign (.name "x") .is (.name "startX")) (.between .lt (.name "x") (.name "endX")) (.step (.after (.name "x") true))
              (.block [
                .assign (.at (.at (.at (.name "CdefFrame") (.num 1)) (.name "y")) (.name "x")) .is (.at (.at (.at (.name "CurrFrame") (.num 1)) (.name "y")) (.name "x")),
                .assign (.at (.at (.at (.name "CdefFrame") (.num 2)) (.name "y")) (.name "x")) .is (.at (.at (.at (.name "CurrFrame") (.num 2)) (.name "y")) (.name "x"))])])]) .skip,
    .branch (.between .eq (.name "idx") (.before .minus (.num 1)))
      (.block [
        .give none]) .skip,
    .assign (.name "coeffShift") .is (.between .minus (.name "BitDepth") (.num 8)),
    .assign (.name "skip") .is (.paren (.between .and (.between .and (.between .and (.at (.at (.name "Skips") (.name "r")) (.name "c")) (.at (.at (.name "Skips") (.between .plus (.name "r") (.num 1))) (.name "c"))) (.at (.at (.name "Skips") (.name "r")) (.between .plus (.name "c") (.num 1)))) (.at (.at (.name "Skips") (.between .plus (.name "r") (.num 1))) (.between .plus (.name "c") (.num 1))))),
    .branch (.between .eq (.name "skip") (.num 0))
      (.block [
        .invoke "process_7_15_2" [.name "r", .name "c"] [{ name := some "yDir", to := .name "yDir", merged := false }, { name := some "var", to := .name "var", merged := false }]]) .skip,
    .branch (.between .eq (.name "skip") (.num 0))
      (.block [
        .assign (.name "priStr") .is (.between .left (.at (.name "cdef_y_pri_strength") (.name "idx")) (.name "coeffShift")),
        .assign (.name "secStr") .is (.between .left (.at (.name "cdef_y_sec_strength") (.name "idx")) (.name "coeffShift")),
        .assign (.name "dir") .is (.choice (.paren (.between .eq (.name "priStr") (.num 0))) (.num 0) (.name "yDir")),
        .assign (.name "varStr") .is (.choice (.paren (.between .right (.name "var") (.num 6))) (.call "Min" [.call "FloorLog2" [.between .right (.name "var") (.num 6)], .num 12]) (.num 0)),
        .assign (.name "priStr") .is (.paren (.choice (.name "var") (.between .right (.paren (.between .plus (.between .times (.name "priStr") (.paren (.between .plus (.num 4) (.name "varStr")))) (.num 8))) (.num 4)) (.num 0))),
        .assign (.name "damping") .is (.between .plus (.name "CdefDamping") (.name "coeffShift")),
        .invoke "process_7_15_3" [.num 0, .name "r", .name "c", .name "priStr", .name "secStr", .name "damping", .name "dir"] [],
        .branch (.between .eq (.name "NumPlanes") (.num 1))
          (.block [
            .give none]) .skip,
        .assign (.name "priStr") .is (.between .left (.at (.name "cdef_uv_pri_strength") (.name "idx")) (.name "coeffShift")),
        .assign (.name "secStr") .is (.between .left (.at (.name "cdef_uv_sec_strength") (.name "idx")) (.name "coeffShift")),
        .assign (.name "dir") .is (.choice (.paren (.between .eq (.name "priStr") (.num 0))) (.num 0) (.at (.at (.at (.name "Cdef_Uv_Dir") (.name "subsampling_x")) (.name "subsampling_y")) (.name "yDir"))),
        .assign (.name "damping") .is (.between .minus (.between .plus (.name "CdefDamping") (.name "coeffShift")) (.num 1)),
        .invoke "process_7_15_3" [.num 1, .name "r", .name "c", .name "priStr", .name "secStr", .name "damping", .name "dir"] [],
        .invoke "process_7_15_3" [.num 2, .name "r", .name "c", .name "priStr", .name "secStr", .name "damping", .name "dir"] []]) .skip]

/-- Av1 7.15.2, from its words. -/
def process_7_15_2 : Function where
  name := "process_7_15_2"
  «section» := "7.15.2"
  parameters := ["r", "c"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "cost") (.name "i")) .is (.num 0),
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 15)) (.step (.after (.name "j") true))
          (.assign (.at (.at (.name "partial") (.name "i")) (.name "j")) .is (.num 0))]),
    .assign (.name "bestCost") .is (.num 0),
    .assign (.name "yDir") .is (.num 0),
    .assign (.name "x0") .is (.between .left (.name "c") (.name "MI_SIZE_LOG2")),
    .assign (.name "y0") .is (.between .left (.name "r") (.name "MI_SIZE_LOG2")),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.num 8)) (.step (.after (.name "j") true))
          (.block [
            .assign (.name "x") .is (.between .minus (.paren (.between .right (.at (.at (.at (.name "CurrFrame") (.num 0)) (.between .plus (.name "y0") (.name "i"))) (.between .plus (.name "x0") (.name "j"))) (.paren (.between .minus (.name "BitDepth") (.num 8))))) (.num 128)),
            .assign (.at (.at (.name "partial") (.num 0)) (.between .plus (.name "i") (.name "j"))) .plus (.name "x"),
            .assign (.at (.at (.name "partial") (.num 1)) (.between .plus (.name "i") (.between .over (.name "j") (.num 2)))) .plus (.name "x"),
            .assign (.at (.at (.name "partial") (.num 2)) (.name "i")) .plus (.name "x"),
            .assign (.at (.at (.name "partial") (.num 3)) (.between .minus (.between .plus (.num 3) (.name "i")) (.between .over (.name "j") (.num 2)))) .plus (.name "x"),
            .assign (.at (.at (.name "partial") (.num 4)) (.between .minus (.between .plus (.num 7) (.name "i")) (.name "j"))) .plus (.name "x"),
            .assign (.at (.at (.name "partial") (.num 5)) (.between .plus (.between .minus (.num 3) (.between .over (.name "i") (.num 2))) (.name "j"))) .plus (.name "x"),
            .assign (.at (.at (.name "partial") (.num 6)) (.name "j")) .plus (.name "x"),
            .assign (.at (.at (.name "partial") (.num 7)) (.between .plus (.between .over (.name "i") (.num 2)) (.name "j"))) .plus (.name "x")])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "cost") (.num 2)) .plus (.between .times (.at (.at (.name "partial") (.num 2)) (.name "i")) (.at (.at (.name "partial") (.num 2)) (.name "i"))),
        .assign (.at (.name "cost") (.num 6)) .plus (.between .times (.at (.at (.name "partial") (.num 6)) (.name "i")) (.at (.at (.name "partial") (.num 6)) (.name "i")))]),
    .assign (.at (.name "cost") (.num 2)) .times (.at (.name "Div_Table") (.num 8)),
    .assign (.at (.name "cost") (.num 6)) .times (.at (.name "Div_Table") (.num 8)),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 7)) (.step (.after (.name "i") true))
      (.block [
        .assign (.at (.name "cost") (.num 0)) .plus (.between .times (.paren (.between .plus (.between .times (.at (.at (.name "partial") (.num 0)) (.name "i")) (.at (.at (.name "partial") (.num 0)) (.name "i"))) (.between .times (.at (.at (.name "partial") (.num 0)) (.between .minus (.num 14) (.name "i"))) (.at (.at (.name "partial") (.num 0)) (.between .minus (.num 14) (.name "i")))))) (.at (.name "Div_Table") (.between .plus (.name "i") (.num 1)))),
        .assign (.at (.name "cost") (.num 4)) .plus (.between .times (.paren (.between .plus (.between .times (.at (.at (.name "partial") (.num 4)) (.name "i")) (.at (.at (.name "partial") (.num 4)) (.name "i"))) (.between .times (.at (.at (.name "partial") (.num 4)) (.between .minus (.num 14) (.name "i"))) (.at (.at (.name "partial") (.num 4)) (.between .minus (.num 14) (.name "i")))))) (.at (.name "Div_Table") (.between .plus (.name "i") (.num 1))))]),
    .assign (.at (.name "cost") (.num 0)) .plus (.between .times (.between .times (.at (.at (.name "partial") (.num 0)) (.num 7)) (.at (.at (.name "partial") (.num 0)) (.num 7))) (.at (.name "Div_Table") (.num 8))),
    .assign (.at (.name "cost") (.num 4)) .plus (.between .times (.between .times (.at (.at (.name "partial") (.num 4)) (.num 7)) (.at (.at (.name "partial") (.num 4)) (.num 7))) (.at (.name "Div_Table") (.num 8))),
    .forLoop (.assign (.name "i") .is (.num 1)) (.between .lt (.name "i") (.num 8)) (.assign (.name "i") .plus (.num 2))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.between .plus (.num 4) (.num 1))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.name "cost") (.name "i")) .plus (.between .times (.at (.at (.name "partial") (.name "i")) (.between .plus (.num 3) (.name "j"))) (.at (.at (.name "partial") (.name "i")) (.between .plus (.num 3) (.name "j"))))]),
        .assign (.at (.name "cost") (.name "i")) .times (.at (.name "Div_Table") (.num 8)),
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.between .minus (.num 4) (.num 1))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.name "cost") (.name "i")) .plus (.between .times (.paren (.between .plus (.between .times (.at (.at (.name "partial") (.name "i")) (.name "j")) (.at (.at (.name "partial") (.name "i")) (.name "j"))) (.between .times (.at (.at (.name "partial") (.name "i")) (.between .minus (.num 10) (.name "j"))) (.at (.at (.name "partial") (.name "i")) (.between .minus (.num 10) (.name "j")))))) (.at (.name "Div_Table") (.between .plus (.between .times (.num 2) (.name "j")) (.num 2))))])]),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 8)) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .gt (.at (.name "cost") (.name "i")) (.name "bestCost"))
          (.block [
            .assign (.name "bestCost") .is (.at (.name "cost") (.name "i")),
            .assign (.name "yDir") .is (.name "i")]) .skip]),
    .assign (.name "var") .is (.between .right (.paren (.between .minus (.name "bestCost") (.at (.name "cost") (.between .bitAnd (.paren (.between .plus (.name "yDir") (.num 4))) (.num 7))))) (.num 10))]

/-- Av1 7.15.3, from its words. -/
def process_7_15_3 : Function where
  name := "process_7_15_3"
  «section» := "7.15.3"
  parameters := ["plane", "r", "c", "priStr", "secStr", "damping", "dir"]
  body := [
    .forLoop (.assign (.name "tile") .is (.num 0)) (.between .lt (.name "tile") (.name "TileCols")) (.step (.after (.name "tile") true))
      (.block [
        .branch (.between .and (.between .le (.at (.name "MiColStarts") (.name "tile")) (.name "c")) (.between .lt (.name "c") (.at (.name "MiColStarts") (.between .plus (.name "tile") (.num 1)))))
          (.block [
            .assign (.name "MiColStart") .is (.at (.name "MiColStarts") (.name "tile")),
            .assign (.name "MiColEnd") .is (.at (.name "MiColStarts") (.between .plus (.name "tile") (.num 1)))]) .skip]),
    .forLoop (.assign (.name "tile") .is (.num 0)) (.between .lt (.name "tile") (.name "TileRows")) (.step (.after (.name "tile") true))
      (.block [
        .branch (.between .and (.between .le (.at (.name "MiRowStarts") (.name "tile")) (.name "r")) (.between .lt (.name "r") (.at (.name "MiRowStarts") (.between .plus (.name "tile") (.num 1)))))
          (.block [
            .assign (.name "MiRowStart") .is (.at (.name "MiRowStarts") (.name "tile")),
            .assign (.name "MiRowEnd") .is (.at (.name "MiRowStarts") (.between .plus (.name "tile") (.num 1)))]) .skip]),
    .assign (.name "coeffShift") .is (.between .minus (.name "BitDepth") (.num 8)),
    .assign (.name "subX") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_x") (.num 0)),
    .assign (.name "subY") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subsampling_y") (.num 0)),
    .assign (.name "x0") .is (.between .right (.paren (.between .times (.name "c") (.name "MI_SIZE"))) (.name "subX")),
    .assign (.name "y0") .is (.between .right (.paren (.between .times (.name "r") (.name "MI_SIZE"))) (.name "subY")),
    .assign (.name "w") .is (.between .right (.num 8) (.name "subX")),
    .assign (.name "h") .is (.between .right (.num 8) (.name "subY")),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "h")) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.name "w")) (.step (.after (.name "j") true))
          (.block [
            .assign (.name "sum") .is (.num 0),
            .assign (.name "x") .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y0") (.name "i"))) (.between .plus (.name "x0") (.name "j"))),
            .assign (.name "max") .is (.name "x"),
            .assign (.name "min") .is (.name "x"),
            .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.num 2)) (.step (.after (.name "k") true))
              (.block [
                .forLoop (.assign (.name "sign") .is (.before .minus (.num 1))) (.between .le (.name "sign") (.num 1)) (.assign (.name "sign") .plus (.num 2))
                  (.block [
                    .assign (.name "p") .is (.call "cdef_get_at" [.name "plane", .name "x0", .name "y0", .name "i", .name "j", .name "dir", .name "k", .name "sign", .name "subX", .name "subY"]),
                    .branch (.name "CdefAvailable")
                      (.block [
                        .assign (.name "sum") .plus (.between .times (.at (.at (.name "Cdef_Pri_Taps") (.between .bitAnd (.paren (.between .right (.name "priStr") (.name "coeffShift"))) (.num 1))) (.name "k")) (.call "constrain" [.between .minus (.name "p") (.name "x"), .name "priStr", .name "damping"])),
                        .assign (.name "max") .is (.call "Max" [.name "p", .name "max"]),
                        .assign (.name "min") .is (.call "Min" [.name "p", .name "min"])]) .skip,
                    .forLoop (.assign (.name "dirOff") .is (.before .minus (.num 2))) (.between .le (.name "dirOff") (.num 2)) (.assign (.name "dirOff") .plus (.num 4))
                      (.block [
                        .assign (.name "s") .is (.call "cdef_get_at" [.name "plane", .name "x0", .name "y0", .name "i", .name "j", .between .bitAnd (.paren (.between .plus (.name "dir") (.name "dirOff"))) (.num 7), .name "k", .name "sign", .name "subX", .name "subY"]),
                        .branch (.name "CdefAvailable")
                          (.block [
                            .assign (.name "sum") .plus (.between .times (.at (.at (.name "Cdef_Sec_Taps") (.between .bitAnd (.paren (.between .right (.name "priStr") (.name "coeffShift"))) (.num 1))) (.name "k")) (.call "constrain" [.between .minus (.name "s") (.name "x"), .name "secStr", .name "damping"])),
                            .assign (.name "max") .is (.call "Max" [.name "s", .name "max"]),
                            .assign (.name "min") .is (.call "Min" [.name "s", .name "min"])]) .skip])])]),
            .assign (.at (.at (.at (.name "CdefFrame") (.name "plane")) (.between .plus (.name "y0") (.name "i"))) (.between .plus (.name "x0") (.name "j"))) .is (.call "Clip3" [.name "min", .name "max", .between .plus (.name "x") (.paren (.between .right (.paren (.between .minus (.between .plus (.num 8) (.name "sum")) (.paren (.between .lt (.name "sum") (.num 0))))) (.num 4)))])])])]

end Codecs.Av1
