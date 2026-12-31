-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 8.5 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 8.5.2.1. -/
def round_mv_comp_q2 : Function where
  name := "round_mv_comp_q2"
  «section» := "8.5.2.1"
  parameters := ["value"]
  body := [
    .give (some (.between .over (.paren (.choice (.between .lt (.name "value") (.num 0)) (.between .minus (.name "value") (.num 1)) (.between .plus (.name "value") (.num 1)))) (.num 2)))]

/-- Vp9 8.5.2.1. -/
def round_mv_comp_q4 : Function where
  name := "round_mv_comp_q4"
  «section» := "8.5.2.1"
  parameters := ["value"]
  body := [
    .give (some (.between .over (.paren (.choice (.between .lt (.name "value") (.num 0)) (.between .minus (.name "value") (.num 2)) (.between .plus (.name "value") (.num 2)))) (.num 4)))]

/-- Vp9 8.5.2.4. -/
def subpel_filters : Table where
  name := "subpel_filters"
  «section» := "8.5.2.4"
  sizes := [.num 4, .num 16, .num 8]
  values := .numbers [4, 16, 8] 8 (-24) [
    0x171d065c70051e17171d085279051d17171c0a4881061d17171c0d3d88081c17171b0f338e0b1c17181a122a920e1b1718191520961319181818181898181818,
    0x1819139620151918171b0e922a121a18171c0b8e330f1b17171c08883d0d1c17171d0681480a1c17171d057952081d17171e05705c061d17171e056666051e17,
    0x1714244d512814171814214b532a141718141f49542d151618141d465630151618141c435732161618151a41573516161815193e583817151818181898181818,
    0x151738583e19151816163557411a151816163257431c141816153056461d141816152d54491f141817142a534b211418171428514d2414171714264f4f261417,
    0x1422035e72002314152105537c0022141520084884012214161e0b3d8b042114161d0e3391071f15171b1229950b1d161819152097111b171818181898181818,
    0x171b119720151918161d0b9529121b17151f0791330e1d161421048b3d0b1e1614220184480820151422007c53052115142300725e0322141423016868012314,
    0x18181850601818181818184868181818181818407018181818181838781818181818183080181818181818288818181818181820901818181818181898181818,
    0x18181890201818181818188828181818181818803018181818181878381818181818187040181818181818684818181818181860501818181818185858181818]

/-- Vp9 8.5, from its words. -/
def process_8_5 : Function where
  name := "process_8_5"
  «section» := "8.5"
  parameters := []
  body := []

/-- Vp9 8.5.1, from its words. -/
def process_8_5_1 : Function where
  name := "process_8_5_1"
  «section» := "8.5.1"
  parameters := ["plane", "x", "y", "haveLeft", "haveAbove", "notOnRight", "txSz", "blockIdx"]
  body := [
    .branch (.between .gt (.name "plane") (.num 0))
      (.block [
        .assign (.name "mode") .is (.name "uv_mode")])
      (.branch (.between .ge (.name "MiSize") (.name "BLOCK_8X8"))
        (.block [
          .assign (.name "mode") .is (.name "y_mode")])
        (.block [
          .assign (.name "mode") .is (.at (.name "sub_modes") (.name "blockIdx"))])),
    .assign (.name "log2Size") .is (.between .plus (.name "txSz") (.num 2)),
    .assign (.name "size") .is (.between .left (.num 1) (.name "log2Size")),
    .assign (.name "maxX") .is (.between .minus (.paren (.between .times (.name "MiCols") (.num 8))) (.num 1)),
    .assign (.name "maxY") .is (.between .minus (.paren (.between .times (.name "MiRows") (.num 8))) (.num 1)),
    .branch (.between .gt (.name "plane") (.num 0))
      (.block [
        .assign (.name "maxX") .is (.between .minus (.paren (.between .right (.paren (.between .times (.name "MiCols") (.num 8))) (.name "subsampling_x"))) (.num 1)),
        .assign (.name "maxY") .is (.between .minus (.paren (.between .right (.paren (.between .times (.name "MiRows") (.num 8))) (.name "subsampling_y"))) (.num 1))]) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .eq (.name "haveAbove") (.num 0))
          (.block [
            .assign (.at (.name "aboveRow") (.name "i")) .is (.between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 1))))) (.num 1))])
          (.block [
            .assign (.at (.name "aboveRow") (.name "i")) .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.num 1))) (.call "Min" [.name "maxX", .between .plus (.name "x") (.name "i")]))])]),
    .forLoop (.assign (.name "i") .is (.name "size")) (.between .le (.name "i") (.between .minus (.between .times (.num 2) (.name "size")) (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .and (.between .and (.between .eq (.name "haveAbove") (.num 1)) (.between .eq (.name "notOnRight") (.num 1))) (.between .eq (.name "txSz") (.num 0)))
          (.block [
            .assign (.at (.name "aboveRow") (.name "i")) .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.num 1))) (.call "Min" [.name "maxX", .between .plus (.name "x") (.name "i")]))])
          (.block [
            .assign (.at (.name "aboveRow") (.name "i")) .is (.at (.name "aboveRow") (.between .minus (.name "size") (.num 1)))])]),
    .assign (.name "i") .is (.before .minus (.num 1)),
    .branch (.between .and (.between .eq (.name "haveAbove") (.num 1)) (.between .eq (.name "haveLeft") (.num 1)))
      (.block [
        .assign (.at (.name "aboveRow") (.before .minus (.num 1))) .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .minus (.name "y") (.num 1))) (.call "Min" [.name "maxX", .between .minus (.name "x") (.num 1)]))])
      (.branch (.between .eq (.name "haveAbove") (.num 1))
        (.block [
          .assign (.at (.name "aboveRow") (.before .minus (.num 1))) .is (.between .plus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 1))))) (.num 1))])
        (.block [
          .assign (.at (.name "aboveRow") (.before .minus (.num 1))) .is (.between .minus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 1))))) (.num 1))])),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .branch (.between .eq (.name "haveLeft") (.num 1))
          (.block [
            .assign (.at (.name "leftCol") (.name "i")) .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.call "Min" [.name "maxY", .between .plus (.name "y") (.name "i")])) (.between .minus (.name "x") (.num 1)))])
          (.block [
            .assign (.at (.name "leftCol") (.name "i")) .is (.between .plus (.paren (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 1))))) (.num 1))])]),
    .branch (.between .eq (.name "mode") (.name "V_PRED"))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
              (.block [
                .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.at (.name "aboveRow") (.name "j"))])])])
      (.branch (.between .eq (.name "mode") (.name "H_PRED"))
        (.block [
          .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
            (.block [
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                (.block [
                  .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.at (.name "leftCol") (.name "i"))])])])
        (.branch (.between .eq (.name "mode") (.name "D207_PRED"))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
              (.block [
                .assign (.at (.at (.name "pred") (.between .minus (.name "size") (.num 1))) (.name "j")) .is (.at (.name "leftCol") (.between .minus (.name "size") (.num 1)))]),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 2))) (.step (.after (.name "i") true))
              (.block [
                .assign (.at (.at (.name "pred") (.name "i")) (.num 0)) .is (.call "Round2" [.between .plus (.at (.name "leftCol") (.name "i")) (.at (.name "leftCol") (.between .plus (.name "i") (.num 1))), .num 1])]),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 3))) (.step (.after (.name "i") true))
              (.block [
                .assign (.at (.at (.name "pred") (.name "i")) (.num 1)) .is (.call "Round2" [.between .plus (.between .plus (.at (.name "leftCol") (.name "i")) (.between .times (.num 2) (.at (.name "leftCol") (.between .plus (.name "i") (.num 1))))) (.at (.name "leftCol") (.between .plus (.name "i") (.num 2))), .num 2])]),
            .assign (.at (.at (.name "pred") (.between .minus (.name "size") (.num 2))) (.num 1)) .is (.call "Round2" [.between .plus (.at (.name "leftCol") (.between .minus (.name "size") (.num 2))) (.between .times (.num 3) (.at (.name "leftCol") (.between .minus (.name "size") (.num 1)))), .num 2]),
            .forLoop (.assign (.name "i") .is (.paren (.between .minus (.name "size") (.num 2)))) (.between .ge (.name "i") (.num 0)) (.step (.after (.name "i") false))
              (.block [
                .forLoop (.assign (.name "j") .is (.num 2)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                  (.block [
                    .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.at (.at (.name "pred") (.between .plus (.name "i") (.num 1))) (.between .minus (.name "j") (.num 2)))])])])
          (.branch (.between .eq (.name "mode") (.name "D45_PRED"))
            (.block [
              .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                (.block [
                  .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                    (.block [
                      .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.choice (.paren (.between .lt (.between .plus (.between .plus (.name "i") (.name "j")) (.num 2)) (.between .times (.name "size") (.num 2)))) (.call "Round2" [.between .plus (.between .plus (.at (.name "aboveRow") (.between .plus (.name "i") (.name "j"))) (.between .times (.at (.name "aboveRow") (.between .plus (.between .plus (.name "i") (.name "j")) (.num 1))) (.num 2))) (.at (.name "aboveRow") (.between .plus (.between .plus (.name "i") (.name "j")) (.num 2))), .num 2]) (.at (.name "aboveRow") (.between .minus (.between .times (.num 2) (.name "size")) (.num 1))))])])])
            (.branch (.between .eq (.name "mode") (.name "D63_PRED"))
              (.block [
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                  (.block [
                    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                      (.block [
                        .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.choice (.paren (.between .bitAnd (.name "i") (.num 1))) (.call "Round2" [.between .plus (.between .plus (.at (.name "aboveRow") (.between .plus (.between .over (.name "i") (.num 2)) (.name "j"))) (.between .times (.at (.name "aboveRow") (.between .plus (.between .plus (.between .over (.name "i") (.num 2)) (.name "j")) (.num 1))) (.num 2))) (.at (.name "aboveRow") (.between .plus (.between .plus (.between .over (.name "i") (.num 2)) (.name "j")) (.num 2))), .num 2]) (.call "Round2" [.between .plus (.at (.name "aboveRow") (.between .plus (.between .over (.name "i") (.num 2)) (.name "j"))) (.at (.name "aboveRow") (.between .plus (.between .plus (.between .over (.name "i") (.num 2)) (.name "j")) (.num 1))), .num 1]))])])])
              (.branch (.between .eq (.name "mode") (.name "D117_PRED"))
                (.block [
                  .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                    (.block [
                      .assign (.at (.at (.name "pred") (.num 0)) (.name "j")) .is (.call "Round2" [.between .plus (.at (.name "aboveRow") (.between .minus (.name "j") (.num 1))) (.at (.name "aboveRow") (.name "j")), .num 1])]),
                  .assign (.at (.at (.name "pred") (.num 1)) (.num 0)) .is (.call "Round2" [.between .plus (.between .plus (.at (.name "leftCol") (.num 0)) (.between .times (.num 2) (.at (.name "aboveRow") (.before .minus (.num 1))))) (.at (.name "aboveRow") (.num 0)), .num 2]),
                  .forLoop (.assign (.name "j") .is (.num 1)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                    (.block [
                      .assign (.at (.at (.name "pred") (.num 1)) (.name "j")) .is (.call "Round2" [.between .plus (.between .plus (.at (.name "aboveRow") (.between .minus (.name "j") (.num 2))) (.between .times (.num 2) (.at (.name "aboveRow") (.between .minus (.name "j") (.num 1))))) (.at (.name "aboveRow") (.name "j")), .num 2])]),
                  .assign (.at (.at (.name "pred") (.num 2)) (.num 0)) .is (.call "Round2" [.between .plus (.between .plus (.at (.name "aboveRow") (.before .minus (.num 1))) (.between .times (.num 2) (.at (.name "leftCol") (.num 0)))) (.at (.name "leftCol") (.num 1)), .num 2]),
                  .forLoop (.assign (.name "i") .is (.num 3)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                    (.block [
                      .assign (.at (.at (.name "pred") (.name "i")) (.num 0)) .is (.call "Round2" [.between .plus (.between .plus (.at (.name "leftCol") (.between .minus (.name "i") (.num 3))) (.between .times (.num 2) (.at (.name "leftCol") (.between .minus (.name "i") (.num 2))))) (.at (.name "leftCol") (.between .minus (.name "i") (.num 1))), .num 2])]),
                  .forLoop (.assign (.name "i") .is (.num 2)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                    (.block [
                      .forLoop (.assign (.name "j") .is (.num 1)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                        (.block [
                          .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.at (.at (.name "pred") (.between .minus (.name "i") (.num 2))) (.between .minus (.name "j") (.num 1)))])])])
                (.branch (.between .eq (.name "mode") (.name "D135_PRED"))
                  (.block [
                    .assign (.at (.at (.name "pred") (.num 0)) (.num 0)) .is (.call "Round2" [.between .plus (.between .plus (.at (.name "leftCol") (.num 0)) (.between .times (.num 2) (.at (.name "aboveRow") (.before .minus (.num 1))))) (.at (.name "aboveRow") (.num 0)), .num 2]),
                    .forLoop (.assign (.name "j") .is (.num 1)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                      (.block [
                        .assign (.at (.at (.name "pred") (.num 0)) (.name "j")) .is (.call "Round2" [.between .plus (.between .plus (.at (.name "aboveRow") (.between .minus (.name "j") (.num 2))) (.between .times (.num 2) (.at (.name "aboveRow") (.between .minus (.name "j") (.num 1))))) (.at (.name "aboveRow") (.name "j")), .num 2])]),
                    .forLoop (.assign (.name "i") .is (.num 1)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                      (.block [
                        .assign (.at (.at (.name "pred") (.num 1)) (.num 0)) .is (.call "Round2" [.between .plus (.between .plus (.at (.name "aboveRow") (.before .minus (.num 1))) (.between .times (.num 2) (.at (.name "leftCol") (.num 0)))) (.at (.name "leftCol") (.num 1)), .num 2])]),
                    .forLoop (.assign (.name "i") .is (.num 2)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                      (.block [
                        .assign (.at (.at (.name "pred") (.name "i")) (.num 0)) .is (.call "Round2" [.between .plus (.between .plus (.at (.name "leftCol") (.between .minus (.name "i") (.num 2))) (.between .times (.num 2) (.at (.name "leftCol") (.between .minus (.name "i") (.num 1))))) (.at (.name "leftCol") (.name "i")), .num 2])]),
                    .forLoop (.assign (.name "i") .is (.num 1)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                      (.block [
                        .forLoop (.assign (.name "j") .is (.num 1)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                          (.block [
                            .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.at (.at (.name "pred") (.between .minus (.name "i") (.num 1))) (.between .minus (.name "j") (.num 1)))])])])
                  (.branch (.between .eq (.name "mode") (.name "D153_PRED"))
                    (.block [
                      .assign (.at (.at (.name "pred") (.num 0)) (.num 0)) .is (.call "Round2" [.between .plus (.at (.name "leftCol") (.num 0)) (.at (.name "aboveRow") (.before .minus (.num 1))), .num 1]),
                      .forLoop (.assign (.name "i") .is (.num 1)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                        (.block [
                          .assign (.at (.at (.name "pred") (.name "i")) (.num 0)) .is (.call "Round2" [.between .plus (.at (.name "leftCol") (.between .minus (.name "i") (.num 1))) (.at (.name "leftCol") (.name "i")), .num 1])]),
                      .assign (.at (.at (.name "pred") (.num 0)) (.num 1)) .is (.call "Round2" [.between .plus (.between .plus (.at (.name "leftCol") (.num 0)) (.between .times (.num 2) (.at (.name "aboveRow") (.before .minus (.num 1))))) (.at (.name "aboveRow") (.num 0)), .num 2]),
                      .assign (.at (.at (.name "pred") (.num 1)) (.num 1)) .is (.call "Round2" [.between .plus (.between .plus (.at (.name "aboveRow") (.before .minus (.num 1))) (.between .times (.num 2) (.at (.name "leftCol") (.num 0)))) (.at (.name "leftCol") (.num 1)), .num 2]),
                      .forLoop (.assign (.name "i") .is (.num 2)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                        (.block [
                          .assign (.at (.at (.name "pred") (.name "i")) (.num 1)) .is (.call "Round2" [.between .plus (.between .plus (.at (.name "leftCol") (.between .minus (.name "i") (.num 2))) (.between .times (.num 2) (.at (.name "leftCol") (.between .minus (.name "i") (.num 1))))) (.at (.name "leftCol") (.name "i")), .num 2])]),
                      .forLoop (.assign (.name "j") .is (.num 2)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                        (.block [
                          .assign (.at (.at (.name "pred") (.num 0)) (.name "j")) .is (.call "Round2" [.between .plus (.between .plus (.at (.name "aboveRow") (.between .minus (.name "j") (.num 3))) (.between .times (.num 2) (.at (.name "aboveRow") (.between .minus (.name "j") (.num 2))))) (.at (.name "aboveRow") (.between .minus (.name "j") (.num 1))), .num 2])]),
                      .forLoop (.assign (.name "i") .is (.num 1)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                        (.block [
                          .forLoop (.assign (.name "j") .is (.num 2)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                            (.block [
                              .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.at (.at (.name "pred") (.between .minus (.name "i") (.num 1))) (.between .minus (.name "j") (.num 2)))])])])
                    (.branch (.between .eq (.name "mode") (.name "TM_PRED"))
                      (.block [
                        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                          (.block [
                            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                              (.block [
                                .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.call "Clip1" [.between .minus (.between .plus (.at (.name "aboveRow") (.name "j")) (.at (.name "leftCol") (.name "i"))) (.at (.name "aboveRow") (.before .minus (.num 1)))])])])])
                      (.branch (.between .and (.between .and (.between .eq (.name "mode") (.name "DC_PRED")) (.between .eq (.name "haveLeft") (.num 1))) (.between .eq (.name "haveAbove") (.num 1)))
                        (.block [
                          .assign (.name "sum") .is (.num 0),
                          .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "size")) (.step (.after (.name "k") true))
                            (.block [
                              .assign (.name "sum") .plus (.at (.name "leftCol") (.name "k")),
                              .assign (.name "sum") .plus (.at (.name "aboveRow") (.name "k"))]),
                          .assign (.name "avg") .is (.between .right (.paren (.between .plus (.name "sum") (.name "size"))) (.paren (.between .plus (.name "log2Size") (.num 1)))),
                          .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                            (.block [
                              .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                                (.block [
                                  .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.name "avg")])])])
                        (.branch (.between .and (.between .and (.between .eq (.name "mode") (.name "DC_PRED")) (.between .eq (.name "haveLeft") (.num 1))) (.between .eq (.name "haveAbove") (.num 0)))
                          (.block [
                            .assign (.name "sum") .is (.num 0),
                            .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "size")) (.step (.after (.name "k") true))
                              (.block [
                                .assign (.name "sum") .plus (.at (.name "leftCol") (.name "k"))]),
                            .assign (.name "leftAvg") .is (.between .right (.paren (.between .plus (.name "sum") (.paren (.between .left (.num 1) (.paren (.between .minus (.name "log2Size") (.num 1))))))) (.name "log2Size")),
                            .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                              (.block [
                                .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                                  (.block [
                                    .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.name "leftAvg")])])])
                          (.branch (.between .and (.between .and (.between .eq (.name "mode") (.name "DC_PRED")) (.between .eq (.name "haveLeft") (.num 0))) (.between .eq (.name "haveAbove") (.num 1)))
                            (.block [
                              .assign (.name "sum") .is (.num 0),
                              .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "size")) (.step (.after (.name "k") true))
                                (.block [
                                  .assign (.name "sum") .plus (.at (.name "aboveRow") (.name "k"))]),
                              .assign (.name "aboveAvg") .is (.between .right (.paren (.between .plus (.name "sum") (.paren (.between .left (.num 1) (.paren (.between .minus (.name "log2Size") (.num 1))))))) (.name "log2Size")),
                              .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                                (.block [
                                  .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                                    (.block [
                                      .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.name "aboveAvg")])])])
                            (.block [
                              .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
                                (.block [
                                  .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
                                    (.block [
                                      .assign (.at (.at (.name "pred") (.name "i")) (.name "j")) .is (.between .left (.num 1) (.paren (.between .minus (.name "BitDepth") (.num 1))))])])])))))))))))),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "size") (.num 1))) (.step (.after (.name "j") true))
          (.block [
            .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "i"))) (.between .plus (.name "x") (.name "j"))) .is (.at (.at (.name "pred") (.name "i")) (.name "j"))])])]

/-- Vp9 8.5.2, from its words. -/
def process_8_5_2 : Function where
  name := "process_8_5_2"
  «section» := "8.5.2"
  parameters := ["plane", "x", "y", "w", "h", "blockIdx"]
  body := [
    .assign (.name "isCompound") .is (.between .gt (.at (.name "ref_frame") (.num 1)) (.name "NONE")),
    .assign (.name "refList") .is (.num 0),
    .invoke "process_8_5_2_1" [.name "plane", .name "refList", .name "blockIdx"] [{ name := some "mv", to := .name "mv", merged := false }],
    .invoke "process_8_5_2_2" [.name "plane", .name "mv"] [{ name := some "clampedMv", to := .name "clampedMv", merged := false }],
    .invoke "process_8_5_2_3" [.name "plane", .name "refList", .name "x", .name "y", .name "clampedMv"] [{ name := some "startX", to := .name "startX", merged := false }, { name := some "startY", to := .name "startY", merged := false }, { name := some "stepX", to := .name "stepX", merged := false }, { name := some "stepY", to := .name "stepY", merged := false }],
    .invoke "process_8_5_2_4" [.name "plane", .name "refList", .name "startX", .name "startY", .name "stepX", .name "stepY", .name "w", .name "h"] [{ name := some "pred", to := .at (.name "preds") (.name "refList"), merged := false }],
    .branch (.between .eq (.name "isCompound") (.num 1))
      (.block [
        .assign (.name "refList") .is (.num 1),
        .block [
          .invoke "process_8_5_2_1" [.name "plane", .name "refList", .name "blockIdx"] [{ name := some "mv", to := .name "mv", merged := false }],
          .invoke "process_8_5_2_2" [.name "plane", .name "mv"] [{ name := some "clampedMv", to := .name "clampedMv", merged := false }],
          .invoke "process_8_5_2_3" [.name "plane", .name "refList", .name "x", .name "y", .name "clampedMv"] [{ name := some "startX", to := .name "startX", merged := false }, { name := some "startY", to := .name "startY", merged := false }, { name := some "stepX", to := .name "stepX", merged := false }, { name := some "stepY", to := .name "stepY", merged := false }],
          .invoke "process_8_5_2_4" [.name "plane", .name "refList", .name "startX", .name "startY", .name "stepX", .name "stepY", .name "w", .name "h"] [{ name := some "pred", to := .at (.name "preds") (.name "refList"), merged := false }]]]) .skip,
    .branch (.between .eq (.name "isCompound") (.num 0))
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
              (.block [
                .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "i"))) (.between .plus (.name "x") (.name "j"))) .is (.at (.at (.at (.name "preds") (.num 0)) (.name "i")) (.name "j"))])])])
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "i") true))
          (.block [
            .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "j") true))
              (.block [
                .assign (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.between .plus (.name "y") (.name "i"))) (.between .plus (.name "x") (.name "j"))) .is (.call "Round2" [.between .plus (.at (.at (.at (.name "preds") (.num 0)) (.name "i")) (.name "j")) (.at (.at (.at (.name "preds") (.num 1)) (.name "i")) (.name "j")), .num 1])])])])]

/-- Vp9 8.5.2.1, from its words. -/
def process_8_5_2_1 : Function where
  name := "process_8_5_2_1"
  «section» := "8.5.2.1"
  parameters := ["plane", "refList", "blockIdx"]
  body := [
    .branch (.between .or (.paren (.between .eq (.name "plane") (.num 0))) (.paren (.between .ge (.name "MiSize") (.name "BLOCK_8X8"))))
      (.block [
        .assign (.name "mv") .is (.at (.at (.name "BlockMvs") (.name "refList")) (.name "blockIdx"))])
      (.branch (.between .and (.between .eq (.name "subsampling_x") (.num 0)) (.between .eq (.name "subsampling_y") (.num 0)))
        (.block [
          .assign (.name "mv") .is (.at (.at (.name "BlockMvs") (.name "refList")) (.name "blockIdx"))])
        (.branch (.between .and (.between .eq (.name "subsampling_x") (.num 0)) (.between .eq (.name "subsampling_y") (.num 1)))
          (.block [
            .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
              (.block [
                .assign (.at (.name "mv") (.name "comp")) .is (.call "round_mv_comp_q2" [.between .plus (.at (.at (.at (.name "BlockMvs") (.name "refList")) (.name "blockIdx")) (.name "comp")) (.at (.at (.at (.name "BlockMvs") (.name "refList")) (.between .plus (.name "blockIdx") (.num 2))) (.name "comp"))])])])
          (.branch (.between .and (.between .eq (.name "subsampling_x") (.num 1)) (.between .eq (.name "subsampling_y") (.num 0)))
            (.block [
              .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
                (.block [
                  .assign (.at (.name "mv") (.name "comp")) .is (.call "round_mv_comp_q2" [.between .plus (.at (.at (.at (.name "BlockMvs") (.name "refList")) (.name "blockIdx")) (.name "comp")) (.at (.at (.at (.name "BlockMvs") (.name "refList")) (.between .plus (.name "blockIdx") (.num 1))) (.name "comp"))])])])
            (.block [
              .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
                (.block [
                  .assign (.at (.name "mv") (.name "comp")) .is (.call "round_mv_comp_q4" [.between .plus (.between .plus (.between .plus (.at (.at (.at (.name "BlockMvs") (.name "refList")) (.num 0)) (.name "comp")) (.at (.at (.at (.name "BlockMvs") (.name "refList")) (.num 1)) (.name "comp"))) (.at (.at (.at (.name "BlockMvs") (.name "refList")) (.num 2)) (.name "comp"))) (.at (.at (.at (.name "BlockMvs") (.name "refList")) (.num 3)) (.name "comp"))])])]))))]

/-- Vp9 8.5.2.2, from its words. -/
def process_8_5_2_2 : Function where
  name := "process_8_5_2_2"
  «section» := "8.5.2.2"
  parameters := ["plane", "mv"]
  body := [
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "sx") .is (.num 0),
        .assign (.name "sy") .is (.num 0)])
      (.block [
        .assign (.name "sx") .is (.name "subsampling_x"),
        .assign (.name "sy") .is (.name "subsampling_y")]),
    .assign (.name "bh") .is (.at (.name "num_8x8_blocks_high_lookup") (.name "MiSize")),
    .assign (.name "mbToTopEdge") .is (.between .right (.before .minus (.paren (.between .times (.paren (.between .times (.name "MiRow") (.name "MI_SIZE"))) (.num 16)))) (.name "sy")),
    .assign (.name "mbToBottomEdge") .is (.between .right (.paren (.between .times (.paren (.between .times (.paren (.between .minus (.between .minus (.name "MiRows") (.name "bh")) (.name "MiRow"))) (.name "MI_SIZE"))) (.num 16))) (.name "sy")),
    .assign (.name "bw") .is (.at (.name "num_8x8_blocks_wide_lookup") (.name "MiSize")),
    .assign (.name "mbToLeftEdge") .is (.between .right (.before .minus (.paren (.between .times (.paren (.between .times (.name "MiCol") (.name "MI_SIZE"))) (.num 16)))) (.name "sx")),
    .assign (.name "mbToRightEdge") .is (.between .right (.paren (.between .times (.paren (.between .times (.paren (.between .minus (.between .minus (.name "MiCols") (.name "bw")) (.name "MiCol"))) (.name "MI_SIZE"))) (.num 16))) (.name "sx")),
    .assign (.name "spelLeft") .is (.between .left (.paren (.between .plus (.name "INTERP_EXTEND") (.paren (.between .right (.paren (.between .times (.name "bw") (.name "MI_SIZE"))) (.name "sx"))))) (.name "SUBPEL_BITS")),
    .assign (.name "spelRight") .is (.between .minus (.name "spelLeft") (.name "SUBPEL_SHIFTS")),
    .assign (.name "spelTop") .is (.between .left (.paren (.between .plus (.name "INTERP_EXTEND") (.paren (.between .right (.paren (.between .times (.name "bh") (.name "MI_SIZE"))) (.name "sy"))))) (.name "SUBPEL_BITS")),
    .assign (.name "spelBottom") .is (.between .minus (.name "spelTop") (.name "SUBPEL_SHIFTS")),
    .assign (.at (.name "clampedMv") (.num 0)) .is (.call "Clip3" [.between .minus (.name "mbToTopEdge") (.name "spelTop"), .between .plus (.name "mbToBottomEdge") (.name "spelBottom"), .between .right (.paren (.between .times (.num 2) (.at (.name "mv") (.num 0)))) (.name "sy")]),
    .assign (.at (.name "clampedMv") (.num 1)) .is (.call "Clip3" [.between .minus (.name "mbToLeftEdge") (.name "spelLeft"), .between .plus (.name "mbToRightEdge") (.name "spelRight"), .between .right (.paren (.between .times (.num 2) (.at (.name "mv") (.num 1)))) (.name "sx")])]

/-- Vp9 8.5.2.3, from its words. -/
def process_8_5_2_3 : Function where
  name := "process_8_5_2_3"
  «section» := "8.5.2.3"
  parameters := ["plane", "refList", "x", "y", "clampedMv"]
  body := [
    .assign (.name "refIdx") .is (.at (.name "ref_frame_idx") (.between .minus (.at (.name "ref_frame") (.name "refList")) (.name "LAST_FRAME"))),
    .assign (.name "xScale") .is (.between .over (.paren (.between .left (.at (.name "RefFrameWidth") (.name "refIdx")) (.name "REF_SCALE_SHIFT"))) (.name "FrameWidth")),
    .assign (.name "yScale") .is (.between .over (.paren (.between .left (.at (.name "RefFrameHeight") (.name "refIdx")) (.name "REF_SCALE_SHIFT"))) (.name "FrameHeight")),
    .assign (.name "baseX") .is (.between .right (.paren (.between .times (.name "x") (.name "xScale"))) (.name "REF_SCALE_SHIFT")),
    .assign (.name "baseY") .is (.between .right (.paren (.between .times (.name "y") (.name "yScale"))) (.name "REF_SCALE_SHIFT")),
    .assign (.name "lumaX") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.between .left (.name "x") (.name "subsampling_x")) (.name "x")),
    .assign (.name "lumaY") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.between .left (.name "y") (.name "subsampling_y")) (.name "y")),
    .assign (.name "fracX") .is (.between .bitAnd (.paren (.between .right (.paren (.between .times (.between .times (.num 16) (.name "lumaX")) (.name "xScale"))) (.name "REF_SCALE_SHIFT"))) (.name "SUBPEL_MASK")),
    .assign (.name "fracY") .is (.between .bitAnd (.paren (.between .right (.paren (.between .times (.between .times (.num 16) (.name "lumaY")) (.name "yScale"))) (.name "REF_SCALE_SHIFT"))) (.name "SUBPEL_MASK")),
    .assign (.name "dX") .is (.between .plus (.paren (.between .right (.paren (.between .times (.at (.name "clampedMv") (.num 1)) (.name "xScale"))) (.name "REF_SCALE_SHIFT"))) (.name "fracX")),
    .assign (.name "dY") .is (.between .plus (.paren (.between .right (.paren (.between .times (.at (.name "clampedMv") (.num 0)) (.name "yScale"))) (.name "REF_SCALE_SHIFT"))) (.name "fracY")),
    .assign (.name "stepX") .is (.between .right (.paren (.between .times (.num 16) (.name "xScale"))) (.name "REF_SCALE_SHIFT")),
    .assign (.name "stepY") .is (.between .right (.paren (.between .times (.num 16) (.name "yScale"))) (.name "REF_SCALE_SHIFT")),
    .assign (.name "startX") .is (.between .plus (.paren (.between .left (.name "baseX") (.name "SUBPEL_BITS"))) (.name "dX")),
    .assign (.name "startY") .is (.between .plus (.paren (.between .left (.name "baseY") (.name "SUBPEL_BITS"))) (.name "dY"))]

/-- Vp9 8.5.2.4, from its words. -/
def process_8_5_2_4 : Function where
  name := "process_8_5_2_4"
  «section» := "8.5.2.4"
  parameters := ["plane", "refList", "x", "y", "xStep", "yStep", "w", "h"]
  body := [
    .assign (.name "refIdx") .is (.at (.name "ref_frame_idx") (.between .minus (.at (.name "ref_frame") (.name "refList")) (.name "LAST_FRAME"))),
    .assign (.name "ref") .is (.at (.name "FrameStore") (.name "refIdx")),
    .branch (.between .eq (.name "plane") (.num 0))
      (.block [
        .assign (.name "subX") .is (.num 0),
        .assign (.name "subY") .is (.num 0)])
      (.block [
        .assign (.name "subX") .is (.name "subsampling_x"),
        .assign (.name "subY") .is (.name "subsampling_y")]),
    .assign (.name "lastX") .is (.between .minus (.paren (.between .right (.paren (.between .plus (.at (.name "RefFrameWidth") (.name "refIdx")) (.name "subX"))) (.name "subX"))) (.num 1)),
    .assign (.name "lastY") .is (.between .minus (.paren (.between .right (.paren (.between .plus (.at (.name "RefFrameHeight") (.name "refIdx")) (.name "subY"))) (.name "subY"))) (.num 1)),
    .assign (.name "intermediateHeight") .is (.between .plus (.paren (.between .right (.paren (.between .plus (.between .times (.paren (.between .minus (.name "h") (.num 1))) (.name "yStep")) (.num 15))) (.num 4))) (.num 8)),
    .forLoop (.assign (.name "r") .is (.num 0)) (.between .lt (.name "r") (.name "intermediateHeight")) (.step (.after (.name "r") true))
      (.block [
        .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.name "w")) (.step (.after (.name "c") true))
          (.block [
            .assign (.name "s") .is (.num 0),
            .assign (.name "p") .is (.between .plus (.name "x") (.between .times (.name "xStep") (.name "c"))),
            .forLoop (.assign (.name "t") .is (.num 0)) (.between .lt (.name "t") (.num 8)) (.step (.after (.name "t") true))
              (.assign (.name "s") .plus (.between .times (.at (.at (.at (.name "subpel_filters") (.name "interp_filter")) (.between .bitAnd (.name "p") (.num 15))) (.name "t")) (.at (.at (.at (.name "ref") (.name "plane")) (.call "Clip3" [.num 0, .name "lastY", .between .minus (.between .plus (.paren (.between .right (.name "y") (.num 4))) (.name "r")) (.num 3)])) (.call "Clip3" [.num 0, .name "lastX", .between .minus (.between .plus (.paren (.between .right (.name "p") (.num 4))) (.name "t")) (.num 3)])))),
            .assign (.at (.at (.name "intermediate") (.name "r")) (.name "c")) .is (.call "Clip1" [.call "Round2" [.name "s", .num 7]])])]),
    .forLoop (.assign (.name "r") .is (.num 0)) (.between .lt (.name "r") (.name "h")) (.step (.after (.name "r") true))
      (.block [
        .forLoop (.assign (.name "c") .is (.num 0)) (.between .lt (.name "c") (.name "w")) (.step (.after (.name "c") true))
          (.block [
            .assign (.name "s") .is (.num 0),
            .assign (.name "p") .is (.between .plus (.paren (.between .bitAnd (.name "y") (.num 15))) (.between .times (.name "yStep") (.name "r"))),
            .forLoop (.assign (.name "t") .is (.num 0)) (.between .lt (.name "t") (.num 8)) (.step (.after (.name "t") true))
              (.assign (.name "s") .plus (.between .times (.at (.at (.at (.name "subpel_filters") (.name "interp_filter")) (.between .bitAnd (.name "p") (.num 15))) (.name "t")) (.at (.at (.name "intermediate") (.between .plus (.paren (.between .right (.name "p") (.num 4))) (.name "t"))) (.name "c")))),
            .assign (.at (.at (.name "pred") (.name "r")) (.name "c")) .is (.call "Clip1" [.call "Round2" [.name "s", .num 7]])])])]

end Codecs.Vp9
