-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.16 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.16. -/
def Upscale_Filter : Table where
  name := "Upscale_Filter"
  «section» := "7.16"
  sizes := [.name "SUPERRES_FILTER_SHIFTS", .name "SUPERRES_FILTER_TAPS"]
  values := .numbers [64, 8] 8 (-20) [
    0x14160e23900b171314160f21910c16131415101f910d16141415111c920e16141415111a93101514141512189311151414141316941314141414141494141414,
    0x1318083786041913131809348804191313180a328905181313170b308a06181313170b2d8c07181313170c2a8d08181313170d288e09171313160e268f0a1713,
    0x131a034c77001a13131a044979001a13131904477b011a13131905447d011a13131906417f011a131319063f810219131319073c830219131318083a84031913,
    0x131b006065001b12121b005e68001b12131a015b6a001b12131a01596c001b12131a01566f001b12121a025471001b12131a025173001a13131a034e75001a13,
    0x131a007351021a13121b007154021a12121b006f56011a13121b006c59011a13121b006a5b011a13121b00685e001b12121b006560001b13121b006363001b12,
    0x131902833c071913131902813f061913131a017f41061913131a017d44051913131a017b47041913131a007949041a13131a00774c031a13131a00754e031a13,
    0x1317098e280d17131318088d2a0c17131318078c2d0b17131318068a300b171313180589320a181313190488340918131319048637081813131903843a081813,
    0x14141394161314141415119318121514141510931a11151414160e921c11151414160d911f10151413160c91210f161413170b90230e161413170a8f260e1613]

/-- Av1 7.16, from its words. -/
def process_7_16 : Function where
  name := "process_7_16"
  «section» := "7.16"
  parameters := ["inputFrame"]
  body := [
    .branch (.between .eq (.name "use_superres") (.num 0))
      (.block [
        .give (some (.name "inputFrame"))]) .skip,
    .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.name "NumPlanes")) (.step (.after (.name "plane") true))
      (.block [
        .branch (.between .gt (.name "plane") (.num 0))
          (.block [
            .assign (.name "subX") .is (.name "subsampling_x"),
            .assign (.name "subY") .is (.name "subsampling_y")])
          (.block [
            .assign (.name "subX") .is (.num 0),
            .assign (.name "subY") .is (.num 0)]),
        .assign (.name "downscaledPlaneW") .is (.call "Round2" [.name "FrameWidth", .name "subX"]),
        .assign (.name "upscaledPlaneW") .is (.call "Round2" [.name "UpscaledWidth", .name "subX"]),
        .assign (.name "planeH") .is (.call "Round2" [.name "FrameHeight", .name "subY"]),
        .assign (.name "stepX") .is (.between .over (.paren (.between .plus (.paren (.between .left (.name "downscaledPlaneW") (.name "SUPERRES_SCALE_BITS"))) (.paren (.between .over (.name "upscaledPlaneW") (.num 2))))) (.name "upscaledPlaneW")),
        .assign (.name "err") .is (.between .minus (.paren (.between .times (.name "upscaledPlaneW") (.name "stepX"))) (.paren (.between .left (.name "downscaledPlaneW") (.name "SUPERRES_SCALE_BITS")))),
        .assign (.name "initialSubpelX") .is (.between .minus (.between .plus (.between .over (.paren (.between .plus (.before .minus (.paren (.between .left (.paren (.between .minus (.name "upscaledPlaneW") (.name "downscaledPlaneW"))) (.paren (.between .minus (.name "SUPERRES_SCALE_BITS") (.num 1)))))) (.between .over (.name "upscaledPlaneW") (.num 2)))) (.name "upscaledPlaneW")) (.paren (.between .left (.num 1) (.paren (.between .minus (.name "SUPERRES_EXTRA_BITS") (.num 1)))))) (.between .over (.name "err") (.num 2))),
        .assign (.name "initialSubpelX") .bitAnd (.name "SUPERRES_SCALE_MASK"),
        .assign (.name "miW") .is (.between .right (.name "MiCols") (.name "subX")),
        .assign (.name "minX") .is (.num 0),
        .assign (.name "maxX") .is (.between .minus (.between .times (.name "miW") (.name "MI_SIZE")) (.num 1)),
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "planeH")) (.step (.after (.name "y") true))
          (.block [
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "upscaledPlaneW")) (.step (.after (.name "x") true))
              (.block [
                .assign (.name "srcX") .is (.between .plus (.between .plus (.before .minus (.paren (.between .left (.num 1) (.name "SUPERRES_SCALE_BITS")))) (.name "initialSubpelX")) (.between .times (.name "x") (.name "stepX"))),
                .assign (.name "srcXPx") .is (.paren (.between .right (.name "srcX") (.name "SUPERRES_SCALE_BITS"))),
                .assign (.name "srcXSubpel") .is (.between .right (.paren (.between .bitAnd (.name "srcX") (.name "SUPERRES_SCALE_MASK"))) (.name "SUPERRES_EXTRA_BITS")),
                .assign (.name "sum") .is (.num 0),
                .forLoop (.assign (.name "k") .is (.num 0)) (.between .lt (.name "k") (.name "SUPERRES_FILTER_TAPS")) (.step (.after (.name "k") true))
                  (.block [
                    .assign (.name "sampleX") .is (.call "Clip3" [.name "minX", .name "maxX", .between .plus (.name "srcXPx") (.paren (.between .minus (.name "k") (.name "SUPERRES_FILTER_OFFSET")))]),
                    .assign (.name "px") .is (.at (.at (.at (.name "inputFrame") (.name "plane")) (.name "y")) (.name "sampleX")),
                    .assign (.name "sum") .plus (.between .times (.name "px") (.at (.at (.name "Upscale_Filter") (.name "srcXSubpel")) (.name "k")))]),
                .assign (.at (.at (.at (.name "outputFrame") (.name "plane")) (.name "y")) (.name "x")) .is (.call "Clip1" [.call "Round2" [.name "sum", .name "FILTER_BITS"]])])])]),
    .give (some (.name "outputFrame"))]

end Codecs.Av1
