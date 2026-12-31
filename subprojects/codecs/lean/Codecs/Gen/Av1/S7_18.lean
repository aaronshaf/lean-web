-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.18 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.18.3.2. -/
def get_random_number : Function where
  name := "get_random_number"
  «section» := "7.18.3.2"
  parameters := ["bits"]
  body := [
    .assign (.name "r") .is (.name "RandomRegister"),
    .assign (.name "bit") .is (.between .bitAnd (.paren (.between .bitXor (.between .bitXor (.between .bitXor (.paren (.between .right (.name "r") (.num 0))) (.paren (.between .right (.name "r") (.num 1)))) (.paren (.between .right (.name "r") (.num 3)))) (.paren (.between .right (.name "r") (.num 12))))) (.num 1)),
    .assign (.name "r") .is (.between .bitOr (.paren (.between .right (.name "r") (.num 1))) (.paren (.between .left (.name "bit") (.num 15)))),
    .assign (.name "result") .is (.between .bitAnd (.paren (.between .right (.name "r") (.paren (.between .minus (.num 16) (.name "bits"))))) (.paren (.between .minus (.paren (.between .left (.num 1) (.name "bits"))) (.num 1)))),
    .assign (.name "RandomRegister") .is (.name "r"),
    .give (some (.name "result"))]

/-- Av1 7.18.3.4. -/
def get_x : Function where
  name := "get_x"
  «section» := "7.18.3.4"
  parameters := ["plane", "i"]
  body := [
    .branch (.between .or (.between .eq (.name "plane") (.num 0)) (.name "chroma_scaling_from_luma"))
      (.give (some (.at (.name "point_y_value") (.name "i"))))
      (.branch (.between .eq (.name "plane") (.num 1))
        (.give (some (.at (.name "point_cb_value") (.name "i"))))
        (.give (some (.at (.name "point_cr_value") (.name "i")))))]

/-- Av1 7.18.3.4. -/
def get_y : Function where
  name := "get_y"
  «section» := "7.18.3.4"
  parameters := ["plane", "i"]
  body := [
    .branch (.between .or (.between .eq (.name "plane") (.num 0)) (.name "chroma_scaling_from_luma"))
      (.give (some (.at (.name "point_y_scaling") (.name "i"))))
      (.branch (.between .eq (.name "plane") (.num 1))
        (.give (some (.at (.name "point_cb_scaling") (.name "i"))))
        (.give (some (.at (.name "point_cr_scaling") (.name "i")))))]

/-- Av1 7.18.3.5. -/
def scale_lut : Function where
  name := "scale_lut"
  «section» := "7.18.3.5"
  parameters := ["plane", "index"]
  body := [
    .assign (.name "shift") .is (.between .minus (.name "BitDepth") (.num 8)),
    .assign (.name "x") .is (.between .right (.name "index") (.name "shift")),
    .assign (.name "rem") .is (.between .minus (.name "index") (.paren (.between .left (.name "x") (.name "shift")))),
    .branch (.between .or (.between .eq (.name "BitDepth") (.num 8)) (.between .eq (.name "x") (.num 255)))
      (.block [
        .give (some (.at (.at (.name "ScalingLut") (.name "plane")) (.name "x")))])
      (.block [
        .assign (.name "start") .is (.at (.at (.name "ScalingLut") (.name "plane")) (.name "x")),
        .assign (.name "end") .is (.at (.at (.name "ScalingLut") (.name "plane")) (.between .plus (.name "x") (.num 1))),
        .give (some (.between .plus (.name "start") (.call "Round2" [.between .times (.paren (.between .minus (.name "end") (.name "start"))) (.name "rem"), .name "shift"])))])]

/-- Av1 7.18.1, from its words. -/
def process_7_18_1 : Function where
  name := "process_7_18_1"
  «section» := "7.18.1"
  parameters := []
  body := [
    .invoke "process_7_18_2" [] [{ name := some "w", to := .name "w", merged := false }, { name := some "h", to := .name "h", merged := false }, { name := some "subX", to := .name "subX", merged := false }, { name := some "subY", to := .name "subY", merged := false }],
    .branch (.between .and (.between .eq (.name "film_grain_params_present") (.num 1)) (.between .eq (.name "apply_grain") (.num 1)))
      (.block [
        .invoke "process_7_18_3_1" [.name "w", .name "h", .name "subX", .name "subY"] []]) .skip,
    .step (.call "show" [.name "w", .name "h", .name "subX", .name "subY", .name "BitDepth", .name "mono_chrome", .name "OperatingPointIdc", .choice (.name "obu_extension_flag") (.name "temporal_id") (.num 0), .choice (.name "obu_extension_flag") (.name "spatial_id") (.num 0), .name "color_primaries", .name "transfer_characteristics", .name "matrix_coefficients", .name "color_range", .name "chroma_sample_position", .name "OutY", .name "OutU", .name "OutV"])]

/-- Av1 7.18.2, from its words. -/
def process_7_18_2 : Function where
  name := "process_7_18_2"
  «section» := "7.18.2"
  parameters := []
  body := [
    .branch (.between .eq (.name "show_existing_frame") (.num 1))
      (.block [
        .assign (.name "w") .is (.at (.name "RefUpscaledWidth") (.name "frame_to_show_map_idx")),
        .assign (.name "h") .is (.at (.name "RefFrameHeight") (.name "frame_to_show_map_idx")),
        .assign (.name "subX") .is (.at (.name "RefSubsamplingX") (.name "frame_to_show_map_idx")),
        .assign (.name "subY") .is (.at (.name "RefSubsamplingY") (.name "frame_to_show_map_idx")),
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "x") true))
          (.block [
            .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "y") true))
              (.block [
                .assign (.at (.at (.name "OutY") (.name "y")) (.name "x")) .is (.at (.at (.at (.at (.name "FrameStore") (.name "frame_to_show_map_idx")) (.num 0)) (.name "y")) (.name "x"))])]),
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "w") (.name "subX"))) (.name "subX"))) (.num 1))) (.step (.after (.name "x") true))
          (.block [
            .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "h") (.name "subY"))) (.name "subY"))) (.num 1))) (.step (.after (.name "y") true))
              (.block [
                .assign (.at (.at (.name "OutU") (.name "y")) (.name "x")) .is (.at (.at (.at (.at (.name "FrameStore") (.name "frame_to_show_map_idx")) (.num 1)) (.name "y")) (.name "x"))])]),
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "w") (.name "subX"))) (.name "subX"))) (.num 1))) (.step (.after (.name "x") true))
          (.block [
            .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "h") (.name "subY"))) (.name "subY"))) (.num 1))) (.step (.after (.name "y") true))
              (.block [
                .assign (.at (.at (.name "OutV") (.name "y")) (.name "x")) .is (.at (.at (.at (.at (.name "FrameStore") (.name "frame_to_show_map_idx")) (.num 2)) (.name "y")) (.name "x"))])]),
        .assign (.name "BitDepth") .is (.at (.name "RefBitDepth") (.name "frame_to_show_map_idx"))])
      (.block [
        .assign (.name "w") .is (.name "UpscaledWidth"),
        .assign (.name "h") .is (.name "FrameHeight"),
        .assign (.name "subX") .is (.name "subsampling_x"),
        .assign (.name "subY") .is (.name "subsampling_y"),
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "w") (.num 1))) (.step (.after (.name "x") true))
          (.block [
            .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.name "h") (.num 1))) (.step (.after (.name "y") true))
              (.block [
                .assign (.at (.at (.name "OutY") (.name "y")) (.name "x")) .is (.at (.at (.at (.name "LrFrame") (.num 0)) (.name "y")) (.name "x"))])]),
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "w") (.name "subX"))) (.name "subX"))) (.num 1))) (.step (.after (.name "x") true))
          (.block [
            .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "h") (.name "subY"))) (.name "subY"))) (.num 1))) (.step (.after (.name "y") true))
              (.block [
                .assign (.at (.at (.name "OutU") (.name "y")) (.name "x")) .is (.at (.at (.at (.name "LrFrame") (.num 1)) (.name "y")) (.name "x"))])]),
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "w") (.name "subX"))) (.name "subX"))) (.num 1))) (.step (.after (.name "x") true))
          (.block [
            .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "h") (.name "subY"))) (.name "subY"))) (.num 1))) (.step (.after (.name "y") true))
              (.block [
                .assign (.at (.at (.name "OutV") (.name "y")) (.name "x")) .is (.at (.at (.at (.name "LrFrame") (.num 2)) (.name "y")) (.name "x"))])])])]

/-- Av1 7.18.3.1, from its words. -/
def process_7_18_3_1 : Function where
  name := "process_7_18_3_1"
  «section» := "7.18.3.1"
  parameters := ["w", "h", "subX", "subY"]
  body := [
    .assign (.name "RandomRegister") .is (.name "grain_seed"),
    .assign (.name "GrainCenter") .is (.between .left (.num 128) (.paren (.between .minus (.name "BitDepth") (.num 8)))),
    .assign (.name "GrainMin") .is (.before .minus (.name "GrainCenter")),
    .assign (.name "GrainMax") .is (.between .minus (.between .minus (.paren (.between .left (.num 256) (.paren (.between .minus (.name "BitDepth") (.num 8))))) (.num 1)) (.name "GrainCenter")),
    .invoke "process_7_18_3_3" [] [],
    .invoke "process_7_18_3_4" [] [],
    .invoke "process_7_18_3_5" [.name "w", .name "h", .name "subX", .name "subY"] []]

/-- Av1 7.18.3.2, from its words. -/
def process_7_18_3_2 : Function where
  name := "process_7_18_3_2"
  «section» := "7.18.3.2"
  parameters := ["bits"]
  body := [
    .give (some (.call "get_random_number" [.name "bits"]))]

/-- Av1 7.18.3.3, from its words. -/
def process_7_18_3_3 : Function where
  name := "process_7_18_3_3"
  «section» := "7.18.3.3"
  parameters := []
  body := [
    .assign (.name "shift") .is (.between .plus (.between .minus (.num 12) (.name "BitDepth")) (.name "grain_scale_shift")),
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.num 73)) (.step (.after (.name "y") true))
      (.block [
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.num 82)) (.step (.after (.name "x") true))
          (.block [
            .branch (.between .gt (.name "num_y_points") (.num 0))
              (.block [
                .assign (.name "g") .is (.at (.name "Gaussian_Sequence") (.call "get_random_number" [.num 11]))])
              (.block [
                .assign (.name "g") .is (.num 0)]),
            .assign (.at (.at (.name "LumaGrain") (.name "y")) (.name "x")) .is (.call "Round2" [.name "g", .name "shift"])])]),
    .assign (.name "shift") .is (.between .plus (.name "ar_coeff_shift_minus_6") (.num 6)),
    .forLoop (.assign (.name "y") .is (.num 3)) (.between .lt (.name "y") (.num 73)) (.step (.after (.name "y") true))
      (.block [
        .forLoop (.assign (.name "x") .is (.num 3)) (.between .lt (.name "x") (.between .minus (.num 82) (.num 3))) (.step (.after (.name "x") true))
          (.block [
            .assign (.name "s") .is (.num 0),
            .assign (.name "pos") .is (.num 0),
            .forLoop (.assign (.name "deltaRow") .is (.before .minus (.name "ar_coeff_lag"))) (.between .le (.name "deltaRow") (.num 0)) (.step (.after (.name "deltaRow") true))
              (.block [
                .forLoop (.assign (.name "deltaCol") .is (.before .minus (.name "ar_coeff_lag"))) (.between .le (.name "deltaCol") (.name "ar_coeff_lag")) (.step (.after (.name "deltaCol") true))
                  (.block [
                    .branch (.between .and (.between .eq (.name "deltaRow") (.num 0)) (.between .eq (.name "deltaCol") (.num 0)))
                      (.leave) .skip,
                    .assign (.name "c") .is (.between .minus (.at (.name "ar_coeffs_y_plus_128") (.name "pos")) (.num 128)),
                    .assign (.name "s") .plus (.between .times (.at (.at (.name "LumaGrain") (.between .plus (.name "y") (.name "deltaRow"))) (.between .plus (.name "x") (.name "deltaCol"))) (.name "c")),
                    .step (.after (.name "pos") true)])]),
            .assign (.at (.at (.name "LumaGrain") (.name "y")) (.name "x")) .is (.call "Clip3" [.name "GrainMin", .name "GrainMax", .between .plus (.at (.at (.name "LumaGrain") (.name "y")) (.name "x")) (.call "Round2" [.name "s", .name "shift"])])])]),
    .branch (.between .eq (.name "mono_chrome") (.num 0))
      (.block [
        .assign (.name "chromaW") .is (.paren (.choice (.name "subsampling_x") (.num 44) (.num 82))),
        .assign (.name "chromaH") .is (.paren (.choice (.name "subsampling_y") (.num 38) (.num 73))),
        .assign (.name "shift") .is (.between .plus (.between .minus (.num 12) (.name "BitDepth")) (.name "grain_scale_shift")),
        .assign (.name "RandomRegister") .is (.between .bitXor (.name "grain_seed") (.num 46372)),
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "chromaH")) (.step (.after (.name "y") true))
          (.block [
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "chromaW")) (.step (.after (.name "x") true))
              (.block [
                .branch (.between .or (.between .gt (.name "num_cb_points") (.num 0)) (.name "chroma_scaling_from_luma"))
                  (.block [
                    .assign (.name "g") .is (.at (.name "Gaussian_Sequence") (.call "get_random_number" [.num 11]))])
                  (.block [
                    .assign (.name "g") .is (.num 0)]),
                .assign (.at (.at (.name "CbGrain") (.name "y")) (.name "x")) .is (.call "Round2" [.name "g", .name "shift"])])]),
        .assign (.name "RandomRegister") .is (.between .bitXor (.name "grain_seed") (.num 18904)),
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "chromaH")) (.step (.after (.name "y") true))
          (.block [
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "chromaW")) (.step (.after (.name "x") true))
              (.block [
                .branch (.between .or (.between .gt (.name "num_cr_points") (.num 0)) (.name "chroma_scaling_from_luma"))
                  (.block [
                    .assign (.name "g") .is (.at (.name "Gaussian_Sequence") (.call "get_random_number" [.num 11]))])
                  (.block [
                    .assign (.name "g") .is (.num 0)]),
                .assign (.at (.at (.name "CrGrain") (.name "y")) (.name "x")) .is (.call "Round2" [.name "g", .name "shift"])])]),
        .assign (.name "shift") .is (.between .plus (.name "ar_coeff_shift_minus_6") (.num 6)),
        .forLoop (.assign (.name "y") .is (.num 3)) (.between .lt (.name "y") (.name "chromaH")) (.step (.after (.name "y") true))
          (.block [
            .forLoop (.assign (.name "x") .is (.num 3)) (.between .lt (.name "x") (.between .minus (.name "chromaW") (.num 3))) (.step (.after (.name "x") true))
              (.block [
                .assign (.name "s0") .is (.num 0),
                .assign (.name "s1") .is (.num 0),
                .assign (.name "pos") .is (.num 0),
                .forLoop (.assign (.name "deltaRow") .is (.before .minus (.name "ar_coeff_lag"))) (.between .le (.name "deltaRow") (.num 0)) (.step (.after (.name "deltaRow") true))
                  (.block [
                    .forLoop (.assign (.name "deltaCol") .is (.before .minus (.name "ar_coeff_lag"))) (.between .le (.name "deltaCol") (.name "ar_coeff_lag")) (.step (.after (.name "deltaCol") true))
                      (.block [
                        .assign (.name "c0") .is (.between .minus (.at (.name "ar_coeffs_cb_plus_128") (.name "pos")) (.num 128)),
                        .assign (.name "c1") .is (.between .minus (.at (.name "ar_coeffs_cr_plus_128") (.name "pos")) (.num 128)),
                        .branch (.between .and (.between .eq (.name "deltaRow") (.num 0)) (.between .eq (.name "deltaCol") (.num 0)))
                          (.block [
                            .branch (.between .gt (.name "num_y_points") (.num 0))
                              (.block [
                                .assign (.name "luma") .is (.num 0),
                                .assign (.name "lumaX") .is (.between .plus (.paren (.between .left (.paren (.between .minus (.name "x") (.num 3))) (.name "subsampling_x"))) (.num 3)),
                                .assign (.name "lumaY") .is (.between .plus (.paren (.between .left (.paren (.between .minus (.name "y") (.num 3))) (.name "subsampling_y"))) (.num 3)),
                                .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.name "subsampling_y")) (.step (.after (.name "i") true))
                                  (.forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.name "subsampling_x")) (.step (.after (.name "j") true))
                                    (.assign (.name "luma") .plus (.at (.at (.name "LumaGrain") (.between .plus (.name "lumaY") (.name "i"))) (.between .plus (.name "lumaX") (.name "j"))))),
                                .assign (.name "luma") .is (.call "Round2" [.name "luma", .between .plus (.name "subsampling_x") (.name "subsampling_y")]),
                                .assign (.name "s0") .plus (.between .times (.name "luma") (.name "c0")),
                                .assign (.name "s1") .plus (.between .times (.name "luma") (.name "c1"))]) .skip,
                            .leave]) .skip,
                        .assign (.name "s0") .plus (.between .times (.at (.at (.name "CbGrain") (.between .plus (.name "y") (.name "deltaRow"))) (.between .plus (.name "x") (.name "deltaCol"))) (.name "c0")),
                        .assign (.name "s1") .plus (.between .times (.at (.at (.name "CrGrain") (.between .plus (.name "y") (.name "deltaRow"))) (.between .plus (.name "x") (.name "deltaCol"))) (.name "c1")),
                        .step (.after (.name "pos") true)])]),
                .assign (.at (.at (.name "CbGrain") (.name "y")) (.name "x")) .is (.call "Clip3" [.name "GrainMin", .name "GrainMax", .between .plus (.at (.at (.name "CbGrain") (.name "y")) (.name "x")) (.call "Round2" [.name "s0", .name "shift"])]),
                .assign (.at (.at (.name "CrGrain") (.name "y")) (.name "x")) .is (.call "Clip3" [.name "GrainMin", .name "GrainMax", .between .plus (.at (.at (.name "CrGrain") (.name "y")) (.name "x")) (.call "Round2" [.name "s1", .name "shift"])])])])]) .skip]

/-- Av1 7.18.3.4, from its words. -/
def process_7_18_3_4 : Function where
  name := "process_7_18_3_4"
  «section» := "7.18.3.4"
  parameters := []
  body := [
    .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.name "NumPlanes")) (.step (.after (.name "plane") true))
      (.block [
        .branch (.between .or (.between .eq (.name "plane") (.num 0)) (.name "chroma_scaling_from_luma"))
          (.assign (.name "numPoints") .is (.name "num_y_points"))
          (.branch (.between .eq (.name "plane") (.num 1))
            (.assign (.name "numPoints") .is (.name "num_cb_points"))
            (.assign (.name "numPoints") .is (.name "num_cr_points"))),
        .branch (.between .eq (.name "numPoints") (.num 0))
          (.block [
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.num 256)) (.step (.after (.name "x") true))
              (.block [
                .assign (.at (.at (.name "ScalingLut") (.name "plane")) (.name "x")) .is (.num 0)])])
          (.block [
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.call "get_x" [.name "plane", .num 0])) (.step (.after (.name "x") true))
              (.block [
                .assign (.at (.at (.name "ScalingLut") (.name "plane")) (.name "x")) .is (.call "get_y" [.name "plane", .num 0])]),
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .minus (.name "numPoints") (.num 1))) (.step (.after (.name "i") true))
              (.block [
                .assign (.name "deltaY") .is (.between .minus (.call "get_y" [.name "plane", .between .plus (.name "i") (.num 1)]) (.call "get_y" [.name "plane", .name "i"])),
                .assign (.name "deltaX") .is (.between .minus (.call "get_x" [.name "plane", .between .plus (.name "i") (.num 1)]) (.call "get_x" [.name "plane", .name "i"])),
                .assign (.name "delta") .is (.between .times (.name "deltaY") (.paren (.between .over (.paren (.between .plus (.num 65536) (.paren (.between .right (.name "deltaX") (.num 1))))) (.name "deltaX")))),
                .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "deltaX")) (.step (.after (.name "x") true))
                  (.block [
                    .assign (.name "v") .is (.between .plus (.call "get_y" [.name "plane", .name "i"]) (.paren (.between .right (.paren (.between .plus (.between .times (.name "x") (.name "delta")) (.num 32768))) (.num 16)))),
                    .assign (.at (.at (.name "ScalingLut") (.name "plane")) (.between .plus (.call "get_x" [.name "plane", .name "i"]) (.name "x"))) .is (.name "v")])]),
            .forLoop (.assign (.name "x") .is (.call "get_x" [.name "plane", .between .minus (.name "numPoints") (.num 1)])) (.between .lt (.name "x") (.num 256)) (.step (.after (.name "x") true))
              (.block [
                .assign (.at (.at (.name "ScalingLut") (.name "plane")) (.name "x")) .is (.call "get_y" [.name "plane", .between .minus (.name "numPoints") (.num 1)])])])])]

/-- Av1 7.18.3.5, from its words. -/
def process_7_18_3_5 : Function where
  name := "process_7_18_3_5"
  «section» := "7.18.3.5"
  parameters := ["w", "h", "subX", "subY"]
  body := [
    .assign (.name "lumaNum") .is (.num 0),
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.between .over (.paren (.between .plus (.name "h") (.num 1))) (.num 2))) (.assign (.name "y") .plus (.num 16))
      (.block [
        .assign (.name "RandomRegister") .is (.name "grain_seed"),
        .assign (.name "RandomRegister") .bitXor (.between .left (.paren (.between .bitAnd (.paren (.between .plus (.between .times (.name "lumaNum") (.num 37)) (.num 178))) (.num 255))) (.num 8)),
        .assign (.name "RandomRegister") .bitXor (.paren (.between .bitAnd (.paren (.between .plus (.between .times (.name "lumaNum") (.num 173)) (.num 105))) (.num 255))),
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.between .over (.paren (.between .plus (.name "w") (.num 1))) (.num 2))) (.assign (.name "x") .plus (.num 16))
          (.block [
            .assign (.name "rand") .is (.call "get_random_number" [.num 8]),
            .assign (.name "offsetX") .is (.between .right (.name "rand") (.num 4)),
            .assign (.name "offsetY") .is (.between .bitAnd (.name "rand") (.num 15)),
            .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.name "NumPlanes")) (.step (.after (.name "plane") true))
              (.block [
                .assign (.name "planeSubX") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subX") (.num 0)),
                .assign (.name "planeSubY") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subY") (.num 0)),
                .assign (.name "planeOffsetX") .is (.choice (.name "planeSubX") (.between .plus (.num 6) (.name "offsetX")) (.between .plus (.num 9) (.between .times (.name "offsetX") (.num 2)))),
                .assign (.name "planeOffsetY") .is (.choice (.name "planeSubY") (.between .plus (.num 6) (.name "offsetY")) (.between .plus (.num 9) (.between .times (.name "offsetY") (.num 2)))),
                .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .right (.num 34) (.name "planeSubY"))) (.step (.after (.name "i") true))
                  (.block [
                    .forLoop (.assign (.name "j") .is (.num 0)) (.between .lt (.name "j") (.between .right (.num 34) (.name "planeSubX"))) (.step (.after (.name "j") true))
                      (.block [
                        .branch (.between .eq (.name "plane") (.num 0))
                          (.assign (.name "g") .is (.at (.at (.name "LumaGrain") (.between .plus (.name "planeOffsetY") (.name "i"))) (.between .plus (.name "planeOffsetX") (.name "j"))))
                          (.branch (.between .eq (.name "plane") (.num 1))
                            (.assign (.name "g") .is (.at (.at (.name "CbGrain") (.between .plus (.name "planeOffsetY") (.name "i"))) (.between .plus (.name "planeOffsetX") (.name "j"))))
                            (.assign (.name "g") .is (.at (.at (.name "CrGrain") (.between .plus (.name "planeOffsetY") (.name "i"))) (.between .plus (.name "planeOffsetX") (.name "j"))))),
                        .branch (.between .eq (.name "planeSubX") (.num 0))
                          (.block [
                            .branch (.between .and (.between .and (.between .lt (.name "j") (.num 2)) (.name "overlap_flag")) (.between .gt (.name "x") (.num 0)))
                              (.block [
                                .assign (.name "old") .is (.at (.at (.at (.at (.name "noiseStripe") (.name "lumaNum")) (.name "plane")) (.name "i")) (.between .plus (.between .times (.name "x") (.num 2)) (.name "j"))),
                                .branch (.between .eq (.name "j") (.num 0))
                                  (.block [
                                    .assign (.name "g") .is (.between .plus (.between .times (.name "old") (.num 27)) (.between .times (.name "g") (.num 17)))])
                                  (.block [
                                    .assign (.name "g") .is (.between .plus (.between .times (.name "old") (.num 17)) (.between .times (.name "g") (.num 27)))]),
                                .assign (.name "g") .is (.call "Clip3" [.name "GrainMin", .name "GrainMax", .call "Round2" [.name "g", .num 5]])]) .skip,
                            .assign (.at (.at (.at (.at (.name "noiseStripe") (.name "lumaNum")) (.name "plane")) (.name "i")) (.between .plus (.between .times (.name "x") (.num 2)) (.name "j"))) .is (.name "g")])
                          (.block [
                            .branch (.between .and (.between .and (.between .eq (.name "j") (.num 0)) (.name "overlap_flag")) (.between .gt (.name "x") (.num 0)))
                              (.block [
                                .assign (.name "old") .is (.at (.at (.at (.at (.name "noiseStripe") (.name "lumaNum")) (.name "plane")) (.name "i")) (.between .plus (.name "x") (.name "j"))),
                                .assign (.name "g") .is (.between .plus (.between .times (.name "old") (.num 23)) (.between .times (.name "g") (.num 22))),
                                .assign (.name "g") .is (.call "Clip3" [.name "GrainMin", .name "GrainMax", .call "Round2" [.name "g", .num 5]])]) .skip,
                            .assign (.at (.at (.at (.at (.name "noiseStripe") (.name "lumaNum")) (.name "plane")) (.name "i")) (.between .plus (.name "x") (.name "j"))) .is (.name "g")])])])])]),
        .step (.after (.name "lumaNum") true)]),
    .forLoop (.assign (.name "plane") .is (.num 0)) (.between .lt (.name "plane") (.name "NumPlanes")) (.step (.after (.name "plane") true))
      (.block [
        .assign (.name "planeSubX") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subX") (.num 0)),
        .assign (.name "planeSubY") .is (.choice (.paren (.between .gt (.name "plane") (.num 0))) (.name "subY") (.num 0)),
        .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.paren (.between .right (.paren (.between .plus (.name "h") (.name "planeSubY"))) (.name "planeSubY")))) (.step (.after (.name "y") true))
          (.block [
            .assign (.name "lumaNum") .is (.between .right (.name "y") (.paren (.between .minus (.num 5) (.name "planeSubY")))),
            .assign (.name "i") .is (.between .minus (.name "y") (.paren (.between .left (.name "lumaNum") (.paren (.between .minus (.num 5) (.name "planeSubY")))))),
            .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.paren (.between .right (.paren (.between .plus (.name "w") (.name "planeSubX"))) (.name "planeSubX")))) (.step (.after (.name "x") true))
              (.block [
                .assign (.name "g") .is (.at (.at (.at (.at (.name "noiseStripe") (.name "lumaNum")) (.name "plane")) (.name "i")) (.name "x")),
                .branch (.between .eq (.name "planeSubY") (.num 0))
                  (.block [
                    .branch (.between .and (.between .and (.between .lt (.name "i") (.num 2)) (.between .gt (.name "lumaNum") (.num 0))) (.name "overlap_flag"))
                      (.block [
                        .assign (.name "old") .is (.at (.at (.at (.at (.name "noiseStripe") (.between .minus (.name "lumaNum") (.num 1))) (.name "plane")) (.between .plus (.name "i") (.num 32))) (.name "x")),
                        .branch (.between .eq (.name "i") (.num 0))
                          (.block [
                            .assign (.name "g") .is (.between .plus (.between .times (.name "old") (.num 27)) (.between .times (.name "g") (.num 17)))])
                          (.block [
                            .assign (.name "g") .is (.between .plus (.between .times (.name "old") (.num 17)) (.between .times (.name "g") (.num 27)))]),
                        .assign (.name "g") .is (.call "Clip3" [.name "GrainMin", .name "GrainMax", .call "Round2" [.name "g", .num 5]])]) .skip])
                  (.block [
                    .branch (.between .and (.between .and (.between .lt (.name "i") (.num 1)) (.between .gt (.name "lumaNum") (.num 0))) (.name "overlap_flag"))
                      (.block [
                        .assign (.name "old") .is (.at (.at (.at (.at (.name "noiseStripe") (.between .minus (.name "lumaNum") (.num 1))) (.name "plane")) (.between .plus (.name "i") (.num 16))) (.name "x")),
                        .assign (.name "g") .is (.between .plus (.between .times (.name "old") (.num 23)) (.between .times (.name "g") (.num 22))),
                        .assign (.name "g") .is (.call "Clip3" [.name "GrainMin", .name "GrainMax", .call "Round2" [.name "g", .num 5]])]) .skip]),
                .assign (.at (.at (.at (.name "noiseImage") (.name "plane")) (.name "y")) (.name "x")) .is (.name "g")])])]),
    .branch (.name "clip_to_restricted_range")
      (.block [
        .assign (.name "minValue") .is (.between .left (.num 16) (.paren (.between .minus (.name "BitDepth") (.num 8)))),
        .assign (.name "maxLuma") .is (.between .left (.num 235) (.paren (.between .minus (.name "BitDepth") (.num 8)))),
        .branch (.between .eq (.name "matrix_coefficients") (.name "MC_IDENTITY"))
          (.assign (.name "maxChroma") .is (.name "maxLuma"))
          (.assign (.name "maxChroma") .is (.between .left (.num 240) (.paren (.between .minus (.name "BitDepth") (.num 8)))))])
      (.block [
        .assign (.name "minValue") .is (.num 0),
        .assign (.name "maxLuma") .is (.between .minus (.paren (.between .left (.num 256) (.paren (.between .minus (.name "BitDepth") (.num 8))))) (.num 1)),
        .assign (.name "maxChroma") .is (.name "maxLuma")]),
    .assign (.name "ScalingShift") .is (.between .plus (.name "grain_scaling_minus_8") (.num 8)),
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.paren (.between .right (.paren (.between .plus (.name "h") (.name "subY"))) (.name "subY")))) (.step (.after (.name "y") true))
      (.block [
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.paren (.between .right (.paren (.between .plus (.name "w") (.name "subX"))) (.name "subX")))) (.step (.after (.name "x") true))
          (.block [
            .assign (.name "lumaX") .is (.between .left (.name "x") (.name "subX")),
            .assign (.name "lumaY") .is (.between .left (.name "y") (.name "subY")),
            .assign (.name "lumaNextX") .is (.call "Min" [.between .plus (.name "lumaX") (.num 1), .between .minus (.name "w") (.num 1)]),
            .branch (.name "subX")
              (.assign (.name "averageLuma") .is (.call "Round2" [.between .plus (.at (.at (.name "OutY") (.name "lumaY")) (.name "lumaX")) (.at (.at (.name "OutY") (.name "lumaY")) (.name "lumaNextX")), .num 1]))
              (.assign (.name "averageLuma") .is (.at (.at (.name "OutY") (.name "lumaY")) (.name "lumaX"))),
            .branch (.between .or (.between .gt (.name "num_cb_points") (.num 0)) (.name "chroma_scaling_from_luma"))
              (.block [
                .assign (.name "orig") .is (.at (.at (.name "OutU") (.name "y")) (.name "x")),
                .branch (.name "chroma_scaling_from_luma")
                  (.block [
                    .assign (.name "merged") .is (.name "averageLuma")])
                  (.block [
                    .assign (.name "combined") .is (.between .plus (.between .times (.name "averageLuma") (.paren (.between .minus (.name "cb_luma_mult") (.num 128)))) (.between .times (.name "orig") (.paren (.between .minus (.name "cb_mult") (.num 128))))),
                    .assign (.name "merged") .is (.call "Clip1" [.between .plus (.paren (.between .right (.name "combined") (.num 6))) (.paren (.between .left (.paren (.between .minus (.name "cb_offset") (.num 256))) (.paren (.between .minus (.name "BitDepth") (.num 8)))))])]),
                .assign (.name "noise") .is (.at (.at (.at (.name "noiseImage") (.num 1)) (.name "y")) (.name "x")),
                .assign (.name "noise") .is (.call "Round2" [.between .times (.call "scale_lut" [.num 1, .name "merged"]) (.name "noise"), .name "ScalingShift"]),
                .assign (.at (.at (.name "OutU") (.name "y")) (.name "x")) .is (.call "Clip3" [.name "minValue", .name "maxChroma", .between .plus (.name "orig") (.name "noise")])]) .skip,
            .branch (.between .or (.between .gt (.name "num_cr_points") (.num 0)) (.name "chroma_scaling_from_luma"))
              (.block [
                .assign (.name "orig") .is (.at (.at (.name "OutV") (.name "y")) (.name "x")),
                .branch (.name "chroma_scaling_from_luma")
                  (.block [
                    .assign (.name "merged") .is (.name "averageLuma")])
                  (.block [
                    .assign (.name "combined") .is (.between .plus (.between .times (.name "averageLuma") (.paren (.between .minus (.name "cr_luma_mult") (.num 128)))) (.between .times (.name "orig") (.paren (.between .minus (.name "cr_mult") (.num 128))))),
                    .assign (.name "merged") .is (.call "Clip1" [.between .plus (.paren (.between .right (.name "combined") (.num 6))) (.paren (.between .left (.paren (.between .minus (.name "cr_offset") (.num 256))) (.paren (.between .minus (.name "BitDepth") (.num 8)))))])]),
                .assign (.name "noise") .is (.at (.at (.at (.name "noiseImage") (.num 2)) (.name "y")) (.name "x")),
                .assign (.name "noise") .is (.call "Round2" [.between .times (.call "scale_lut" [.num 2, .name "merged"]) (.name "noise"), .name "ScalingShift"]),
                .assign (.at (.at (.name "OutV") (.name "y")) (.name "x")) .is (.call "Clip3" [.name "minValue", .name "maxChroma", .between .plus (.name "orig") (.name "noise")])]) .skip])]),
    .forLoop (.assign (.name "y") .is (.num 0)) (.between .lt (.name "y") (.name "h")) (.step (.after (.name "y") true))
      (.block [
        .forLoop (.assign (.name "x") .is (.num 0)) (.between .lt (.name "x") (.name "w")) (.step (.after (.name "x") true))
          (.block [
            .assign (.name "orig") .is (.at (.at (.name "OutY") (.name "y")) (.name "x")),
            .assign (.name "noise") .is (.at (.at (.at (.name "noiseImage") (.num 0)) (.name "y")) (.name "x")),
            .assign (.name "noise") .is (.call "Round2" [.between .times (.call "scale_lut" [.num 0, .name "orig"]) (.name "noise"), .name "ScalingShift"]),
            .branch (.between .gt (.name "num_y_points") (.num 0))
              (.block [
                .assign (.at (.at (.name "OutY") (.name "y")) (.name "x")) .is (.call "Clip3" [.name "minValue", .name "maxLuma", .between .plus (.name "orig") (.name "noise")])]) .skip])])]

end Codecs.Av1
