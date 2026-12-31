-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 8.10 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 8.10, from its words. -/
def process_8_10 : Function where
  name := "process_8_10"
  «section» := "8.10"
  parameters := []
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.between .minus (.name "NUM_REF_FRAMES") (.num 1))) (.step (.after (.name "i") true))
      (.branch (.between .bitAnd (.paren (.between .right (.name "refresh_frame_flags") (.name "i"))) (.num 1))
        (.block [
          .assign (.at (.name "RefFrameWidth") (.name "i")) .is (.name "FrameWidth"),
          .assign (.at (.name "RefFrameHeight") (.name "i")) .is (.name "FrameHeight"),
          .assign (.at (.name "RefSubsamplingX") (.name "i")) .is (.name "subsampling_x"),
          .assign (.at (.name "RefSubsamplingY") (.name "i")) .is (.name "subsampling_y"),
          .assign (.at (.name "RefBitDepth") (.name "i")) .is (.name "BitDepth"),
          .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.name "FrameWidth") (.num 1))) (.step (.after (.name "x") true))
            (.block [
              .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.name "FrameHeight") (.num 1))) (.step (.after (.name "y") true))
                (.block [
                  .assign (.at (.at (.at (.at (.name "FrameStore") (.name "i")) (.num 0)) (.name "y")) (.name "x")) .is (.at (.at (.at (.name "CurrFrame") (.num 0)) (.name "y")) (.name "x"))])]),
          .forLoop (.assign (.name "plane") .is (.num 1)) (.between .le (.name "plane") (.num 2)) (.step (.after (.name "plane") true))
            (.block [
              .forLoop (.assign (.name "x") .is (.num 0)) (.between .le (.name "x") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "FrameWidth") (.name "subsampling_x"))) (.name "subsampling_x"))) (.num 1))) (.step (.after (.name "x") true))
                (.block [
                  .forLoop (.assign (.name "y") .is (.num 0)) (.between .le (.name "y") (.between .minus (.paren (.between .right (.paren (.between .plus (.name "FrameHeight") (.name "subsampling_y"))) (.name "subsampling_y"))) (.num 1))) (.step (.after (.name "y") true))
                    (.block [
                      .assign (.at (.at (.at (.at (.name "FrameStore") (.name "i")) (.name "plane")) (.name "y")) (.name "x")) .is (.at (.at (.at (.name "CurrFrame") (.name "plane")) (.name "y")) (.name "x"))])])])]) .skip),
    .branch (.between .eq (.name "show_existing_frame") (.num 0))
      (.block [
        .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
          (.block [
            .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
              (.block [
                .forLoop (.assign (.name "list") .is (.num 0)) (.between .le (.name "list") (.num 1)) (.step (.after (.name "list") true))
                  (.block [
                    .assign (.at (.at (.at (.name "PrevRefFrames") (.name "row")) (.name "col")) (.name "list")) .is (.at (.at (.at (.name "RefFrames") (.name "row")) (.name "col")) (.name "list"))])])]),
        .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
          (.block [
            .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
              (.block [
                .forLoop (.assign (.name "list") .is (.num 0)) (.between .le (.name "list") (.num 1)) (.step (.after (.name "list") true))
                  (.block [
                    .forLoop (.assign (.name "comp") .is (.num 0)) (.between .le (.name "comp") (.num 1)) (.step (.after (.name "comp") true))
                      (.block [
                        .assign (.at (.at (.at (.at (.name "PrevMvs") (.name "row")) (.name "col")) (.name "list")) (.name "comp")) .is (.at (.at (.at (.at (.name "Mvs") (.name "row")) (.name "col")) (.name "list")) (.name "comp"))])])])])]) .skip]

end Codecs.Vp9
