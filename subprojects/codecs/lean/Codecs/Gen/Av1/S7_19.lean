-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.19 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.19, from its words. -/
def process_7_19 : Function where
  name := "process_7_19"
  «section» := "7.19"
  parameters := []
  body := [
    .forLoop (.assign (.name "row") .is (.num 0)) (.between .le (.name "row") (.between .minus (.name "MiRows") (.num 1))) (.step (.after (.name "row") true))
      (.block [
        .forLoop (.assign (.name "col") .is (.num 0)) (.between .le (.name "col") (.between .minus (.name "MiCols") (.num 1))) (.step (.after (.name "col") true))
          (.block [
            .assign (.at (.at (.name "MfRefFrames") (.name "row")) (.name "col")) .is (.name "NONE"),
            .assign (.at (.at (.at (.name "MfMvs") (.name "row")) (.name "col")) (.num 0)) .is (.num 0),
            .assign (.at (.at (.at (.name "MfMvs") (.name "row")) (.name "col")) (.num 1)) .is (.num 0),
            .forLoop (.assign (.name "list") .is (.num 0)) (.between .lt (.name "list") (.num 2)) (.step (.after (.name "list") true))
              (.block [
                .assign (.name "r") .is (.at (.at (.at (.name "RefFrames") (.name "row")) (.name "col")) (.name "list")),
                .branch (.between .gt (.name "r") (.name "INTRA_FRAME"))
                  (.block [
                    .assign (.name "refIdx") .is (.at (.name "ref_frame_idx") (.between .minus (.name "r") (.name "LAST_FRAME"))),
                    .assign (.name "dist") .is (.call "get_relative_dist" [.at (.name "RefOrderHint") (.name "refIdx"), .name "OrderHint"]),
                    .branch (.between .lt (.name "dist") (.num 0))
                      (.block [
                        .assign (.name "mvRow") .is (.at (.at (.at (.at (.name "Mvs") (.name "row")) (.name "col")) (.name "list")) (.num 0)),
                        .assign (.name "mvCol") .is (.at (.at (.at (.at (.name "Mvs") (.name "row")) (.name "col")) (.name "list")) (.num 1)),
                        .branch (.between .and (.between .le (.call "Abs" [.name "mvRow"]) (.name "REFMVS_LIMIT")) (.between .le (.call "Abs" [.name "mvCol"]) (.name "REFMVS_LIMIT")))
                          (.block [
                            .assign (.at (.at (.name "MfRefFrames") (.name "row")) (.name "col")) .is (.name "r"),
                            .assign (.at (.at (.at (.name "MfMvs") (.name "row")) (.name "col")) (.num 0)) .is (.name "mvRow"),
                            .assign (.at (.at (.at (.name "MfMvs") (.name "row")) (.name "col")) (.num 1)) .is (.name "mvCol")]) .skip]) .skip]) .skip])])])]

end Codecs.Av1
