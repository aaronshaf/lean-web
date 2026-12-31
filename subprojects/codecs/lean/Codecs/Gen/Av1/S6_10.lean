-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 6.10 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 6.10.25. -/
def is_mv_valid : Function where
  name := "is_mv_valid"
  «section» := "6.10.25"
  parameters := ["isCompound"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.between .plus (.num 1) (.name "isCompound"))) (.step (.after (.name "i") true))
      (.block [
        .forLoop (.assign (.name "comp") .is (.num 0)) (.between .lt (.name "comp") (.num 2)) (.step (.after (.name "comp") true))
          (.block [
            .branch (.between .ge (.call "Abs" [.at (.at (.name "Mv") (.name "i")) (.name "comp")]) (.paren (.between .left (.num 1) (.num 14))))
              (.give (some (.num 0))) .skip])]),
    .branch (.before .not (.name "use_intrabc"))
      (.block [
        .give (some (.num 1))]) .skip,
    .assign (.name "bw") .is (.at (.name "Block_Width") (.name "MiSize")),
    .assign (.name "bh") .is (.at (.name "Block_Height") (.name "MiSize")),
    .branch (.between .or (.paren (.between .bitAnd (.at (.at (.name "Mv") (.num 0)) (.num 0)) (.num 7))) (.paren (.between .bitAnd (.at (.at (.name "Mv") (.num 0)) (.num 1)) (.num 7))))
      (.block [
        .give (some (.num 0))]) .skip,
    .assign (.name "deltaRow") .is (.between .right (.at (.at (.name "Mv") (.num 0)) (.num 0)) (.num 3)),
    .assign (.name "deltaCol") .is (.between .right (.at (.at (.name "Mv") (.num 0)) (.num 1)) (.num 3)),
    .assign (.name "srcTopEdge") .is (.between .plus (.between .times (.name "MiRow") (.name "MI_SIZE")) (.name "deltaRow")),
    .assign (.name "srcLeftEdge") .is (.between .plus (.between .times (.name "MiCol") (.name "MI_SIZE")) (.name "deltaCol")),
    .assign (.name "srcBottomEdge") .is (.between .plus (.name "srcTopEdge") (.name "bh")),
    .assign (.name "srcRightEdge") .is (.between .plus (.name "srcLeftEdge") (.name "bw")),
    .branch (.name "HasChroma")
      (.block [
        .branch (.between .and (.between .lt (.name "bw") (.num 8)) (.name "subsampling_x"))
          (.assign (.name "srcLeftEdge") .minus (.num 4)) .skip,
        .branch (.between .and (.between .lt (.name "bh") (.num 8)) (.name "subsampling_y"))
          (.assign (.name "srcTopEdge") .minus (.num 4)) .skip]) .skip,
    .branch (.between .or (.between .or (.between .or (.between .lt (.name "srcTopEdge") (.between .times (.name "MiRowStart") (.name "MI_SIZE"))) (.between .lt (.name "srcLeftEdge") (.between .times (.name "MiColStart") (.name "MI_SIZE")))) (.between .gt (.name "srcBottomEdge") (.between .times (.name "MiRowEnd") (.name "MI_SIZE")))) (.between .gt (.name "srcRightEdge") (.between .times (.name "MiColEnd") (.name "MI_SIZE"))))
      (.block [
        .give (some (.num 0))]) .skip,
    .assign (.name "sbSize") .is (.choice (.name "use_128x128_superblock") (.name "BLOCK_128X128") (.name "BLOCK_64X64")),
    .assign (.name "sbH") .is (.at (.name "Block_Height") (.name "sbSize")),
    .assign (.name "activeSbRow") .is (.between .over (.paren (.between .times (.name "MiRow") (.name "MI_SIZE"))) (.name "sbH")),
    .assign (.name "activeSb64Col") .is (.between .right (.paren (.between .times (.name "MiCol") (.name "MI_SIZE"))) (.num 6)),
    .assign (.name "srcSbRow") .is (.between .over (.paren (.between .minus (.name "srcBottomEdge") (.num 1))) (.name "sbH")),
    .assign (.name "srcSb64Col") .is (.between .right (.paren (.between .minus (.name "srcRightEdge") (.num 1))) (.num 6)),
    .assign (.name "totalSb64PerRow") .is (.between .plus (.paren (.between .right (.paren (.between .minus (.between .minus (.name "MiColEnd") (.name "MiColStart")) (.num 1))) (.num 4))) (.num 1)),
    .assign (.name "activeSb64") .is (.between .plus (.between .times (.name "activeSbRow") (.name "totalSb64PerRow")) (.name "activeSb64Col")),
    .assign (.name "srcSb64") .is (.between .plus (.between .times (.name "srcSbRow") (.name "totalSb64PerRow")) (.name "srcSb64Col")),
    .branch (.between .ge (.name "srcSb64") (.between .minus (.name "activeSb64") (.name "INTRABC_DELAY_SB64")))
      (.block [
        .give (some (.num 0))]) .skip,
    .assign (.name "gradient") .is (.between .plus (.between .plus (.num 1) (.name "INTRABC_DELAY_SB64")) (.name "use_128x128_superblock")),
    .assign (.name "wfOffset") .is (.between .times (.name "gradient") (.paren (.between .minus (.name "activeSbRow") (.name "srcSbRow")))),
    .branch (.between .or (.between .gt (.name "srcSbRow") (.name "activeSbRow")) (.between .ge (.name "srcSb64Col") (.between .plus (.between .minus (.name "activeSb64Col") (.name "INTRABC_DELAY_SB64")) (.name "wfOffset"))))
      (.block [
        .give (some (.num 0))]) .skip,
    .give (some (.num 1))]

/-- Av1 6.10.2, from its words. -/
def clear_left_context : Function where
  name := "clear_left_context"
  «section» := "6.10.2"
  parameters := []
  body := [
    .assign (.name "LeftLevelContext") .is (.every (.num 0)),
    .assign (.name "LeftDcContext") .is (.every (.num 0)),
    .assign (.name "LeftSegPredContext") .is (.every (.num 0))]

/-- Av1 6.10.2, from its words. -/
def clear_above_context : Function where
  name := "clear_above_context"
  «section» := "6.10.2"
  parameters := []
  body := [
    .assign (.name "AboveLevelContext") .is (.every (.num 0)),
    .assign (.name "AboveDcContext") .is (.every (.num 0)),
    .assign (.name "AboveSegPredContext") .is (.every (.num 0))]

end Codecs.Av1
