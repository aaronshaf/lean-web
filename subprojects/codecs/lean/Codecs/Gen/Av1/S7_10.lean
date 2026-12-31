-- Written by `codecs-notation gen` from the pinned text of AV1's specification, and not by hand.
import Codecs.Notation.Tree

/-! # AV1, section 7.10 -/

namespace Codecs.Av1

open Codecs.Notation

/-- Av1 7.10.2.5. -/
def check_sb_border : Function where
  name := "check_sb_border"
  «section» := "7.10.2.5"
  parameters := ["deltaRow", "deltaCol"]
  body := [
    .assign (.name "row") .is (.between .plus (.paren (.between .bitAnd (.name "MiRow") (.num 15))) (.name "deltaRow")),
    .assign (.name "col") .is (.between .plus (.paren (.between .bitAnd (.name "MiCol") (.num 15))) (.name "deltaCol")),
    .give (some (.paren (.between .and (.between .and (.between .and (.between .ge (.name "row") (.num 0)) (.between .lt (.name "row") (.num 16))) (.between .ge (.name "col") (.num 0))) (.between .lt (.name "col") (.num 16)))))]

/-- Av1 7.10.2.9. -/
def has_newmv : Function where
  name := "has_newmv"
  «section» := "7.10.2.9"
  parameters := ["mode"]
  body := [
    .give (some (.paren (.between .or (.between .or (.between .or (.between .or (.between .or (.between .eq (.name "mode") (.name "NEWMV")) (.between .eq (.name "mode") (.name "NEW_NEWMV"))) (.between .eq (.name "mode") (.name "NEAR_NEWMV"))) (.between .eq (.name "mode") (.name "NEW_NEARMV"))) (.between .eq (.name "mode") (.name "NEAREST_NEWMV"))) (.between .eq (.name "mode") (.name "NEW_NEARESTMV")))))]

/-- Av1 7.10.2.11. -/
def swap_stack : Function where
  name := "swap_stack"
  «section» := "7.10.2.11"
  parameters := ["i", "j"]
  body := [
    .assign (.name "temp") .is (.at (.name "WeightStack") (.name "i")),
    .assign (.at (.name "WeightStack") (.name "i")) .is (.at (.name "WeightStack") (.name "j")),
    .assign (.at (.name "WeightStack") (.name "j")) .is (.name "temp"),
    .forLoop (.assign (.name "list") .is (.num 0)) (.between .lt (.name "list") (.between .plus (.num 1) (.name "isCompound"))) (.step (.after (.name "list") true))
      (.block [
        .forLoop (.assign (.name "comp") .is (.num 0)) (.between .lt (.name "comp") (.num 2)) (.step (.after (.name "comp") true))
          (.block [
            .assign (.name "temp") .is (.at (.at (.at (.name "RefStackMv") (.name "i")) (.name "list")) (.name "comp")),
            .assign (.at (.at (.at (.name "RefStackMv") (.name "i")) (.name "list")) (.name "comp")) .is (.at (.at (.at (.name "RefStackMv") (.name "j")) (.name "list")) (.name "comp")),
            .assign (.at (.at (.at (.name "RefStackMv") (.name "j")) (.name "list")) (.name "comp")) .is (.name "temp")])])]

/-- Av1 7.10.3. -/
def has_overlappable_candidates : Function where
  name := "has_overlappable_candidates"
  «section» := "7.10.3"
  parameters := []
  body := [
    .branch (.name "AvailU")
      (.block [
        .assign (.name "w4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize")),
        .forLoop (.assign (.name "x4") .is (.name "MiCol")) (.between .lt (.name "x4") (.call "Min" [.name "MiCols", .between .plus (.name "MiCol") (.name "w4")])) (.assign (.name "x4") .plus (.num 2))
          (.block [
            .branch (.between .gt (.at (.at (.at (.name "RefFrames") (.between .minus (.name "MiRow") (.num 1))) (.between .bitOr (.name "x4") (.num 1))) (.num 0)) (.name "INTRA_FRAME"))
              (.give (some (.num 1))) .skip])]) .skip,
    .branch (.name "AvailL")
      (.block [
        .assign (.name "h4") .is (.at (.name "Num_4x4_Blocks_High") (.name "MiSize")),
        .forLoop (.assign (.name "y4") .is (.name "MiRow")) (.between .lt (.name "y4") (.call "Min" [.name "MiRows", .between .plus (.name "MiRow") (.name "h4")])) (.assign (.name "y4") .plus (.num 2))
          (.block [
            .branch (.between .gt (.at (.at (.at (.name "RefFrames") (.between .bitOr (.name "y4") (.num 1))) (.between .minus (.name "MiCol") (.num 1))) (.num 0)) (.name "INTRA_FRAME"))
              (.give (some (.num 1))) .skip])]) .skip,
    .give (some (.num 0))]

/-- Av1 7.10.2, from its words. -/
def process_7_10_2 : Function where
  name := "process_7_10_2"
  «section» := "7.10.2"
  parameters := ["isCompound"]
  body := [
    .assign (.name "bw4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize")),
    .assign (.name "bh4") .is (.at (.name "Num_4x4_Blocks_High") (.name "MiSize")),
    .assign (.name "NumMvFound") .is (.num 0),
    .assign (.name "NewMvCount") .is (.num 0),
    .invoke "process_7_10_2_1" [.num 0] [{ name := some "mv", to := .at (.name "GlobalMvs") (.num 0), merged := false }],
    .branch (.between .eq (.name "isCompound") (.num 1))
      (.block [
        .invoke "process_7_10_2_1" [.num 1] [{ name := some "mv", to := .at (.name "GlobalMvs") (.num 1), merged := false }]]) .skip,
    .assign (.name "FoundMatch") .is (.num 0),
    .invoke "process_7_10_2_2" [.before .minus (.num 1), .name "isCompound"] [],
    .assign (.name "foundAboveMatch") .is (.name "FoundMatch"),
    .assign (.name "FoundMatch") .is (.num 0),
    .invoke "process_7_10_2_3" [.before .minus (.num 1), .name "isCompound"] [],
    .assign (.name "foundLeftMatch") .is (.name "FoundMatch"),
    .assign (.name "FoundMatch") .is (.num 0),
    .branch (.between .le (.call "Max" [.name "bw4", .name "bh4"]) (.num 16))
      (.block [
        .invoke "process_7_10_2_4" [.before .minus (.num 1), .name "bw4", .name "isCompound"] []]) .skip,
    .branch (.between .eq (.name "FoundMatch") (.num 1))
      (.block [
        .assign (.name "foundAboveMatch") .is (.num 1)]) .skip,
    .assign (.name "CloseMatches") .is (.between .plus (.name "foundAboveMatch") (.name "foundLeftMatch")),
    .assign (.name "numNearest") .is (.name "NumMvFound"),
    .assign (.name "numNew") .is (.name "NewMvCount"),
    .branch (.between .gt (.name "numNearest") (.num 0))
      (.block [
        .forLoop (.assign (.name "idx") .is (.num 0)) (.between .le (.name "idx") (.paren (.between .minus (.name "numNearest") (.num 1)))) (.step (.after (.name "idx") true))
          (.block [
            .assign (.at (.name "WeightStack") (.name "idx")) .plus (.name "REF_CAT_LEVEL")])]) .skip,
    .assign (.name "ZeroMvContext") .is (.num 0),
    .branch (.between .eq (.name "use_ref_frame_mvs") (.num 1))
      (.block [
        .invoke "process_7_10_2_5" [.name "isCompound"] []]) .skip,
    .invoke "process_7_10_2_4" [.before .minus (.num 1), .before .minus (.num 1), .name "isCompound"] [],
    .branch (.between .eq (.name "FoundMatch") (.num 1))
      (.block [
        .assign (.name "foundAboveMatch") .is (.num 1)]) .skip,
    .assign (.name "FoundMatch") .is (.num 0),
    .invoke "process_7_10_2_2" [.before .minus (.num 3), .name "isCompound"] [],
    .branch (.between .eq (.name "FoundMatch") (.num 1))
      (.block [
        .assign (.name "foundAboveMatch") .is (.num 1)]) .skip,
    .assign (.name "FoundMatch") .is (.num 0),
    .invoke "process_7_10_2_3" [.before .minus (.num 3), .name "isCompound"] [],
    .branch (.between .eq (.name "FoundMatch") (.num 1))
      (.block [
        .assign (.name "foundLeftMatch") .is (.num 1)]) .skip,
    .assign (.name "FoundMatch") .is (.num 0),
    .branch (.between .gt (.name "bh4") (.num 1))
      (.block [
        .invoke "process_7_10_2_2" [.before .minus (.num 5), .name "isCompound"] []]) .skip,
    .branch (.between .eq (.name "FoundMatch") (.num 1))
      (.block [
        .assign (.name "foundAboveMatch") .is (.num 1)]) .skip,
    .assign (.name "FoundMatch") .is (.num 0),
    .branch (.between .gt (.name "bw4") (.num 1))
      (.block [
        .invoke "process_7_10_2_3" [.before .minus (.num 5), .name "isCompound"] []]) .skip,
    .branch (.between .eq (.name "FoundMatch") (.num 1))
      (.block [
        .assign (.name "foundLeftMatch") .is (.num 1)]) .skip,
    .assign (.name "TotalMatches") .is (.between .plus (.name "foundAboveMatch") (.name "foundLeftMatch")),
    .invoke "process_7_10_2_11" [.num 0, .name "numNearest", .name "isCompound"] [],
    .invoke "process_7_10_2_11" [.name "numNearest", .name "NumMvFound", .name "isCompound"] [],
    .branch (.between .lt (.name "NumMvFound") (.num 2))
      (.block [
        .invoke "process_7_10_2_12" [.name "isCompound"] []]) .skip,
    .invoke "process_7_10_2_14" [.name "isCompound", .name "numNew"] []]

/-- Av1 7.10.2.1, from its words. -/
def process_7_10_2_1 : Function where
  name := "process_7_10_2_1"
  «section» := "7.10.2.1"
  parameters := ["refList"]
  body := [
    .assign (.name "ref") .is (.at (.name "RefFrame") (.name "refList")),
    .branch (.between .ne (.name "ref") (.name "INTRA_FRAME"))
      (.block [
        .assign (.name "typ") .is (.at (.name "GmType") (.name "ref"))]) .skip,
    .assign (.name "bw") .is (.at (.name "Block_Width") (.name "MiSize")),
    .assign (.name "bh") .is (.at (.name "Block_Height") (.name "MiSize")),
    .branch (.between .or (.between .eq (.name "ref") (.name "INTRA_FRAME")) (.between .eq (.name "typ") (.name "IDENTITY")))
      (.block [
        .assign (.at (.name "mv") (.num 0)) .is (.num 0),
        .assign (.at (.name "mv") (.num 1)) .is (.num 0)])
      (.branch (.between .eq (.name "typ") (.name "TRANSLATION"))
        (.block [
          .assign (.at (.name "mv") (.num 0)) .is (.between .right (.at (.at (.name "gm_params") (.name "ref")) (.num 0)) (.paren (.between .minus (.name "WARPEDMODEL_PREC_BITS") (.num 3)))),
          .assign (.at (.name "mv") (.num 1)) .is (.between .right (.at (.at (.name "gm_params") (.name "ref")) (.num 1)) (.paren (.between .minus (.name "WARPEDMODEL_PREC_BITS") (.num 3))))])
        (.block [
          .assign (.name "x") .is (.between .minus (.between .plus (.between .times (.name "MiCol") (.name "MI_SIZE")) (.between .over (.name "bw") (.num 2))) (.num 1)),
          .assign (.name "y") .is (.between .minus (.between .plus (.between .times (.name "MiRow") (.name "MI_SIZE")) (.between .over (.name "bh") (.num 2))) (.num 1)),
          .assign (.name "xc") .is (.between .plus (.between .plus (.between .times (.paren (.between .minus (.at (.at (.name "gm_params") (.name "ref")) (.num 2)) (.paren (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS"))))) (.name "x")) (.between .times (.at (.at (.name "gm_params") (.name "ref")) (.num 3)) (.name "y"))) (.at (.at (.name "gm_params") (.name "ref")) (.num 0))),
          .assign (.name "yc") .is (.between .plus (.between .plus (.between .times (.at (.at (.name "gm_params") (.name "ref")) (.num 4)) (.name "x")) (.between .times (.paren (.between .minus (.at (.at (.name "gm_params") (.name "ref")) (.num 5)) (.paren (.between .left (.num 1) (.name "WARPEDMODEL_PREC_BITS"))))) (.name "y"))) (.at (.at (.name "gm_params") (.name "ref")) (.num 1))),
          .branch (.name "allow_high_precision_mv")
            (.block [
              .assign (.at (.name "mv") (.num 0)) .is (.call "Round2Signed" [.name "yc", .between .minus (.name "WARPEDMODEL_PREC_BITS") (.num 3)]),
              .assign (.at (.name "mv") (.num 1)) .is (.call "Round2Signed" [.name "xc", .between .minus (.name "WARPEDMODEL_PREC_BITS") (.num 3)])])
            (.block [
              .assign (.at (.name "mv") (.num 0)) .is (.between .times (.call "Round2Signed" [.name "yc", .between .minus (.name "WARPEDMODEL_PREC_BITS") (.num 2)]) (.num 2)),
              .assign (.at (.name "mv") (.num 1)) .is (.between .times (.call "Round2Signed" [.name "xc", .between .minus (.name "WARPEDMODEL_PREC_BITS") (.num 2)]) (.num 2))])])),
    .step (.call "lower_mv_precision" [.name "mv"])]

/-- Av1 7.10.2.2, from its words. -/
def process_7_10_2_2 : Function where
  name := "process_7_10_2_2"
  «section» := "7.10.2.2"
  parameters := ["deltaRow", "isCompound"]
  body := [
    .assign (.name "bw4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize")),
    .assign (.name "end4") .is (.call "Min" [.call "Min" [.name "bw4", .between .minus (.name "MiCols") (.name "MiCol")], .num 16]),
    .assign (.name "deltaCol") .is (.num 0),
    .assign (.name "useStep16") .is (.paren (.between .ge (.name "bw4") (.num 16))),
    .branch (.between .gt (.call "Abs" [.name "deltaRow"]) (.num 1))
      (.block [
        .assign (.name "deltaRow") .plus (.between .bitAnd (.name "MiRow") (.num 1)),
        .assign (.name "deltaCol") .is (.between .minus (.num 1) (.paren (.between .bitAnd (.name "MiCol") (.num 1))))]) .skip,
    .assign (.name "i") .is (.num 0),
    .whileLoop (.between .lt (.name "i") (.name "end4"))
      (.block [
        .assign (.name "mvRow") .is (.between .plus (.name "MiRow") (.name "deltaRow")),
        .assign (.name "mvCol") .is (.between .plus (.between .plus (.name "MiCol") (.name "deltaCol")) (.name "i")),
        .branch (.before .not (.call "is_inside" [.name "mvRow", .name "mvCol"]))
          (.leave) .skip,
        .assign (.name "len") .is (.call "Min" [.name "bw4", .at (.name "Num_4x4_Blocks_Wide") (.at (.at (.name "MiSizes") (.name "mvRow")) (.name "mvCol"))]),
        .branch (.between .gt (.call "Abs" [.name "deltaRow"]) (.num 1))
          (.assign (.name "len") .is (.call "Max" [.num 2, .name "len"])) .skip,
        .branch (.name "useStep16")
          (.assign (.name "len") .is (.call "Max" [.num 4, .name "len"])) .skip,
        .assign (.name "weight") .is (.between .times (.name "len") (.num 2)),
        .step (.call "add_ref_mv_candidate" [.name "mvRow", .name "mvCol", .name "isCompound", .name "weight"]),
        .assign (.name "i") .plus (.name "len")])]

/-- Av1 7.10.2.3, from its words. -/
def process_7_10_2_3 : Function where
  name := "process_7_10_2_3"
  «section» := "7.10.2.3"
  parameters := ["deltaCol", "isCompound"]
  body := [
    .assign (.name "bh4") .is (.at (.name "Num_4x4_Blocks_High") (.name "MiSize")),
    .assign (.name "end4") .is (.call "Min" [.call "Min" [.name "bh4", .between .minus (.name "MiRows") (.name "MiRow")], .num 16]),
    .assign (.name "deltaRow") .is (.num 0),
    .assign (.name "useStep16") .is (.paren (.between .ge (.name "bh4") (.num 16))),
    .branch (.between .gt (.call "Abs" [.name "deltaCol"]) (.num 1))
      (.block [
        .assign (.name "deltaRow") .is (.between .minus (.num 1) (.paren (.between .bitAnd (.name "MiRow") (.num 1)))),
        .assign (.name "deltaCol") .plus (.between .bitAnd (.name "MiCol") (.num 1))]) .skip,
    .assign (.name "i") .is (.num 0),
    .whileLoop (.between .lt (.name "i") (.name "end4"))
      (.block [
        .assign (.name "mvRow") .is (.between .plus (.between .plus (.name "MiRow") (.name "deltaRow")) (.name "i")),
        .assign (.name "mvCol") .is (.between .plus (.name "MiCol") (.name "deltaCol")),
        .branch (.before .not (.call "is_inside" [.name "mvRow", .name "mvCol"]))
          (.leave) .skip,
        .assign (.name "len") .is (.call "Min" [.name "bh4", .at (.name "Num_4x4_Blocks_High") (.at (.at (.name "MiSizes") (.name "mvRow")) (.name "mvCol"))]),
        .branch (.between .gt (.call "Abs" [.name "deltaCol"]) (.num 1))
          (.assign (.name "len") .is (.call "Max" [.num 2, .name "len"])) .skip,
        .branch (.name "useStep16")
          (.assign (.name "len") .is (.call "Max" [.num 4, .name "len"])) .skip,
        .assign (.name "weight") .is (.between .times (.name "len") (.num 2)),
        .step (.call "add_ref_mv_candidate" [.name "mvRow", .name "mvCol", .name "isCompound", .name "weight"]),
        .assign (.name "i") .plus (.name "len")])]

/-- Av1 7.10.2.4, from its words. -/
def process_7_10_2_4 : Function where
  name := "process_7_10_2_4"
  «section» := "7.10.2.4"
  parameters := ["deltaRow", "deltaCol", "isCompound"]
  body := [
    .assign (.name "mvRow") .is (.between .plus (.name "MiRow") (.name "deltaRow")),
    .assign (.name "mvCol") .is (.between .plus (.name "MiCol") (.name "deltaCol")),
    .assign (.name "weight") .is (.num 4),
    .branch (.between .and (.between .eq (.call "is_inside" [.name "mvRow", .name "mvCol"]) (.num 1)) (.there (.at (.at (.at (.name "RefFrames") (.name "mvRow")) (.name "mvCol")) (.num 0))))
      (.block [
        .invoke "process_7_10_2_7" [.name "mvRow", .name "mvCol", .name "isCompound", .name "weight"] []]) .skip]

/-- Av1 7.10.2.5, from its words. -/
def process_7_10_2_5 : Function where
  name := "process_7_10_2_5"
  «section» := "7.10.2.5"
  parameters := ["isCompound"]
  body := [
    .assign (.name "bw4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize")),
    .assign (.name "bh4") .is (.at (.name "Num_4x4_Blocks_High") (.name "MiSize")),
    .assign (.name "stepW4") .is (.choice (.paren (.between .ge (.name "bw4") (.num 16))) (.num 4) (.num 2)),
    .assign (.name "stepH4") .is (.choice (.paren (.between .ge (.name "bh4") (.num 16))) (.num 4) (.num 2)),
    .forLoop (.assign (.name "deltaRow") .is (.num 0)) (.between .lt (.name "deltaRow") (.call "Min" [.name "bh4", .num 16])) (.assign (.name "deltaRow") .plus (.name "stepH4"))
      (.block [
        .forLoop (.assign (.name "deltaCol") .is (.num 0)) (.between .lt (.name "deltaCol") (.call "Min" [.name "bw4", .num 16])) (.assign (.name "deltaCol") .plus (.name "stepW4"))
          (.block [
            .step (.call "add_tpl_ref_mv" [.name "deltaRow", .name "deltaCol", .name "isCompound"])])]),
    .assign (.name "allowExtension") .is (.paren (.between .and (.between .and (.between .and (.paren (.between .ge (.name "bh4") (.at (.name "Num_4x4_Blocks_High") (.name "BLOCK_8X8")))) (.paren (.between .lt (.name "bh4") (.at (.name "Num_4x4_Blocks_High") (.name "BLOCK_64X64"))))) (.paren (.between .ge (.name "bw4") (.at (.name "Num_4x4_Blocks_Wide") (.name "BLOCK_8X8"))))) (.paren (.between .lt (.name "bw4") (.at (.name "Num_4x4_Blocks_Wide") (.name "BLOCK_64X64")))))),
    .assign (.name "tplSamplePos") .is (.list [.list [.name "bh4", .before .minus (.num 2)], .list [.name "bh4", .name "bw4"], .list [.between .minus (.name "bh4") (.num 2), .name "bw4"]]),
    .branch (.name "allowExtension")
      (.block [
        .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.num 3)) (.step (.after (.name "i") true))
          (.block [
            .assign (.name "deltaRow") .is (.at (.at (.name "tplSamplePos") (.name "i")) (.num 0)),
            .assign (.name "deltaCol") .is (.at (.at (.name "tplSamplePos") (.name "i")) (.num 1)),
            .branch (.call "check_sb_border" [.name "deltaRow", .name "deltaCol"])
              (.block [
                .step (.call "add_tpl_ref_mv" [.name "deltaRow", .name "deltaCol", .name "isCompound"])]) .skip])]) .skip]

/-- Av1 7.10.2.6, from its words. -/
def process_7_10_2_6 : Function where
  name := "process_7_10_2_6"
  «section» := "7.10.2.6"
  parameters := ["deltaRow", "deltaCol", "isCompound"]
  body := [
    .assign (.name "mvRow") .is (.between .bitOr (.paren (.between .plus (.name "MiRow") (.name "deltaRow"))) (.num 1)),
    .assign (.name "mvCol") .is (.between .bitOr (.paren (.between .plus (.name "MiCol") (.name "deltaCol"))) (.num 1)),
    .branch (.between .eq (.call "is_inside" [.name "mvRow", .name "mvCol"]) (.num 0))
      (.block [
        .give none]) .skip,
    .assign (.name "x8") .is (.between .right (.name "mvCol") (.num 1)),
    .assign (.name "y8") .is (.between .right (.name "mvRow") (.num 1)),
    .branch (.between .and (.between .eq (.name "deltaRow") (.num 0)) (.between .eq (.name "deltaCol") (.num 0)))
      (.block [
        .assign (.name "ZeroMvContext") .is (.num 1)]) .skip,
    .branch (.before .not (.name "isCompound"))
      (.block [
        .assign (.name "candMv") .is (.at (.at (.at (.name "MotionFieldMvs") (.at (.name "RefFrame") (.num 0))) (.name "y8")) (.name "x8")),
        .branch (.between .eq (.at (.name "candMv") (.num 0)) (.between .left (.before .minus (.num 1)) (.num 15)))
          (.give none) .skip,
        .step (.call "lower_mv_precision" [.name "candMv"]),
        .branch (.between .and (.between .eq (.name "deltaRow") (.num 0)) (.between .eq (.name "deltaCol") (.num 0)))
          (.block [
            .branch (.between .or (.between .ge (.call "Abs" [.between .minus (.at (.name "candMv") (.num 0)) (.at (.at (.name "GlobalMvs") (.num 0)) (.num 0))]) (.num 16)) (.between .ge (.call "Abs" [.between .minus (.at (.name "candMv") (.num 1)) (.at (.at (.name "GlobalMvs") (.num 0)) (.num 1))]) (.num 16)))
              (.assign (.name "ZeroMvContext") .is (.num 1))
              (.assign (.name "ZeroMvContext") .is (.num 0))]) .skip,
        .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.name "NumMvFound")) (.step (.after (.name "idx") true))
          (.block [
            .branch (.between .and (.between .eq (.at (.name "candMv") (.num 0)) (.at (.at (.at (.name "RefStackMv") (.name "idx")) (.num 0)) (.num 0))) (.between .eq (.at (.name "candMv") (.num 1)) (.at (.at (.at (.name "RefStackMv") (.name "idx")) (.num 0)) (.num 1))))
              (.leave) .skip]),
        .branch (.between .lt (.name "idx") (.name "NumMvFound"))
          (.block [
            .assign (.at (.name "WeightStack") (.name "idx")) .plus (.num 2)])
          (.branch (.between .lt (.name "NumMvFound") (.name "MAX_REF_MV_STACK_SIZE"))
            (.block [
              .assign (.at (.at (.name "RefStackMv") (.name "NumMvFound")) (.num 0)) .is (.name "candMv"),
              .assign (.at (.name "WeightStack") (.name "NumMvFound")) .is (.num 2),
              .assign (.name "NumMvFound") .plus (.num 1)]) .skip)])
      (.block [
        .assign (.name "candMv0") .is (.at (.at (.at (.name "MotionFieldMvs") (.at (.name "RefFrame") (.num 0))) (.name "y8")) (.name "x8")),
        .branch (.between .eq (.at (.name "candMv0") (.num 0)) (.between .left (.before .minus (.num 1)) (.num 15)))
          (.give none) .skip,
        .assign (.name "candMv1") .is (.at (.at (.at (.name "MotionFieldMvs") (.at (.name "RefFrame") (.num 1))) (.name "y8")) (.name "x8")),
        .branch (.between .eq (.at (.name "candMv1") (.num 0)) (.between .left (.before .minus (.num 1)) (.num 15)))
          (.give none) .skip,
        .step (.call "lower_mv_precision" [.name "candMv0"]),
        .step (.call "lower_mv_precision" [.name "candMv1"]),
        .branch (.between .and (.between .eq (.name "deltaRow") (.num 0)) (.between .eq (.name "deltaCol") (.num 0)))
          (.block [
            .branch (.between .or (.between .or (.between .or (.between .ge (.call "Abs" [.between .minus (.at (.name "candMv0") (.num 0)) (.at (.at (.name "GlobalMvs") (.num 0)) (.num 0))]) (.num 16)) (.between .ge (.call "Abs" [.between .minus (.at (.name "candMv0") (.num 1)) (.at (.at (.name "GlobalMvs") (.num 0)) (.num 1))]) (.num 16))) (.between .ge (.call "Abs" [.between .minus (.at (.name "candMv1") (.num 0)) (.at (.at (.name "GlobalMvs") (.num 1)) (.num 0))]) (.num 16))) (.between .ge (.call "Abs" [.between .minus (.at (.name "candMv1") (.num 1)) (.at (.at (.name "GlobalMvs") (.num 1)) (.num 1))]) (.num 16)))
              (.assign (.name "ZeroMvContext") .is (.num 1))
              (.assign (.name "ZeroMvContext") .is (.num 0))]) .skip,
        .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.name "NumMvFound")) (.step (.after (.name "idx") true))
          (.block [
            .branch (.between .and (.between .and (.between .and (.between .eq (.at (.name "candMv0") (.num 0)) (.at (.at (.at (.name "RefStackMv") (.name "idx")) (.num 0)) (.num 0))) (.between .eq (.at (.name "candMv0") (.num 1)) (.at (.at (.at (.name "RefStackMv") (.name "idx")) (.num 0)) (.num 1)))) (.between .eq (.at (.name "candMv1") (.num 0)) (.at (.at (.at (.name "RefStackMv") (.name "idx")) (.num 1)) (.num 0)))) (.between .eq (.at (.name "candMv1") (.num 1)) (.at (.at (.at (.name "RefStackMv") (.name "idx")) (.num 1)) (.num 1))))
              (.leave) .skip]),
        .branch (.between .lt (.name "idx") (.name "NumMvFound"))
          (.block [
            .assign (.at (.name "WeightStack") (.name "idx")) .plus (.num 2)])
          (.branch (.between .lt (.name "NumMvFound") (.name "MAX_REF_MV_STACK_SIZE"))
            (.block [
              .assign (.at (.at (.name "RefStackMv") (.name "NumMvFound")) (.num 0)) .is (.name "candMv0"),
              .assign (.at (.at (.name "RefStackMv") (.name "NumMvFound")) (.num 1)) .is (.name "candMv1"),
              .assign (.at (.name "WeightStack") (.name "NumMvFound")) .is (.num 2),
              .assign (.name "NumMvFound") .plus (.num 1)]) .skip)])]

/-- Av1 7.10.2.7, from its words. -/
def process_7_10_2_7 : Function where
  name := "process_7_10_2_7"
  «section» := "7.10.2.7"
  parameters := ["mvRow", "mvCol", "isCompound", "weight"]
  body := [
    .branch (.between .eq (.at (.at (.name "IsInters") (.name "mvRow")) (.name "mvCol")) (.num 0))
      (.block [
        .give none]) .skip,
    .branch (.between .eq (.name "isCompound") (.num 0))
      (.block [
        .forLoop (.assign (.name "candList") .is (.num 0)) (.between .le (.name "candList") (.num 1)) (.step (.after (.name "candList") true))
          (.block [
            .branch (.between .eq (.at (.at (.at (.name "RefFrames") (.name "mvRow")) (.name "mvCol")) (.name "candList")) (.at (.name "RefFrame") (.num 0)))
              (.block [
                .invoke "process_7_10_2_8" [.name "mvRow", .name "mvCol", .name "candList", .name "weight"] []]) .skip])])
      (.block [
        .branch (.between .and (.between .eq (.at (.at (.at (.name "RefFrames") (.name "mvRow")) (.name "mvCol")) (.num 0)) (.at (.name "RefFrame") (.num 0))) (.between .eq (.at (.at (.at (.name "RefFrames") (.name "mvRow")) (.name "mvCol")) (.num 1)) (.at (.name "RefFrame") (.num 1))))
          (.block [
            .invoke "process_7_10_2_9" [.name "mvRow", .name "mvCol", .name "weight"] []]) .skip])]

/-- Av1 7.10.2.8, from its words. -/
def process_7_10_2_8 : Function where
  name := "process_7_10_2_8"
  «section» := "7.10.2.8"
  parameters := ["mvRow", "mvCol", "candList", "weight"]
  body := [
    .assign (.name "candMode") .is (.at (.at (.name "YModes") (.name "mvRow")) (.name "mvCol")),
    .assign (.name "candSize") .is (.at (.at (.name "MiSizes") (.name "mvRow")) (.name "mvCol")),
    .assign (.name "large") .is (.paren (.between .ge (.call "Min" [.at (.name "Block_Width") (.name "candSize"), .at (.name "Block_Height") (.name "candSize")]) (.num 8))),
    .branch (.between .and (.between .and (.paren (.paren (.between .or (.between .eq (.name "candMode") (.name "GLOBALMV")) (.between .eq (.name "candMode") (.name "GLOBAL_GLOBALMV"))))) (.paren (.paren (.between .gt (.at (.name "GmType") (.at (.name "RefFrame") (.num 0))) (.name "TRANSLATION"))))) (.paren (.paren (.between .eq (.name "large") (.num 1)))))
      (.block [
        .assign (.name "candMv") .is (.at (.name "GlobalMvs") (.num 0))])
      (.block [
        .assign (.name "candMv") .is (.at (.at (.at (.name "Mvs") (.name "mvRow")) (.name "mvCol")) (.name "candList"))]),
    .invoke "process_7_10_2_10" [.name "candMv"] [],
    .branch (.between .eq (.call "has_newmv" [.name "candMode"]) (.num 1))
      (.block [
        .assign (.name "NewMvCount") .is (.between .plus (.name "NewMvCount") (.num 1))]) .skip,
    .assign (.name "FoundMatch") .is (.num 1),
    .assign (.name "idx") .is (.num 0),
    .whileLoop (.between .and (.between .lt (.name "idx") (.name "NumMvFound")) (.between .ne (.name "candMv") (.at (.at (.name "RefStackMv") (.name "idx")) (.num 0))))
      (.step (.after (.name "idx") true)),
    .branch (.between .lt (.name "idx") (.name "NumMvFound"))
      (.assign (.at (.name "WeightStack") (.name "idx")) .plus (.name "weight"))
      (.branch (.between .lt (.name "NumMvFound") (.name "MAX_REF_MV_STACK_SIZE"))
        (.block [
          .assign (.at (.at (.name "RefStackMv") (.name "NumMvFound")) (.num 0)) .is (.name "candMv"),
          .assign (.at (.name "WeightStack") (.name "NumMvFound")) .is (.name "weight"),
          .assign (.name "NumMvFound") .is (.between .plus (.name "NumMvFound") (.num 1))])
        (.block []))]

/-- Av1 7.10.2.9, from its words. -/
def process_7_10_2_9 : Function where
  name := "process_7_10_2_9"
  «section» := "7.10.2.9"
  parameters := ["mvRow", "mvCol", "weight"]
  body := [
    .assign (.name "candMvs") .is (.at (.at (.name "Mvs") (.name "mvRow")) (.name "mvCol")),
    .assign (.name "candMode") .is (.at (.at (.name "YModes") (.name "mvRow")) (.name "mvCol")),
    .assign (.name "candSize") .is (.at (.at (.name "MiSizes") (.name "mvRow")) (.name "mvCol")),
    .branch (.between .eq (.name "candMode") (.name "GLOBAL_GLOBALMV"))
      (.block [
        .forLoop (.assign (.name "refList") .is (.num 0)) (.between .le (.name "refList") (.num 1)) (.step (.after (.name "refList") true))
          (.block [
            .branch (.between .gt (.at (.name "GmType") (.at (.name "RefFrame") (.name "refList"))) (.name "TRANSLATION"))
              (.block [
                .assign (.at (.name "candMvs") (.name "refList")) .is (.at (.name "GlobalMvs") (.name "refList"))]) .skip])]) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .invoke "process_7_10_2_10" [.at (.name "candMvs") (.name "i")] []]),
    .assign (.name "FoundMatch") .is (.num 1),
    .assign (.name "idx") .is (.num 0),
    .whileLoop (.between .and (.between .lt (.name "idx") (.name "NumMvFound")) (.paren (.between .or (.between .ne (.at (.name "candMvs") (.num 0)) (.at (.at (.name "RefStackMv") (.name "idx")) (.num 0))) (.between .ne (.at (.name "candMvs") (.num 1)) (.at (.at (.name "RefStackMv") (.name "idx")) (.num 1))))))
      (.step (.after (.name "idx") true)),
    .branch (.between .lt (.name "idx") (.name "NumMvFound"))
      (.assign (.at (.name "WeightStack") (.name "idx")) .plus (.name "weight"))
      (.branch (.between .lt (.name "NumMvFound") (.name "MAX_REF_MV_STACK_SIZE"))
        (.block [
          .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
            (.block [
              .assign (.at (.at (.name "RefStackMv") (.name "NumMvFound")) (.name "i")) .is (.at (.name "candMvs") (.name "i"))]),
          .assign (.at (.name "WeightStack") (.name "NumMvFound")) .is (.name "weight"),
          .assign (.name "NumMvFound") .is (.between .plus (.name "NumMvFound") (.num 1))])
        (.block [])),
    .branch (.between .eq (.call "has_newmv" [.name "candMode"]) (.num 1))
      (.block [
        .assign (.name "NewMvCount") .is (.between .plus (.name "NewMvCount") (.num 1))]) .skip]

/-- Av1 7.10.2.10, from its words. -/
def process_7_10_2_10 : Function where
  name := "process_7_10_2_10"
  «section» := "7.10.2.10"
  parameters := ["candMv"]
  body := [
    .branch (.between .eq (.name "allow_high_precision_mv") (.num 1))
      (.block [
        .give none]) .skip,
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .le (.name "i") (.num 1)) (.step (.after (.name "i") true))
      (.block [
        .branch (.name "force_integer_mv")
          (.block [
            .assign (.name "a") .is (.call "Abs" [.at (.name "candMv") (.name "i")]),
            .assign (.name "aInt") .is (.between .right (.paren (.between .plus (.name "a") (.num 3))) (.num 3)),
            .branch (.between .gt (.at (.name "candMv") (.name "i")) (.num 0))
              (.assign (.at (.name "candMv") (.name "i")) .is (.between .left (.name "aInt") (.num 3)))
              (.assign (.at (.name "candMv") (.name "i")) .is (.before .minus (.paren (.between .left (.name "aInt") (.num 3)))))])
          (.block [
            .branch (.between .bitAnd (.at (.name "candMv") (.name "i")) (.num 1))
              (.block [
                .branch (.between .gt (.at (.name "candMv") (.name "i")) (.num 0))
                  (.step (.after (.at (.name "candMv") (.name "i")) false))
                  (.step (.after (.at (.name "candMv") (.name "i")) true))]) .skip])])]

/-- Av1 7.10.2.11, from its words. -/
def process_7_10_2_11 : Function where
  name := "process_7_10_2_11"
  «section» := "7.10.2.11"
  parameters := ["start", "end", "isCompound"]
  body := [
    .whileLoop (.between .gt (.name "end") (.name "start"))
      (.block [
        .assign (.name "newEnd") .is (.name "start"),
        .forLoop (.assign (.name "idx") .is (.between .plus (.name "start") (.num 1))) (.between .lt (.name "idx") (.name "end")) (.step (.after (.name "idx") true))
          (.block [
            .branch (.between .lt (.at (.name "WeightStack") (.between .minus (.name "idx") (.num 1))) (.at (.name "WeightStack") (.name "idx")))
              (.block [
                .step (.call "swap_stack" [.between .minus (.name "idx") (.num 1), .name "idx"]),
                .assign (.name "newEnd") .is (.name "idx")]) .skip]),
        .assign (.name "end") .is (.name "newEnd")])]

/-- Av1 7.10.2.12, from its words. -/
def process_7_10_2_12 : Function where
  name := "process_7_10_2_12"
  «section» := "7.10.2.12"
  parameters := ["isCompound"]
  body := [
    .forLoop (.assign (.name "list") .is (.num 0)) (.between .lt (.name "list") (.num 2)) (.step (.after (.name "list") true))
      (.block [
        .assign (.at (.name "RefIdCount") (.name "list")) .is (.num 0),
        .assign (.at (.name "RefDiffCount") (.name "list")) .is (.num 0)]),
    .assign (.name "w4") .is (.call "Min" [.num 16, .at (.name "Num_4x4_Blocks_Wide") (.name "MiSize")]),
    .assign (.name "h4") .is (.call "Min" [.num 16, .at (.name "Num_4x4_Blocks_High") (.name "MiSize")]),
    .assign (.name "w4") .is (.call "Min" [.name "w4", .between .minus (.name "MiCols") (.name "MiCol")]),
    .assign (.name "h4") .is (.call "Min" [.name "h4", .between .minus (.name "MiRows") (.name "MiRow")]),
    .assign (.name "num4x4") .is (.call "Min" [.name "w4", .name "h4"]),
    .forLoop (.assign (.name "pass") .is (.num 0)) (.between .lt (.name "pass") (.num 2)) (.step (.after (.name "pass") true))
      (.block [
        .assign (.name "idx") .is (.num 0),
        .whileLoop (.between .and (.between .lt (.name "idx") (.name "num4x4")) (.between .lt (.name "NumMvFound") (.num 2)))
          (.block [
            .branch (.between .eq (.name "pass") (.num 0))
              (.block [
                .assign (.name "mvRow") .is (.between .minus (.name "MiRow") (.num 1)),
                .assign (.name "mvCol") .is (.between .plus (.name "MiCol") (.name "idx"))])
              (.block [
                .assign (.name "mvRow") .is (.between .plus (.name "MiRow") (.name "idx")),
                .assign (.name "mvCol") .is (.between .minus (.name "MiCol") (.num 1))]),
            .branch (.before .not (.call "is_inside" [.name "mvRow", .name "mvCol"]))
              (.leave) .skip,
            .step (.call "add_extra_mv_candidate" [.name "mvRow", .name "mvCol", .name "isCompound"]),
            .branch (.between .eq (.name "pass") (.num 0))
              (.block [
                .assign (.name "idx") .plus (.at (.name "Num_4x4_Blocks_Wide") (.at (.at (.name "MiSizes") (.name "mvRow")) (.name "mvCol")))])
              (.block [
                .assign (.name "idx") .plus (.at (.name "Num_4x4_Blocks_High") (.at (.at (.name "MiSizes") (.name "mvRow")) (.name "mvCol")))])])]),
    .branch (.between .eq (.name "isCompound") (.num 1))
      (.block [
        .forLoop (.assign (.name "list") .is (.num 0)) (.between .lt (.name "list") (.num 2)) (.step (.after (.name "list") true))
          (.block [
            .assign (.name "compCount") .is (.num 0),
            .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.at (.name "RefIdCount") (.name "list"))) (.step (.after (.name "idx") true))
              (.block [
                .assign (.at (.at (.name "combinedMvs") (.name "compCount")) (.name "list")) .is (.at (.at (.name "RefIdMvs") (.name "list")) (.name "idx")),
                .step (.after (.name "compCount") true)]),
            .forLoop (.assign (.name "idx") .is (.num 0)) (.between .and (.between .lt (.name "idx") (.at (.name "RefDiffCount") (.name "list"))) (.between .lt (.name "compCount") (.num 2))) (.step (.after (.name "idx") true))
              (.block [
                .assign (.at (.at (.name "combinedMvs") (.name "compCount")) (.name "list")) .is (.at (.at (.name "RefDiffMvs") (.name "list")) (.name "idx")),
                .step (.after (.name "compCount") true)]),
            .whileLoop (.between .lt (.name "compCount") (.num 2))
              (.block [
                .assign (.at (.at (.name "combinedMvs") (.name "compCount")) (.name "list")) .is (.at (.name "GlobalMvs") (.name "list")),
                .step (.after (.name "compCount") true)])]),
        .branch (.between .eq (.name "NumMvFound") (.num 1))
          (.block [
            .branch (.between .and (.between .eq (.at (.at (.name "combinedMvs") (.num 0)) (.num 0)) (.at (.at (.name "RefStackMv") (.num 0)) (.num 0))) (.between .eq (.at (.at (.name "combinedMvs") (.num 0)) (.num 1)) (.at (.at (.name "RefStackMv") (.num 0)) (.num 1))))
              (.block [
                .assign (.at (.at (.name "RefStackMv") (.name "NumMvFound")) (.num 0)) .is (.at (.at (.name "combinedMvs") (.num 1)) (.num 0)),
                .assign (.at (.at (.name "RefStackMv") (.name "NumMvFound")) (.num 1)) .is (.at (.at (.name "combinedMvs") (.num 1)) (.num 1))])
              (.block [
                .assign (.at (.at (.name "RefStackMv") (.name "NumMvFound")) (.num 0)) .is (.at (.at (.name "combinedMvs") (.num 0)) (.num 0)),
                .assign (.at (.at (.name "RefStackMv") (.name "NumMvFound")) (.num 1)) .is (.at (.at (.name "combinedMvs") (.num 0)) (.num 1))]),
            .assign (.at (.name "WeightStack") (.name "NumMvFound")) .is (.num 2),
            .step (.after (.name "NumMvFound") true)])
          (.block [
            .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.num 2)) (.step (.after (.name "idx") true))
              (.block [
                .assign (.at (.at (.name "RefStackMv") (.name "NumMvFound")) (.num 0)) .is (.at (.at (.name "combinedMvs") (.name "idx")) (.num 0)),
                .assign (.at (.at (.name "RefStackMv") (.name "NumMvFound")) (.num 1)) .is (.at (.at (.name "combinedMvs") (.name "idx")) (.num 1)),
                .assign (.at (.name "WeightStack") (.name "NumMvFound")) .is (.num 2),
                .step (.after (.name "NumMvFound") true)])])]) .skip,
    .branch (.between .eq (.name "isCompound") (.num 0))
      (.block [
        .forLoop (.assign (.name "idx") .is (.name "NumMvFound")) (.between .lt (.name "idx") (.num 2)) (.step (.after (.name "idx") true))
          (.block [
            .assign (.at (.at (.name "RefStackMv") (.name "idx")) (.num 0)) .is (.at (.name "GlobalMvs") (.num 0))])]) .skip]

/-- Av1 7.10.2.13, from its words. -/
def process_7_10_2_13 : Function where
  name := "process_7_10_2_13"
  «section» := "7.10.2.13"
  parameters := ["mvRow", "mvCol", "isCompound"]
  body := [
    .branch (.name "isCompound")
      (.block [
        .forLoop (.assign (.name "candList") .is (.num 0)) (.between .lt (.name "candList") (.num 2)) (.step (.after (.name "candList") true))
          (.block [
            .assign (.name "candRef") .is (.at (.at (.at (.name "RefFrames") (.name "mvRow")) (.name "mvCol")) (.name "candList")),
            .branch (.between .gt (.name "candRef") (.name "INTRA_FRAME"))
              (.block [
                .forLoop (.assign (.name "list") .is (.num 0)) (.between .lt (.name "list") (.num 2)) (.step (.after (.name "list") true))
                  (.block [
                    .assign (.name "candMv") .is (.at (.at (.at (.name "Mvs") (.name "mvRow")) (.name "mvCol")) (.name "candList")),
                    .branch (.between .and (.between .eq (.name "candRef") (.at (.name "RefFrame") (.name "list"))) (.between .lt (.at (.name "RefIdCount") (.name "list")) (.num 2)))
                      (.block [
                        .assign (.at (.at (.name "RefIdMvs") (.name "list")) (.at (.name "RefIdCount") (.name "list"))) .is (.name "candMv"),
                        .step (.after (.at (.name "RefIdCount") (.name "list")) true)])
                      (.branch (.between .lt (.at (.name "RefDiffCount") (.name "list")) (.num 2))
                        (.block [
                          .branch (.between .ne (.at (.name "RefFrameSignBias") (.name "candRef")) (.at (.name "RefFrameSignBias") (.at (.name "RefFrame") (.name "list"))))
                            (.block [
                              .assign (.at (.name "candMv") (.num 0)) .times (.before .minus (.num 1)),
                              .assign (.at (.name "candMv") (.num 1)) .times (.before .minus (.num 1))]) .skip,
                          .assign (.at (.at (.name "RefDiffMvs") (.name "list")) (.at (.name "RefDiffCount") (.name "list"))) .is (.name "candMv"),
                          .step (.after (.at (.name "RefDiffCount") (.name "list")) true)]) .skip)])]) .skip])])
      (.block [
        .forLoop (.assign (.name "candList") .is (.num 0)) (.between .lt (.name "candList") (.num 2)) (.step (.after (.name "candList") true))
          (.block [
            .assign (.name "candRef") .is (.at (.at (.at (.name "RefFrames") (.name "mvRow")) (.name "mvCol")) (.name "candList")),
            .branch (.between .gt (.name "candRef") (.name "INTRA_FRAME"))
              (.block [
                .assign (.name "candMv") .is (.at (.at (.at (.name "Mvs") (.name "mvRow")) (.name "mvCol")) (.name "candList")),
                .branch (.between .ne (.at (.name "RefFrameSignBias") (.name "candRef")) (.at (.name "RefFrameSignBias") (.at (.name "RefFrame") (.num 0))))
                  (.block [
                    .assign (.at (.name "candMv") (.num 0)) .times (.before .minus (.num 1)),
                    .assign (.at (.name "candMv") (.num 1)) .times (.before .minus (.num 1))]) .skip,
                .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.name "NumMvFound")) (.step (.after (.name "idx") true))
                  (.block [
                    .branch (.between .eq (.name "candMv") (.at (.at (.name "RefStackMv") (.name "idx")) (.num 0)))
                      (.leave) .skip]),
                .branch (.between .eq (.name "idx") (.name "NumMvFound"))
                  (.block [
                    .assign (.at (.at (.name "RefStackMv") (.name "idx")) (.num 0)) .is (.name "candMv"),
                    .assign (.at (.name "WeightStack") (.name "idx")) .is (.num 2),
                    .step (.after (.name "NumMvFound") true)]) .skip]) .skip])])]

/-- Av1 7.10.2.14, from its words. -/
def process_7_10_2_14 : Function where
  name := "process_7_10_2_14"
  «section» := "7.10.2.14"
  parameters := ["isCompound", "numNew"]
  body := [
    .assign (.name "bw") .is (.at (.name "Block_Width") (.name "MiSize")),
    .assign (.name "bh") .is (.at (.name "Block_Height") (.name "MiSize")),
    .assign (.name "numLists") .is (.paren (.choice (.name "isCompound") (.num 2) (.num 1))),
    .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.name "NumMvFound")) (.step (.after (.name "idx") true))
      (.block [
        .assign (.name "z") .is (.num 0),
        .branch (.between .lt (.between .plus (.name "idx") (.num 1)) (.name "NumMvFound"))
          (.block [
            .assign (.name "w0") .is (.at (.name "WeightStack") (.name "idx")),
            .assign (.name "w1") .is (.at (.name "WeightStack") (.between .plus (.name "idx") (.num 1))),
            .branch (.between .ge (.name "w0") (.name "REF_CAT_LEVEL"))
              (.block [
                .branch (.between .lt (.name "w1") (.name "REF_CAT_LEVEL"))
                  (.block [
                    .assign (.name "z") .is (.num 1)]) .skip])
              (.block [
                .assign (.name "z") .is (.num 2)])]) .skip,
        .assign (.at (.name "DrlCtxStack") (.name "idx")) .is (.name "z")]),
    .forLoop (.assign (.name "list") .is (.num 0)) (.between .lt (.name "list") (.name "numLists")) (.step (.after (.name "list") true))
      (.block [
        .forLoop (.assign (.name "idx") .is (.num 0)) (.between .lt (.name "idx") (.name "NumMvFound")) (.step (.after (.name "idx") true))
          (.block [
            .assign (.name "refMv") .is (.at (.at (.name "RefStackMv") (.name "idx")) (.name "list")),
            .assign (.at (.name "refMv") (.num 0)) .is (.call "clamp_mv_row" [.at (.name "refMv") (.num 0), .between .plus (.name "MV_BORDER") (.between .times (.name "bh") (.num 8))]),
            .assign (.at (.name "refMv") (.num 1)) .is (.call "clamp_mv_col" [.at (.name "refMv") (.num 1), .between .plus (.name "MV_BORDER") (.between .times (.name "bw") (.num 8))]),
            .assign (.at (.at (.name "RefStackMv") (.name "idx")) (.name "list")) .is (.name "refMv")])]),
    .branch (.between .eq (.name "CloseMatches") (.num 0))
      (.block [
        .assign (.name "NewMvContext") .is (.call "Min" [.name "TotalMatches", .num 1]),
        .assign (.name "RefMvContext") .is (.name "TotalMatches")])
      (.branch (.between .eq (.name "CloseMatches") (.num 1))
        (.block [
          .assign (.name "NewMvContext") .is (.between .minus (.num 3) (.call "Min" [.name "numNew", .num 1])),
          .assign (.name "RefMvContext") .is (.between .plus (.num 2) (.name "TotalMatches"))])
        (.block [
          .assign (.name "NewMvContext") .is (.between .minus (.num 5) (.call "Min" [.name "numNew", .num 1])),
          .assign (.name "RefMvContext") .is (.num 5)]))]

/-- Av1 7.10.3, from its words. -/
def process_7_10_3 : Function where
  name := "process_7_10_3"
  «section» := "7.10.3"
  parameters := []
  body := [
    .give (some (.call "has_overlappable_candidates" []))]

/-- Av1 7.10.4.1, from its words. -/
def process_7_10_4_1 : Function where
  name := "process_7_10_4_1"
  «section» := "7.10.4.1"
  parameters := []
  body := [
    .assign (.name "NumSamples") .is (.num 0),
    .assign (.name "NumSamplesScanned") .is (.num 0),
    .assign (.name "w4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "MiSize")),
    .assign (.name "h4") .is (.at (.name "Num_4x4_Blocks_High") (.name "MiSize")),
    .assign (.name "doTopLeft") .is (.num 1),
    .assign (.name "doTopRight") .is (.num 1),
    .branch (.name "AvailU")
      (.block [
        .assign (.name "srcSize") .is (.at (.at (.name "MiSizes") (.between .minus (.name "MiRow") (.num 1))) (.name "MiCol")),
        .assign (.name "srcW") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "srcSize")),
        .branch (.between .le (.name "w4") (.name "srcW"))
          (.block [
            .assign (.name "colOffset") .is (.before .minus (.paren (.between .bitAnd (.name "MiCol") (.paren (.between .minus (.name "srcW") (.num 1)))))),
            .branch (.between .lt (.name "colOffset") (.num 0))
              (.assign (.name "doTopLeft") .is (.num 0)) .skip,
            .branch (.between .gt (.between .plus (.name "colOffset") (.name "srcW")) (.name "w4"))
              (.assign (.name "doTopRight") .is (.num 0)) .skip,
            .step (.call "add_sample" [.before .minus (.num 1), .num 0])])
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.call "Min" [.name "w4", .between .minus (.name "MiCols") (.name "MiCol")])) (.assign (.name "i") .plus (.name "miStep"))
              (.block [
                .assign (.name "srcSize") .is (.at (.at (.name "MiSizes") (.between .minus (.name "MiRow") (.num 1))) (.between .plus (.name "MiCol") (.name "i"))),
                .assign (.name "srcW") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "srcSize")),
                .assign (.name "miStep") .is (.call "Min" [.name "w4", .name "srcW"]),
                .step (.call "add_sample" [.before .minus (.num 1), .name "i"])])])]) .skip,
    .branch (.name "AvailL")
      (.block [
        .assign (.name "srcSize") .is (.at (.at (.name "MiSizes") (.name "MiRow")) (.between .minus (.name "MiCol") (.num 1))),
        .assign (.name "srcH") .is (.at (.name "Num_4x4_Blocks_High") (.name "srcSize")),
        .branch (.between .le (.name "h4") (.name "srcH"))
          (.block [
            .assign (.name "rowOffset") .is (.before .minus (.paren (.between .bitAnd (.name "MiRow") (.paren (.between .minus (.name "srcH") (.num 1)))))),
            .branch (.between .lt (.name "rowOffset") (.num 0))
              (.assign (.name "doTopLeft") .is (.num 0)) .skip,
            .step (.call "add_sample" [.num 0, .before .minus (.num 1)])])
          (.block [
            .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.call "Min" [.name "h4", .between .minus (.name "MiRows") (.name "MiRow")])) (.assign (.name "i") .plus (.name "miStep"))
              (.block [
                .assign (.name "srcSize") .is (.at (.at (.name "MiSizes") (.between .plus (.name "MiRow") (.name "i"))) (.between .minus (.name "MiCol") (.num 1))),
                .assign (.name "srcH") .is (.at (.name "Num_4x4_Blocks_High") (.name "srcSize")),
                .assign (.name "miStep") .is (.call "Min" [.name "h4", .name "srcH"]),
                .step (.call "add_sample" [.name "i", .before .minus (.num 1)])])])]) .skip,
    .branch (.name "doTopLeft")
      (.block [
        .step (.call "add_sample" [.before .minus (.num 1), .before .minus (.num 1)])]) .skip,
    .branch (.name "doTopRight")
      (.block [
        .branch (.between .le (.call "Max" [.name "w4", .name "h4"]) (.num 16))
          (.block [
            .step (.call "add_sample" [.before .minus (.num 1), .name "w4"])]) .skip]) .skip,
    .branch (.between .and (.between .eq (.name "NumSamples") (.num 0)) (.between .gt (.name "NumSamplesScanned") (.num 0)))
      (.assign (.name "NumSamples") .is (.num 1)) .skip]

/-- Av1 7.10.4.2, from its words. -/
def process_7_10_4_2 : Function where
  name := "process_7_10_4_2"
  «section» := "7.10.4.2"
  parameters := ["deltaRow", "deltaCol"]
  body := [
    .branch (.between .ge (.name "NumSamplesScanned") (.name "LEAST_SQUARES_SAMPLES_MAX"))
      (.block [
        .give none]) .skip,
    .assign (.name "mvRow") .is (.between .plus (.name "MiRow") (.name "deltaRow")),
    .assign (.name "mvCol") .is (.between .plus (.name "MiCol") (.name "deltaCol")),
    .branch (.between .eq (.call "is_inside" [.name "mvRow", .name "mvCol"]) (.num 0))
      (.block [
        .give none]) .skip,
    .branch (.before .not (.there (.at (.at (.at (.name "RefFrames") (.name "mvRow")) (.name "mvCol")) (.num 0))))
      (.block [
        .give none]) .skip,
    .branch (.between .ne (.at (.at (.at (.name "RefFrames") (.name "mvRow")) (.name "mvCol")) (.num 0)) (.at (.name "RefFrame") (.num 0)))
      (.block [
        .give none]) .skip,
    .branch (.between .ne (.at (.at (.at (.name "RefFrames") (.name "mvRow")) (.name "mvCol")) (.num 1)) (.name "NONE"))
      (.block [
        .give none]) .skip,
    .assign (.name "candSz") .is (.at (.at (.name "MiSizes") (.name "mvRow")) (.name "mvCol")),
    .assign (.name "candW4") .is (.at (.name "Num_4x4_Blocks_Wide") (.name "candSz")),
    .assign (.name "candH4") .is (.at (.name "Num_4x4_Blocks_High") (.name "candSz")),
    .assign (.name "candRow") .is (.between .bitAnd (.name "mvRow") (.before .flip (.paren (.between .minus (.name "candH4") (.num 1))))),
    .assign (.name "candCol") .is (.between .bitAnd (.name "mvCol") (.before .flip (.paren (.between .minus (.name "candW4") (.num 1))))),
    .assign (.name "midY") .is (.between .minus (.between .plus (.between .times (.name "candRow") (.num 4)) (.between .times (.name "candH4") (.num 2))) (.num 1)),
    .assign (.name "midX") .is (.between .minus (.between .plus (.between .times (.name "candCol") (.num 4)) (.between .times (.name "candW4") (.num 2))) (.num 1)),
    .assign (.name "threshold") .is (.call "Clip3" [.num 16, .num 112, .call "Max" [.at (.name "Block_Width") (.name "MiSize"), .at (.name "Block_Height") (.name "MiSize")]]),
    .assign (.name "mvDiffRow") .is (.call "Abs" [.between .minus (.at (.at (.at (.at (.name "Mvs") (.name "candRow")) (.name "candCol")) (.num 0)) (.num 0)) (.at (.at (.name "Mv") (.num 0)) (.num 0))]),
    .assign (.name "mvDiffCol") .is (.call "Abs" [.between .minus (.at (.at (.at (.at (.name "Mvs") (.name "candRow")) (.name "candCol")) (.num 0)) (.num 1)) (.at (.at (.name "Mv") (.num 0)) (.num 1))]),
    .assign (.name "valid") .is (.paren (.between .le (.paren (.between .plus (.name "mvDiffRow") (.name "mvDiffCol"))) (.name "threshold"))),
    .assign (.at (.name "cand") (.num 0)) .is (.between .times (.name "midY") (.num 8)),
    .assign (.at (.name "cand") (.num 1)) .is (.between .times (.name "midX") (.num 8)),
    .assign (.at (.name "cand") (.num 2)) .is (.between .plus (.between .times (.name "midY") (.num 8)) (.at (.at (.at (.at (.name "Mvs") (.name "candRow")) (.name "candCol")) (.num 0)) (.num 0))),
    .assign (.at (.name "cand") (.num 3)) .is (.between .plus (.between .times (.name "midX") (.num 8)) (.at (.at (.at (.at (.name "Mvs") (.name "candRow")) (.name "candCol")) (.num 0)) (.num 1))),
    .assign (.name "NumSamplesScanned") .plus (.num 1),
    .branch (.between .and (.between .eq (.name "valid") (.num 0)) (.between .gt (.name "NumSamplesScanned") (.num 1)))
      (.block [
        .give none]) .skip,
    .forLoop (.assign (.name "j") .is (.num 0)) (.between .le (.name "j") (.num 3)) (.step (.after (.name "j") true))
      (.block [
        .assign (.at (.at (.name "CandList") (.name "NumSamples")) (.name "j")) .is (.at (.name "cand") (.name "j"))]),
    .branch (.between .eq (.name "valid") (.num 1))
      (.block [
        .assign (.name "NumSamples") .plus (.num 1)]) .skip]

end Codecs.Av1
