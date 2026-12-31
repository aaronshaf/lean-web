-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 6.4 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 6.4, from its words. -/
def process_6_4 : Function where
  name := "process_6_4"
  «section» := "6.4"
  parameters := []
  body := []

/-- H264 6.4.1, from its words. -/
def process_6_4_1 : Function where
  name := "process_6_4_1"
  «section» := "6.4.1"
  parameters := []
  body := [
    .step (.call "section 6.4.1, 4" []),
    .assign (.name "x") .is (.call "InverseRasterScan" [.name "mbAddr", .num 16, .num 16, .name "PicWidthInSamples_L", .num 0]),
    .assign (.name "y") .is (.call "InverseRasterScan" [.name "mbAddr", .num 16, .num 16, .name "PicWidthInSamples_L", .num 1]),
    .step (.call "section 6.4.1, 7" [])]

/-- H264 6.4.2, from its words. -/
def process_6_4_2 : Function where
  name := "process_6_4_2"
  «section» := "6.4.2"
  parameters := []
  body := [
    .step (.call "section 6.4.2, 5" [])]

/-- H264 6.4.2.1, from its words. -/
def process_6_4_2_1 : Function where
  name := "process_6_4_2_1"
  «section» := "6.4.2.1"
  parameters := []
  body := [
    .assign (.name "x") .is (.call "InverseRasterScan" [.name "mbPartIdx", .call "MbPartWidth" [.name "mb_type"], .call "MbPartHeight" [.name "mb_type"], .num 16, .num 0]),
    .assign (.name "y") .is (.call "InverseRasterScan" [.name "mbPartIdx", .call "MbPartWidth" [.name "mb_type"], .call "MbPartHeight" [.name "mb_type"], .num 16, .num 1])]

/-- H264 6.4.2.2, from its words. -/
def process_6_4_2_2 : Function where
  name := "process_6_4_2_2"
  «section» := "6.4.2.2"
  parameters := []
  body := [
    .step (.call "section 6.4.2.2, 4" []),
    .assign (.name "x") .is (.call "InverseRasterScan" [.name "subMbPartIdx", .call "SubMbPartWidth" [.at (.name "sub_mb_type") (.name "mbPartIdx")], .call "SubMbPartHeight" [.at (.name "sub_mb_type") (.name "mbPartIdx")], .num 8, .num 0]),
    .assign (.name "y") .is (.call "InverseRasterScan" [.name "subMbPartIdx", .call "SubMbPartWidth" [.at (.name "sub_mb_type") (.name "mbPartIdx")], .call "SubMbPartHeight" [.at (.name "sub_mb_type") (.name "mbPartIdx")], .num 8, .num 1]),
    .step (.call "section 6.4.2.2, 7" []),
    .assign (.name "x") .is (.call "InverseRasterScan" [.name "subMbPartIdx", .num 4, .num 4, .num 8, .num 0]),
    .assign (.name "y") .is (.call "InverseRasterScan" [.name "subMbPartIdx", .num 4, .num 4, .num 8, .num 1])]

/-- H264 6.4.3, from its words. -/
def process_6_4_3 : Function where
  name := "process_6_4_3"
  «section» := "6.4.3"
  parameters := []
  body := [
    .assign (.name "x") .is (.between .plus (.call "InverseRasterScan" [.between .over (.name "luma4x4BlkIdx") (.num 4), .num 8, .num 8, .num 16, .num 0]) (.call "InverseRasterScan" [.between .mod (.name "luma4x4BlkIdx") (.num 4), .num 4, .num 4, .num 8, .num 0])),
    .assign (.name "y") .is (.between .plus (.call "InverseRasterScan" [.between .over (.name "luma4x4BlkIdx") (.num 4), .num 8, .num 8, .num 16, .num 1]) (.call "InverseRasterScan" [.between .mod (.name "luma4x4BlkIdx") (.num 4), .num 4, .num 4, .num 8, .num 1]))]

/-- H264 6.4.4, from its words. -/
def process_6_4_4 : Function where
  name := "process_6_4_4"
  «section» := "6.4.4"
  parameters := []
  body := [
    .step (.call "section 6.4.4, 1" []),
    .step (.call "section 6.4.4, 2" [])]

/-- H264 6.4.5, from its words. -/
def process_6_4_5 : Function where
  name := "process_6_4_5"
  «section» := "6.4.5"
  parameters := []
  body := [
    .assign (.name "x") .is (.call "InverseRasterScan" [.name "luma8x8BlkIdx", .num 8, .num 8, .num 16, .num 0]),
    .assign (.name "y") .is (.call "InverseRasterScan" [.name "luma8x8BlkIdx", .num 8, .num 8, .num 16, .num 1])]

/-- H264 6.4.6, from its words. -/
def process_6_4_6 : Function where
  name := "process_6_4_6"
  «section» := "6.4.6"
  parameters := []
  body := [
    .step (.call "section 6.4.6, 1" []),
    .step (.call "section 6.4.6, 2" [])]

/-- H264 6.4.7, from its words. -/
def process_6_4_7 : Function where
  name := "process_6_4_7"
  «section» := "6.4.7"
  parameters := []
  body := [
    .assign (.name "x") .is (.call "InverseRasterScan" [.name "chroma4x4BlkIdx", .num 4, .num 4, .num 8, .num 0]),
    .assign (.name "y") .is (.call "InverseRasterScan" [.name "chroma4x4BlkIdx", .num 4, .num 4, .num 8, .num 1])]

/-- H264 6.4.8, from its words. -/
def process_6_4_8 : Function where
  name := "process_6_4_8"
  «section» := "6.4.8"
  parameters := []
  body := [
    .step (.call "section 6.4.8, 4" [])]

/-- H264 6.4.9, from its words. -/
def process_6_4_9 : Function where
  name := "process_6_4_9"
  «section» := "6.4.9"
  parameters := []
  body := [
    .step (.call "section 6.4.9, 1" []),
    .step (.call "section 6.4.9, 3" []),
    .step (.call "section 6.4.9, 4" []),
    .step (.call "section 6.4.9, 5" []),
    .step (.call "section 6.4.9, 6" []),
    .step (.call "section 6.4.9, table 8" []),
    .step (.call "section 6.4.9, 9" []),
    .step (.call "section 6.4.9, 11" []),
    .step (.call "section 6.4.9, 12" []),
    .step (.call "section 6.4.9, 14" [])]

/-- H264 6.4.10, from its words. -/
def process_6_4_10 : Function where
  name := "process_6_4_10"
  «section» := "6.4.10"
  parameters := []
  body := [
    .step (.call "section 6.4.10, 1" []),
    .step (.call "section 6.4.10, 3" []),
    .step (.call "section 6.4.10, 4" []),
    .step (.call "section 6.4.10, 5" []),
    .step (.call "section 6.4.10, 6" []),
    .step (.call "section 6.4.10, table 9" []),
    .step (.call "section 6.4.10, 10" []),
    .step (.call "section 6.4.10, 12" []),
    .step (.call "section 6.4.10, 13" []),
    .step (.call "section 6.4.10, 15" [])]

/-- H264 6.4.11, from its words. -/
def process_6_4_11 : Function where
  name := "process_6_4_11"
  «section» := "6.4.11"
  parameters := []
  body := [
    .step (.call "section 6.4.11, 8" []),
    .step (.call "section 6.4.11, table 11" [])]

/-- H264 6.4.11.1, from its words. -/
def process_6_4_11_1 : Function where
  name := "process_6_4_11_1"
  «section» := "6.4.11.1"
  parameters := []
  body := [
    .step (.call "section 6.4.11.1, 2" []),
    .step (.call "section 6.4.11.1, 3" []),
    .step (.call "section 6.4.11.1, 5" []),
    .step (.call "section 6.4.11.1, 7" [])]

/-- H264 6.4.11.2, from its words. -/
def process_6_4_11_2 : Function where
  name := "process_6_4_11_2"
  «section» := "6.4.11.2"
  parameters := []
  body := [
    .step (.call "section 6.4.11.2, 2" []),
    .step (.call "section 6.4.11.2, 4" []),
    .step (.call "section 6.4.11.2, 5" []),
    .step (.call "section 6.4.11.2, 6" []),
    .step (.call "section 6.4.11.2, 7" []),
    .step (.call "section 6.4.11.2, 9" []),
    .assign (.name "xN") .is (.between .plus (.between .times (.paren (.between .mod (.name "luma8x8BlkIdx") (.num 2))) (.num 8)) (.name "xD")),
    .assign (.name "yN") .is (.between .plus (.between .times (.paren (.between .over (.name "luma8x8BlkIdx") (.num 2))) (.num 8)) (.name "yD")),
    .step (.call "section 6.4.11.2, 15" []),
    .step (.call "section 6.4.11.2, 19" []),
    .step (.call "section 6.4.11.2, 20" [])]

/-- H264 6.4.11.3, from its words. -/
def process_6_4_11_3 : Function where
  name := "process_6_4_11_3"
  «section» := "6.4.11.3"
  parameters := []
  body := [
    .step (.call "section 6.4.11.3, 1" []),
    .step (.call "section 6.4.11.3, 2" [])]

/-- H264 6.4.11.4, from its words. -/
def process_6_4_11_4 : Function where
  name := "process_6_4_11_4"
  «section» := "6.4.11.4"
  parameters := []
  body := [
    .step (.call "section 6.4.11.4, 3" []),
    .step (.call "section 6.4.11.4, 4" []),
    .step (.call "section 6.4.11.4, 5" []),
    .step (.call "section 6.4.11.4, 6" []),
    .step (.call "section 6.4.11.4, 8" []),
    .step (.call "section 6.4.11.4, 10" []),
    .assign (.name "xN") .is (.between .plus (.name "x") (.name "xD")),
    .assign (.name "yN") .is (.between .plus (.name "y") (.name "yD")),
    .step (.call "section 6.4.11.4, 16" []),
    .step (.call "section 6.4.11.4, 20" []),
    .step (.call "section 6.4.11.4, 21" [])]

/-- H264 6.4.11.5, from its words. -/
def process_6_4_11_5 : Function where
  name := "process_6_4_11_5"
  «section» := "6.4.11.5"
  parameters := []
  body := [
    .step (.call "section 6.4.11.5, 1" []),
    .step (.call "section 6.4.11.5, 4" []),
    .step (.call "section 6.4.11.5, 5" []),
    .step (.call "section 6.4.11.5, 6" []),
    .step (.call "section 6.4.11.5, 7" []),
    .step (.call "section 6.4.11.5, 9" []),
    .step (.call "section 6.4.11.5, 11" []),
    .assign (.name "xN") .is (.between .plus (.name "x") (.name "xD")),
    .assign (.name "yN") .is (.between .plus (.name "y") (.name "yD")),
    .step (.call "section 6.4.11.5, 17" []),
    .step (.call "section 6.4.11.5, 21" []),
    .step (.call "section 6.4.11.5, 22" [])]

/-- H264 6.4.11.6, from its words. -/
def process_6_4_11_6 : Function where
  name := "process_6_4_11_6"
  «section» := "6.4.11.6"
  parameters := []
  body := [
    .step (.call "section 6.4.11.6, 1" []),
    .step (.call "section 6.4.11.6, 2" [])]

/-- H264 6.4.11.7, from its words. -/
def process_6_4_11_7 : Function where
  name := "process_6_4_11_7"
  «section» := "6.4.11.7"
  parameters := []
  body := [
    .step (.call "section 6.4.11.7, 2" []),
    .step (.call "section 6.4.11.7, 3" []),
    .step (.call "section 6.4.11.7, 4" []),
    .step (.call "section 6.4.11.7, 6" []),
    .step (.call "section 6.4.11.7, 7" []),
    .step (.call "section 6.4.11.7, 8" []),
    .step (.call "section 6.4.11.7, 9" []),
    .step (.call "section 6.4.11.7, 11" []),
    .step (.call "section 6.4.11.7, 15" []),
    .step (.call "section 6.4.11.7, 16" []),
    .branch (.paren (.between .or (.between .or (.between .eq (.name "mb_type") (.name "P_Skip")) (.between .eq (.name "mb_type") (.name "B_Skip"))) (.between .eq (.name "mb_type") (.name "B_Direct_16x16"))))
      (.block [
        .assign (.name "predPartWidth") .is (.num 16)])
      (.branch (.between .eq (.name "mb_type") (.name "B_8x8"))
        (.block [
          .branch (.between .eq (.name "currSubMbType") (.name "B_Direct_8x8"))
            (.block [
              .assign (.name "predPartWidth") .is (.num 16)])
            (.block [
              .assign (.name "predPartWidth") .is (.call "SubMbPartWidth" [.at (.name "sub_mb_type") (.name "mbPartIdx")])])])
        (.branch (.paren (.between .or (.between .eq (.name "mb_type") (.name "P_8x8")) (.between .eq (.name "mb_type") (.name "P_8x8ref0"))))
          (.block [
            .assign (.name "predPartWidth") .is (.call "SubMbPartWidth" [.at (.name "sub_mb_type") (.name "mbPartIdx")])])
          (.block [
            .assign (.name "predPartWidth") .is (.call "MbPartWidth" [.name "mb_type"])]))),
    .step (.call "section 6.4.11.7, 26" []),
    .assign (.name "xN") .is (.between .plus (.between .plus (.name "x") (.name "xS")) (.name "xD")),
    .assign (.name "yN") .is (.between .plus (.between .plus (.name "y") (.name "yS")) (.name "yD")),
    .step (.call "section 6.4.11.7, 32" []),
    .step (.call "section 6.4.11.7, 36" []),
    .step (.call "section 6.4.11.7, 37" [])]

/-- H264 6.4.12, from its words. -/
def process_6_4_12 : Function where
  name := "process_6_4_12"
  «section» := "6.4.12"
  parameters := []
  body := [
    .step (.call "section 6.4.12, 3" []),
    .step (.call "section 6.4.12, 4" []),
    .step (.call "section 6.4.12, 6" []),
    .assign (.name "maxW") .is (.num 16),
    .assign (.name "maxH") .is (.num 16),
    .step (.call "section 6.4.12, 8" []),
    .assign (.name "maxW") .is (.name "MbWidthC"),
    .assign (.name "maxH") .is (.name "MbHeightC"),
    .step (.call "section 6.4.12, 12" []),
    .step (.call "section 6.4.12, 13" [])]

/-- H264 6.4.13, from its words. -/
def process_6_4_13 : Function where
  name := "process_6_4_13"
  «section» := "6.4.13"
  parameters := []
  body := []

/-- H264 6.4.13.1, from its words. -/
def process_6_4_13_1 : Function where
  name := "process_6_4_13_1"
  «section» := "6.4.13.1"
  parameters := []
  body := [
    .assign (.name "luma4x4BlkIdx") .is (.between .plus (.between .plus (.between .plus (.between .times (.num 8) (.paren (.between .over (.name "yP") (.num 8)))) (.between .times (.num 4) (.paren (.between .over (.name "xP") (.num 8))))) (.between .times (.num 2) (.paren (.between .over (.paren (.between .mod (.name "yP") (.num 8))) (.num 4))))) (.paren (.between .over (.paren (.between .mod (.name "xP") (.num 8))) (.num 4))))]

/-- H264 6.4.13.2, from its words. -/
def process_6_4_13_2 : Function where
  name := "process_6_4_13_2"
  «section» := "6.4.13.2"
  parameters := []
  body := [
    .step (.call "section 6.4.13.2, 1" []),
    .assign (.name "chroma4x4BlkIdx") .is (.between .plus (.between .times (.num 2) (.paren (.between .over (.name "yP") (.num 4)))) (.paren (.between .over (.name "xP") (.num 4))))]

/-- H264 6.4.13.3, from its words. -/
def process_6_4_13_3 : Function where
  name := "process_6_4_13_3"
  «section» := "6.4.13.3"
  parameters := []
  body := [
    .step (.call "section 6.4.13.3, 2" []),
    .assign (.name "luma8x8BlkIdx") .is (.between .plus (.between .times (.num 2) (.paren (.between .over (.name "yP") (.num 8)))) (.paren (.between .over (.name "xP") (.num 8))))]

/-- H264 6.4.13.4, from its words. -/
def process_6_4_13_4 : Function where
  name := "process_6_4_13_4"
  «section» := "6.4.13.4"
  parameters := []
  body := [
    .step (.call "section 6.4.13.4, 2" []),
    .step (.call "section 6.4.13.4, 3" []),
    .step (.call "section 6.4.13.4, 4" []),
    .step (.call "section 6.4.13.4, 6" []),
    .step (.call "section 6.4.13.4, 7" []),
    .step (.call "section 6.4.13.4, 9" []),
    .step (.call "section 6.4.13.4, 10" []),
    .step (.call "section 6.4.13.4, 13" []),
    .step (.call "section 6.4.13.4, 14" []),
    .step (.call "section 6.4.13.4, 16" [])]

end Codecs.H264
