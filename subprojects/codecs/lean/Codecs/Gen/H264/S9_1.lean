-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 9.1 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 9.1, from its words. -/
def code_num : Function where
  name := "code_num"
  «section» := "9.1"
  parameters := []
  body := [
    .assign (.name "leadingZeroBits") .is (.before .minus (.num 1)),
    .forLoop (.assign (.name "b") .is (.num 0)) (.before .not (.name "b")) (.step (.after (.name "leadingZeroBits") true))
      (.assign (.name "b") .is (.call "read_bits" [.num 1])),
    .give (some (.between .plus (.between .minus (.paren (.between .left (.num 1) (.name "leadingZeroBits"))) (.num 1)) (.call "read_bits" [.name "leadingZeroBits"])))]

/-- H264 9.1, from its words. -/
def ue : Function where
  name := "ue"
  «section» := "9.1"
  parameters := []
  body := [
    .give (some (.call "code_num" []))]

/-- H264 9.1, from its words. -/
def se : Function where
  name := "se"
  «section» := "9.1"
  parameters := []
  body := [
    .give (some (.call "signed_code" [.call "code_num" []]))]

/-- H264 9.1.1, from its words. -/
def signed_code : Function where
  name := "signed_code"
  «section» := "9.1.1"
  parameters := ["k"]
  body := [
    .give (some (.choice (.between .eq (.between .mod (.name "k") (.num 2)) (.num 1)) (.between .over (.paren (.between .plus (.name "k") (.num 1))) (.num 2)) (.before .minus (.paren (.between .over (.name "k") (.num 2))))))]

/-- H264 9.1.2, from its words. -/
def process_9_1_2 : Function where
  name := "process_9_1_2"
  «section» := "9.1.2"
  parameters := []
  body := [
    .step (.call "section 9.1.2, table 4" []),
    .step (.call "section 9.1.2, table 5" [])]

end Codecs.H264
