-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 9.2 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 9.2, from its words. -/
def process_9_2 : Function where
  name := "process_9_2"
  «section» := "9.2"
  parameters := []
  body := [
    .step (.call "section 9.2, 1" []),
    .step (.call "section 9.2, 5" []),
    .step (.call "section 9.2, 7" []),
    .step (.call "section 9.2, 11" []),
    .step (.call "section 9.2, 12" [])]

/-- H264 9.2.1, from its words. -/
def process_9_2_1 : Function where
  name := "process_9_2_1"
  «section» := "9.2.1"
  parameters := []
  body := [
    .step (.call "section 9.2.1, 2" []),
    .step (.call "section 9.2.1, 3" []),
    .step (.call "section 9.2.1, 50" []),
    .step (.call "section 9.2.1, table 51" [])]

/-- H264 9.2.2, from its words. -/
def process_9_2_2 : Function where
  name := "process_9_2_2"
  «section» := "9.2.2"
  parameters := []
  body := [
    .step (.call "section 9.2.2, 3" []),
    .branch (.between .and (.between .gt (.call "TotalCoeff" [.name "coeff_token"]) (.num 10)) (.between .lt (.call "TrailingOnes" [.name "coeff_token"]) (.num 3)))
      (.block [
        .assign (.name "suffixLength") .is (.num 1)])
      (.block [
        .assign (.name "suffixLength") .is (.num 0)]),
    .step (.call "section 9.2.2, 14" [])]

/-- H264 9.2.2.1, from its words. -/
def process_9_2_2_1 : Function where
  name := "process_9_2_2_1"
  «section» := "9.2.2.1"
  parameters := []
  body := [
    .step (.call "section 9.2.2.1, 3" []),
    .step (.call "section 9.2.2.1, table 9" [])]

/-- H264 9.2.3, from its words. -/
def process_9_2_3 : Function where
  name := "process_9_2_3"
  «section» := "9.2.3"
  parameters := []
  body := [
    .step (.call "section 9.2.3, 3" []),
    .step (.call "section 9.2.3, 5" []),
    .step (.call "section 9.2.3, 6" []),
    .assign (.name "tzVlcIndex") .is (.call "TotalCoeff" [.name "coeff_token"]),
    .step (.call "section 9.2.3, 9" []),
    .step (.call "section 9.2.3, 10" []),
    .step (.call "section 9.2.3, 11" []),
    .step (.call "section 9.2.3, 15" []),
    .step (.call "section 9.2.3, 16" []),
    .step (.call "section 9.2.3, 17" []),
    .step (.call "section 9.2.3, 20" []),
    .step (.call "section 9.2.3, 22" []),
    .step (.call "section 9.2.3, table 23" []),
    .step (.call "section 9.2.3, table 24" []),
    .step (.call "section 9.2.3, table 26" []),
    .step (.call "section 9.2.3, table 28" []),
    .step (.call "section 9.2.3, table 29" [])]

end Codecs.H264
