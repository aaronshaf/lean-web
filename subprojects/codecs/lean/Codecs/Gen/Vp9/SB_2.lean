-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section B.2 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 B.2. -/
def superframe : Function where
  name := "superframe"
  «section» := "B.2"
  parameters := ["sz"]
  body := [
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NumFrames")) (.step (.after (.name "i") true))
      (.step (.call "frame" [.at (.name "frame_sizes") (.name "i")])),
    .step (.call "superframe_index" [])]

/-- Vp9 B.2.1. -/
def superframe_index : Function where
  name := "superframe_index"
  «section» := "B.2.1"
  parameters := []
  body := [
    .step (.call "superframe_header" []),
    .forLoop (.assign (.name "i") .is (.num 0)) (.between .lt (.name "i") (.name "NumFrames")) (.step (.after (.name "i") true))
      (.read (.at (.name "frame_sizes") (.name "i")) (some (.call "f" [.name "SzBytes"]))),
    .step (.call "superframe_header" [])]

/-- Vp9 B.2.2. -/
def superframe_header : Function where
  name := "superframe_header"
  «section» := "B.2.2"
  parameters := []
  body := [
    .read (.name "superframe_marker") (some (.call "f" [.num 3])),
    .read (.name "bytes_per_framesize_minus_1") (some (.call "f" [.num 2])),
    .read (.name "frames_in_superframe_minus_1") (some (.call "f" [.num 3]))]

end Codecs.Vp9
