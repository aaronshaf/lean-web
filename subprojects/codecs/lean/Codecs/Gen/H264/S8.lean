-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 8 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 8, from its words. -/
def process_8 : Function where
  name := "process_8"
  «section» := "8"
  parameters := []
  body := [
    .step (.call "section 8, 1" []),
    .step (.call "section 8, 3" []),
    .step (.call "section 8, 4" []),
    .step (.call "section 8, 6" []),
    .step (.call "section 8, 12" []),
    .step (.call "section 8, 13" []),
    .step (.call "section 8, 29" []),
    .step (.call "section 8, 31" []),
    .step (.call "section 8, 44" [])]

end Codecs.H264
