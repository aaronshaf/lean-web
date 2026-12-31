-- Written by `codecs-notation gen` from the pinned text of H264's specification, and not by hand.
import Codecs.Notation.Tree

/-! # H264, section 9 -/

namespace Codecs.H264

open Codecs.Notation

/-- H264 9, from its words. -/
def process_9 : Function where
  name := "process_9"
  «section» := "9"
  parameters := []
  body := [
    .step (.call "section 9, 2" []),
    .step (.call "section 9, 3" [])]

end Codecs.H264
