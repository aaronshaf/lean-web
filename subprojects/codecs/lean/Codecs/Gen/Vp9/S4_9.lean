-- Written by `codecs-notation gen` from the pinned text of VP9's specification, and not by hand.
import Codecs.Notation.Tree

/-! # VP9, section 4.9 -/

namespace Codecs.Vp9

open Codecs.Notation

/-- Vp9 4.9.2. -/
def s : Function where
  name := "s"
  «section» := "4.9.2"
  parameters := ["n"]
  body := [
    .read (.name "value") (some (.call "f" [.name "n"])),
    .read (.name "sign") (some (.call "f" [.num 1])),
    .give (some (.choice (.name "sign") (.before .minus (.name "value")) (.name "value")))]

end Codecs.Vp9
