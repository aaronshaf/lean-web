import Pdf.Gen.Data.Operators
import Pdf.Object

/-!
# Where an operator can stand (ISO 32000-2, 8.2, Figure 9)

A content stream is a list of objects that are painted, and what stands between them (7.8.2; 8.2: 0x9bccd4fa, 0x285d7ad0). Each kind of
object allows some operators, and some of these lead to another kind (0xac999886). `Gen.operatorCategories` has the operators of each
category (table 50).
-/

namespace Pdf

/-- The boxes of Figure 9 where operators can stand. `sh`, `Do` and an image between `BI` and `EI` go through theirs at once. -/
inductive Level where
  /-- Between all objects. -/
  | page
  | path
  /-- Behind `W` or `W*`. -/
  | clippingPath
  | text
deriving Repr, DecidableEq, Inhabited

namespace Level

/-- The categories that a box allows. -/
def allowed : Level → List String
  | page => ["General graphics state", "Special graphics state", "Colour", "Text state", "Marked-content", "Compatibility"]
  | path => ["Path construction"]
  | clippingPath => []
  | text => ["General graphics state", "Colour", "Text state", "Text showing", "Text positioning", "Marked-content", "Compatibility"]

def isIn (operator category : String) : Bool := Gen.operatorCategories.any fun one =>
  one.name == category && one.operators.contains operator

/-- The box after an operator, or nothing where it can't stand (8.5.2.1, 0xa719a0dc; 9.4.2, 0xd6fa49a0; 9.4.3, 0xb7a2e802; table 105,
0xf924239b). `d0` and `d1` are for the beginning of a glyph (9.6.4, 0xf4d1ca6d). `q` and `Q` can stand in a text object, too, as the
corrections say. -/
def after (level : Level) (operator : String) : Option Level :=
  let isPainting := isIn operator "Path painting"
  match level with
  | page =>
    if operator == "m" || operator == "re" then some path
    else if operator == "BT" then some text
    else if ["sh", "Do", "BI", "d0", "d1"].contains operator || page.allowed.any (isIn operator) then some page
    else none
  | path => if isPainting then some page else if isIn operator "Clipping paths" then some clippingPath
    else if path.allowed.any (isIn operator) then some path else none
  | clippingPath => if isPainting then some page else none
  | text => if operator == "ET" then some page else if ["q", "Q"].contains operator || text.allowed.any (isIn operator) then some text
    else none

/-- spec 070 FR12: every operator of the text can stand somewhere, but for `ID` and `EI`, which an image has in it. -/
theorem every_operator_has_a_place :
    (Gen.operatorCategories.flatMap (·.operators)).filter (fun operator => [page, path, clippingPath, text].all fun level =>
      (level.after operator).isNone) = ["ID", "EI"] := by
  decide +kernel

end Level

end Pdf
