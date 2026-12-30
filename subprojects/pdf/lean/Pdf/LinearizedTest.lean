import Pdf.FileTest
import Pdf.Linearized

/-!
# Files whose first page comes first (ISO 32000-2, annex F)
-/

namespace Pdf.LinearizedTest

open FileTest

/-- What is wrong with a document of one page, for one that says that it is linearized: its catalog, its tree of pages, its page and a number,
of which some stand in an object stream. -/
def problems (within : List Nat) : Option (List String) := do
  let objects : List (Nat × String) := [(1, "<</Type/Catalog/Pages 2 0 R>>"), (2, "<</Count 1/Kids[3 0 R]/Type/Pages>>"),
    (3, "<</MediaBox[0 0 9 9]/Resources<<>>/Parent 2 0 R/Type/Page>>"), (4, "7")]
  let (own, others) := objects.partition fun (number, _) => within.contains number
  let draft := others.foldl (init := ({} : Draft)) fun draft (number, value) => draft.object number value
  let (heads, data) := own.foldl (init := ("", "")) fun (heads, data) (number, value) =>
    (s!"{heads}{number} {data.utf8ByteSize} ", s!"{data}{value} ")
  let entries := s!"/Type/ObjStm/N {own.length}/First {heads.utf8ByteSize}/Length {(heads ++ data).utf8ByteSize}"
  let rows := objects.map fun (number, _) => match draft.places.lookup number with
    | some place => (1, place, 0)
    | none => (2, 5, own.findIdx (·.1 == number))
  let whole := (draft.object 5 s!"<<{entries}>>stream\n{heads}{data}\nendstream").stream 6
    ([(0, 0, 255)] ++ rows ++ [(1, draft.bytes.size, 0), (1, 0, 0)]) "/Root 1 0 R"
  let file ← FileTest.file? whole
  (file.linearizationProblems { number := 9, length := 0, hints := [], firstPage := 3, firstPageEnd := 0, firstIndex := 0, pages := 1
                                mainTable := 0 }).toOption

/-- spec 070 FR1: the catalog and the pages of a linearized file stand in no object stream (F.3.1, 0x10427be3), and other objects can. -/
def some_objects_are_in_no_stream : Bool :=
  let says (within : List Nat) : Option Bool := (problems within).map (·.contains "F.3.1: object streams")
  says [4] == some false && says [1, 4] == some true && says [3, 4] == some true && says [2, 4] == some false

#guard some_objects_are_in_no_stream

end Pdf.LinearizedTest
