import Pdf.FileTest
import Pdf.Linearized

/-!
# Files whose first page comes first (ISO 32000-2, annex F)
-/

namespace Pdf.LinearizedTest

open FileTest Linearized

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

/-! ## Hint streams (annex F) -/

/-- Packed page-offset and shared-object tables for a one-page file (`S` is byte 38). -/
def hintData : ByteArray :=
  ⟨#[0, 0, 0, 5, 0, 0, 1, 244, 0, 0, 0, 0, 1, 44, 0, 0, 0, 0, 0, 40, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 4, 0, 8, 0, 64, 0, 0, 0, 0, 0, 7,
    0, 0, 2, 88, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 244, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

def linearizedFile : ByteArray :=
  ⟨#[
    37, 80, 68, 70, 45, 49, 46, 52, 10, 49, 32, 48, 32, 111, 98, 106, 10, 60, 60, 47,
    76, 105, 110, 101, 97, 114, 105, 122, 101, 100, 32, 49, 47, 76, 32, 57, 55, 53, 47, 72,
    32, 91, 54, 53, 51, 32, 56, 48, 93, 47, 79, 32, 52, 47, 69, 32, 54, 53, 51, 47,
    78, 32, 49, 47, 84, 32, 55, 56, 55, 47, 80, 32, 48, 62, 62, 10, 101, 110, 100, 111,
    98, 106, 10, 37, 32, 112, 97, 100, 10, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
    46, 46, 46, 46, 46, 46, 46, 46, 46, 10, 50, 32, 48, 32, 111, 98, 106, 10, 60, 60,
    47, 84, 121, 112, 101, 47, 67, 97, 116, 97, 108, 111, 103, 47, 80, 97, 103, 101, 115, 32,
    51, 32, 48, 32, 82, 62, 62, 10, 101, 110, 100, 111, 98, 106, 10, 51, 32, 48, 32, 111,
    98, 106, 10, 60, 60, 47, 84, 121, 112, 101, 47, 80, 97, 103, 101, 115, 47, 67, 111, 117,
    110, 116, 32, 49, 47, 75, 105, 100, 115, 91, 52, 32, 48, 32, 82, 93, 62, 62, 10, 101,
    110, 100, 111, 98, 106, 10, 52, 32, 48, 32, 111, 98, 106, 10, 60, 60, 47, 84, 121, 112,
    101, 47, 80, 97, 103, 101, 47, 80, 97, 114, 101, 110, 116, 32, 51, 32, 48, 32, 82, 47,
    82, 101, 115, 111, 117, 114, 99, 101, 115, 60, 60, 62, 62, 47, 77, 101, 100, 105, 97, 66,
    111, 120, 91, 48, 32, 48, 32, 57, 32, 57, 93, 62, 62, 10, 101, 110, 100, 111, 98, 106,
    10, 53, 32, 48, 32, 111, 98, 106, 10, 60, 60, 47, 76, 101, 110, 103, 116, 104, 32, 56,
    48, 32, 47, 83, 32, 51, 56, 62, 62, 10, 115, 116, 114, 101, 97, 109, 10, 0, 0, 0,
    5, 0, 0, 1, 244, 0, 0, 0, 0, 1, 44, 0, 0, 0, 0, 0, 40, 0, 0, 0,
    0, 0, 100, 0, 0, 0, 0, 0, 4, 0, 8, 0, 64, 0, 0, 0, 0, 0, 7, 0,
    0, 2, 88, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 244, 0, 4, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 101, 110,
    100, 115, 116, 114, 101, 97, 109, 10, 101, 110, 100, 111, 98, 106, 10, 120, 114, 101, 102, 10,
    48, 32, 54, 10, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 32, 54, 53, 53, 51, 53,
    32, 102, 32, 10, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 32, 48, 48, 48, 48, 48,
    32, 110, 32, 10, 48, 48, 48, 48, 48, 48, 48, 52, 57, 48, 32, 48, 48, 48, 48, 48,
    32, 110, 32, 10, 48, 48, 48, 48, 48, 48, 48, 53, 51, 53, 32, 48, 48, 48, 48, 48,
    32, 110, 32, 10, 48, 48, 48, 48, 48, 48, 48, 53, 56, 54, 32, 48, 48, 48, 48, 48,
    32, 110, 32, 10, 48, 48, 48, 48, 48, 48, 48, 54, 54, 49, 32, 48, 48, 48, 48, 48,
    32, 110, 32, 10, 116, 114, 97, 105, 108, 101, 114, 10, 60, 60, 47, 83, 105, 122, 101, 32,
    54, 47, 82, 111, 111, 116, 32, 50, 32, 48, 32, 82, 62, 62, 10, 115, 116, 97, 114, 116,
    120, 114, 101, 102, 10, 55, 57, 53, 10, 37, 37, 69, 79, 70, 10
  ]⟩

/-- Read hint tables from packed data and linearization parameters (as `hints?` does for a hint stream). -/
def hintsFromData? (parameters : Parameters) : Option Hints := do
  let pages ← pageTable? hintData parameters.pages
  let shared ← sharedTable? hintData (38 * 8) parameters pages
  return { parameters, pages, shared, thumbnails := none, others := [], files := [] }

/-- spec 070 FR1: what a linearized file says of itself — parameters, packed hint tables, byte ranges and unchanged pages. -/
def hint_tables_are_read : Bool :=
  match parameters? linearizedFile, pageTable? hintData 1 with
  | some parameters, some pages =>
    match sharedTable? hintData (38 * 8) parameters pages with
    | some shared =>
      let hints := { parameters, pages, shared, thumbnails := none, others := [], files := [] }
      parameters.number == 1 && parameters.length == linearizedFile.size && parameters.firstPage == 4
        && parameters.pages == 1 && parameters.hints == [(653, hintData.size)]
        && pages.first == 500 && pages.pages.length == 1 && pages.pages[0]!.objects == 5
        && pages.pages[0]!.length == 300 && shared.length == 1 && shared[0]!.number == 4
        && (hintsFromData? parameters).isSome && rangesFor hints 0 == [(0, parameters.firstPageEnd)]
        && unchanged hints [10] == [0]
    | none => false
  | _, _ => false

#guard hint_tables_are_read

/-- spec 070 FR1: negative `/H` hint offsets/lengths are rejected instead of clamping to `0` (table F.1). -/
def negative_linearized_hints_are_rejected : Bool :=
  let head := "%PDF-1.7\n1 0 obj\n<</Linearized 1/L 120/H [-1 80]/O 4/E 100/N 1/T 110>>\nendobj\n"
  let bad := (head ++ String.ofList (List.replicate (120 - head.length) ' ')).toUTF8
  let head4 := "%PDF-1.7\n1 0 obj\n<</Linearized 1/L 120/H [10 20 -1 40]/O 4/E 100/N 1/T 110>>\nendobj\n"
  let bad4 := (head4 ++ String.ofList (List.replicate (120 - head4.length) ' ')).toUTF8
  (parameters? bad).isNone && (parameters? bad4).isNone

#guard negative_linearized_hints_are_rejected

/-- spec 070 FR1: a range takes in all that lie in it or touch it, so no byte is asked for twice. -/
def merged_absorbs_nested_ranges : Bool :=
  merged [(0, 100), (10, 5), (50, 5)] == [(0, 100)]
    && merged [(0, 100), (10, 5), (50, 60)] == [(0, 110)]
    && merged [(0, 10), (10, 5), (15, 5)] == [(0, 20)]

#guard merged_absorbs_nested_ranges

end Pdf.LinearizedTest
