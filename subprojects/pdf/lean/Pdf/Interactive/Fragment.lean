import Pdf.Gen.Data.Interaction
import Pdf.Interactive.View

/-!
# What stands behind a URL (ISO 32000-2, annex O)

`#page=3&zoom=200` says which part of a document to show. Coordinates are in the space of the page, but those of a window and of a rectangle
to mark are counted from its upper left corner.

Told to whoever writes a URL: O.2.2, 0xfcd2d985; tables O.1 and O.2: 0x5168791c, 0x834249ae.
-/

namespace Pdf

namespace Fragment

/-- One parameter (tables O.1 and O.2). -/
inductive Parameter where
  /-- From 0 on; the first page is 1 in a URL (0x2708f90f, 0x43c736b3). -/
  | page (index : Nat)
  /-- A name of the document (0x897fa6ed, 0x67af2de0). -/
  | destination (name : ByteArray)
  /-- An element of its structure (0x5fe4982c). -/
  | element (name : ByteArray)
  /-- An annotation, which is then selected (0x26a7bc94, 0xc2c3991a). -/
  | comment (name : String)
  /-- A file in the document (0x85f8a031, 0xfe489a2c): all parameters behind it are for that one. -/
  | embedded (name : ByteArray)
  /-- By how much the page is larger, and what of it is in the upper left corner (0x7b92d624, 0xaac01f00, 0x03a18548). -/
  | zoom (scale : Rat) (corner : Option (Rat × Rat))
  /-- A keyword of table 149 with its numbers (0x02f6ad3b, 0x5b7c498f). -/
  | view (keyword : String) (numbers : List Rat)
  /-- What of the page fills the window (0xf43bc1f3). -/
  | window (left top width height : Rat)
  /-- A rectangle to mark (0x34a27df5). -/
  | highlight (left right top bottom : Rat)
  /-- Words to look for, of which the first is then selected (0x6368d476). -/
  | search (words : List String)
  /-- An FDF or XFDF file for the form (0x77838f07). -/
  | data (uri : String)
deriving DecidableEq

/-- A number: an integer, or one with a point. -/
def number? (text : String) : Option Rat :=
  let (isNegative, digits) := match text.toList with | '-' :: rest => (true, rest) | rest => (false, rest)
  let (whole, part) := (digits.takeWhile (· != '.'), (digits.dropWhile (· != '.')).drop 1)
  if (whole ++ part).isEmpty || !(whole ++ part).all Char.isDigit then none
  else
    let value (all : List Char) : Nat := all.foldl (fun n c => 10 * n + (c.toNat - 48)) 0
    let size : Rat := value whole + (value part : Rat) / (10 ^ part.length : Nat)
    some (if isNegative then -size else size)

/-- The bytes of a text in a URL: `%` and two digits are one (RFC 3986, 2.1). -/
def bytesOf : List Char → List UInt8
  | '%' :: a :: b :: rest => match digit? a, digit? b with
    | some x, some y => (16 * x + y).toUInt8 :: bytesOf rest
    | _, _ => 0x25 :: bytesOf (a :: b :: rest)
  | c :: rest => (String.singleton c).toUTF8.toList ++ bytesOf rest
  | [] => []
where
  digit? (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 87) else none

def text (value : String) : String := (String.fromUTF8? ⟨(bytesOf value.toList).toArray⟩).getD value

/-- One parameter, or nothing for one that nobody knows or that has other arguments (O.2, 0xd9f4d767). -/
def parameter? (part : String) : Option Parameter := do
  let name :: rest := part.splitOn "=" | none
  let value := "=".intercalate rest
  let arguments := value.splitOn ","
  let numbers := arguments.mapM number?
  let bytes : ByteArray := ⟨(bytesOf value.toList).toArray⟩
  match name with
  | "page" => match numbers with | some [n] => if 1 ≤ n && n.den = 1 then some (.page (n.num.toNat - 1)) else none | _ => none
  | "nameddest" => some (.destination bytes)
  | "structelem" => some (.element bytes)
  | "comment" => some (.comment (text value))
  | "ef" => some (.embedded bytes)
  | "zoom" => match numbers with
    | some [scale] => some (.zoom (scale / 100) none)
    | some [scale, left, top] => some (.zoom (scale / 100) (some (left, top)))
    | _ => none
  | "view" => match arguments with | keyword :: rest => (rest.mapM number?).map (.view keyword) | [] => none
  | "viewrect" => match numbers with | some [left, top, width, height] => some (.window left top width height) | _ => none
  | "highlight" => match numbers with | some [left, right, top, bottom] => some (.highlight left right top bottom) | _ => none
  | "search" => some (.search (((text value).toList.filter (· != '"') |> String.ofList).splitOn " " |>.filter (· != "")))
  | "fdf" => some (.data (text value))
  | _ => none

/-- All that a fragment says, from left to right (O.2, 0x7f1d9965), without what nobody knows. -/
def read (fragment : String) : List Parameter := (fragment.splitOn "&").filterMap parameter?

/-- spec 070 FR18: every name of the two tables is read. -/
def all_parameters_are_read : Bool :=
  read "page=3&other=1&nameddest=a%20b" == [.page 2, .destination "a b".toUTF8] &&
  (Gen.fragmentIdentifiers ++ Gen.openParameters).all fun one => match one.name with
    | "page" => (parameter? "page=1").isSome
    | "zoom" => read "zoom=50" == [.zoom (1 / 2) none] && read "zoom=200,10,20.5" == [.zoom 2 (some (10, 41 / 2))]
    | "view" => read "view=FitH,100" == [.view "FitH" [100]]
    | "viewrect" => read "viewrect=1,2,3,4" == [.window 1 2 3 4]
    | "highlight" => read "highlight=1,2,3,4" == [.highlight 1 2 3 4]
    | "search" => read "search=\"a b\"" == [.search ["a", "b"]]
    | name => (parameter? (name ++ "=x")).isSome

#guard all_parameters_are_read

/-- What a viewer does with a document that a URL leads to. -/
structure Opening where
  page : Nat := 0
  goTo : Option GoTo := none
  scale : Option Rat := none
  corner : Option (Rat × Rat) := none
  window : Option (Rat × Rat × Rat × Rat) := none
  highlights : List (Nat × Rat × Rat × Rat × Rat) := []
  comment : Option String := none
  words : List String := []
  data : Option String := none
  /-- A file in this one, with what is said for it. -/
  embedded : Option (ByteArray × List Parameter) := none

/-- The parameters in their order, for a document: a page that nothing leads to is the first one (table O.1, 0x2da4099f). Before a file in
the document is opened, a viewer asks its user, if the document is not one that can be trusted (0x40067433). -/
def opening (file : File) (limits : Limits := {}) : List Parameter → (before : Opening) → Except Fault Opening
  | [], before => .ok before
  | parameter :: rest, before => do
    let place := file.place
    let pages ← file.pages
    let next (own : Opening) := opening file limits rest own
    match parameter with
    | .page index => next { before with page := if index < pages.length then index else before.page, goTo := none }
    | .destination name =>
      let goTo ← GoTo.read? file (.string name)
      let index ← match goTo with | some goTo => goTo.pageIndex? file limits | none => pure none
      next { before with page := index.getD 0, goTo }
    | .element name =>
      let root := ((Gen.Catalog.get place file.catalog Gen.Catalog.StructTreeRoot).map Object.entries).getD []
      let element := (← place.namesIn root "IDTree").lookup name
      let page := element.bind fun object => GoTo.pageOfElement? place limits.depth (place.follow object).entries
      next { before with page := (page.bind fun page => pages.findIdx? (·.identifier = page)).getD 0, goTo := none }
    | .comment name => next { before with comment := some name }
    | .embedded name => return { before with embedded := some (name, rest) }
    | .zoom scale corner => next { before with scale := some scale, corner }
    | .view keyword numbers =>
      let page := (pages[before.page]?).map (·.identifier)
      let goTo := page.bind fun (number, generation) =>
        GoTo.ofArray? place false (.reference number generation :: .name keyword :: numbers.map .real)
      next { before with goTo }
    | .window left top width height => next { before with window := some (left, top, width, height) }
    | .highlight left right top bottom =>
      next { before with highlights := before.highlights ++ [(before.page, left, right, top, bottom)] }
    | .search words => next { before with words }
    | .data uri => next { before with data := some uri }

end Fragment

end Pdf
