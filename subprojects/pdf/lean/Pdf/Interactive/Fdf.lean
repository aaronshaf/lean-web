import Pdf.Interactive.Form
import Pdf.Write

/-!
# The data of a form by themselves (ISO 32000-2, 12.7.8)

FDF is a file with the syntax of PDF that has the values of fields, new pages and annotations, to be put into a document or taken out of
one. Its cross-reference table can be left out, so its objects are looked for one after the other (12.7.8.2.1, 0x769bec4d; 12.7.8.2.3,
0x0f59b762).

Told to whoever writes such files: 12.7.8.1: 0x6b609de9, 0xe6b4cb9e, 0x92edd4cf; table 245, 0x9ca85a27; table 246: 0xd026ac22, 0xc022e5a3,
0xb1a2d99c.
-/

namespace Pdf

/-- A field of such a file (12.7.8.3.2, 0xcffea641; table 249), with its name from the root on. -/
structure FdfField where
  name : String
  entries : Dictionary

/-- What an FDF file has (12.7.8.3.1, 0xbeb56be7; tables 245 and 246). XFDF is ISO 19444-1 (4.2, 0xc29bb1d9). -/
structure Fdf where
  version : Version
  place : Place
  entries : Dictionary
  fields : List FdfField

namespace Fdf

def wrong (pos : Nat) (wrong : Wrong) : Stop := .wrong ⟨pos, wrong⟩

/-- The objects of a file from a place on, and its trailer (12.7.8.2.4: 0xa7f26b49, 0x7cc6033d). All have the generation 0, and none is
there twice (12.7.8.1, 0x6b8fa486). The length of a stream stands in it (0x61ad5755). -/
def objectsFrom (bytes : ByteArray) (limits : Limits) : (fuel pos : Nat) → Objects → Except Stop (Objects × Dictionary)
  | 0, pos, _ => .error (wrong pos .fileEnd)
  | fuel + 1, pos, objects => do
    let pos := skipWhite bytes bytes.size pos
    match bytes[pos]? with
    | none => throw (wrong pos .fileEnd)
    | some c =>
      if isDigit c then
        let (definition, next) ← definitionAt bytes pos limits
        if definition.generation ≠ 0 || objects.contains (definition.number, 0) then throw (wrong pos (.numberTwice definition.number))
        match definition.data, definition.value.entries.lookup "Length" with
        | some start, some (.integer length) =>
          let (data, _) ← (dataAt bytes start length.toNat).mapError Stop.wrong
          -- Behind the data stand `endstream` and `endobj`.
          let next := lineEnd bytes bytes.size (skipWhite bytes bytes.size (start + length.toNat))
          let next := lineEnd bytes bytes.size (skipWhite bytes bytes.size next)
          objectsFrom bytes limits fuel next (objects.insert (definition.number, 0) (.stream definition.value.entries data))
        | some _, _ => throw (wrong pos .length)
        | none, _ => objectsFrom bytes limits fuel next (objects.insert (definition.number, 0) definition.value)
      else if isAt bytes pos "trailer" then do
        let ((found, _), _) ← objectsAt bytes (pos + 7) (atMost := limits.depth)
        match found with
        | [.dictionary trailer] => return (objects, trailer)
        | _ => throw (wrong pos .trailer)
      -- A comment, or a cross-reference table, which nobody needs.
      else objectsFrom bytes limits fuel (behindLineEnd bytes (lineEnd bytes bytes.size pos)) objects

/-- The fields at and below some of the tree (table 249, 0xec4cb572): one can be a dictionary by itself. -/
def fieldsFrom (place : Place) : (fuel : Nat) → (name : String) → List Object → List FdfField
  | 0, _, _ | _, _, [] => []
  | fuel + 1, name, object :: rest =>
    let entries := (place.follow object).entries
    let own := (textOf? ((place.find? entries "T").map place.follow)).getD ""
    let full := if name == "" then own else if own == "" then name else name ++ "." ++ own
    let kids := match (place.find? entries "Kids").map place.follow with | some (.array kids) => kids | _ => []
    (if entries.any fun (key, _) => key != "T" && key != "Kids" then [{ name := full, entries }] else []) ++ fieldsFrom place fuel full kids
        ++ fieldsFrom place fuel name rest

/-- Read an FDF file (12.7.8.2.2, 0xef9a0b3f). -/
def read (bytes : ByteArray) (limits : Limits := {}) : Except Stop Fdf := do
  let some start := Pdf.find? bytes "%FDF-" bytes.size 0 | throw (wrong 0 .header)
  let version : Version := match bytes[start + 5]?, bytes[start + 7]? with
    | some major, some minor => ⟨natural [major], natural [minor]⟩
    | _, _ => ⟨1, 2⟩
  let (objects, trailer) ← objectsFrom bytes limits (bytes.size + 1) (behindLineEnd bytes (lineEnd bytes bytes.size start)) {}
  let place : Place := { version, objects }
  let catalog := ((Gen.FdfTrailer.get place trailer Gen.FdfTrailer.Root).map Object.entries).getD []
  let some entries := (Gen.FdfCatalog.get place catalog Gen.FdfCatalog.FDF).map Object.entries | throw (wrong 0 .trailer)
  let roots := match Gen.Fdf.get place entries Gen.Fdf.Fields with | some (.array items) => items | _ => []
  return { version, place, entries, fields := fieldsFrom place (min limits.data (bytes.size + 1)) "" roots }

/-- The key of an FDF file that is encrypted inside of another one (12.7.8.3.1: 0x40c540ab, 0xdceeac1b, 0xbd1c63c5; table 247): the first
five bytes of a digest of the password, which is made as long as those of a PDF file. The rest is as for these, with RC4. -/
def fileKey (password : ByteArray) : ByteArray := (Handler.md5 (Handler.padded password)).extract 0 5

/-! ## Into a document -/

/-- A flag word after `Ff`, or after `SetFf` and then `ClrFf` (table 249: 0x08a5c638, 0x3ba18e5e, 0x1c0ff502, 0xa15dfa6c, 0x2cad723c,
0x678ae294; the same for `F`: 0x019af431, 0x4ad9364f, 0x6b7a0513, 0xc92f36c2, 0x64310e31, 0xdcec98cf). -/
def flagsAfter (own set clear : Option Nat) (before : Nat) : Nat := match own with
  | some own => own
  | none => let both := before ||| set.getD 0; both ^^^ (both &&& clear.getD 0)

/-- spec 070 FR16: flags are set before they are cleared. -/
theorem set_comes_before_clear : flagsAfter none (some 0b0110) (some 0b0010) 0b1000 = 0b1100 ∧ flagsAfter (some 1) (some 2) none 4 = 1 :=
  by decide +kernel

/-- The entries of a field after the data of the same name (12.7.8.3.2; table 249): most of them take the place of those that are there.
Table 249: 0x99a46f72, 0x3b1d9d09. -/
def importedInto (fdf : Fdf) (place : Place) (own : FdfField) (field : Field) : Field :=
  let number (entries : Dictionary) (key : String) : Option Nat := match (place.find? entries key).map place.follow with
    | some (.integer n) => some n.toNat
    | _ => none
  let data (key : String) : Option Nat := match (fdf.place.find? own.entries key).map fdf.place.follow with
    | some (.integer n) => some n.toNat
    | _ => none
  let set (entries : Dictionary) (key : String) (value : Object) : Dictionary := (key, value) :: entries.filter (·.1 != key)
  let copied := ["V", "Opt", "RV"].foldl (init := field.entries) fun entries key => match fdf.place.find? own.entries key with
    | some value => set entries key (fdf.place.follow value)
    | none => entries
  let hasFlags (names : List String) := names.any fun name => (data name).isSome
  let flags := match field.get place Gen.Field Gen.Field.Ff with | some (.integer n) => n.toNat | _ => 0
  let entries := if hasFlags ["Ff", "SetFf", "ClrFf"] then
    set copied "Ff" (.integer (flagsAfter (data "Ff") (data "SetFf") (data "ClrFf") flags)) else copied
  -- Table 249: 0xba68b185, 0x3ec7750e, 0xbdbb7c7a.
  let widgets := field.widgets.map fun (identifier, widget) =>
    let widget := if hasFlags ["F", "SetF", "ClrF"] then
      set widget "F" (.integer (flagsAfter (data "F") (data "SetF") (data "ClrF") ((number widget "F").getD 0))) else widget
    (identifier, ["AP", "A", "AA"].foldl (init := widget) fun widget key => match fdf.place.find? own.entries key with
      | some value => set widget key (fdf.place.follow value)
      | none => widget)
  { field with entries, widgets }

/-- A form after an import (12.7.6.4, 0xc11ef008; table 246, 0x2e866c17): every field with a name that the file has (table 252,
0x1bc12544). -/
def importedIntoForm (fdf : Fdf) (place : Place) (form : Form) : Form :=
  { form with fields := form.fields.map fun field => (fdf.fields.filter (·.name == field.name)).foldl (fun field own =>
    fdf.importedInto place own field) field }

/-- The text of a string in the encoding that the file says (table 246, 0x75774de5): with a mark in front it is as in any PDF file. `decode`
has the encodings by their names. -/
def textIn (fdf : Fdf) (decode : (encoding : String) → ByteArray → Option String) (bytes : ByteArray) : String :=
  let encoding := nameIn (Gen.Fdf.get fdf.place fdf.entries Gen.Fdf.Encoding) "PDFDocEncoding"
  let isMarked := bytes[0]? = some 0xfe && bytes[1]? = some 0xff
  if isMarked || encoding == "PDFDocEncoding" then textOf bytes else (decode encoding bytes).getD (textOf bytes)

/-- The scripts that come with it, in the order in which they run (12.7.8.3.1: 0xf15770fc, 0x1a78298f; table 248): those of `Doc`, which
stay in the document, and `Before`; then the import, and `After`; and one more when it is known what the user may do (0x8b1d6984,
0x9a696ace, 0x2e268d75, 0xcf3c87c5, 0x815a455f, 0xc74490ac, 0x82cc23ba). -/
structure Scripts where
  forDocument : List (String × String)
  before : Option String
  after : Option String
  afterPermissions : Option String

def scripts (fdf : Fdf) (limits : Limits := {}) : Except Stop Scripts := do
  let entries := ((Gen.Fdf.get fdf.place fdf.entries Gen.Fdf.JavaScript).map Object.entries).getD []
  let get := Gen.FdfEcmaScript.get fdf.place entries
  let rec pairs : List Object → Except Stop (List (String × String))
    | name :: script :: rest => do
      let name := fdf.place.follow name
      return ((textOf? (some name)).getD (nameIn (some name)), (← Action.longText? fdf.place (some script) limits).getD "")
          :: (← pairs rest)
    | _ => .ok []
  return {
    forDocument := ← match get Gen.FdfEcmaScript.Doc with | some (.array items) => pairs items | _ => pure []
    before := ← Action.longText? fdf.place (get Gen.FdfEcmaScript.Before) limits
    after := ← Action.longText? fdf.place (get Gen.FdfEcmaScript.After) limits
    afterPermissions := ← Action.longText? fdf.place (get Gen.FdfEcmaScript.AfterPermsReady) limits }

/-- A page to be added, made of one or more templates (12.7.8.3.3: 0x16f17a71, 0x32a4eda3, 0x18d9e698; table 246, 0x4e5d1750; tables 251 to
253: 0xcd68d337, 0xa263a9f2, 0x13857810, 0x5292953e, 0x434fbd66): each with the file that it is in, or nothing for the document itself, its
name, the fields that come with it, and whether they get other names than those that are there (0x0b605e0a, 0x045c8f76, 0xa8990049). -/
structure Template where
  file : Option FileSpecification
  name : ByteArray
  fields : List FdfField
  renames : Bool

def pages (fdf : Fdf) (limits : Limits := {}) : List (List Template) :=
  let place := fdf.place
  let template (object : Object) : Option Template := do
    let get := Gen.FdfTemplate.get place (place.follow object).entries
    let reference := (← get Gen.FdfTemplate.TRef).entries
    let .string name ← Gen.FdfNamedPageReference.get place reference Gen.FdfNamedPageReference.Name | none
    let roots := match get Gen.FdfTemplate.Fields with | some (.array items) => items | _ => []
    return { file := (Gen.FdfNamedPageReference.get place reference Gen.FdfNamedPageReference.F).bind place.fileSpecification?, name
             fields := fieldsFrom place limits.data "" roots
             renames := get Gen.FdfTemplate.Rename != some (.boolean false) }
  match Gen.Fdf.get place fdf.entries Gen.Fdf.Pages with
  | some (.array items) => items.map fun item => match Gen.FdfPage.get place (place.follow item).entries Gen.FdfPage.Templates with
    | some (.array templates) => templates.filterMap template
    | _ => []
  | _ => []

/-- A name for a field that has one which is there already: with the number of the page, the template and one more number before it. -/
def renamed (page : Nat) (template name : String) (taken : List String) : String :=
  let made (i : Nat) := s!"P{page}.{template}_{i}.{name}"
  match (List.range (taken.length + 1)).find? fun i => !taken.contains (made i) with
  | some i => made i
  | none => made taken.length

/-- The annotations that it brings, each with the page that it is for, 0 for the first (12.7.8.3.4, 0xb0c625a9; table 254, 0x0efbbe7d). What
one is in reply to is named by its `NM` there (table 172, 0x4ca54050). -/
def annotations (fdf : Fdf) : List (Nat × Dictionary) := match Gen.Fdf.get fdf.place fdf.entries Gen.Fdf.Annots with
  | some (.array items) => items.filterMap fun item =>
    let entries := (fdf.place.follow item).entries
    match Gen.FdfAnnotation.get fdf.place entries Gen.FdfAnnotation.Page with | some (.integer n) => some (n.toNat, entries) | _ => none
  | _ => []

/-- What to show to the user, and the frame of a browser to open the document in (table 246: 0x3a5ed2ab, 0xa5acff9b). -/
def status? (fdf : Fdf) : Option String := textOf? (Gen.Fdf.get fdf.place fdf.entries Gen.Fdf.Status)
def frame? (fdf : Fdf) : Option String := textOf? (Gen.Fdf.get fdf.place fdf.entries Gen.Fdf.Target)

/-! ## Out of a document -/

/-- What a submission can have beside the fields (table 240: 0x44374626, 0x1300239d, 0xe2f4d1f2, 0xee3a3eab, 0x75087c60, 0xf6f80bfe,
0xf5a6b416, 0x630e1c4d, 0x34578b9b, 0x23b9d916): the bytes that were appended to the document since it was opened, once it has all changes
(table 246: 0x5461f26d, 0x63d3ba7d, 0xdb8b1596, 0x1127be47), its annotations or only those of the user, and the document itself or its
name. -/
structure Extras where
  updates : Option ByteArray := none
  annotations : List (Nat × Dictionary) := []
  file : Option Object := none
  identifier : Option Object := none

/-- An FDF file with the values of some fields, which `Submission.values` has (12.7.6.2; table 240: 0xb6227387, 0xade644df, 0xb2359ecb,
0xd1d11dcb). The names go into the file whole, which reads as the same fields. -/
def file? (submission : Submission) (extras : Extras := {}) : Option ByteArray := do
  let text (s : String) : Object :=
    let isPlain := s.toList.all fun c => c.toNat < 128
    if isPlain then .string s.toUTF8 else .string (⟨#[0xfe, 0xff]⟩ ++ ⟨(s.toList.flatMap fun c =>
      let units := if c.toNat < 0x10000 then [c.toNat] else [0xd800 + (c.toNat - 0x10000) / 1024, 0xdc00 + (c.toNat - 0x10000) % 1024]
      units.flatMap fun unit => [(unit / 256).toUInt8, (unit % 256).toUInt8]).toArray⟩)
  let fields := submission.values.map fun (name, value) => Object.dictionary (("T", text name) :: match value with
    | some value => [("V", text value)]
    | none => [])
  let annotations := extras.annotations.map fun (page, entries) =>
    Object.dictionary (("Page", .integer page) :: entries.filter (·.1 != "P"))
  let optional (key : String) (value : Option Object) : Dictionary := (value.map (key, ·)).toList
  let own : Dictionary := [("Fields", .array fields)] ++ optional "F" extras.file ++ optional "ID" extras.identifier
    ++ (if annotations.isEmpty then [] else [("Annots", .array annotations)])
        ++ (if extras.updates.isSome then [("Differences", .reference 2 0)] else [])
  let one (number : Nat) (value : Object) : Option ByteArray := do
    let body ← Write.object? value
    return s!"{number} 0 obj\n".toUTF8 ++ ⟨body.toArray⟩ ++ "\nendobj\n".toUTF8
  let first ← one 1 (.dictionary [("FDF", .dictionary own)])
  let second ← match extras.updates with
    | some data => one 2 (.stream [("Length", .integer data.size)] data)
    | none => some .empty
  return "%FDF-1.2\n".toUTF8 ++ first ++ second ++ "trailer\n<</Root 1 0 R>>\n%%EOF\n".toUTF8

/-- The names and values in the way of HTML's `application/x-www-form-urlencoded` (table 240: 0x4ea9019a, 0x785793ed, 0x3b025995,
0x9bb13ade, 0x7bdd3d25): with the coordinates of a click behind them, for which `button` is the name of the button, or a single space for
none. -/
def urlencoded (submission : Submission) (button : String) : String :=
  let escape (s : String) : String := String.join (s.toUTF8.toList.map fun c =>
    if c = 0x20 then "+"
    else if isDigit c || 'a'.toUInt8 ≤ c && c ≤ 'z'.toUInt8 || 'A'.toUInt8 ≤ c && c ≤ 'Z'.toUInt8 || "*-._".toUTF8.toList.contains c then
      String.singleton (Char.ofNat c.toNat)
    else "%" ++ String.ofList [(Nat.digitChar (c.toNat / 16)).toUpper, (Nat.digitChar (c.toNat % 16)).toUpper])
  let values := submission.values.map fun (name, value) => s!"{escape name}={escape (value.getD "")}"
  let click := match submission.coordinates with
    | some (x, y) => if button == " " then [s!"x={x}", s!"y={y}"] else [s!"{escape button}.x={x}", s!"{escape button}.y={y}"]
    | none => []
  "&".intercalate (values ++ click)

end Fdf

end Pdf
