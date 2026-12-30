import Pdf.Interactive.Action

/-!
# Forms (ISO 32000-2, 12.7.1 to 12.7.7)

A form has fields, which users fill in, and each field lies on pages as widget annotations. What a field says is not always in the file as
an appearance, and then one is made from it.

Told to whoever writes files: 12.7.2, 0x03dc497c; 12.7.3, 0xb63dbab5; 12.7.4.1, 0x7d3bb009; 12.7.4.2: 0x0bacb3be, 0x2bf3ac0a, 0x1fd2b1d2;
12.7.4.3: 0xa313bd87, 0x857be407, 0xec7b3069; 12.7.5.2.2, 0xeca43897; 12.7.5.2.3, 0x503bbe16; 12.7.5.5: 0x29d36359, 0x902b3d3b, 0x9819b246,
0x4bcbc6e6; 12.7.6.2, 0x0d41b99e; 12.7.6.3, 0x7d3bb009; tables 224 and 226: 0x46d7f51a, 0x9143e9cb.
-/

namespace Pdf

open Raster (Transform)

/-- A field with its widgets (0x0a3505b0, 0xbf883584, 0x74c7770f): one that has fields below it only gives them what they lack, and is not
here itself (table 226: 0x9257012d, 0x1448e1d3). -/
structure Field where
  identifier : Option (Nat × Nat)
  /-- The names from the root on with periods between them (12.7.4.2, 0xa9f96b68). -/
  name : String
  entries : Dictionary
  /-- The fields above it, the nearest first, and then the form, whose `DA` and `Q` are for all. -/
  above : List Dictionary
  /-- Its annotations, each with its object. -/
  widgets : List (Option (Nat × Nat) × Dictionary)

namespace Field

def place (field : Field) (place : Place) : Place := { place with above := some field.above }

def get (field : Field) (place : Place) (table : Table) (entry : Entry) : Option Object := table.get (field.place place) field.entries entry

/-- `Btn`, `Tx`, `Ch` or `Sig` (12.7.5.3, 0x41cc5309; 12.7.5.4, 0x9ee03863; 12.7.5.5, 0xd9bdba17). -/
def type (field : Field) (place : Place) : String := nameIn (field.get place Gen.Field Gen.Field.FT)

/-- Whether one of its flags is set, by its place in tables 227, 229, 231 and 233 (12.7.5.2.1: 0x4859bbe6, 0xc77811bf; 12.7.5.3,
0x7a2a7056). What they mean is for whoever shows the field: 1 and 2 (0x80a8e0b7, 0x42404009, 0x1f2bc26d), 3 (0x9bbf4c74), 13 to 26 for text
(0x20cf32a8, 0x8fafede7, 0xc187ce82, 0xb0eeaa15, 0x61f79a8a, 0x21df691d, 0x018c723a, 0x8183e0de, 0x4d6a19bf, 0x03739d5f), 18 to 27 for a
choice (0x0c04c7ae, 0xa8cf83a7, 0x9cd36d2b, 0x7c533e8d, 0x271126be, 0x0c96e971, 0x5c90a19a), and 15 for a radio button (0x5cd44884). -/
def has (field : Field) (place : Place) (bit : Nat) : Bool := match field.get place Gen.Field Gen.Field.Ff with
  | some (.integer n) => n.toNat.testBit (bit - 1)
  | _ => false

def value? (field : Field) (place : Place) : Option Object := field.get place Gen.Field Gen.Field.V

/-- What is said to people in place of its name (table 226, 0x74eee228), and what it is called when its value leaves the document
(0xa06f1d4e). -/
def shownName (field : Field) (place : Place) : String := (textOf? (field.get place Gen.Field Gen.Field.TU)).getD field.name
def mappingName (field : Field) (place : Place) : String := (textOf? (field.get place Gen.Field Gen.Field.TM)).getD field.name

/-- The fields at and below an object of the tree (12.7.2). What has no `T` of its own below a field is a widget of that one (12.7.4.2,
0x092dbcac). -/
def readFrom (place : Place) : (fuel : Nat) → (name : String) → (above : List Dictionary) → List Object → List Field
  | 0, _, _, _ | _, _, _, [] => []
  | fuel + 1, name, above, object :: rest =>
    let entries := (place.follow object).entries
    let own := (textOf? ((place.find? entries "T").map place.follow)).getD ""
    let full := if name == "" then own else if own == "" then name else name ++ "." ++ own
    let kids := match (place.find? entries "Kids").map place.follow with | some (.array kids) => kids | _ => []
    let isField (kid : Object) : Bool := (place.find? (place.follow kid).entries "T").isSome
    let fields := kids.filter isField
    let widgets := (kids.filter (!isField ·)).map fun kid => (place.identifier? kid, (place.follow kid).entries)
    let isWidget := nameIn ((place.find? entries "Subtype").map place.follow) == "Widget"
    let found : List Field := if fields.isEmpty then
        [{ identifier := place.identifier? object, name := full, entries, above
           widgets := if isWidget then [(place.identifier? object, entries)] else widgets }]
      else readFrom place fuel full (entries :: above) fields
    found ++ readFrom place fuel name above rest

end Field

/-- The form of a document (12.7.3, 0xe0aab791; table 224), and all of its fields. -/
structure Form where
  entries : Dictionary
  fields : List Field

/-- Resources for the text of fields (table 224: 0x855a21e0, 0xa26b88ba). An XFA form beside it (0xe18443e1) is not read (Annex K). -/
def Form.resources (form : Form) (place : Place) : Dictionary :=
  ((Gen.InteractiveForm.get place form.entries Gen.InteractiveForm.DR).map Object.entries).getD []

def File.form? (file : File) (limits : Limits := {}) : Option Form := do
  let place := file.place
  let entries := (← Gen.Catalog.get place file.catalog Gen.Catalog.AcroForm).entries
  let roots := match Gen.InteractiveForm.get place entries Gen.InteractiveForm.Fields with | some (.array items) => items | _ => []
  -- `DA` and `Q` of the form hold for all fields, and nothing else of it does.
  let own := entries.filter fun (key, _) => key == "DA" || key == "Q"
  return { entries, fields := Field.readFrom place (min limits.data (4 * file.objects.size + 4)) "" [own] roots }

namespace Form

def field? (form : Form) (name : String) : Option Field := form.fields.find? (·.name == name)

/-- The fields that a list means (12.7.6.2: 0x6cb05666, 0xc72272ec, 0x1f7df55d): by an object or by a name, each with all that are below it;
all where there is no list, and with the flag all others. Tables 239 to 242: 0x73e509e2, 0x081263cd, 0x465a063c, 0x4dab390d, 0xe97026f0,
0xeceac3db. -/
def chosen (form : Form) (place : Place) (list : Option Object) (isExcluding : Bool) : List Field :=
  match list with
  | some (.array items) =>
    let isListed (field : Field) : Bool := items.any fun item => match place.follow item with
      | .string name => let name := textOf name; field.name == name || field.name.startsWith (name ++ ".")
      | .dictionary entries => (field.identifier.isSome && place.identifier? item = field.identifier) || field.above.contains entries
      | _ => false
    form.fields.filter fun field => isListed field != isExcluding
  | _ => form.fields

end Form

/-! ## Values -/

namespace Field

/-- The text of a text field or of a choice (12.7.5.3, 0x416f6a4c). -/
def text? (field : Field) (place : Place) (limits : Limits := {}) : Except Stop (Option String) :=
  Action.longText? place (field.value? place) limits

/-- The options of a choice: what is shown of each, and what it is outside of the document (12.7.5.4: 0x4a4f1610, 0x092830e1; table 234:
0xb53a8b3b, 0x4226cac3, 0xa6566405). -/
def options (field : Field) (place : Place) : List (String × String) := match field.get place Gen.ChoiceField Gen.ChoiceField.Opt with
  | some (.array items) => items.filterMap fun item => match place.follow item with
    | .string text => some (textOf text, textOf text)
    | .array [value, text] => match place.follow value, place.follow text with
      | .string value, .string text => some (textOf text, textOf value)
      | _, _ => none
    | _ => none
  | _ => []

/-- Which options are chosen, by their places (table 234: 0x3c852db5, 0x12a085d3): `V` has them, and `I` tells apart those that are called
the same where it does not say something else. -/
def selected (field : Field) (place : Place) : List Nat :=
  let values : List String := match field.value? place with
    | some (.string text) => [textOf text]
    | some (.array items) => items.filterMap fun item => textOf? (some (place.follow item))
    | _ => []
  let options := field.options place
  let isIt (i : Nat) (value : String) : Bool := (options[i]?).any fun (shown, outside) => shown == value || outside == value
  let named := match field.get place Gen.ChoiceField Gen.ChoiceField.I with
    | some (.array items) => items.filterMap fun item => match place.follow item with | .integer n => some n.toNat | _ => none
    | _ => []
  if !named.isEmpty && named.length = values.length && named.all (fun i => values.any (isIt i)) then named
  else values.filterMap fun value => (List.range options.length).find? (isIt · value)

/-! ### Buttons (12.7.5.2) -/

/-- The name of the state in which a widget is on: that of its normal appearances which is not `Off` (12.7.5.2.3 and 12.7.5.2.4: 0x47e7aaa7,
0xe4a1ee66). -/
def onState? (place : Place) (widget : Dictionary) : Option String := do
  let all := (← Gen.Annotation.get place widget Gen.Annotation.AP).entries
  let .dictionary states ← Gen.Appearance.get place all Gen.Appearance.N | none
  (states.map (·.1)).find? (· != "Off")

/-- The state of a widget: `AS`, and otherwise `V` of the field (0x7e18d417, 0x2a82fa3a, 0xac113172). -/
def stateOf (field : Field) (place : Place) (widget : Dictionary) : String :=
  match (place.find? widget "AS").map place.follow with
  | some (.name name) => name
  | _ => nameIn (field.value? place) "Off"

/-- What a check box or a radio button is outside of the document when it is on (table 230, 0x07ae2ceb; 12.7.5.2.3, 0xa5090bbf). -/
def exportValue (field : Field) (place : Place) : String :=
  let state := nameIn (field.value? place) "Off"
  match field.get place Gen.CheckBoxRadioButtonField Gen.CheckBoxRadioButtonField.Opt with
  | some (.array names) => match (field.widgets.findIdx? fun (_, widget) => onState? place widget == some state).bind (names[·]?) with
    | some name => (textOf? (some (place.follow name))).getD state
    | none => state
  | _ => state

/-- The states of all widgets of a field after a click on one of them, and the value that the field has then. A push button keeps none. A
check box is the other one, with all that have the same name (0xdf544764); a radio button turns the others off (0x5dc94ac5), but for those
with its name where `RadiosInUnison` is set, and stays on if one of them has to be (0x52eb9a6a). That none of them is turned off but by
another one (0x7022a6cb) is said of all of them, and what the flag says (0xe55eb5ba) comes after it. -/
def clicked (field : Field) (place : Place) (which : Nat) : List String × String :=
  let states := field.widgets.map fun (_, widget) => field.stateOf place widget
  let names := field.widgets.map fun (_, widget) => (onState? place widget).getD "Yes"
  let before := nameIn (field.value? place) "Off"
  let isOn := (states[which]?.getD "Off") != "Off"
  let name := names[which]?.getD "Yes"
  let isRadio := field.has place 16
  if field.has place 17 then (states, before)
  else if isOn && isRadio && field.has place 15 then (states, before)
  else
    let next := if isOn then "Off" else name
    let states := names.mapIdx fun i own =>
      let isSame := own == name && (!isRadio || field.has place 26)
      if i = which || isSame then next else if isRadio then "Off" else if next == "Off" then states[i]?.getD "Off" else "Off"
    (states, next)

end Field

/-! ## The appearance of text (12.7.4.3) -/

/-- What the string `DA` sets: its operators, the font by its name, and the size, where 0 asks for one that fits (0x6360ded9,
0x82c0cee4). -/
structure TextAppearance where
  operators : ByteArray
  font : String
  size : Rat
  /-- `Tm` of the string, if it has one (0xef8e75c7). -/
  matrix : Option Transform := none
  /-- `Q`: at the left, in the middle, or at the right (table 228, 0x64502e29). -/
  quadding : Nat := 0

namespace TextAppearance

/-- The operators of a string one by one. -/
def operatorsOf (bytes : ByteArray) (limits : Limits) : (fuel pos : Nat) → Except Stop (List (List Object × String))
  | 0, _ => .ok []
  | fuel + 1, pos => do
    let ((operands, ending), next) ← objectsAt bytes pos false limits.depth
    match ending with
    | .dataEnd => return []
    | .word operator => return (operands, operator) :: (← operatorsOf bytes limits fuel next)

def read (bytes : ByteArray) (quadding : Nat) (limits : Limits := {}) : Except Stop TextAppearance := do
  let all ← operatorsOf bytes limits (bytes.size + 1) 0
  let fontOf : List Object × String → Option (String × Rat)
    | ([.name font, size], "Tf") => size.number?.map (font, ·)
    | _ => none
  let some (font, size) := all.reverse.findSome? fontOf | throw (.wrong ⟨0, .operands "Tf"⟩)
  let matrix := all.findSome? fun (operands, operator) => if operator == "Tm" then match operands.mapM Object.number? with
    | some [a, b, c, d, e, f] => some ⟨a, b, c, d, e, f⟩
    | _ => none else none
  return { operators := bytes, font, size, matrix, quadding }

end TextAppearance

/-- One line of text with how wide it is at size 1. -/
structure TextLine where
  codes : ByteArray
  width : Rat
deriving Inhabited

/-- What of a field is written into its widget: the lines, and whether each character has a cell of its own (table 231, 25: 0xcee70f51 needs
`MaxLen`). -/
structure FieldText where
  lines : List TextLine
  isMultiline : Bool := false
  cells : Option Nat := none

/-- A size that fits where `DA` has 0: the text is as wide or as high as its rectangle, and never larger than 12 (`docs/open-points.md`). -/
def FieldText.autoSize (text : FieldText) (width height leading : Rat) : Rat :=
  let widest := (text.lines.map (·.width)).foldl max 0
  let byHeight := height / (leading * max 1 (text.lines.length : Rat))
  let byWidth := if widest = 0 then byHeight else width / widest
  max 1 (min 12 (min byHeight byWidth))

/-- The content of a form for the text of a field (0x4be06282, 0xa71c69a9, 0x39646f8e; 12.7.5.3, 0x2b35b642): `/Tx BMC q BT`, the string
`DA`, and for each line its place and its characters. The box of the form is that of the widget with its corner at the origin, and its
resources those of the form (0x07eeab95). `leading` is the height of a line and `descent` how far letters go below it, both at size 1. -/
def FieldText.content (text : FieldText) (appearance : TextAppearance) (width height leading descent padding : Rat) : ByteArray :=
  let size := if appearance.size = 0 then text.autoSize (width - 2 * padding) (height - 2 * padding) leading else appearance.size
  let decimal (x : Rat) : String :=
    let n := (x * 10000 + 1 / 2).floor
    let digits := toString (n.natAbs % 10000)
    (if n < 0 then "-" else "") ++ toString (n.natAbs / 10000) ++ "." ++ String.ofList (List.replicate (4 - digits.length) '0') ++ digits
  let hex (bytes : ByteArray) : String := "<" ++ String.join (bytes.toList.map fun c =>
    String.ofList [Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)]) ++ ">"
  let at' (line : TextLine) : Rat := match appearance.quadding with
    | 1 => (width - line.width * size) / 2
    | 2 => width - padding - line.width * size
    | _ => padding
  -- One line is in the middle of its height, and several begin at the top.
  let first := if text.isMultiline then height - padding - (leading - descent) * size else (height - leading * size) / 2 + descent * size
  let matrix (x y : Rat) : String := match appearance.matrix with
    | some m => s!"{decimal m.a} {decimal m.b} {decimal m.c} {decimal m.d} {decimal x} {decimal y} Tm"
    | none => s!"1 0 0 1 {decimal x} {decimal y} Tm"
  let shown := match text.cells, text.lines with
    | some cells, line :: _ => String.join (line.codes.toList.mapIdx fun i c =>
        let cell := width / max 1 (cells : Rat)
        s!"{matrix (cell * i + cell / 4) first} {hex ⟨#[c]⟩} Tj\n")
    | _, lines => String.join (lines.mapIdx fun i line => s!"{matrix (at' line) (first - i * leading * size)} {hex line.codes} Tj\n")
  "/Tx BMC\nq\nBT\n".toUTF8 ++ appearance.operators ++ s!"\n/{appearance.font} {decimal size} Tf\n{shown}ET\nQ\nEMC\n".toUTF8

/-- A new text in a content stream that is there (0xe8c24332): what stands from `/Tx BMC` to its `EMC` is replaced, or it is put at the end
where there is none. The places come from whoever has read the stream. -/
def replaceText (before : ByteArray) (place : Option (Nat × Nat)) (content : ByteArray) : ByteArray := match place with
  | some (start, stop) => before.extract 0 start ++ content ++ before.extract stop before.size
  | none => before ++ "\n".toUTF8 ++ content

/-- Resources of a form together with those that its text needs (0x730fe2c8, 0x7fde5e8f): one that is there already stays. -/
def withResources (place : Place) (own fromForm : Dictionary) : Dictionary :=
  let kinds := (own.map (·.1) ++ fromForm.map (·.1)).eraseDups
  kinds.map fun kind =>
    let entries (all : Dictionary) := (((place.find? all kind).map place.follow).map Object.entries).getD []
    let (a, b) := (entries own, entries fromForm)
    if a.isEmpty && b.isEmpty then (kind, (own.lookup kind <|> fromForm.lookup kind).getD .null)
    else (kind, .dictionary (a ++ b.filter fun (name, _) => (a.lookup name).isNone))

/-! ## Icons of buttons (table 250) -/

/-- Where the icon of a button goes in its rectangle, for the size of its form (table 192, 0x0db03af5, 0xac145af2): whether it is made
larger or smaller, whether both ways alike, and where the space that is left is. Table 250: 0x40ef91c0, 0x7f3ac248, 0xd3728b90, 0x2886ff26,
0xe7217eb5, 0xe1097f55, 0x3b1c54e4. -/
def iconMatrix (place : Place) (fit : Dictionary) (box area : Rectangle) : Transform :=
  let get := Gen.IconFit.get place fit
  let (sx, sy) := (if box.width = 0 then 1 else area.width / box.width, if box.height = 0 then 1 else area.height / box.height)
  let isLarger := area.width < box.width || area.height < box.height
  let scales := match nameIn (get Gen.IconFit.SW) "A" with
    | "N" => false
    | "B" => isLarger
    | "S" => !isLarger
    | _ => true
  let (sx, sy) := if !scales then (1, 1) else if nameIn (get Gen.IconFit.S) "P" == "A" then (sx, sy) else (min sx sy, min sx sy)
  let (ax, ay) := match (get Gen.IconFit.A).bind (Function.numbers? place) with | some [x, y] => (x, y) | _ => (1 / 2, 1 / 2)
  ⟨sx, 0, 0, sy, area.left + (area.width - sx * box.width) * ax - sx * box.left,
      area.bottom + (area.height - sy * box.height) * ay - sy * box.bottom⟩

/-- What a button shows for what a user does with it (tables 191 and 192: 0xc4028bca, 0x22e80585, 0x9a716a51, 0x8e067d0f, 0x7ff5801d,
0xda62cc1e, 0x30721944): the caption and the icon of `MK`. -/
def buttonParts (place : Place) (widget : Dictionary) (touch : Annotation.Touch) : Option String × Option Object :=
  let own := (((place.find? widget "MK").map place.follow).map Object.entries).getD []
  let get := Gen.AppearanceCharacteristics.get place own
  let (caption, icon) := (textOf? (get Gen.AppearanceCharacteristics.CA), get Gen.AppearanceCharacteristics.I)
  match touch with
  | .normal => (caption, icon)
  | .rollover => (textOf? (get Gen.AppearanceCharacteristics.RC) <|> caption, get Gen.AppearanceCharacteristics.RI <|> icon)
  | .down => (textOf? (get Gen.AppearanceCharacteristics.AC) <|> caption, get Gen.AppearanceCharacteristics.IX <|> icon)

/-- The background and the border of a widget, and how it is turned (table 192: 0xbe59e1ce, 0x9b12a0c3, 0x30d32e1a): against the clock. -/
def widgetFrame (place : Place) (widget : Dictionary) : Option Color × Option Color × Nat :=
  let own := (((place.find? widget "MK").map place.follow).map Object.entries).getD []
  let get := Gen.AppearanceCharacteristics.get place own
  let turns := match get Gen.AppearanceCharacteristics.R with | some (.integer n) => ((n / 90) % 4).toNat | _ => 0
  (Annotation.color? place (get Gen.AppearanceCharacteristics.BG), Annotation.color? place (get Gen.AppearanceCharacteristics.BC), turns)

/-- What a widget or a link looks like while it is pressed (tables 176 and 191: 0x5c5ea588, 0x167a9588, 0x1398325d, 0x8f6777a4). -/
inductive Highlight where
  | nothing
  /-- Every component of its colors is `1 - x`, in all of it or only in its border. -/
  | inverted (isBorderOnly : Bool)
  /-- The appearance for `D`, or without one all that is there a little lower. -/
  | pushed (hasDown : Bool)
deriving Repr, DecidableEq

def highlightOf (place : Place) (annotation : Annotation) : Highlight :=
  match nameIn ((place.find? annotation.entries "H").map place.follow) "I" with
  | "N" => .nothing
  | "O" => .inverted true
  | "P" | "T" => .pushed (((annotation.get place Gen.Annotation.AP).map Object.entries).any fun all => (place.find? all "D").isSome)
  | _ => .inverted false

/-! ## Signature fields (12.7.5.5) -/

/-- Whether a signature is seen (0xaa9a5e81, 0x5f2454ab, 0x3df4ec42): not in a rectangle without a width and a height, and not with one of
two flags. What it looks like says nothing about whether it holds (0xa3f32917). -/
def isSignatureShown (place : Place) (annotation : Annotation) : Bool :=
  !(annotation.area.width = 0 && annotation.area.height = 0) && !annotation.has place .hidden && !annotation.has place .noView

/-- The fields that are locked when a signature is made (0x0be4716b; tables 235 and 236: 0xfcbc58bd, 0x6ad9a71d), and what may be changed in
the document from then on (0xa7033334, 0xa212ab98, 0xa253ed51, 0xf858dab0, 0x131c3db8): 1 nothing, 2 filling in and signing, 3 annotations
as well. A later one never allows more than one before it (0x0b4d7401). -/
def lockedBy (form : Form) (place : Place) (lock : Dictionary) (before : Option Nat) : List Field × Option Nat :=
  let get := Gen.SignatureFieldLock.get place lock
  let fields := match nameIn (get Gen.SignatureFieldLock.Action) with
    | "All" => form.fields
    | "Include" => form.chosen place (get Gen.SignatureFieldLock.Fields) false
    | "Exclude" => form.chosen place (get Gen.SignatureFieldLock.Fields) true
    | _ => []
  let permission := match get Gen.SignatureFieldLock.P, before with
    | some (.integer n), some before => some (min n.toNat before)
    | some (.integer n), none => some n.toNat
    | _, before => before
  (fields, permission)

/-! ## Actions of forms (12.7.6) -/

/-- What a submission sends to a URL (12.7.6.2, 0x9b4d5a91). Table 240: 0x87c5f935, 0xb4c92c60, 0x597b8008, 0xd150b21e, 0xc734c533,
0x3af845f5, 0xc02a159b, 0x12883815. -/
inductive SubmitFormat where
  /-- `x-www-form-urlencoded` of HTML, by `GET` or by `POST`. -/
  | html (isGet : Bool)
  | fdf
  | xfdf
  /-- The whole document (0xafdb0f68). -/
  | pdf
deriving Repr, DecidableEq

structure Submission where
  file : Option FileSpecification
  format : SubmitFormat
  /-- Names and values (0x97492e09); a field that has none only by its name (0xcbb315da). -/
  values : List (String × Option String)
  /-- Where on the button the mouse was, down and to the right of its upper left corner (table 240, 5). -/
  coordinates : Option (Int × Int)
  charset : Option String

/-- A bit of a flag word, by its number from 1 on (12.7.6.2: 0x429bd472, 0x60a1ae62; 12.7.6.3, 0x07830c17). -/
def flagBit (object : Option Object) (bit : Nat) : Bool := match object with | some (.integer n) => n.toNat.testBit (bit - 1) | _ => false

/-- What a submit-form action sends (12.7.6.2; tables 239 and 240). A field that is not to leave the document does not (0x7d7d3ebb), and a
push button has no value (0x87b127df, 0x906246b3: in FDF it has its appearance if it is asked for). A field that names a file sends what is
in that (12.7.5.3: 0xe4ddcf10, 0x6d2ce5ee, 0xa2e51a85, 0xd78ca6f2, 0xe8da4486), which `isFile` says of its value. -/
def Form.submission (form : Form) (place : Place) (action : Dictionary) (click : Option (Rectangle × Raster.Point))
    (limits : Limits := {}) : Except Stop Submission := do
  let get := Gen.SubmitFormAction.get place action
  let has := flagBit (get Gen.SubmitFormAction.Flags)
  let format : SubmitFormat := if has 9 then .pdf else if has 6 then .xfdf else if has 3 then .html (has 4) else .fdf
  let fields := (form.chosen place (get Gen.SubmitFormAction.Fields) (has 1)).filter fun field => !field.has place 3
  let value (field : Field) : Except Stop (Option String) := match field.type place with
    | "Btn" => return if field.has place 17 then none else if (field.value? place).isSome then some (field.exportValue place) else none
    | "Ch" =>
      let options := field.options place
      return match field.selected place with
        | [] => textOf? (field.value? place)
        | places => some (",".intercalate (places.filterMap fun i => (options[i]?).map (·.2)))
    | _ => field.text? place limits
  let values ← fields.filterMapM fun field => do
    let isEmptyAllowed := has 2
    let isPushButton := field.type place == "Btn" && field.has place 17
    return match ← value field with
      | some value => if isPushButton then none else some (field.name, some value)
      | none => if isEmptyAllowed && !isPushButton then some (field.name, none) else none
  return {
    file := (get Gen.SubmitFormAction.F).bind place.fileSpecification?, format, values
    charset := textOf? (get Gen.SubmitFormAction.CharSet)
    coordinates := match has 5 && format matches .html _, click with
      | true, some (area, p) => some ((p.x - area.left).floor, (area.top - p.y).floor)
      | _, _ => none }

/-- A field after a reset-form action (12.7.6.3: 0x0d9ef5a2, 0x3de8a6a2): with its default value, or without any. A push button stays as it
is. -/
def Field.reset (field : Field) (place : Place) : Field :=
  if field.type place == "Btn" && field.has place 17 then field
  else
    let entries := field.entries.filter (·.1 != "V")
    { field with entries := match field.get place Gen.Field Gen.Field.DV with | some value => ("V", value) :: entries | none => entries }

/-- The form after it (tables 241 and 242). -/
def Form.reset (form : Form) (place : Place) (action : Dictionary) : Form :=
  let get := Gen.ResetFormAction.get place action
  let chosen := (form.chosen place (get Gen.ResetFormAction.Fields) (flagBit (get Gen.ResetFormAction.Flags) 1)).map (·.name)
  { form with fields := form.fields.map fun field => if chosen.contains field.name then field.reset place else field }

/-- The fields whose values are computed again when one changes, in their order (table 199, 0xd6f7be62), each with its script. -/
def Form.calculations (form : Form) (place : Place) : List (Field × Object) :=
  match Gen.InteractiveForm.get place form.entries Gen.InteractiveForm.CO with
  | some (.array items) => items.filterMap fun item => do
    let field ← form.fields.find? fun field => field.identifier.isSome && field.identifier = place.identifier? item
    return (field, ← Action.triggered? place field.entries .calculate)
  | _ => []

/-! ## Named pages (12.7.7) -/

/-- The pages of a document that have names (0xf757beb4), and those that are only there to be copied, which are in no tree of pages
(0xa4957f03, 0xa0295a51; table 31: 0xa3fc6493, 0xdf54efaa). -/
def File.namedPages (file : File) : Except Fault (List (ByteArray × Object) × List (ByteArray × Object)) := do
  return (← file.namesOf "Pages", ← file.namesOf "Templates")

end Pdf
