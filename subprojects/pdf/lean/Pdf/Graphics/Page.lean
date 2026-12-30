import Pdf.Gen.Interchange
import Pdf.Graphics.Render

/-!
# A page (ISO 32000-2, 7.7.3.3, 7.8 and 14.11.2)

A page has content streams, resources, and boxes that say what of it is shown. Its space is turned into that of a device by its `Rotate` and
its `UserUnit`, and by how many pixels an inch has.
-/

namespace Pdf

open Raster (Point Transform)

namespace Page

/-- The content of a page (table 31: 0x13cdda3c, 0x0d485dd8, 0x45308066, 0x175f8429, 0x81090b29; 7.8.2, 0x1b4c88d5): one stream, or several
that are one with a space between them, or nothing. -/
def content (page : Page) (file : File) (limits : Limits := {}) : Except Stop ByteArray := do
  let place := page.place file
  let one (object : Object) : Except Stop ByteArray := match place.follow object with
    | .stream entries data => decoded place entries data limits
    | _ => .error (.wrong ⟨0, .object⟩)
  match page.get file Gen.Page.Contents with
  | none => return .empty
  | some (.array items) => items.foldlM (init := .empty) fun all item => return (all.push 0x20) ++ (← one item)
  | some object => one object

/-- The resources of its content: its own, or those of a node above it (table 31: 0x824b68e1, 0xca03ceb6; 7.8.3: 0x47c5732b, 0x361fe3da). -/
def resources (page : Page) (file : File) : Dictionary := ((page.get file Gen.Page.Resources).map Object.entries).getD []

/-- The box that is as large as the paper (table 31, 0xd272c0bc). A page has to have one. -/
def mediaBox? (page : Page) (file : File) : Option Rectangle := (page.get file Gen.Page.MediaBox).bind (page.place file).rectangle?

/-- Another box of a page, which is nowhere larger than the paper (14.11.2.1: 0x1318eb70, 0x86d51765): `CropBox`, or `BleedBox`, `TrimBox`
and `ArtBox`, which are where that one is without a place of their own (table 31: 0x07bb76c0, 0x34009f3e, 0xfe974060; 14.11.2.1,
0xe81623bd). What these three are for is told to whoever prints. -/
def box? (page : Page) (file : File) (entry : Entry) : Option Rectangle := do
  let media ← page.mediaBox? file
  let own := (page.get file entry).bind (page.place file).rectangle?
  return (own.getD media).intersection media

/-- What of a page is shown (table 31: 0xb1e74265, 0x0a000429; 14.11.2.1: 0xabe687e9, 0x711baba5; 8.3.2.3, 0x3059671f; 8.5.1, 0x0660d7dd;
8.5.4, 0x2c3fba6b). -/
def shownBox? (page : Page) (file : File) : Option Rectangle := page.box? file Gen.Page.CropBox

/-- How many quarters a page is turned clockwise (table 31: 0x73b2c44e, 0xcfa0255c). -/
def quarters (page : Page) (file : File) : Nat := match page.get file Gen.Page.Rotate with
  | some (.integer angle) => ((angle / 90) % 4).toNat
  | _ => 0

/-- How many points a unit of its space has, 1 where it says nothing (table 31: 0x21c595e7, 0x863fa783). -/
def userUnit (page : Page) (file : File) : Rat := match (page.get file Gen.Page.UserUnit).bind Object.number? with
  | some unit => if 0 < unit then unit else 1
  | none => 1

/-- From the space of a box to a device whose y axis goes down, with the upper left corner of the turned box at `(0, 0)` and so many pixels
for a unit, and how wide and high it is there. -/
def toDevice (box : Rectangle) (quarters : Nat) (scale : Rat) : Transform × Rat × Rat :=
  let (w, h) := (box.width * scale, box.height * scale)
  let (l, b, r, t) := (box.left * scale, box.bottom * scale, box.right * scale, box.top * scale)
  match quarters with
  | 0 => (⟨scale, 0, 0, -scale, -l, t⟩, w, h)
  | 1 => (⟨0, scale, scale, 0, -b, -l⟩, h, w)
  | 2 => (⟨-scale, 0, 0, scale, r, -b⟩, w, h)
  | _ => (⟨0, -scale, -scale, 0, t, r⟩, h, w)

/-- spec 070 FR14: the box comes to lie between `(0, 0)` and its size, however the page is turned, and its corners go around clockwise. -/
theorem box_is_at_the_origin (box : Rectangle) (scale : Rat) :
    (toDevice box 0 scale).1.apply ⟨box.left, box.top⟩ = ⟨0, 0⟩
        ∧ (toDevice box 0 scale).1.apply ⟨box.right, box.bottom⟩ = ⟨(toDevice box 0 scale).2.1, (toDevice box 0 scale).2.2⟩ ∧
    (toDevice box 1 scale).1.apply ⟨box.left, box.bottom⟩ = ⟨0, 0⟩
        ∧ (toDevice box 1 scale).1.apply ⟨box.right, box.top⟩ = ⟨(toDevice box 1 scale).2.1, (toDevice box 1 scale).2.2⟩ ∧
    (toDevice box 2 scale).1.apply ⟨box.right, box.bottom⟩ = ⟨0, 0⟩
        ∧ (toDevice box 2 scale).1.apply ⟨box.left, box.top⟩ = ⟨(toDevice box 2 scale).2.1, (toDevice box 2 scale).2.2⟩ ∧
    (toDevice box 3 scale).1.apply ⟨box.right, box.top⟩ = ⟨0, 0⟩
        ∧ (toDevice box 3 scale).1.apply ⟨box.left, box.bottom⟩ = ⟨(toDevice box 3 scale).2.1, (toDevice box 3 scale).2.2⟩ := by
  simp only [toDevice, Transform.apply, Rectangle.width, Rectangle.height, Point.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-! ## What is painted -/

/-- What a page is read with beside the file. -/
structure Reading where
  /-- A program for a font: its own, or one that stands for it. For the fourteen fonts it has all characters of annex D.2 (D.1,
  0x7dd54f77). -/
  program : Font → Except Stop Program
  unicode : Font.GlyphList
  predefined : String → Option CMap := fun _ => none
  surroundings : OptionalContent.Surroundings := {}
  /-- For what the page is shown: on a screen, on paper, or in another format. -/
  occasion : OptionalContent.Occasion := .view
  limits : Limits := {}

/-- The states of the optional content when a document is shown (8.11.4.5; 8.11.4.1, 0xd1b2aa2e): those of the default configuration, and
then what the usage of the groups says for looking at it. When that changes, as the size does, they are asked again (0x32fcda3e), and a
group that was switched by hand stays as it was (0x2644f3c4). For printing and for another format it is the same on top of these states, for
as long as that takes (0xb005689b, 0x5af187b3; 0x29d870c2, 0x01c83ac7). -/
def statesFor (place : Place) (properties : Dictionary) (occasion : OptionalContent.Occasion) (surroundings : OptionalContent.Surroundings)
    (byHand : GroupStates) : GroupStates :=
  let configuration := (((place.find? properties "D").map place.follow).map Object.entries).getD []
  let adjusted := OptionalContent.adjusted place properties configuration
  let seen := (adjusted .view surroundings (OptionalContent.initial place properties)).map fun (group, isOn) =>
    (group, (byHand.lookup group).getD isOn)
  if occasion = .view then seen else adjusted occasion surroundings seen

/-- The marks of a page, for a transformation to the device. -/
def marks (page : Page) (file : File) (reading : Reading) (matrix : Transform) (box : Rectangle) : Except Stop
    (Machine × Context × List Mark) := do
  let place := page.place file
  let first := GraphicsState.initial matrix box
  let context : Context := {
    place, resources := page.resources file, first, atPage := first, limits := reading.limits, program := reading.program
    unicode := reading.unicode
    predefined := reading.predefined
    optional := (OptionalContent.properties? place file.catalog).map fun properties =>
      (properties, statesFor place properties reading.occasion reading.surroundings [])
    occasion := reading.occasion }
  let marks ← Machine.runStream context reading.limits.depth first false (← page.content file reading.limits)
  return ({ state := first }, context, marks)

/-- A page that is read, to be asked for the color of any point (table 31, 0xb351c942; 11.6.6): its layers, and what its own group says. -/
structure Sheet where
  layers : List Layer
  isKnockout : Bool
  space : Option ColorSpace
  target : Target
  /-- How many pixels it has along both axes, rounded up. -/
  width : Nat
  height : Nat

def sheet (page : Page) (file : File) (reading : Reading) (device : Device) (pixelsPerPoint : Rat) : Except Stop Sheet := do
  let some box := page.shownBox? file | throw (.wrong ⟨0, .node⟩)
  let (matrix, width, height) := toDevice box (page.quarters file) (pixelsPerPoint * page.userUnit file)
  let (_, context, marks) ← page.marks file reading matrix box
  let group ← Machine.groupOf context context.resources (page.get file Gen.Page.Group)
  return {
    layers := ← Layer.ofMarks context (reading.limits.depth * 1000) marks, isKnockout := (group.map (·.2.1)).getD false
    space := group.bind (·.2.2)
    target := { device, place := context.place, limits := reading.limits }, width := width.ceil.toNat, height := height.ceil.toNat }

/-- The color of a point of the device. -/
def Sheet.at (sheet : Sheet) (medium : List Rat) (p : Point) : Except FunctionFailure (List Rat) :=
  Render.pageAt sheet.target medium sheet.isKnockout sheet.space sheet.layers sheet.target.limits.depth p

/-! ## The last object at a point (11.7.5.2) -/

/-- The parameters of the topmost object at a point that say what the device does with its color, and whether that object alone gives the
color there (0x26af791e, 0xf407ff19, 0x6dfea946, 0xa06f0ee7): nothing of it or of the groups around it lets anything through. -/
def topmost? (sheet : Sheet) (p : Point) : (fuel : Nat) → (isAlone : Bool) → List Layer
    → Except FunctionFailure (Option (LayerLook × Bool × Bool))
  | 0, _, _ => .ok none
  | fuel + 1, isAlone, layers => layers.reverse.findSomeM? fun layer => do
    let plain (look : LayerLook) (mask : Option Masking) : Bool := isAlone && look.alpha = 1 && look.blend = .normal && mask.isNone
    match layer with
    | .object shape source look mask =>
      let some sample ← Render.shapeAt shape look (fun _ => .ok (some { space := .gray, color := [0] })) p | return none
      if sample.shape = 0 then return none
      return some (look, plain look mask && sample.alpha = 1, match source with | .color .gray _ => true | _ => false)
    | .group _ _ _ layers look mask => if look.clip.has p then topmost? sheet p fuel (plain look mask) layers else return none

/-- What the device gets for a color of its space (10.5): each component through its transfer function, the one of the topmost object if
that is opaque, and otherwise that of the device (11.7.5.2: 0x2ce592b5, 0x9e357951). A gray that goes to four inks uses the function for
gray alone, and the three others stay 0 (10.5: 0x02853307, 0xd1f78206, 0x454f2b30). -/
def Sheet.toDevice (sheet : Sheet) (ownTransfer : List Tone) (p : Point) (color : List Rat) : Except FunctionFailure (List Rat) := do
  let isInk := sheet.target.device.space.isSubtractive
  let (functions, isGray) := match ← topmost? sheet p sheet.target.limits.depth true sheet.layers with
    | some (look, true, isGray) => (look.transferTones.getD ownTransfer, isGray)
    | _ => (ownTransfer, false)
  color.zipIdx.mapM fun (x, i) => do
    let function := transferFor functions color.length i
    if isGray && color.length = 4 then
      if i = 3 then return 1 - (← transferred (transferFor functions 1 0) true x) else return x
    else if isInk then return 1 - (← transferred function true x)
    else transferred function false x

end Page

/-! ## Guidelines for the boxes of a page (14.11.2.2) -/

/-- How the border of a box is drawn on a screen (table 397). Table 397: 0x8d63d5c5, 0x5f63c651, 0x22ff0c68, 0x75195e58. -/
structure Guideline where
  color : List Rat
  width : Rat
  isDashed : Bool
  dashes : List Rat
deriving Repr, DecidableEq

/-- What `BoxColorInfo` says for a box by its name (table 31: 0xef8cee8f, 0xa33aceed; 14.11.2.2, 0x2cb53918), or nothing, and then whoever
shows it knows it. -/
def Page.guideline? (page : Page) (file : File) (box : String) : Option Guideline := do
  let place := page.place file
  let entries := (← page.get file Gen.Page.BoxColorInfo).entries
  let own := (place.follow (← place.find? entries box)).entries
  -- Table 396: 0xb7306003, 0x796b04e2, 0xd79ffaba, 0x0850788c
  guard (place.find? page.entries box).isSome
  let get := Gen.BoxStyle.get place own
  let numbers (entry : Entry) := ((get entry).bind (Function.numbers? place)).getD []
  return { color := numbers Gen.BoxStyle.C, width := ((get Gen.BoxStyle.W).bind Object.number?).getD 1
           isDashed := get Gen.BoxStyle.S == some (.name "D"), dashes := numbers Gen.BoxStyle.D }

end Pdf
