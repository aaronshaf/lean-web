import Pdf.Graphics.Transparency
import Pdf.Interactive.Collection
import Pdf.Interactive.Form
import Pdf.Interactive.Measure
import Pdf.Interchange.Production
import Pdf.Interchange.Text

/-!
# A document as a viewer has it (ISO 32000-2, 6.3.2, 7.6.7 and 7.7.2)

What a page shows is its content and what lies on it, and how a document begins is what its catalog says (6.3.2.2: 0xa4675e1f, 0x0843c098;
6.3.2.3: 0xe1b70891, 0x34b6e083).

Told to whoever writes files: 6.3.2.1, 0x9d205750; 7.6.7: 0xcaf357f1, 0x0c116cec, 0x7126175b of tables 29 and 32; tables 29 to 32 and 43:
0x539d6eeb, 0x639bf629, 0xdec90e0d, 0x86e9e224, 0x91ba69cd, 0x254ff989; table 99, 0x409884c6; 8.10.4.3: 0xd64eeb11, 0x852027c4.
-/

namespace Pdf

open Raster (Point Transform)

/-- The type of every PDF, whichever version it has (RFC 8118, §4, §5 and §8), and the end of the names of such files (§8). -/
def mediaType : String := "application/pdf"
def fileExtension : String := ".pdf"

/-- How a document is shown when it is opened (table 29: 0x673b1fc5, 0xd9fd9074, 0x82e88a40): which pages stand beside each other, what is
beside them, and whether the appearances of its fields are made anew. -/
structure Opened where
  /-- `SinglePage`, `OneColumn`, `TwoColumnLeft`, `TwoColumnRight`, `TwoPageLeft` or `TwoPageRight`. -/
  layout : String
  /-- `UseNone`, `UseOutlines`, `UseThumbs`, `FullScreen`, `UseOC` or `UseAttachments`. -/
  mode : String
  needsRendering : Bool
  /-- Nobody knows it where it is not there or is no language (0xddd11856). -/
  language : String
deriving Repr, DecidableEq

def File.opened (file : File) : Opened :=
  let get := Gen.Catalog.get file.place file.catalog
  let language := (textOf? (get Gen.Catalog.Lang)).getD ""
  let isTag := !language.isEmpty && (language.splitOn "-").all fun part => 1 ≤ part.length && part.length ≤ 8
      && part.toList.all Char.isAlphanum
  { layout := nameIn (get Gen.Catalog.PageLayout) "SinglePage", mode := nameIn (get Gen.Catalog.PageMode) "UseNone"
    needsRendering := flagOf (get Gen.Catalog.NeedsRendering), language := if isTag then language else "" }

/-- The pages that are seen together with one, by the layout: alone, in one column, or in two of which the first page stands left or
right. -/
def Opened.together (opened : Opened) (index count : Nat) : List Nat :=
  let pair (first : Nat) : List Nat := [first, first + 1].filter (· < count)
  match opened.layout with
  | "TwoColumnLeft" | "TwoPageLeft" => pair (index / 2 * 2)
  | "TwoColumnRight" | "TwoPageRight" => if index = 0 then [0] else pair ((index - 1) / 2 * 2 + 1)
  | _ => [index]

/-- spec 070 FR2: which pages are seen together, by each layout. -/
theorem pages_beside_each_other : (Opened.mk "TwoPageRight" "UseNone" false "").together 2 5 = [1, 2]
    ∧ (Opened.mk "TwoPageLeft" "UseNone" false "").together 4 5 = [4] := by decide +kernel

/-- The document that is encrypted in this one (7.6.7: 0x84108176, 0x84ce15b2, 0x1871100e; table 43, 0x0d186853), and what is needed to read
it: a program that has the filter shows that one at once, and any other shows this one, which says how to get it. -/
def File.payload? (file : File) : Option (FileSpecification × String × Option String) := do
  let place := file.place
  let (found, _) ← (place.associatedFiles file.catalog).find? (·.2 == "EncryptedPayload")
  let entries := ((Gen.FileSpecification.get place found.entries Gen.FileSpecification.EP).map Object.entries).getD []
  let get := Gen.EncryptedPayload.get place entries
  return (found, nameIn (get Gen.EncryptedPayload.Subtype), textOf? (get Gen.EncryptedPayload.Version))

/-- What `AFRelationship` says that a file is to what it belongs to (table 43: 0x339e696b, 0x4e815c41, 0xe9429cc4, 0xbfa98042, 0xf18d82c7,
0x5b0189f0, 0xfb6dffeb), and which of several is to be taken by who looks for one kind: the source to change it, the data to count with
them, another form to read it aloud. -/
def fileFor? (files : List (FileSpecification × String)) (kinds : List String) : Option FileSpecification :=
  kinds.findSome? fun kind => (files.find? (·.2 == kind)).map (·.1)

/-- Whether a file from elsewhere can be kept, or is asked for again each time (table 43: 0xb96e2605, 0x7cfbc04c). -/
def FileSpecification.canBeKept (file : FileSpecification) (place : Place) : Bool :=
  !flagOf (Gen.FileSpecification.get place file.entries Gen.FileSpecification.V)

/-- The measure and the places on the earth of an image or a form (tables 87 and 93: 0xca4fbb4c, 0x5d05c00c, 0xc5f48f1a, 0xcb16d97b), as
those of a part of a page. -/
def Place.measureOf (place : Place) (xobject : Dictionary) : Dictionary × List Object :=
  ((((place.find? xobject "Measure").map place.follow).map Object.entries).getD [], match place.find? xobject "PtData" with
    | some object => match place.follow object with | .array items => items | _ => [object]
    | none => [])

/-- By how much a page is to be larger so that it is as large as what it was made of (table 31, 0x9d60d89a; 14.10.6). -/
def Page.preferredZoom (page : Page) (file : File) : Rat := ((page.get file Gen.Page.PZ).bind Object.number?).getD 1

/-- All that a page shows (6.3.2.2, 0x05b354d1): its content, and on it its annotations in their order, each with its appearance, or with
what is drawn for one that has none. -/
def Page.allMarks (page : Page) (file : File) (reading : Page.Reading) (isPrinting : Bool) (matrix : Transform) (box : Rectangle)
    : Except Stop (List Mark) := do
  let (machine, context, marks) ← page.marks file reading matrix box
  let place := context.place
  let quarters := page.quarters file
  -- How many pixels a unit of the page has, for what stays as large as it is.
  let along := if matrix.a = 0 then matrix.b else matrix.a
  let zoom := if along < 0 then -along else along
  let own ← (page.annotations file).mapM fun annotation => do
    let appearance := annotation.appearance? place .normal
    let isOn ← Machine.isVisible context (place.find? annotation.entries "OC")
    if !annotation.isShown place isPrinting appearance.isSome isOn then return []
    match appearance with
    | some form => annotation.marks context machine.state (annotation.unscaled place quarters zoom) form annotation.area
    | none => return annotation.drawnMarks place machine.state
  return marks ++ own.flatten

end Pdf
