import Pdf.FileSpecification
import Pdf.Graphics.Page

/-!
# Pages of other documents (ISO 32000-2, 8.10.4)

A form can stand for a page of another file. Who has that file can paint its page there, and everybody else paints the form
(`Machine.paintForm`).
-/

namespace Pdf

open Raster (Transform)

/-- What a form refers to (8.10.4.1: 0x088fa835, 0x19b7bd8c; table 95): a file, a page of it by its index or its label, and the identifier
that the file had. -/
structure PageReference where
  file : FileSpecification
  page : Nat ⊕ String
  identifier : Option (ByteArray × ByteArray) := none

namespace PageReference

/-- The `Ref` of a form (table 95: 0xaf909b0e, 0x8ee8862b, 0xbb6b2ae3, 0xac240263). -/
def of? (place : Place) (form : Dictionary) : Option PageReference := do
  let entries := (place.follow (← Gen.FormXObject.get place form Gen.FormXObject.Ref)).entries
  let get := Gen.FormReference.get place entries
  let file ← (get Gen.FormReference.F).bind place.fileSpecification?
  let page ← match get Gen.FormReference.Page with
    | some (.integer n) => if 0 ≤ n then some (.inl n.toNat) else none
    | some (.string label) => some (.inr (textOf label))
    | _ => none
  let identifier := match get Gen.FormReference.ID with
    | some (.array [first, second]) => match place.follow first, place.follow second with
      | .string first, .string second => some (first, second)
      | _, _ => none
    | _ => none
  return { file, page, identifier }

/-- Paint a page of another file in place of a form: moved as the form is and clipped to its box, and in a group if the form has one
(0x43e29f16, 0xf7fbf358; table 93, 0x24eafdff). What the page has beside its content and is to be printed comes with it (8.10.4.3,
0xda194815): `appearances` gives its marks. -/
def marks (context : Context) (state : GraphicsState) (form : Dictionary) (page : Page) (file : File) (reading : Page.Reading)
    (appearances : (matrix : Transform) → Except Stop (List Mark)) : Except Stop (List Mark) := do
  let get := Gen.FormXObject.get context.place form
  let some box := (get Gen.FormXObject.BBox).bind context.place.rectangle? | throw (.wrong ⟨0, .form⟩)
  let some matrix := (get Gen.FormXObject.Matrix).bind context.place.matrix? | throw (.wrong ⟨0, .form⟩)
  let own := state.concatenated matrix
  let (_, _, content) ← page.marks file reading own.matrix box
  let all := content ++ (← appearances own.matrix)
  let clip := (.nonzero, box.path own.matrix) :: state.clip
  match ← Machine.groupOf context context.resources (get Gen.FormXObject.Group) with
  | some (isIsolated, isKnockout, space) => return [.group isIsolated isKnockout space all { state.look with clip }]
  | none => return [.group false false none all { clip }]

end PageReference

end Pdf
