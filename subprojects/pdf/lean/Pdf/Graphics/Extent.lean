import Pdf.Graphics.Page

/-!
# How far the content of a page reaches (ISO 32000-2, 12.3.2.2)

A destination can ask for the least rectangle around all that a page paints (0x9dd14ef4). It follows from the marks of the page: each shape
has points that say how far it reaches, and its clip leaves only a part of it.
-/

namespace Pdf

open Raster (Point Transform)

/-- The least rectangle around the stroke of a path in device space, by the pieces that it is made of. -/
def Pen.extent? (pen : Pen) (matrix : Transform) (path : Raster.Path) : Option Rectangle := do
  let (pen, matrix, pieces) ← pen.pieces? matrix path
  let half := pen.width / 2
  -- A circle of user space is an ellipse on the device.
  let (rx, ry) := (half * Function.root (matrix.a * matrix.a + matrix.c * matrix.c), half * Function.root (matrix.b * matrix.b
    + matrix.d * matrix.d))
  Rectangle.around (pieces.flatMap fun
    | .polygon corners => corners.map matrix.apply
    | .disk center =>
      let q := matrix.apply center
      [⟨q.x - rx, q.y - ry⟩, ⟨q.x + rx, q.y + ry⟩])

/-- The least rectangle around a path. Curves are the lines that a fill takes for them. -/
def pathExtent? (path : Raster.Path) : Option Rectangle :=
  Rectangle.around (path.flatMap fun contour => (Stroke.pointsOf contour).map (·.1))

/-- What a clip can leave at most: the part that the boxes of all its paths have (`docs/open-points.md`). -/
def Clip.extent? (clip : Clip) : Option Rectangle :=
  clip.foldl (init := none) fun before (_, path) => match before, pathExtent? path with
    | some before, some own => some (before.intersection own)
    | before, own => own <|> before

/-- The least rectangle around what some marks paint, or nothing where that is nothing. What is hidden does not count. -/
def extentOf : (fuel : Nat) → List Mark → Option Rectangle
  | 0, _ | _, [] => none
  | fuel + 1, mark :: rest =>
    let square (matrix : Transform) : Option Rectangle := Rectangle.around ((Rectangle.mk 0 0 1 1).corners.map matrix.apply)
    let inside (clip : Clip) (own : Option Rectangle) : Option Rectangle :=
      let left := match own, clip.extent? with | some own, some clip => some (own.intersection clip) | own, _ => own
      left.filter fun r => 0 ≤ r.width && 0 ≤ r.height
    let own := match mark with
      | .object shape _ look => inside look.clip (match shape with
        | .fill _ path => pathExtent? path
        | .stroke pen matrix path => pen.extent? matrix path
        | .image _ matrix | .stencil _ matrix => square matrix
        | .shading .. => look.clip.extent?)
      | .group _ _ _ marks look => inside look.clip (extentOf fuel marks)
      | .part _ isVisible marks => if isVisible then extentOf fuel marks else none
    match own, extentOf fuel rest with
    | some a, some b => some (a.join b)
    | a, b => a <|> b

/-- The least rectangle around all that the content of a page paints, in its own space, or nothing for an empty page. -/
def Page.contentBox? (page : Page) (file : File) (reading : Page.Reading) : Except Stop (Option Rectangle) := do
  let some box := page.mediaBox? file | throw (.wrong ⟨0, .node⟩)
  let (_, _, marks, _) ← page.marks file reading {} box
  return extentOf (reading.limits.depth * 1000) marks

end Pdf
