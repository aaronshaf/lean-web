import Raster.Bitmap

/-!
# Cropping, turning and mirroring (ISO/IEC 23008-12, 6.3, 6.5.9, 6.5.10 and 6.5.12)

An image item can have properties that change its image, and they are applied one after the other, in the order in which the item has them. Whatever the order is, they come to a part of the image and to
one of the eight ways in which a rectangle can lie. `Laid` is that, so no sample is moved, and a plane of chroma with fewer samples stays as it was coded. The theorems say what each of the three does with
each pixel.
-/

namespace Heif

open Raster

/-- How wide and how high a pixel is as it lies: after one quarter of a turn or three it is the other way round. -/
def _root_.Raster.Orientation.aspect (o : Orientation) (own : Nat × Nat) : Nat × Nat := o.size own.1 own.2

/-- A part of an image, and how it lies. -/
structure Laid where
  part : Crop
  orientation : Orientation := {}
deriving Repr, DecidableEq, Inhabited

namespace Laid

/-- All of an image, as it is. -/
def whole (width height : Nat) : Laid := { part := ⟨0, 0, width, height⟩ }

/-- How wide and how high it is as it lies. -/
def size (l : Laid) : Nat × Nat := l.orientation.size l.part.width l.part.height

/-- Which pixel of the image is in a column and a row of what is shown. -/
def place (l : Laid) (x y : Nat) : Nat × Nat :=
  let (column, row) := l.orientation.place l.part.width l.part.height x y
  (l.part.left + column, l.part.top + row)

/-- Turned by a quarter, anti-clockwise. A turn after a reflection is one the other way round before it. -/
def quarter (l : Laid) : Laid :=
  { l with orientation := { l.orientation with quarters := if l.orientation.isFlipped then l.orientation.quarters + 1 else l.orientation.quarters + 3 } }

/-- `irot`: so many quarters, anti-clockwise (6.5.10.3). -/
def turned (l : Laid) : (angle : Nat) → Laid
  | 0 => l
  | angle + 1 => (l.turned angle).quarter

/-- `imir` (6.5.12.3): with 0 the upper and the lower part change places, with 1 the left and the right one. The first is the second after a half turn. -/
def mirrored (l : Laid) (axis : Nat) : Laid :=
  let o := l.orientation
  { l with orientation := { quarters := if axis = 0 then o.quarters + 2 else o.quarters, isFlipped := !o.isFlipped } }

/-- `clap`: a part of what is there now. -/
def cropped (l : Laid) (own : Crop) : Laid :=
  let (left, top) := l.orientation.place l.part.width l.part.height own.left own.top
  let (right, bottom) := l.orientation.place l.part.width l.part.height (own.left + own.width - 1) (own.top + own.height - 1)
  let (width, height) := l.orientation.size own.width own.height
  { l with part := { left := l.part.left + min left right, top := l.part.top + min top bottom, width, height } }

/-- spec 066 FR5: after a quarter of a turn anti-clockwise, the rows from the top are the columns from the right. -/
theorem place_quarter (l : Laid) {x y : Nat} (hx : x < l.quarter.size.1) (hy : y < l.quarter.size.2) :
    l.quarter.size = (l.size.2, l.size.1) ∧ l.quarter.place x y = l.place (l.size.1 - 1 - y) x := by
  obtain ⟨⟨left, top, width, height⟩, quarters, isFlipped⟩ := l
  match quarters, isFlipped with
  | 0, false | 0, true | 1, false | 1, true | 2, false | 2, true | 3, false | 3, true =>
    simp [quarter, size, place, Orientation.size, Orientation.place] at hx hy ⊢
    try omega

/-- spec 066 FR5: mirrored one way the rows are counted from the bottom, and the other way the columns from the right. -/
theorem place_mirrored (l : Laid) (axis : Nat) {x y : Nat} (hx : x < (l.mirrored axis).size.1) (hy : y < (l.mirrored axis).size.2) :
    (l.mirrored axis).size = l.size ∧ (l.mirrored axis).place x y = if axis = 0 then l.place x (l.size.2 - 1 - y) else l.place (l.size.1 - 1 - x) y := by
  obtain ⟨⟨left, top, width, height⟩, quarters, isFlipped⟩ := l
  by_cases h : axis = 0
  · subst h
    match quarters, isFlipped with
    | 0, false | 0, true | 1, false | 1, true | 2, false | 2, true | 3, false | 3, true =>
      simp [mirrored, size, place, Orientation.size, Orientation.place] at hx hy ⊢
      try omega
  · match quarters, isFlipped with
    | 0, false | 0, true | 1, false | 1, true | 2, false | 2, true | 3, false | 3, true =>
      simp [mirrored, size, place, Orientation.size, Orientation.place, h] at hx hy ⊢
      try omega

/-- spec 066 FR5: a part of what is there has its own size, and its pixels are those from its corner on. -/
theorem place_cropped (l : Laid) (own : Crop) {x y : Nat} (hx : x < own.width) (hy : y < own.height) (hw : own.left + own.width ≤ l.size.1) (hh : own.top + own.height ≤ l.size.2) :
    (l.cropped own).size = (own.width, own.height) ∧ (l.cropped own).place x y = l.place (own.left + x) (own.top + y) := by
  obtain ⟨⟨left, top, width, height⟩, quarters, isFlipped⟩ := l
  obtain ⟨cl, ct, cw, ch⟩ := own
  match quarters, isFlipped with
  | 0, false | 0, true | 1, false | 1, true | 2, false | 2, true | 3, false | 3, true =>
    simp [cropped, size, place, Orientation.size, Orientation.place] at hx hy hw hh ⊢
    omega

/-- spec 066 FR5: a part of what is there is a part of the image. -/
theorem cropped_inside (l : Laid) (own : Crop) (h1 : 0 < own.width) (h2 : 0 < own.height) (hw : own.left + own.width ≤ l.size.1) (hh : own.top + own.height ≤ l.size.2) :
    l.part.left ≤ (l.cropped own).part.left ∧ (l.cropped own).part.left + (l.cropped own).part.width ≤ l.part.left + l.part.width ∧
      l.part.top ≤ (l.cropped own).part.top ∧ (l.cropped own).part.top + (l.cropped own).part.height ≤ l.part.top + l.part.height := by
  obtain ⟨⟨left, top, width, height⟩, quarters, isFlipped⟩ := l
  obtain ⟨cl, ct, cw, ch⟩ := own
  match quarters, isFlipped with
  | 0, false | 0, true | 1, false | 1, true | 2, false | 2, true | 3, false | 3, true =>
    simp [cropped, size, Orientation.size, Orientation.place] at h1 h2 hw hh ⊢
    omega

end Laid

end Heif
