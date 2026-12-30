import Pdf.Document
import Pdf.Function.Evaluation
import Raster.Geometry

/-!
# Coordinates (ISO 32000-2, 8.3)

A place is a pair of numbers in one of several spaces (0xc3779191, 0x27afd95c), and a transformation leads from one space to another
(0xe5b91fda). It has six numbers, which `Raster.Transform` calls by the same letters (0xf8ea5809, 0x89240817), and `Transform.apply` is the
product of 8.3.4 (0xf56a6b7b): it takes a place in the new space and gives the one in the space before (0x4dcd8bf6). So a transformation
changes what comes behind it (0x53afd848, 0xdf06d729), and nothing that is painted already (0x08557b02).
-/

namespace Pdf

open Raster (Point Transform)

namespace Matrix

/-- `[1 0 0 1 tx ty]` (8.3.3, 0x033d20d7). Figure 13 shows what these four do. -/
def translation (tx ty : Rat) : Transform := { e := tx, f := ty }

/-- `[sx 0 0 sy 0 0]` (8.3.3, 0xff171ec8). -/
def scaling (sx sy : Rat) : Transform := { a := sx, d := sy }

/-- The axes turned counterclockwise by an angle with this cosine and this sine (8.3.3, 0x14d68254). -/
def rotation (cosine sine : Rat) : Transform := ⟨cosine, sine, -sine, cosine, 0, 0⟩

/-- The x axis and the y axis turned by two angles with these tangents (8.3.3, 0x9567969c). -/
def skew (tangent₁ tangent₂ : Rat) : Transform := ⟨1, tangent₁, tangent₂, 1, 0, 0⟩

/-- The transformation back, if there is one. -/
def inverse? (t : Transform) : Option Transform :=
  let determinant := t.a * t.d - t.b * t.c
  if determinant = 0 then none
  else some
    { a := t.d / determinant, b := -t.b / determinant, c := -t.c / determinant, d := t.a / determinant
      e := (t.c * t.f - t.d * t.e) / determinant, f := (t.b * t.e - t.a * t.f) / determinant }

/-- One that comes in addition stands in front of what was there (8.3.4, 0xf335f581): it is done first, so its own order counts, as Figure
14 shows. -/
def concatenated (added before : Transform) : Transform := before.after added

/-- spec 070 FR12: a transformation in front of another one is applied first. -/
theorem apply_concatenated (added before : Transform) (p : Point) : (concatenated added before).apply p = before.apply (added.apply p) :=
  Transform.apply_after before added p

/-- spec 070 FR12: two transformations that turn the axes do not come to the same in both orders (Figure 14). -/
theorem order_counts : concatenated (translation 1 0) (scaling 2 1) ≠ concatenated (scaling 2 1) (translation 1 0) := by decide +kernel

/-- spec 070 FR12: the inverse leads back. -/
theorem apply_inverse {t back : Transform} (h : inverse? t = some back) (p : Point) : back.apply (t.apply p) = p := by
  unfold inverse? at h
  dsimp only at h
  split at h
  · cases h
  · rename_i determinant
    cases h
    cases p
    simp only [Transform.apply, Point.mk.injEq]
    constructor <;> grind

end Matrix

/-- Six numbers of a file as a transformation: `Matrix` of a form, a pattern or a shading. -/
def Place.matrix? (place : Place) (object : Object) : Option Transform :=
  match Function.numbers? place object with
  | some [a, b, c, d, e, f] => some ⟨a, b, c, d, e, f⟩
  | _ => none

/-- The smallest rectangle with its sides along the axes that has all of some points in it. -/
def Rectangle.around : List Point → Option Rectangle
  | [] => none
  | p :: rest => some (rest.foldl (init := ⟨p.x, p.y, p.x, p.y⟩) fun r q =>
    ⟨min r.left q.x, min r.bottom q.y, max r.right q.x, max r.top q.y⟩)

namespace Rectangle

/-- Its corners, counterclockwise from the lower left. -/
def corners (r : Rectangle) : List Point := [⟨r.left, r.bottom⟩, ⟨r.right, r.bottom⟩, ⟨r.right, r.top⟩, ⟨r.left, r.top⟩]

/-- The rectangle as a path in the space that a transformation leads to. -/
def path (r : Rectangle) (t : Transform) : Raster.Path :=
  [{ start := t.apply ⟨r.left, r.bottom⟩, segments := (r.corners.drop 1).map fun p => .line (t.apply p) }]

def intersection (r s : Rectangle) : Rectangle := ⟨max r.left s.left, max r.bottom s.bottom, min r.right s.right, min r.top s.top⟩

def has (r : Rectangle) (p : Point) : Bool := r.left ≤ p.x && p.x ≤ r.right && r.bottom ≤ p.y && p.y ≤ r.top

def width (r : Rectangle) : Rat := r.right - r.left
def height (r : Rectangle) : Rat := r.top - r.bottom

/-- The least rectangle around two. -/
def join (r s : Rectangle) : Rectangle := ⟨min r.left s.left, min r.bottom s.bottom, max r.right s.right, max r.top s.top⟩

end Rectangle

/-- A point of a page as it is seen when the page is turned by so many quarters clockwise, with y upwards. -/
def quarterTurn (quarters : Nat) (p : Point) : Point := match quarters % 4 with
  | 0 => p
  | 1 => ⟨p.y, -p.x⟩
  | 2 => ⟨-p.x, -p.y⟩
  | _ => ⟨-p.y, p.x⟩

/-- A rectangle of a page as it is seen then. -/
def Rectangle.quarterTurn (quarters : Nat) (r : Rectangle) : Rectangle := match quarters % 4 with
  | 0 => r
  | 1 => ⟨r.bottom, -r.right, r.top, -r.left⟩
  | 2 => ⟨-r.right, -r.top, -r.left, -r.bottom⟩
  | _ => ⟨-r.top, r.left, -r.bottom, r.right⟩

/-- spec 070 FR14: a rectangle turns as its corners do, and as many quarters as a whole turn lacks lead back. -/
theorem quarters_lead_back (r : Rectangle) (p : Point) : ∀ n < 4,
    Pdf.quarterTurn (4 - n) (Pdf.quarterTurn n p) = p ∧ (r.quarterTurn n).quarterTurn (4 - n) = r := by
  intro n hn
  match n with
  | 0 | 1 | 2 | 3 => simp [Pdf.quarterTurn, Rectangle.quarterTurn]
  | n + 4 => omega

end Pdf
