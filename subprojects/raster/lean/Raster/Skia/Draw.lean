import Raster.Skia.PathBuilder
import Raster.Skia.Scan

/-!
# Drawing on a bitmap

`SkBitmapDevice` (`src/core/SkBitmapDevice.cpp`): what Skia draws on a bitmap of some size. The coordinates of the scan converter
end at 8191, so a larger bitmap is drawn in tiles, each with the shape moved to where the tile begins.
-/

namespace Raster.Skia

/-- A piece somewhere else. -/
def Blit.translate (dx dy : Int) : Blit → Blit
  | .row x y width => .row (x + dx) (y + dy) width
  | .runs x y alphas => .runs (x + dx) (y + dy) alphas
  | .two x y a b => .two (x + dx) (y + dy) a b
  | .below x y a b => .below (x + dx) (y + dy) a b
  | .column x y height alpha => .column (x + dx) (y + dy) height alpha
  | .rect x y width height => .rect (x + dx) (y + dy) width height
  | .antiRect x y width height a b => .antiRect (x + dx) (y + dy) width height a b
  | .mask bounds clip alphas => .mask (bounds.translate dx dy) (clip.translate dx dy) alphas

/-- The side of a tile. -/
def tileSide : Nat := 8191

/-- `SkDrawTiler`: the parts of an area in which something with these bounds is drawn, each with the corner that its coordinates
count from. An area that is small enough is one part, and counts from its own corner. -/
def tiles (area bounds : IRect) : List (IRect × Int × Int) :=
  let isSmall (r : IRect) : Bool := r.right ≤ tileSide && r.bottom ≤ tileSide
  let part := bounds.inter area
  if isSmall area then [(area, 0, 0)]
  else if part.isEmpty then []
  else if isSmall part then [(area, 0, 0)]
  else
    let corners (first size : Int) : List Int :=
      (List.range ((size.toNat + tileSide - 1) / tileSide)).map fun (i : Nat) => first + i * tileSide
    (corners part.top part.height).flatMap fun y => (corners part.left part.width).map fun x =>
      (area.inter ⟨x, y, x + tileSide, y + tileSide⟩, x, y)

/-- `SkBitmapDevice::drawPath`: what is drawn for a path that is filled and moved by a matrix, on a bitmap of so many pixels.
Nothing is for one that has a number too large. -/
def Path.draw (p : Path) (width height : Nat) (isAntialiased : Bool := true) (m : Matrix := {}) : Except Gap (Array Blit) :=
  match p.bounds with
  | none => .ok #[]
  | some bounds =>
    (tiles ⟨0, 0, width, height⟩ (m.mapRect bounds).roundOut).foldlM (init := #[]) fun blits (tile, x, y) => do
      let moved := p.transform (m.thenShift (.ofInt (-x)) (.ofInt (-y)))
      return blits ++ (← moved.fill (tile.translate (-x) (-y)) isAntialiased).map (Blit.translate x y)

/-- `SkCanvas::quickReject`: whether nothing with these bounds is seen on a bitmap of so many pixels, after a matrix. That goes
for what has no width or no height at all, too. -/
def quickReject (m : Matrix) (r : FRect) (width height : Nat) : Bool :=
  -- the least of a·x + b·y at the four corners
  let low (a b : Float32) : Float32 :=
    least (least (a * r.left + b * r.top) (a * r.right + b * r.top)) (least (a * r.left + b * r.bottom) (a * r.right + b * r.bottom))
  let (left, top) := (m.tx + low m.sx m.kx, m.ty + low m.ky m.sy)
  let (right, bottom) := (m.tx + -low (-m.sx) (-m.kx), m.ty + -low (-m.ky) (-m.sy))
  let isFinite := left.isFinite && top.isFinite && right.isFinite && bottom.isFinite
  -- one pixel more on each side, which antialiasing may reach
  !isFinite || ((⟨left, top, right, bottom⟩ : FRect).inter ⟨-1, -1, .ofNat width + 1, .ofNat height + 1⟩).isNone

/-- `SkCanvas::drawPath`: what is drawn for a path that is filled. `bounds` are those of the shape that it stands for. -/
def Path.drawOnCanvas (p : Path) (width height : Nat) (isAntialiased : Bool := true) (m : Matrix := {})
    (bounds : Option FRect := p.bounds) : Except Gap (Array Blit) :=
  match bounds with
  | some r => if quickReject m r width height then .ok #[] else p.draw width height isAntialiased m
  | none => .ok #[]

end Raster.Skia
