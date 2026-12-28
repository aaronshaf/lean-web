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

/-- `SkBitmapDevice::drawPath`: what is drawn for a path that is filled, on a bitmap of so many pixels. The path is in the
coordinates of the bitmap: Skia adds where a tile is to a matrix, which rounds in another way than moving the path after it. -/
def Path.draw (p : Path) (width height : Nat) (isAntialiased : Bool := true) : Except Gap (Array Blit) :=
  let tiles := tiles ⟨0, 0, width, height⟩ (p.bounds.getD ⟨0, 0, 0, 0⟩).roundOut
  tiles.foldlM (init := #[]) fun blits (tile, x, y) => do
    let moved := if x == 0 && y == 0 then p else p.place 1 (.ofInt (-x)) (.ofInt (-y))
    return blits ++ (← moved.fill (tile.translate (-x) (-y)) isAntialiased).map (Blit.translate x y)

end Raster.Skia
