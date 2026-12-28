import Raster.Skia.Scan

/-!
# From pieces to pixels

What a device keeps of the pieces that the scan converter gives it, when an opaque black shape is drawn on nothing: its
coverage. A pixel that two pieces touch has one drawn over the other, and each kind of device rounds that in its own way.
-/

namespace Raster.Skia

/-- What a device keeps for a pixel. -/
inductive Device where
  /-- 32 bits, of which 8 are alpha: a canvas, a page (`SkARGB32_Black_Blitter`). -/
  | argb32
  /-- 8 bits of coverage: the mask of a glyph (`SkA8_Blitter`). -/
  | a8
deriving DecidableEq, Repr, Inhabited

/-- `div255`: the nearest integer to a number divided by 255, where the number is a product of two bytes. -/
def div255 (n : Nat) : Nat := (n + 128) * 257 / 65536

/-- The coverage of a pixel that has `old` when `new` comes over it. -/
def Device.over : Device → (old new : UInt8) → UInt8
  | argb32, old, new => (new.toNat + old.toNat * (256 - new.toNat) / 256).toUInt8
  | a8, old, new => (new.toNat + div255 ((255 - new.toNat) * old.toNat)).toUInt8

/-- The coverage of the pixels of an area, row by row, after some pieces are drawn on nothing. -/
def Device.coverage (device : Device) (area : IRect) (blits : Array Blit) : ByteArray :=
  let draw (pixels : ByteArray) (x y : Int) (alpha : UInt8) : ByteArray :=
    let i := ((y - area.top) * area.width + (x - area.left)).toNat
    if h : i < pixels.size then pixels.set i (device.over pixels[i] alpha) else pixels
  let rect (pixels : ByteArray) (x y : Int) (width height : Nat) (alpha : UInt8) : ByteArray :=
    (List.range height).foldl (init := pixels) fun pixels (j : Nat) =>
      (List.range width).foldl (init := pixels) fun pixels (i : Nat) => draw pixels (x + i) (y + j) alpha
  blits.foldl (init := ⟨.replicate (area.width * area.height).toNat 0⟩) fun pixels b => match b with
    | .row x y width => rect pixels x y width 1 255
    | .runs x y alphas =>
      (List.range alphas.size).foldl (fun pixels (i : Nat) => draw pixels (x + i) y (alphas.get! i)) pixels
    | .two x y a b => draw (draw pixels x y a) (x + 1) y b
    | .column x y height alpha => rect pixels x y 1 height alpha
    | .rect x y width height => rect pixels x y width height 255
    | .antiRect x y width height a b =>
      rect (rect (rect pixels x y 1 height a) (x + 1) y width height 255) (x + 1 + width) y 1 height b
    | .mask bounds shared alphas =>
      (List.range shared.height.toNat).foldl (init := pixels) fun pixels (j : Nat) =>
        (List.range shared.width.toNat).foldl (init := pixels) fun pixels (i : Nat) =>
          let (x, y) := (shared.left + i, shared.top + j)
          draw pixels x y (alphas.get! ((y - bounds.top) * bounds.width + (x - bounds.left)).toNat)

/-- The path with every point (x, y) at (x · scale + dx, y + dy). -/
def Path.place (p : Path) (scale dx dy : Float32) : Path :=
  let move (q : FPoint) : FPoint := ⟨q.x * scale + dx, q.y + dy⟩
  { p with
    verbs := p.verbs.map fun
      | .move q => .move (move q)
      | .line q => .line (move q)
      | .quad q r => .quad (move q) (move r)
      | .conic q r w => .conic (move q) (move r) w
      | .cubic q r s => .cubic (move q) (move r) (move s)
      | .close => .close }

/-- `SkScalerContext::GenerateImageFromPath`, up to the filters that follow: the coverage of a glyph's outline in the pixels of
`bounds`, row by row, with `samples` of them in a row for each pixel. Skia takes 1, or 4 for glyphs with colors of subpixels.
The outline is in pixels, y down. -/
def Path.glyph (p : Path) (bounds : IRect) (samples : Nat := 1) : Except Gap ByteArray :=
  let area : IRect := ⟨0, 0, bounds.width * samples, bounds.height⟩
  let placed := p.place (.ofNat samples) (-(.ofInt bounds.left) * .ofNat samples) (-(.ofInt bounds.top))
  (placed.fill area).map (Device.a8.coverage area)

end Raster.Skia
