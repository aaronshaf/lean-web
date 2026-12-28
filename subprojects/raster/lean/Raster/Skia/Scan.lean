import Raster.Skia.Analytic

/-!
# Filling a path with antialiasing

`SkScan::AntiFillPath` (`src/core/SkScan_AntiPath.cpp`) and `SkScan::AAAFillPath` (`src/core/SkScan_AAAPath.cpp`): what Skia's
software rasterizer asks the device to draw for a path. `Raster.Skia.Device` says what a device makes of it.

A path is in the device's coordinates here, where the pixel (i, j) goes from i to i + 1 and from j to j + 1. `Path.fill` does
not have the paths that reach beyond 8191 pixels, which Skia fills without antialiasing.
-/

namespace Raster.Skia

/-- `SkRect::roundOut`: the pixels that a rectangle touches. -/
def FRect.roundOut (r : FRect) : IRect :=
  ⟨(floor2int r.left).toInt, (floor2int r.top).toInt, (ceil2int r.right).toInt, (ceil2int r.bottom).toInt⟩

/-- The rectangle of some pixels in floating point. -/
def IRect.toFloat (r : IRect) : FRect := ⟨.ofInt r.left, .ofInt r.top, .ofInt r.right, .ofInt r.bottom⟩

/-- `aaa_fill_path`: walks down the edges of a path in the rows of `bounds`, which are where it is. Nothing if that takes more
steps than there are. -/
def Path.walk (p : Path) (clip bounds : IRect) (painter : Painter) (inRows : Bool) : Option Painter :=
  let isInside := clip.contains bounds
  let start := if isInside then bounds.top else max bounds.top clip.top
  let stop := if isInside then bounds.bottom else min bounds.bottom clip.bottom
  let fixed (n : Int) : Fixed := ofInt n.toInt32
  let (left, right) := if painter.isMask then (max clip.left bounds.left, min clip.right bounds.right) else (clip.left, clip.right)
  let (low, high) := (fixed left, fixed right)
  -- four quarters in every row, each of which a convex shape can find that an edge ended at
  let steps := 8 * (stop - start).toNat + 8
  let edges := Sorting.quick Edge.isBefore (p.edges (if isInside then none else some clip.toFloat))
  match p.isConvex, edges.toList with
  | _, [] => some painter
  | true, l :: r :: edges => Convex.walk low high stop.toInt32 steps painter (max l.upperY r.upperY) l r edges
  | _, first :: edges =>
    let y := max first.upperY (fixed start)
    let edges := first :: edges
    let event := edges.foldl (fun event e => General.note event (if e.upperY ≤ y then e.lowerY else e.upperY) y) maxInt
    let area : General.Area := {
      rule := p.rule, low, high, stop := stop.toInt32, inRows
      ignoreCrossings := decide ((2 * (stop - start)).toNat < p.points.length) }
    -- the edges that begin above go to where the walk begins
    General.walk area steps painter y event (edges.map fun e => if e.upperY ≤ y then e.goTo y else e)

/-- `scalar_to_alpha`. -/
def scalarAlpha (x : Float32) : UInt8 :=
  let a := (x * 255 : Float32).toUInt8
  if 247 < a then 255 else if a < 8 then 0 else a

/-- `blitFatAntiRect`: a rectangle that is three pixels wide or more. -/
def fatRectangle (r : FRect) : List Blit :=
  let b := r.roundOut
  let width := b.width.toNat
  if b.height ≤ 0 then []
  else
    let left := Float32.ofInt (b.left + 1) - r.left
    let right := r.right - Float32.ofInt (b.right - 1)
    let top := if b.height == 1 then r.bottom - r.top else Float32.ofInt (b.top + 1) - r.top
    let bottom := r.bottom - Float32.ofInt (b.bottom - 1)
    let row (y : Int) (part : Float32) : Blit :=
      .runs b.left y ⟨#[scalarAlpha (left * part)] ++ .replicate (width - 2) (scalarAlpha part) ++ #[scalarAlpha (right * part)]⟩
    [row b.top top] ++
    (if 2 < b.height then
      [.antiRect b.left (b.top + 1) (width - 2) (b.height - 2).toNat (scalarAlpha left) (scalarAlpha right)] else []) ++
    (if 1 < b.height then [row (b.bottom - 1) bottom] else [])

/-- The part of a rectangle that is inside of another one, if there is one (`SkRect::intersect`). -/
def FRect.inter (r s : FRect) : Option FRect :=
  let larger (a b : Float32) : Float32 := if a < b then b else a
  let smaller (a b : Float32) : Float32 := if b < a then b else a
  let t : FRect := ⟨larger r.left s.left, larger r.top s.top, smaller r.right s.right, smaller r.bottom s.bottom⟩
  if t.left < t.right && t.top < t.bottom then some t else none

/-- `SkScan::AAAFillPath`: what is drawn for a path at `bounds`. -/
def Path.fillAt (p : Path) (clip bounds : IRect) (inRows : Bool) : Option (Array Blit) :=
  let isSmall := bounds.width ≤ 32 && (bounds.width + 3) / 4 * 4 * bounds.height ≤ 1024
  let walk (adding : Adding) : Option (Array Blit) :=
    (p.walk clip bounds (.new adding bounds clip) inRows).map Painter.finish
  if isSmall && !inRows then
    match p.rect? with
    | some r => match r.inter clip.toFloat with
      | none => some #[]
      | some r => if r.roundOut.width < 3 then walk .mask else some (fatRectangle r).toArray
    | none => walk .mask
  else walk (if p.isConvex then .rows else .rowsSafely)

/-! ## Clipping what is drawn -/

/-- `SkRectClipBlitter::blitAntiH`. -/
def clipRuns (c : IRect) (x y : Int) (alphas : ByteArray) : List Blit :=
  let (l, r) := (max x c.left, min (x + alphas.size) c.right)
  if y < c.top || c.bottom ≤ y || r ≤ l then [] else [.runs l y (alphas.extract (l - x).toNat (r - x).toNat)]

/-- `SkRectClipBlitter`: the part of a piece that is inside of a rectangle, as the pieces that Skia makes of it. -/
def Blit.clip (c : IRect) : Blit → List Blit
  | .row x y width =>
    let (l, r) := (max x c.left, min (x + width) c.right)
    if y < c.top || c.bottom ≤ y || r ≤ l then [] else [.row l y (r - l).toNat]
  | .runs x y alphas => clipRuns c x y alphas
  | .two x y a b => clipRuns c x y ⟨#[a, b]⟩
  | .column x y height alpha =>
    let (t, b) := (max y c.top, min (y + height) c.bottom)
    if x < c.left || c.right ≤ x || b ≤ t then [] else [.column x t (b - t).toNat alpha]
  | .rect x y width height =>
    let r := (IRect.mk x y (x + width) (y + height)).inter c
    if r.isEmpty then [] else [.rect r.left r.top r.width.toNat r.height.toNat]
  | .antiRect x y width height a b =>
    let r := (IRect.mk x y (x + width + 2) (y + height)).inter c
    if r.isEmpty then []
    else
      let a := if r.left == x then a else 255
      let b := if r.right == x + width + 2 then b else 255
      if a == 255 && b == 255 then [.rect r.left r.top r.width.toNat r.height.toNat]
      else if r.width == 1 then [.column r.left r.top r.height.toNat (if r.left == x then a else b)]
      else [.antiRect r.left r.top (r.width - 2).toNat r.height.toNat a b]
  | .mask bounds clip alphas => let r := clip.inter c; if r.isEmpty then [] else [.mask bounds r alphas]

/-- Why there is no answer to what Skia draws. -/
inductive Gap where
  /-- The path reaches beyond 8191 pixels inside of the area, and Skia fills it without antialiasing, which is not here yet. -/
  | tooFar
  /-- A walk took more steps than there are quarters of a pixel, which none ever did. -/
  | tooManySteps
deriving DecidableEq, Repr

/-- `SkScan::AntiFillPath` in a rectangle of pixels: what Skia draws for a path. It draws nothing for a path with a number that is
not finite. -/
def Path.fill (p : Path) (clip : IRect) (inRows : Bool := false) : Except Gap (Array Blit) :=
  let bounds := (p.bounds.getD ⟨0, 0, 0, 0⟩).roundOut
  -- so that no width is beyond the integers
  let limit : Int := 536870911
  let bounds := if bounds.isEmpty then bounds else bounds.inter ⟨-limit, -limit, limit, limit⟩
  let shared := bounds.inter clip
  if bounds.isEmpty || shared.isEmpty then .ok #[]
  else if shared.left < -8192 || shared.top < -8192 || 8191 < shared.right || 8191 < shared.bottom then .error .tooFar
  else match p.fillAt clip bounds inRows with
    | none => .error .tooManySteps
    | some blits =>
      let isWider := bounds.left < clip.left || clip.right < bounds.right
      .ok (if isWider then (blits.toList.flatMap (Blit.clip clip)).toArray else blits)

end Raster.Skia
