import Pdf.Jbig2.Symbol

/-!
# Halftones (ITU-T T.88, 6.6, 6.7 and annex C)

A picture of grays is a grid of numbers, and each number is a pattern of a dictionary, which is drawn at its place of the grid. The grid can
be turned against the page.
-/

namespace Pdf.Jbig2

/-- The patterns of a dictionary, which stand side by side in one picture (6.7.5, table 27). The first adaptive pixel is one pattern to the
left. -/
def readPatterns (isMmr : Bool) (template width height count : Nat) : Reader (Array Bitmap) := do
  if width = 0 || height = 0 then refuse "7.4.4.1.2"
  let all ←
    if isMmr then readMmr (count * width) height (← get).stop false
    else readGeneric (count * width) height { template, adaptive := (-(width : Int), 0) :: (nominal template false).drop 1 }
  return (all.split (List.replicate count width)).toArray

/-- Numbers of so many bits as planes, the highest one first, each as what is another one than in the plane before it (C.5). -/
def grays (plane : Reader Bitmap) : (planes : Nat) → Array Nat → Reader (Array Nat)
  | 0, values => return values
  | planes + 1, values => do
    let own ← plane
    grays plane planes (values.mapIdx fun i value => 2 * value + (value % 2 ^^^ (own.pixels[i]?.getD 0).toNat))

/-- What a halftone region is made of (table 20), but for its size and its patterns. -/
structure Halftone where
  isMmr : Bool := false
  template : Nat := 0
  /-- Whether numbers are left out whose patterns would be outside of the region. -/
  isSkipping : Bool := false
  operator : Operator := .or
  pixel : UInt8 := 0
  gridWidth : Nat
  gridHeight : Nat
  /-- Where the grid begins, and how far it is from one number to the next, all 256 times. -/
  x : Int := 0
  y : Int := 0
  dx : Nat
  dy : Nat := 0
deriving Repr, Inhabited

/-- Where the pattern of a number of the grid has its first pixel, by its row and column (6.6.5.2, Figure 26). -/
def Halftone.place (h : Halftone) (row column : Nat) : Int × Int :=
  ((h.x + row * h.dy + column * h.dx) >>> 8, (h.y + row * h.dx - column * h.dy) >>> 8)

/-- The numbers that are left out, for their patterns have no pixel in the region (6.6.5.1). -/
def Halftone.skip (h : Halftone) (width height patternWidth patternHeight : Nat) : Bitmap :=
  { width := h.gridWidth, height := h.gridHeight, pixels := h.gridHeight.fold (init := .empty) fun row _ pixels =>
      h.gridWidth.fold (init := pixels) fun column _ pixels =>
        let (x, y) := h.place row column
        pixels.push (if x + patternWidth ≤ 0 || width ≤ x || y + patternHeight ≤ 0 || height ≤ y then 1 else 0) }

/-- A halftone region with these patterns (6.6.5; tables 23 and C.4). -/
def readHalftone (width height : Nat) (h : Halftone) (patterns : Array Bitmap) : Reader Bitmap := do
  let some first := patterns[0]? | refuse "6.6.2"
  spend (width * height + h.gridWidth * h.gridHeight * (first.width * first.height + 1))
  let skip := if h.isSkipping && !h.isMmr then some (h.skip width height first.width first.height) else none
  let last := (← get).stop
  let plane :=
    if h.isMmr then readMmr h.gridWidth h.gridHeight last true
    else readGeneric h.gridWidth h.gridHeight { template := h.template, skip }
  let values ← grays plane (bitsFor patterns.size) (Array.replicate (h.gridWidth * h.gridHeight) 0)
  h.gridHeight.foldM (init := Bitmap.filled width height h.pixel) fun row _ region =>
    h.gridWidth.foldM (init := region) fun column _ region => do
      let some own := patterns[values[row * h.gridWidth + column]?.getD 0]? | refuse "6.6.5.2"
      let (x, y) := h.place row column
      return region.draw own x y h.operator

end Pdf.Jbig2
