import Pdf.Jpeg2000.Codestream

/-!
# From the reference grid to code-blocks (ITU-T T.800, B.2 to B.7)

All parts of an image are rectangles on grids: the image and its tiles on the reference grid, a tile's component on the grid of its samples, and its
resolution levels, sub-bands, precincts and code-blocks on smaller and smaller ones.
-/

namespace Pdf.Jpeg2000

open Gen (Kind)

/-- A quotient that is rounded up (3.2). -/
def overUp (a b : Nat) : Nat := (a + b - 1) / b

/-- A rectangle: what is on its left and its upper side belongs to it, and what is on the other two doesn't (B.1). -/
structure Area where
  x0 : Nat
  y0 : Nat
  x1 : Nat
  y1 : Nat
deriving Repr, DecidableEq, Inhabited

namespace Area

def width (a : Area) : Nat := a.x1 - a.x0
def height (a : Area) : Nat := a.y1 - a.y0
def isEmpty (a : Area) : Bool := a.x1 ≤ a.x0 || a.y1 ≤ a.y0

/-- What two of them share. -/
def and (a b : Area) : Area := ⟨max a.x0 b.x0, max a.y0 b.y0, min a.x1 b.x1, min a.y1 b.y1⟩

/-- The points of a grid on which only each `dx`th column and each `dy`th row is. -/
def over (a : Area) (dx dy : Nat) : Area := ⟨overUp a.x0 dx, overUp a.y0 dy, overUp a.x1 dx, overUp a.y1 dy⟩

end Area

/-! ## The image and its tiles (B.2, B.3) -/

namespace Size

/-- The image on the reference grid (Figure B.1). -/
def area (size : Size) : Area := ⟨size.xo, size.yo, size.x, size.y⟩

/-- The samples of a component (B-1, B-2). -/
def ofComponent (size : Size) (component : Component) : Area := size.area.over component.dx component.dy

/-- How many tiles stand in a row, and how many rows there are (B-5). -/
def tilesWide (size : Size) : Nat := overUp (size.x - size.xto) size.xt
def tilesHigh (size : Size) : Nat := overUp (size.y - size.yto) size.yt

/-- A tile by its number, row by row (B-6 to B-10). -/
def tile (size : Size) (t : Nat) : Area :=
  let p := t % size.tilesWide
  let q := t / size.tilesWide
  Area.and ⟨size.xto + p * size.xt, size.yto + q * size.yt, size.xto + (p + 1) * size.xt, size.yto + (q + 1) * size.yt⟩ size.area

end Size

/-! ## Resolution levels and sub-bands (B.5) -/

/-- Where the coefficients of a kind of sub-band stand among those of all four (table B.1). -/
def offsetOf (kind : Kind) : Nat × Nat := ((Gen.kinds.find? (·.1 = kind)).map fun (_, x, y, _) => (x, y)).getD (0, 0)

/-- The exponent of a kind's gain (table E.1). -/
def gainOf (kind : Kind) : Nat := ((Gen.kinds.find? (·.1 = kind)).map (·.2.2.2)).getD 0

/-- One coordinate of a sub-band (B-15). -/
def inBand (x level offset : Nat) : Nat := overUp (x - 2 ^ (level - 1) * offset) (2 ^ level)

/-- A component's part of a tile, `nLL` (B-14), and any other sub-band of it (B-15), by its decomposition level. -/
def bandOf (area : Area) (kind : Kind) (level : Nat) : Area :=
  let (x, y) := offsetOf kind
  ⟨inBand area.x0 level x, inBand area.y0 level y, inBand area.x1 level x, inBand area.y1 level y⟩

/-- A resolution level: what is there of the image then (B-14), its sub-bands, each with its decomposition level, and the exponents of the size of its
precincts. -/
structure Level where
  area : Area
  bands : List (Kind × Nat)
  px : Nat
  py : Nat
deriving Repr, DecidableEq, Inhabited

/-- The resolution levels of a component's part of a tile, from the lowest one on (B.5, F.3.1). -/
def levelsOf (area : Area) (coding : Coding) : List Level :=
  (List.range (coding.levels + 1)).map fun r =>
    let (px, py) := (coding.precincts.bind (·[r]?)).getD (15, 15)
    let n := coding.levels - r
    { area := area.over (2 ^ n) (2 ^ n), px, py
      bands := if r = 0 then [(.LL, n)] else [(.HL, n + 1), (.LH, n + 1), (.HH, n + 1)] }

namespace Level

/-- How many precincts a level has in a row, and how many rows (B-16). -/
def precinctsWide (level : Level) : Nat :=
  if level.area.x0 < level.area.x1 then overUp level.area.x1 (2 ^ level.px) - level.area.x0 / 2 ^ level.px else 0
def precinctsHigh (level : Level) : Nat :=
  if level.area.y0 < level.area.y1 then overUp level.area.y1 (2 ^ level.py) - level.area.y0 / 2 ^ level.py else 0

def precincts (level : Level) : Nat := level.precinctsWide * level.precinctsHigh

/-- A precinct in one of the sub-bands (Figure B.9): each of the three of a level above the lowest one has half of it in both directions. -/
def precinctIn (level : Level) (isLowest : Bool) (k : Nat) : Area :=
  let (px, py) := if isLowest then (level.px, level.py) else (level.px - 1, level.py - 1)
  let i := level.area.x0 / 2 ^ level.px + k % level.precinctsWide
  let j := level.area.y0 / 2 ^ level.py + k / level.precinctsWide
  ⟨i * 2 ^ px, j * 2 ^ py, (i + 1) * 2 ^ px, (j + 1) * 2 ^ py⟩

end Level

/-! ## Code-blocks (B.7) -/

/-- The exponents of a code-block's size at a level (B-17, B-18): no larger than a precinct is there. -/
def blockExponents (coding : Coding) (level : Level) (isLowest : Bool) : Nat × Nat :=
  if isLowest then (min coding.xcb level.px, min coding.ycb level.py) else (min coding.xcb (level.px - 1), min coding.ycb (level.py - 1))

/-- The code-blocks of a precinct in one sub-band, row by row: how many stand in a row, how many rows there are, and what each has. -/
structure Blocks where
  wide : Nat
  high : Nat
  areas : Array Area
deriving Repr, DecidableEq, Inhabited

/-- The blocks that have coefficients of the band in the precinct (B.9). -/
def blocksOf (band precinct : Area) (exponents : Nat × Nat) : Blocks :=
  let own := band.and precinct
  if own.isEmpty then { wide := 0, high := 0, areas := #[] }
  else
    let (w, h) := (2 ^ exponents.1, 2 ^ exponents.2)
    let (i0, j0) := (own.x0 / w, own.y0 / h)
    let (wide, high) := (overUp own.x1 w - i0, overUp own.y1 h - j0)
    { wide, high
      areas := .ofFn fun k : Fin (wide * high) =>
        let (i, j) := (i0 + k.val % wide, j0 + k.val / wide)
        Area.and ⟨i * w, j * h, (i + 1) * w, (j + 1) * h⟩ own }

end Pdf.Jpeg2000
