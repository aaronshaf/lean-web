import Images.Gen.Jpeg.Segments
import Images.Gen.Jpeg.Tables
import Raster.Real.Elementary

/-!
# Samples, blocks and their order in a scan (T.81, annex A)

An image has components, which are arrays of samples. Their sizes come from the largest one by sampling factors (§A.1.1). A process works on units: a block of 8 by 8
samples, or one sample (§A.1.3). A scan has them in the order of this file, one after the other or in groups of all its components (§A.2).
-/

namespace Images.Jpeg

open Images.Gen.Jpeg Raster

/-! ## Planes and sizes (§A.1) -/

/-- An array of numbers, row by row from the top, and from the left in each row (§A.1.1, §A.1.4). -/
structure Plane where
  width : Nat
  height : Nat
  values : Array Int
deriving Repr, DecidableEq, Inhabited

namespace Plane

def of (width height : Nat) (value : Nat → Nat → Int) : Plane :=
  ⟨width, height, .ofFn fun i : Fin (width * height) => value (i.val % width) (i.val / width)⟩

@[inline] def filled (width height : Nat) (value : Int) : Plane := ⟨width, height, .replicate (width * height) value⟩

/-- What stands in a column and a row, and 0 where nothing is. -/
@[inline] def at_ (p : Plane) (x y : Nat) : Int := p.values.getD (y * p.width + x) 0

@[inline] def put (p : Plane) (x y : Nat) (value : Int) : Plane := { p with values := p.values.setIfInBounds (y * p.width + x) value }

/-- What stands at the nearest place that there is: the last column and the last row go on (§A.2.4, §J.1.1.2). -/
@[inline] def nearest (p : Plane) (x y : Nat) : Int := p.at_ (min x (p.width - 1)) (min y (p.height - 1))

/-- As many rows and columns of it as these, where it has more: what an encoder added is taken away (§A.2.4, §A.3.2). -/
def cut (p : Plane) (width height : Nat) : Plane := if p.width = width ∧ p.height = height then p else of width height p.at_

end Plane

/-- A quotient that is rounded up. -/
@[inline] def overUp (a b : Nat) : Nat := (a + b - 1) / b

/-- The largest sampling factors of a frame, `Hmax` and `Vmax` (§A.1.1). -/
def mostH (components : Array FrameComponent) : Nat := components.foldl (fun most c => max most c.H) 1
def mostV (components : Array FrameComponent) : Nat := components.foldl (fun most c => max most c.V) 1

/-- How many columns and lines a component has, in an image of X columns and Y lines (§A.1.1). -/
def columns (components : Array FrameComponent) (X : Nat) (c : FrameComponent) : Nat := overUp (X * c.H) (mostH components)
def lines (components : Array FrameComponent) (Y : Nat) (c : FrameComponent) : Nat := overUp (Y * c.V) (mostV components)

/-! ## The order of the units (§A.2) -/

/-- How many samples a unit has in a row, and how many rows (§A.1.3). -/
def side : Process → Nat
  | .lossless => 1
  | _ => 8

/-- Which component of a scan a unit is of, by its place there, and where it is among the units of this component. -/
structure DataUnit where
  component : Nat
  x : Nat
  y : Nat
deriving Repr, DecidableEq, Inhabited

/-- How a scan orders its units. -/
structure Order where
  /-- The sampling factors of its components. -/
  factors : Array (Nat × Nat)
  /-- How many minimum coded units stand in a row, and how many rows there are. -/
  across : Nat
  down : Nat
deriving Repr, DecidableEq, Inhabited

namespace Order

/-- The order for components with these factors and sizes. A scan of one has all units that the component needs, whatever its factors are (§A.2.2). One of several has them in
groups, H by V of each component, and as many groups as the largest component of the frame needs (§A.2.3, §A.2.4). -/
def of (frame : Array FrameComponent) (process : Process) (X Y : Nat) (scan : Array FrameComponent) : Order :=
  let n := side process
  match scan.toList with
  | [c] => { factors := #[(1, 1)], across := overUp (columns frame X c) n, down := overUp (lines frame Y c) n }
  | _ => { factors := scan.map fun c => (c.H, c.V), across := overUp X (n * mostH frame), down := overUp Y (n * mostV frame) }

/-- How many units a minimum coded unit has, Nb (§A.2.1). -/
def size (o : Order) : Nat := o.factors.foldl (fun sum (h, v) => sum + h * v) 0

/-- How many minimum coded units the scan has. -/
def count (o : Order) : Nat := o.across * o.down

/-- The unit at a place in a minimum coded unit, both counted from 0: those of the first component first, and in each from the left to the right and from the top to the bottom, as
the groups themselves (§A.2.3). -/
def unit (o : Order) (group place : Nat) : DataUnit := go 0 o.factors.toList place
where
  go (component : Nat) : List (Nat × Nat) → Nat → DataUnit
    | [], _ => default
    | (h, v) :: rest, place =>
      if place < h * v then ⟨component, group % o.across * h + place % h, group / o.across * v + place / h⟩
      else go (component + 1) rest (place - h * v)

end Order

/-- How many units of a component there have to be room for: all that a scan of several components has of it. -/
def room (components : Array FrameComponent) (process : Process) (X Y : Nat) (c : FrameComponent) : Nat × Nat :=
  (overUp X (side process * mostH components) * c.H, overUp Y (side process * mostV components) * c.V)

/-- At most ten blocks, or samples, stand in a group of a scan of several components (§B.2.3). -/
def isSmallEnough (scan : Array FrameComponent) : Bool := scan.size ≤ 1 || (scan.foldl (fun sum c => sum + c.H * c.V) 0) ≤ 10

/-! ## The level shift, the transforms and quantization (§A.3) -/

/-- Samples become numbers around 0 for the transform (§A.3.1). -/
def shiftDown (P : Nat) (sample : Int) : Int := sample - 2 ^ (P - 1)

/-- And samples again behind it (§A.3.1): what is outside of their range becomes the nearest that is in it, 0 to 255 for 8 bits and 0 to 4095 for 12 (§F.2.1.5). -/
def shiftUp (P : Nat) (value : Int) : Int := min (max (value + 2 ^ (P - 1)) 0) (2 ^ P - 1)

/-- Where a coefficient of the zig-zag sequence is in its block, by `v * 8 + u` with `u` across and `v` down (§A.3.6, §F.1.1.5). -/
def placeOf (k : Nat) : Nat := places[k]!
where
  places : Array Nat := .ofFn fun k : Fin 64 => (zigzag.findIdx? (· = k.val)).getD 0

/-- The digits behind the point in the sums of a transform. -/
def digits : Nat := 40

/-- `C(u)/2 · cos((2x + 1)uπ/16)` as bounds with these digits: one factor of both transforms, whose product with the one for the other direction has the 1/4 of the formula. `C(0)` is `1/√2`,
and every other one is 1 (§A.3.3). -/
def factor (x u : Nat) : Real.Fixed :=
  let angle := (((Real.pi (digits + 8)).timesInt ((2 * x + 1) * u)).overNat 16).interval (digits + 8)
  let cosine := (angle.cos (digits + 8)).getD ⟨-1, 1⟩
  let scale := if u = 0 then ((Real.sqrt (digits + 8) (Real.twoTo (-1))).getD (.point 0)) else .point 1
  Real.Fixed.ofInterval digits ((cosine.mul scale).mul (.point (Real.twoTo (-1))))

/-- The 64 factors, by `u * 8 + x`, each as the middle of its bounds, which are nowhere further from it than one digit. -/
def factors : Array Int := .ofFn fun i : Fin 64 => let f := factor (i.val % 8) (i.val / 8); (f.low + f.high) / 2

/-- The sum of a row with factors: `Σ row[i] · f(i)`. -/
@[inline] def sumOf (row : Nat → Int) (f : Nat → Int) : Int := Nat.fold 8 (fun i _ sum => sum + row i * f i) 0

/-- A number with these digits as the nearest integer. What is just in the middle goes up. -/
def nearestOf (digits : Nat) (value : Int) : Int := (value + 2 ^ (digits - 1)) >>> digits

/-- The inverse transform: from the 64 coefficients by `v * 8 + u` to the 64 numbers by `y * 8 + x`, with the digits of both factors behind the point (§A.3.3). First every row, then
every column, for the double sum is one of sums. -/
def idct (S : Array Int) : Array Int :=
  let table := factors
  let rows : Array Int := .ofFn fun i : Fin 64 => sumOf (fun u => S.getD (i.val / 8 * 8 + u) 0) fun u => table.getD (u * 8 + i.val % 8) 0
  .ofFn fun i : Fin 64 => sumOf (fun v => rows.getD (v * 8 + i.val % 8) 0) fun v => table.getD (v * 8 + i.val / 8) 0

/-- The forward one, from samples to coefficients (§A.3.3). -/
def fdct (s : Array Int) : Array Int :=
  let table := factors
  let rows : Array Int := .ofFn fun i : Fin 64 => sumOf (fun x => s.getD (i.val / 8 * 8 + x) 0) fun x => table.getD (i.val % 8 * 8 + x) 0
  .ofFn fun i : Fin 64 => sumOf (fun y => rows.getD (y * 8 + i.val % 8) 0) fun y => table.getD (i.val / 8 * 8 + y) 0

/-- A coefficient over the step of its quantizer, as the nearest integer (§A.3.4). Of two that are as near it is the one further from 0. -/
def quantize (digits : Nat) (coefficient : Int) (step : Nat) : Int :=
  let whole := 2 ^ digits * step
  let size := (2 * coefficient.natAbs + whole) / (2 * whole)
  if coefficient < 0 then -size else size

/-- And back (§A.3.4). -/
def dequantize (value : Int) (step : Nat) : Int := value * step

/-! ## The point transform (§A.4) -/

/-- A number over `2^Pt`, without its fraction. Samples are not below 0, and differences and AC coefficients lose the fraction of their magnitude. -/
def divided (Pt : Nat) (value : Int) : Int := value.tdiv (2 ^ Pt)

/-- That of a DC coefficient is a shift, which rounds down: below 0 it is another number (§A.4, §K.10). -/
def shifted (Al : Nat) (value : Int) : Int := value >>> Al

/-- What a decoder multiplies with to come back. -/
def scaled (Pt : Nat) (value : Int) : Int := value * 2 ^ Pt

/-! ## What is modulo 2¹⁶ (§A.5, §H.1.2.1, §J.1.1) -/

/-- A sum as a number of 16 bits. -/
def modulo (value : Int) : Int := value % 2 ^ 16

/-- A difference of 16 bits as one with a sign: from -32767 to 32768, as table H.2 has them. -/
def signed (value : Int) : Int := let r := value % 2 ^ 16; if r ≤ 2 ^ 15 then r else r - 2 ^ 16

end Images.Jpeg
