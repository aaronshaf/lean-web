/-!
# Pictures of two values (ITU-T T.88, 5.6 and 4.3)

A pixel is a byte here, 0 or 1, row by row from the top, each from the left. What the two values look like is for whoever uses the picture.
-/

namespace Pdf.Jbig2

structure Bitmap where
  width : Nat
  height : Nat
  pixels : ByteArray
deriving DecidableEq, Inhabited

/-- How what is drawn goes together with what is there (4.3; 7.4.1.5). -/
inductive Operator where
  | or
  | and
  | xor
  | xnor
  | replace
deriving Repr, DecidableEq, Inhabited

/-- An operator by its number, which is the same wherever a segment has one (7.4.1.5, 7.4.3.1.1, 7.4.5.1.1, 7.4.8.5). -/
def Operator.of? (number : Nat) : Option Operator := [or, and, xor, xnor, replace][number]?

def Operator.apply (operator : Operator) (there new : UInt8) : UInt8 :=
  match operator with
  | or => there ||| new
  | and => there &&& new
  | xor => there ^^^ new
  | xnor => (there ^^^ new) ^^^ 1
  | replace => new

namespace Bitmap

/-- The pixel at a place, and 0 outside of the picture (6.2.5.2, 6.3.5.2). -/
def pixelAt (b : Bitmap) (x y : Int) : UInt8 :=
  if 0 ≤ x && x < b.width && 0 ≤ y && y < b.height then b.pixels[(y * b.width + x).toNat]?.getD 0 else 0

/-- It with more rows below, up to a height, which have one value everywhere. -/
def grow (b : Bitmap) (height : Nat) (value : UInt8) : Bitmap :=
  { b with
    height := max b.height height
    pixels := (b.width * (height - b.height)).fold (init := b.pixels) fun _ _ pixels => pixels.push value }

def filled (width height : Nat) (value : UInt8) : Bitmap := grow ⟨width, 0, .empty⟩ height value

/-- Its first rows. -/
def top (b : Bitmap) (height : Nat) : Bitmap := { b with height := min b.height height, pixels := b.pixels.extract 0 (b.width * height) }

/-- A part of it. What of the part is outside of it is 0, but `below` stands in its columns under its last row. -/
def part (b : Bitmap) (x y : Int) (width height : Nat) (below : UInt8 := 0) : Bitmap :=
  { width, height, pixels := height.fold (init := .empty) fun j _ pixels =>
      width.fold (init := pixels) fun i _ pixels =>
        let (x, y) := (x + i, y + j)
        pixels.push (if b.height ≤ y && 0 ≤ x && x < b.width then below else b.pixelAt x y) }

/-- The pictures of these widths that stand side by side in it, from the left (6.5.5, step 4 d; 6.7.5, step 4). -/
def split (b : Bitmap) (widths : List Nat) : List Bitmap :=
  (widths.foldl (init := ([], 0)) fun (parts, x) width => (b.part x 0 width b.height :: parts, x + width)).1.reverse

/-- The picture of rows of bits, each with whole bytes, the first pixel in the highest bit (6.5.9, step 3; 6.2.6). -/
def ofRows (width height : Nat) (rows : ByteArray) : Bitmap :=
  let stride := (width + 7) / 8
  { width, height, pixels := height.fold (init := .empty) fun y _ pixels => width.fold (init := pixels) fun x _ pixels =>
      pixels.push (((rows[y * stride + x / 8]?.getD 0) >>> (7 - x % 8).toUInt8) &&& 1) }

/-- It as rows of bits, each with whole bytes. The bits behind the last pixel of a row are 0. -/
def rows (b : Bitmap) : ByteArray :=
  b.height.fold (init := .empty) fun y _ rows => ((b.width + 7) / 8).fold (init := rows) fun i _ rows =>
    rows.push ((8).fold (init := 0) fun k _ byte =>
      2 * byte + if 8 * i + k < b.width then b.pixels[y * b.width + 8 * i + k]?.getD 0 else 0)

/-- 1 where it has 0. -/
def negated (b : Bitmap) : Bitmap := { b with pixels := b.pixels.foldl (init := .empty) fun pixels pixel => pixels.push (pixel ^^^ 1) }

/-- Draw another one into it, with its first pixel at a place. What is outside of it is left out (6.4.5, step 4 c viii; 6.6.5.2; 8.2). -/
def draw (b other : Bitmap) (x y : Int) (operator : Operator) : Bitmap :=
  -- The columns and rows of the other one that are in here.
  let (left, right) := ((-x).toNat, min other.width ((b.width : Int) - x).toNat)
  let (above, below) := ((-y).toNat, min other.height ((b.height : Int) - y).toNat)
  { b with pixels := (below - above).fold (init := b.pixels) fun j _ pixels =>
      let own := (above + j) * other.width + left
      let first := ((y + above + j) * b.width + x + left).toNat
      (right - left).fold (init := pixels) fun i _ pixels =>
        if inside : first + i < pixels.size then
          pixels.set (first + i) (operator.apply pixels[first + i] (other.pixels[own + i]?.getD 0)) inside
        else pixels }

end Bitmap

end Pdf.Jbig2
