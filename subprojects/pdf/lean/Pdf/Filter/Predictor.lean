import Pdf.Fault

/-!
# Predictors (ISO 32000-2, 7.4.4.4)

Data that change little from one sample to the next get shorter when each stands as its difference from what is before it. A row is a whole
number of bytes (0xfc3aab60), with its samples from the highest bit on (0x1fe72898), and the rows stand from top to bottom (0xe7cef425).
What is outside of the picture is 0 (0xa9604952).
-/

namespace Pdf.Filter.Predictor

/-- How the samples of a row are written: the parameters of the filter (table 8). -/
structure Layout where
  colors : Nat := 1
  bitsPerComponent : Nat := 8
  columns : Nat := 1
deriving Repr, DecidableEq

namespace Layout

/-- How many bytes a sample has, at least one. -/
def sample (layout : Layout) : Nat := max 1 ((layout.colors * layout.bitsPerComponent + 7) / 8)

/-- How many bytes a row has. -/
def row (layout : Layout) : Nat := (layout.columns * layout.colors * layout.bitsPerComponent + 7) / 8

end Layout

/-- The byte so far before the end; 0 where there is none. -/
def back (output : ByteArray) (distance : Nat) : UInt8 := if distance ≤ output.size then output[output.size - distance]! else 0

/-! ## The PNG group

Its predictors are those of W3C's recommendation for PNG (0x3ff58e25). -/

/-- PaethPredictor (W3C PNG, section 9.4): of the bytes on the left, above, and above that one the nearest to `a + b - c`. -/
def paeth (a b c : UInt8) : UInt8 :=
  let p : Int := a.toNat + b.toNat - c.toNat
  let pa := (p - a.toNat).natAbs
  let pb := (p - b.toNat).natAbs
  let pc := (p - c.toNat).natAbs
  if pa ≤ pb && pa ≤ pc then a else if pb ≤ pc then b else c

/-- What is added to a byte again, by the number that a row begins with (table 9; W3C PNG, table 11), from the byte of the sample before,
the one above, and the one above that. -/
def added (type a b c : UInt8) : Option UInt8 :=
  match type with
  | 0 => some 0
  | 1 => some a
  | 2 => some b
  | 3 => some ((a.toNat + b.toNat) / 2).toUInt8
  | 4 => some (paeth a b c)
  | _ => none

/-- The bytes of a row, from a place in the data on. `at'` counts them. -/
def pngRow (layout : Layout) (type : UInt8) (data : ByteArray) : (count at' pos : Nat) → ByteArray → Option ByteArray
  | 0, _, _, output => some output
  | count + 1, at', pos, output =>
    let (sample, row) := (layout.sample, layout.row)
    let isInside := sample ≤ at'
    let a := if isInside then back output sample else 0
    let c := if isInside then back output (row + sample) else 0
    match added type a (back output row) c with
    | some byte => pngRow layout type data count (at' + 1) (pos + 1) (output.push (data[pos]! + byte))
    | none => none

/-- The rows from a place on, each behind a byte that says how it is predicted (0x98e23c53, 0xfc22203e): byte by byte, whatever a sample is
(0x2b24d28e). The last one can be cut short. -/
def png (layout : Layout) (data : ByteArray) : (fuel pos : Nat) → ByteArray → Except Fault ByteArray
  | 0, _, output => .ok output
  | fuel + 1, pos, output =>
    if pos < data.size then
      let count := min layout.row (data.size - (pos + 1))
      match pngRow layout data[pos]! data count 0 (pos + 1) output with
      | some output => png layout data fuel (pos + 1 + count) output
      | none => .error ⟨pos, .data⟩
    else .ok output

/-! ## The TIFF group -/

/-- The bits from a place in a row on, as a number. A component is in one byte or is several whole ones. -/
def component (data : ByteArray) (row bit count : Nat) : Nat :=
  let first := (data[row + bit / 8]?.getD 0).toNat
  if count = 16 then 256 * first + (data[row + bit / 8 + 1]?.getD 0).toNat else (first >>> (8 - bit % 8 - count)) % 2 ^ count

/-- The components of a row, from the one with the number `at'` on: to each, what the same component of the sample before is, is added again
(0x6415bbc6, 0xf5fc3a19). `last` has those of the sample before, the next one first, and `byte` the bits of a byte that is not whole yet. -/
def tiffRow (layout : Layout) (data : ByteArray) (row : Nat) :
    (count at' : Nat) → (last : List Nat) → (byte : Nat) → ByteArray → ByteArray
  | 0, at', _, byte, output =>
    let bits := at' * layout.bitsPerComponent % 8
    if bits = 0 then output else output.push (byte <<< (8 - bits)).toUInt8
  | count + 1, at', last, byte, output =>
    let bits := layout.bitsPerComponent
    let value := (component data row (at' * bits) bits + last.headD 0) % 2 ^ bits
    let last := last.tail ++ [value]
    if bits = 16 then tiffRow layout data row count (at' + 1) last 0 ((output.push (value / 256).toUInt8).push value.toUInt8)
    else
      let byte := byte <<< bits ||| value
      if (at' + 1) * bits % 8 = 0 then tiffRow layout data row count (at' + 1) last 0 (output.push byte.toUInt8)
      else tiffRow layout data row count (at' + 1) last byte output

/-- The rows, all with the one predictor of this group (0xbf3b15a9). -/
def tiff (layout : Layout) (data : ByteArray) : (rows row : Nat) → ByteArray → ByteArray
  | 0, _, output => output
  | rows + 1, row, output =>
    let output := tiffRow layout data row (layout.columns * layout.colors) 0 (List.replicate layout.colors 0) 0 output
    tiff layout data rows (row + layout.row) output

/-- The data before they were predicted, by the number of the predictor (table 10): 1 is none, 2 the TIFF group, and from 10 on it is the
PNG group, where each row says itself which one it has (0x633b3f9e). Any other number is none of a predictor, and a component has a number
of bits that table 8 allows. -/
def undo (predictor : Nat) (layout : Layout) (data : ByteArray) : Except Fault ByteArray :=
  if predictor = 1 then .ok data
  else if layout.row = 0 || ![1, 2, 4, 8, 16].contains layout.bitsPerComponent then .error ⟨0, .data⟩
  else if predictor = 2 then .ok (tiff layout data ((data.size + layout.row - 1) / layout.row) 0 .empty)
  else if 10 ≤ predictor then png layout data (data.size + 1) 0 .empty
  else .error ⟨0, .data⟩

end Pdf.Filter.Predictor
