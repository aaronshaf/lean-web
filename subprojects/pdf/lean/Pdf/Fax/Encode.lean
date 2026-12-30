import Pdf.Fax.Decode
import Pdf.Filter.Encode

/-!
# The other way: lines as fax has them (ITU-T T.4 and T.6)

Both texts say how a line is coded, and the decoder undoes that. Here it is done, for the tests of the decoder and for whoever writes a
file. A line is the places of its changes, as there.
-/

namespace Pdf.Fax.Encode

open Filter.Encode (Bits)

def add (bits : Bits) (word : Nat × Nat) : Bits := bits.add word.1 word.2

/-- The word of a run in a table, by its length. -/
def wordOf (own : List (Nat × Nat × Nat)) (length : Nat) : Nat × Nat := ((own ++ Gen.long).lookup length).getD (0, 0)

/-- A run (T.4, 4.1.1 and the note below table 3b; T.6, 2.2.4): 2560 as often as it is there from 2624 on, then the greatest multiple of 64
that is not longer than the rest, and then what is left, also where that is 0. -/
def run (isBlack : Bool) (length : Nat) (bits : Bits) : Bits :=
  let own := if isBlack then Gen.black else Gen.white
  let long := if length < 2624 then 0 else length / 2560
  let rest := length - 2560 * long
  let bits := (List.range long).foldl (fun bits _ => add bits (wordOf own 2560)) bits
  let bits := if 64 ≤ rest then add bits (wordOf own (rest / 64 * 64)) else bits
  add bits (wordOf own (rest % 64))

/-- A line by itself: runs of white and black in turn, a white one first, which has no element where the line begins black (T.4, 4.1.1). -/
def one (columns : Nat) (changes : List Nat) (bits : Bits) : Bits :=
  let ends := changes ++ [columns]
  ((0 :: changes).zip ends).zipIdx.foldl (fun bits ((start, stop), i) => run (i % 2 = 1) (stop - start) bits) bits

/-- The word of a mode. -/
def mode (mode : Gen.Mode) (bits : Bits) : Bits := add bits ((Gen.modes.lookup mode).getD (0, 0))

/-- A line by the one above it (T.4, 4.2.1.3.3, Figure 7; T.6, 2.2.4, Figure 5), from `a0` on, whose color is `isBlack`. `changes` are those of
the line behind `a0`, and `above` all of the other one.

- Step 1: where `b2` is left of `a1`, the pass mode, and `a0` goes to the place below `b2`.
- Step 2: `a1` up to three places from `b1` is coded by that, and `a0` goes there. Otherwise come the two runs up to `a1` and `a2`, the first
  one shorter by one at the beginning of a line (4.2.1.3.4, T.6, 2.2.5.1), and `a0` goes to `a2`. -/
def two (columns : Nat) (above : List Nat) : (fuel : Nat) → (a0 : Int) → (isBlack : Bool) → (changes : List Nat) → Bits → Bits
  | 0, _, _, _, bits => bits
  | fuel + 1, a0, isBlack, changes, bits =>
    let (a1, a2) := (changes.headD columns, (changes.drop 1).headD columns)
    -- Changes to black have even numbers, and `b1` is one to the other color than that of `a0`.
    let behind := (above.zipIdx.filter fun (place, i) => a0 < place && (i % 2 = 1) = isBlack).map (·.1)
    let b1 := behind.headD columns
    let b2 := (above.find? (b1 < ·)).getD columns
    if b2 < a1 then two columns above fuel b2 isBlack changes (mode .pass bits)
    else
      let distance : Int := (a1 : Int) - b1
      if -3 ≤ distance && distance ≤ 3 then
        let bits := mode (.vertical distance) bits
        if a1 < columns then two columns above fuel a1 (!isBlack) (changes.drop 1) bits else bits
      else
        let bits := run (!isBlack) (a2 - a1) (run isBlack (a1 - a0.toNat) (mode .horizontal bits))
        if a2 < columns then two columns above fuel a2 isBlack (changes.drop 2) bits else bits

/-- Zeros up to a place where `behind` more bits end a byte. -/
def aligned (behind : Nat) (bits : Bits) : Bits := bits.add ((8 - (bits.count + behind) % 8) % 8) 0

/-- Which zeros stand in front of an end of a line, besides those for whole bytes. -/
inductive Fill where
  /-- As many as let the word, with the bit behind it, end a byte, so that the next line begins with one (ISO 32000-2, table 11): both belong to
  the line before (see T.4, 3). -/
  | toItsEnd
  /-- As many as let the word begin a byte. -/
  | toItsBeginning
  /-- This many, which only take time (T.4, 4.1.3, 4.2.3). -/
  | zeros (count : Nat)
deriving Repr, DecidableEq, Inhabited

/-- A picture by its lines with the parameters of the filter (ISO 32000-2, table 11). With `K` above 0 every `K`-th line is coded by itself
(T.4, 4.2.1.1), and a bit behind each end of a line says it of the next one (4.2.2). An end of a line stands before the first one, too
(4.1.2), and six of them, or two in T.6, end the picture (4.1.4, 4.2.4; T.6, 2.4.1.1). What `EncodedByteAlign` fills stands before the end
of a line, or before the line where there is none. -/
def picture (p : Parameters) (lines : List (List Nat)) (fill : Fill := if p.isByteAligned then .toItsEnd else .zeros 0) : ByteArray :=
  let withTag (isOne : Bool) (bits : Bits) : Bits := if 0 < p.k then bits.add 1 (if isOne then 1 else 0) else bits
  let before (isOne : Bool) (bits : Bits) : Bits :=
    let bits := if p.isByteAligned then aligned 0 bits else bits
    if !p.endOfLine then withTag isOne bits
    else
      let bits := match fill with
        | .toItsEnd => aligned (Gen.endOfLine.1 + if 0 < p.k then 1 else 0) bits
        | .toItsBeginning => aligned 0 bits
        | .zeros count => bits.add count 0
      withTag isOne (add bits Gen.endOfLine)
  let (bits, _) := lines.zipIdx.foldl (init := (({} : Bits), ([] : List Nat))) fun (bits, above) (changes, i) =>
    let isOne := p.k = 0 || 0 < p.k && i % p.k.toNat = 0
    let bits := before isOne bits
    (if isOne then one p.columns changes bits else two p.columns above (2 * p.columns + 2) (-1) false changes bits, changes)
  let last := if p.k < 0 then Gen.endOfBlock else Gen.returnToControl
  -- The ends of lines at the end of the picture stand right behind each other.
  let bits := if p.endOfBlock then (List.range last).foldl (init := bits) fun bits _ => withTag true (add bits Gen.endOfLine) else bits
  (aligned 0 bits).output

end Pdf.Fax.Encode
