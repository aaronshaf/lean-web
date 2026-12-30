import Images.Jpeg.Files
import Pdf.Check
import Pdf.Fault
import Pdf.Gen.Syntax

/-!
# JPEG in a PDF (ISO 32000-2, 7.4.8)

The data are an image as ISO/IEC 10918 has it, which is ITU-T T.81 (0xab5e0cf9, 0xbe2829a0), and `Images.Jpeg` decodes them. How large it is
and how many components it has stands in the data themselves (0x138bacb7, 0x0d5fb4b3, 0x7c47f4d3), and so does whether it is progressive
(0x439af76f). A byte comes out for each component of a sample, and those of one sample stand together (0x7698ba0e, 0x4611fcdb).

What T.81 leaves open is in Adobe's Technical Note #5116 of 1992, whose rules PDF follows exactly (0x6677d07f; 7.4.8: 0xc413d7d6): which
files are taken, how a smaller component becomes as large as the others, and how colors are transformed.
-/

namespace Pdf.Filter.Dct

open Images.Gen.Jpeg (Coding FrameHeader FrameComponent Marker)
open Images.Jpeg (Plane Decoded frames mostH mostV segmentsOf)
open Images.Jpeg.Files (clamp complement)

/-- Whether the filter takes a frame: a baseline one (0xab5e0cf9), a progressive one (0x22f48be3) or an extended sequential one, with
samples of 8 bits, up to four components (0x803cbc1a), and the number of its lines in its header (the note, sections 2, 6 and 7). -/
def isTaken (coding : Coding) (header : FrameHeader) : Bool :=
  [.baseline, .sequential, .progressive].contains coding.process && !coding.isArithmetic && !coding.isDifferential && header.P = 8
    && 0 < header.X && 0 < header.Y && 1 ≤ header.components.size && header.components.size ≤ 4

/-- The markers that are read, those of applications and comments among them, which change nothing; an image with another one is refused
(the note, section 6). That of a progressive frame came with PDF 1.3. -/
def isKnown : Marker → Bool
  | .soi | .sof0 | .sof1 | .sof2 | .dht | .rst _ | .eoi | .sos | .dqt | .dri | .com | .app _ => true
  | _ => false

/-- What T.81 does not allow and the note does (section 6): bytes behind a segment, and more than ten units in a group where the frame is an
extended sequential one. -/
def isAllowed (coding : Coding) : Images.Jpeg.Problem → Bool
  | .skipped _ => true
  | .tooManyUnits => coding.process = .sequential
  | _ => false

/-! ## Components of different sizes (the note, section 15) -/

/-- Which samples a component has for a place among those that belong together: where the largest component has `most` samples, this one has
`own`. It is the nearest one, or both that are as near. -/
def nearest (most own place : Nat) : Nat × Nat :=
  let twice := (2 * place + 1) * own
  let after := twice / (2 * most)
  if twice % (2 * most) = 0 then (after - 1, after) else (after, after)

/-- spec 070 FR5: table 2 of the note, for lines and for columns: `(0, 1)` is its `(0+1) / 2`, of which a line takes the first. -/
theorem nearest_is_that_of_the_note :
    [(2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3)].map (fun (most, own) => (List.range most).map (nearest most own)) =
      [[(0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)], [(0, 0), (0, 1), (1, 1)], [(0, 0), (0, 0), (0, 0), (0, 0)],
        [(0, 0), (0, 0), (1, 1), (1, 1)], [(0, 0), (1, 1), (1, 1), (2, 2)]] := by decide

/-- A component as large as the image: what it has at a column and a line. -/
def valueAt (mostH mostV : Nat) (component : FrameComponent × Plane) (x y : Nat) : Int :=
  let (header, plane) := component
  let line := y / mostV * header.V + (nearest mostV header.V (y % mostV)).1
  let (first, second) := nearest mostH header.H (x % mostH)
  let column := x / mostH * header.H
  if first = second then plane.nearest (column + first) line
  else (plane.nearest (column + first) line + plane.nearest (column + second) line) / 2

/-! ## Colors (table 13; the note, section 13) -/

/-- The transform that Adobe's own segment has, behind its name, the version of the filter and two numbers of 16 bits. One that begins in
another way is somebody else's (the note, section 18; 0x9882f5a3). -/
def markerOf (segments : List (Marker × ByteArray)) : Option Nat :=
  segments.findSome? fun (marker, data) =>
    if marker = .app 14 && data.extract 0 5 == "Adobe".toUTF8 then (data[11]?).map (·.toNat) else none

/-- Whether colors are transformed: Adobe's marker says it, then the parameter, and without both an image of three components is
(0xdcf59f3c, 0x4322ede1, 0xdff5bec7, 0x63fe3e27, 0x8e7757ed). With one component or two they never are (0x65db6e87). -/
def isTransformed (components : Nat) (marker parameter : Option Nat) : Bool :=
  3 ≤ components && ((marker <|> parameter).getD (if components = 3 then 1 else 0)) ≠ 0

/-- Red, green and blue from luminance and chrominance, as whole numbers (0xc3512d7d). -/
def toRgb (Y CB CR : Int) : Int × Int × Int :=
  let nearest (above below : Int) : Int := clamp (Y + (2 * above + below) / (2 * below))
  (nearest (701 * (CR - 128)) 500, nearest (-(34413630 * (CB - 128) + 71413636 * (CR - 128))) 100000000, nearest (443 * (CB - 128)) 250)

/-- The nearest integer to a whole number and a fraction, half of the way up. -/
theorem round_add (whole above below : Int) (positive : 0 < below) :
    Images.Jpeg.Files.round (whole + (above : Rat) / below) = whole + (2 * above + below) / (2 * below) := by
  have hb : (0 : Rat) < (below : Rat) := by exact_mod_cast positive
  have key (n : Int) :
      n ≤ Images.Jpeg.Files.round (whole + (above : Rat) / below) ↔ n ≤ whole + (2 * above + below) / (2 * below) := by
    unfold Images.Jpeg.Files.round
    rw [Rat.le_floor_iff, show (n ≤ whole + (2 * above + below) / (2 * below)) ↔ (n - whole ≤ (2 * above + below) / (2 * below)) by omega,
      Int.le_ediv_iff_mul_le (by omega)]
    have cast : ((n - whole) * (2 * below) ≤ 2 * above + below) ↔
        (((n - whole) * (2 * below) : Int) : Rat) ≤ ((2 * above + below : Int) : Rat) := Rat.intCast_le_intCast.symm
    rw [cast]
    have divided : (above : Rat) / below * below = above := Rat.div_mul_cancel (by grind)
    simp only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_add, Rat.intCast_ofNat]
    generalize (above : Rat) / below = quotient at *
    constructor
    · intro h
      have := Rat.mul_le_mul_of_nonneg_right h (by grind : (0 : Rat) ≤ 2 * below)
      grind
    · intro h
      apply Rat.le_of_mul_le_mul_right (c := 2 * below) _ (by grind)
      grind
  apply Int.le_antisymm
  · exact (key _).1 (Int.le_refl _)
  · exact (key _).2 (Int.le_refl _)

/-- spec 070 FR5: these are the formulas of the note (section 13.2), with its numbers: each result is the nearest whole one from 0 to
255. -/
theorem toRgb_is_that_of_the_note (Y CB CR : Int) :
    toRgb Y CB CR =
      (clamp (Images.Jpeg.Files.round (Y + 1.4020 * ((CR : Rat) - 128))),
        clamp (Images.Jpeg.Files.round (Y - 0.3441363 * ((CB : Rat) - 128) - 0.71413636 * ((CR : Rat) - 128))),
        clamp (Images.Jpeg.Files.round (Y + 1.772 * ((CB : Rat) - 128)))) := by
  unfold toRgb
  dsimp only
  rw [← round_add Y (701 * (CR - 128)) 500 (by decide),
    ← round_add Y (-(34413630 * (CB - 128) + 71413636 * (CR - 128))) 100000000 (by decide),
        ← round_add Y (443 * (CB - 128)) 250 (by decide)]
  have red : (Y : Rat) + 1.4020 * ((CR : Rat) - 128) = Y + ((701 * (CR - 128) : Int) : Rat) / ((500 : Int) : Rat) := by
    push_cast; grind
  have green : (Y : Rat) - 0.3441363 * ((CB : Rat) - 128) - 0.71413636 * ((CR : Rat) - 128) =
      Y + ((-(34413630 * (CB - 128) + 71413636 * (CR - 128)) : Int) : Rat) / ((100000000 : Int) : Rat) := by
    push_cast; grind
  have blue : (Y : Rat) + 1.772 * ((CB : Rat) - 128) = Y + ((443 * (CB - 128) : Int) : Rat) / ((250 : Int) : Rat) := by
    push_cast; grind
  rw [red, green, blue]

/-- One sample before it was transformed. Of four components the first three are inks, and red is what is left of cyan (0x1ff26e42; the
note, section 13.1). The fourth stays as it is. -/
def untransformed : List Int → List Int
  | [Y, CB, CR] => let (R, G, B) := toRgb Y CB CR; [R, G, B]
  | [Y, CB, CR, K] => let (R, G, B) := toRgb Y CB CR; [complement R, complement G, complement B, K]
  | sample => sample

/-! ## The filter -/

/-- The bytes of an image, line by line from the top and each from the left. -/
def bytesOf (image : Decoded) (isTransformed : Bool) : ByteArray :=
  let headers := image.components.map (·.1)
  let (mostH, mostV) := (mostH headers, mostV headers)
  let all := image.components.toList
  image.height.fold (init := .emptyWithCapacity (image.width * image.height * all.length)) fun y _ output =>
    image.width.fold (init := output) fun x _ output =>
      let sample := all.map fun component => valueAt mostH mostV component x y
      (if isTransformed then untransformed sample else sample).foldl (fun output value => output.push value.toNat.toUInt8) output

/-- A marker's name, without going through `reprStr` (whose `Std.Format.be` is `partial`, spec 005 FR2). -/
def markerName : Marker → String
  | .sof0 => "sof0" | .sof1 => "sof1" | .sof2 => "sof2" | .sof3 => "sof3"
  | .sof5 => "sof5" | .sof6 => "sof6" | .sof7 => "sof7" | .jpg => "jpg"
  | .sof9 => "sof9" | .sof10 => "sof10" | .sof11 => "sof11"
  | .sof13 => "sof13" | .sof14 => "sof14" | .sof15 => "sof15"
  | .dht => "dht" | .dac => "dac" | .rst n => s!"rst {n}"
  | .soi => "soi" | .eoi => "eoi" | .sos => "sos"
  | .dqt => "dqt" | .dnl => "dnl" | .dri => "dri"
  | .dhp => "dhp" | .exp => "exp" | .app n => s!"app {n}"
  | .jpgN n => s!"jpgN {n}" | .com => "com" | .tem => "tem" | .res n => s!"res {n}"

/-- Why the JPEG decoder stopped, without `reprStr` (spec 005 FR2). -/
def stopName : Images.Jpeg.Stop → String
  | .input => "input"
  | .marker code => s!"marker {code}"
  | .lines => "lines"
  | .nothing list index => s!"nothing {list} {index}"
  | .nowhere => "nowhere"
  | .endless => "endless"
  | .noImage => "noImage"
  | .onlyTables => "onlyTables"
  | .segment code => s!"segment {code}"
  | .misplaced code => s!"misplaced {code}"
  | .plain => "plain"
  | .noComponent id => s!"noComponent {id}"
  | .noTable kind place => s!"noTable {kind} {place}"
  | .limit _ => "limit"
  | .plan => "plan"

/-- What problem the JPEG decoder recorded, without `reprStr` (spec 005 FR2). -/
def problemName : Images.Jpeg.Problem → String
  | .parameter _ => "parameter"
  | .components => "components"
  | .tooManyUnits => "tooManyUnits"
  | .skipped count => s!"skipped {count}"
  | .misplaced code => s!"misplaced {code}"
  | .damaged interval why => s!"damaged {interval} ({stopName why})"
  | .restart expected found => s!"restart {expected} {found}"
  | .incomplete => "incomplete"
  | .lines => "lines"
  | .progression => "progression"
  | .restartInterval => "restartInterval"
  | .precision => "precision"
  | .tableChanged => "tableChanged"
  | .noQuantization place => s!"noQuantization {place}"
  | .hierarchy => "hierarchy"

/-- Why the filter doesn't take an image, by the note and by 7.4.8, if there is a reason. -/
def refusal? (segments : List (Marker × ByteArray)) (coding : Coding) (header : FrameHeader) : Option String :=
  -- Several scans are for a progressive frame only (the note, section 6).
  let scans := (segments.filter (·.1 = .sos)).length
  if !isTaken coding header then some "a frame that the filter doesn't take"
  else if scans ≠ 1 && coding.process ≠ .progressive then some "several scans of a frame that is not progressive"
  else (segments.find? (!isKnown ·.1)).map fun (marker, _) => s!"the marker {markerName marker}"

/-- The data of an image, and how many bytes it has read: up to its last marker. An entry of table 13 is the only parameter (0x9a33c809). -/
def decode (place : Place) (parameters : Dictionary) (data : ByteArray) (limits : Limits) : Except Stop (ByteArray × Nat) := do
  let refuse {α : Type} (why : String) : Except Stop α := throw (.wrong ⟨0, .jpeg why⟩)
  let segments := segmentsOf data
  let [(coding, header)] := frames data | refuse "not one frame"
  if let some why := refusal? segments coding header then refuse why
  let components := header.components.size
  if limits.data < header.X * header.Y * components then throw (.limit "decoded data")
  match Images.Jpeg.decode data with
  | .error .input => throw (.wrong ⟨data.size, .dataEnd⟩)
  | .error why => refuse (stopName why)
  | .ok image =>
    if let some problem := image.problems.find? (!isAllowed coding ·) then refuse (problemName problem)
    if !image.isWhole then throw (.wrong ⟨data.size, .dataEnd⟩)
    let parameter := match Gen.DctParameters.get place parameters Gen.DctParameters.ColorTransform with
      | some (.integer n) => some n.toNat
      | _ => none
    return (bytesOf image (isTransformed components (markerOf segments) parameter), image.next)

end Pdf.Filter.Dct
