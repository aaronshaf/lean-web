import Images.Jpeg.Encode
import Pdf.Filter.Decode

/-!
# Images in JPEG, as a PDF has them (ISO 32000-2, 7.4.8, table 13; Adobe's Technical Note #5116)
-/

namespace Pdf.DctTest

open Images.Jpeg
open Images.Gen.Jpeg (Coding Marker QuantizationTable)

/-- Quantizers of 1, with which a block of one color comes back as it was. -/
def fine : Array QuantizationTable := #[{ Pq := 0, Tq := 0, Q := .replicate 64 1 }, { Pq := 0, Tq := 1, Q := .replicate 64 1 }]

/-- A picture whose components have these factors and, from the left, blocks of these values. -/
structure Case where
  width : Nat
  height : Nat := 8
  components : List ((Nat × Nat) × List Int)
  plan : Plan → Plan := id
  segments : Array (Marker × ByteArray) := #[]

def Case.file (own : Case) : ByteArray :=
  let factors := own.components.map (·.1)
  let (H, V) := factors.foldl (fun (H, V) (h, v) => (max H h, max V v)) (1, 1)
  let planes := own.components.map fun ((h, v), values) => Plane.of (overUp (own.width * h) H) (overUp (own.height * v) V) fun x _ =>
    values.getD (x / 8) 0
  let plan := own.plan { Images.Jpeg.baseline factors with quantization := fine }
  (encode { width := own.width, height := own.height, components := planes.toArray } plan own.segments).toOption.getD .empty

def place : Place := { version := ⟨2, 0⟩ }

/-- What comes out of the filter for a file, with a parameter. -/
def decoded (file : ByteArray) (transform : Option Int := none) : Except Stop ByteArray :=
  Pdf.decoded place ([("Filter", .name "DCTDecode")] ++ match transform with
    | some n => [("DecodeParms", .dictionary [("ColorTransform", .integer n)])]
    | none => []) file

/-- The first line of an image, as lists of a sample's components. -/
def lineOf (own : Case) (transform : Option Int := none) : List (List Nat) := match decoded own.file transform with
  | .ok data =>
    let count := own.components.length
    if data.size ≠ own.width * own.height * count then [] else
      (List.range own.width).map fun x => (List.range count).map fun i => (data[x * count + i]!).toNat
  | .error _ => []

/-- Adobe's segment with a transform. -/
def adobe (transform : UInt8) (name : String := "Adobe") : Array (Marker × ByteArray) :=
  #[(.app 14, name.toUTF8 ++ ⟨#[0, 0x65, 0, 0, 0, 0, transform]⟩)]

def one : Nat × Nat := (1, 1)

/-- spec 070 FR5: images of one to four components, with each way to say whether their colors are transformed (table 13). The three numbers
are those of T.871's formula for the red of a screen, worked out by hand. -/
def colors_are_transformed : Bool :=
  let red : List ((Nat × Nat) × List Int) := [(one, [76]), (one, [85]), (one, [255])]
  let of (components : List ((Nat × Nat) × List Int)) (segments : Array (Marker × ByteArray) := #[]) (transform : Option Int := none) :=
    lineOf { width := 8, components, segments } transform
  let is (line : List (List Nat)) (sample : List Nat) := line == List.replicate 8 sample
  is (of [(one, [77])]) [77] && is (of [(one, [77])] #[] (some 1)) [77] && is (of [(one, [77]), (one, [99])] #[] (some 1)) [77, 99]
    -- 76 + 1.402 · 127 = 254.05, 76 + 0.344 · 43 - 0.714 · 127 = 0.1, and 76 - 1.772 · 43 = -0.2.
    && is (of red) [254, 0, 0] && is (of red #[] (some 1)) [254, 0, 0] && is (of red #[] (some 0)) [76, 85, 255]
    && is (of red (adobe 0) (some 1)) [76, 85, 255] && is (of red (adobe 1) (some 0)) [254, 0, 0]
    -- A segment that is not Adobe's says nothing.
    && is (of red (adobe 0 "Other")) [254, 0, 0]
    -- The inks are what is left of red, green and blue, and the black stays.
    && is (of (red ++ [(one, [40])])) [76, 85, 255, 40] && is (of (red ++ [(one, [40])]) #[] (some 1)) [1, 255, 255, 40]
    && is (of (red ++ [(one, [40])]) (adobe 2)) [1, 255, 255, 40] && is (of (red ++ [(one, [40])]) (adobe 0) (some 1)) [76, 85, 255, 40]

#guard colors_are_transformed

/-- spec 070 FR5: ITU-T T.871 has the same transform with more digits, and only one of all pairs of chrominances comes out in another way:
its green is 1 more or less. -/
def transform_is_that_of_jfif : Bool :=
  let all : List (Nat × Nat) := (List.range 256).flatMap fun (CB : Nat) => (List.range 256).filterMap fun (CR : Nat) =>
    let (own, other) := (Filter.Dct.toRgb 128 CB CR, Files.toRgb 128 CB CR)
    if own = other then none else some (CB, CR)
  all == [(78, 178)]

#guard transform_is_that_of_jfif

/-- spec 070 FR5: a component with fewer samples becomes as large as the image by table 2 of the note, and the last column is cut where the
image ends. -/
def smaller_components_grow : Bool :=
  let second (factors : Nat × Nat) (width : Nat) (values : List Int) (own : Nat × Nat := one) : List Nat :=
    (lineOf { width, components := [(factors, [128, 128, 128, 128]), (own, values)] }).map (·.getD 1 0)
  second (2, 1) 32 [50, 200] == List.replicate 16 50 ++ List.replicate 16 200
    && second (4, 1) 60 [50, 200] == List.replicate 32 50 ++ List.replicate 28 200
    -- Two samples for each three columns: the middle one is between both.
    && second (3, 1) 24 [50, 200] (2, 1) == List.replicate 12 50 ++ List.replicate 12 200
    && second (1, 2) 8 [50] == List.replicate 8 50
    && (List.range 6).map (Filter.Dct.valueAt 3 1 (⟨2, 2, 1, 0⟩, .of 4 1 fun x _ => [10, 20, 30, 41].getD x 0) · 0)
        == [10, 15, 20, 30, 35, 41]

#guard smaller_components_grow

def coding (process : Images.Gen.Jpeg.Process) (isArithmetic : Bool := false) : Coding := { process, isDifferential := false, isArithmetic }

/-- spec 070 FR5: what the filter takes: a baseline, a sequential and a progressive frame. It ends behind the image, whatever follows. All
else is refused: other processes, 12 bits, five components, several scans, a number of lines that comes later, and data that end early. -/
def frames_are_taken_or_refused : Bool :=
  let gray : Case := { width := 8, components := [(one, [77])] }
  let two : List ((Nat × Nat) × List Int) := [(one, [77]), (one, [99])]
  let takes (own : Case) : Bool := match decoded own.file with
    | .ok data => data.size = own.width * own.height * own.components.length && data[0]? == some 77
    | .error _ => false
  let refuses (file : ByteArray) (wrong : Wrong) : Bool := match decoded file with
    | .error (.wrong fault) => fault.wrong = wrong
    | _ => false
  let frame := Wrong.jpeg "a frame that the filter doesn't take"
  let after := gray.file ++ "endstream".toUTF8
  let each : Array Pass := #[together 1, { members := #[(1, 1, 1)] }]
  takes gray && takes { gray with plan := fun plan => { plan with coding := coding .sequential } }
    && takes { gray with components := two, plan := fun plan => { plan with coding := coding .progressive
                                                                            passes := #[together 2 0 0, together 1 1 63] } }
    && (Pdf.Filter.Dct.decode place [] after {}).toOption.map (·.2) == some gray.file.size
    && refuses { gray with plan := fun plan => { plan with coding := coding .sequential true } }.file frame
    && refuses { gray with plan := fun plan => { plan with linesLater := true } }.file frame
    && refuses { gray with components := two, plan := fun plan => { plan with passes := each } }.file
      (.jpeg "several scans of a frame that is not progressive")
    && refuses { gray with components := List.replicate 5 (one, [77]) }.file frame
    && refuses (gray.file.extract 0 (gray.file.size - 2)) .dataEnd && refuses "none".toUTF8 (.jpeg "not one frame")
    && refuses .empty (.jpeg "not one frame")

#guard frames_are_taken_or_refused

/-- spec 070 FR15: an image has no more bytes than the limit allows, and its header says so before anything is decoded. -/
def images_have_a_limit : Bool :=
  let gray : Case := { width := 8, components := [(one, [77])] }
  let decode (data : Nat) := Pdf.Filter.Dct.decode place [] gray.file { data }
  (decode 64).toOption.map (·.1.size) == some 64 && (match decode 63 with | .error (.limit _) => true | _ => false)

#guard images_have_a_limit

end Pdf.DctTest
