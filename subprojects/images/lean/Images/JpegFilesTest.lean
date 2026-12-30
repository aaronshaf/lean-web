import Images.Jpeg.Decode
import Images.Jpeg.Encode
import Images.Jpeg.Files
import Images.Jpeg.Smoothing

/-!
# Pictures through the encoder and the decoder of JPEG

Small pictures as every process of T.81 codes them, with both coders, restart intervals, a number of lines that comes later, and frames that build on each other.
-/

namespace Images.JpegFilesTest

open Images.Jpeg Images.Gen.Jpeg

/-- A picture of components with these sampling factors, whose neighbors are often far apart. -/
def picture (width height : Nat) (most : Nat := 256) (factors : List (Nat × Nat) := [(1, 1)]) : Picture :=
  let (H, V) := factors.foldl (fun (H, V) (h, v) => (max H h, max V v)) (1, 1)
  { width, height
    components := (factors.mapIdx fun i (h, v) => .of (overUp (width * h) H) (overUp (height * v) V) fun x y => ((x * (most / 19) + y * (most / 37) + i * 50 + x * y % 11 * 3) % most : Nat)).toArray }

/-- How far a decoded picture is from the first one, or none when it has other sizes, problems or no end. -/
def distance (p : Picture) (decoded : Except Stop Decoded) : Option Nat := match decoded with
  | .ok d =>
    let sizes (all : List Plane) := all.map fun plane => (plane.width, plane.height)
    let planes := (d.components.map (·.2)).toList
    if !d.problems.isEmpty || !d.isWhole || (d.width, d.height) ≠ (p.width, p.height) || sizes planes ≠ sizes p.components.toList then none
    else some ((p.components.toList.zip planes).foldl (init := 0) fun most (a, b) => (a.values.zip b.values).foldl (fun most (x, y) => max most (x - y).natAbs) most)
  | .error _ => none

def through (p : Picture) (plan : Plan) : Option Nat := match encode p plan with
  | .ok file => distance p (decode file)
  | .error _ => none

def coding (process : Process) (isArithmetic : Bool := false) : Coding := { process, isDifferential := false, isArithmetic }

/-- A table of codes for all 256 values. -/
def full (Tc Th : Nat) : HuffmanTable := { Tc, Th, L := #[0, 0, 0, 0, 0, 0, 0, 0, 255, 1, 0, 0, 0, 0, 0, 0], V := .ofFn fun i : Fin 256 => i.val }

/-- Quantizers that take nothing but the fraction, so that a sample is off by 1 at most. -/
def fine : Array QuantizationTable := #[{ Pq := 0, Tq := 0, Q := .replicate 64 1 }, { Pq := 0, Tq := 1, Q := .replicate 64 1 }]

def factors : List (Nat × Nat) := [(2, 2), (1, 1), (1, 1)]
def three : Picture := picture 33 17 256 factors
def plan : Plan := { baseline factors with quantization := fine }

/-- A plan with one component. -/
def one : Plan := { baseline with quantization := fine }

def isNear (all : List (Option Nat)) : Bool := all.all fun d => d.any (· ≤ 1)

/-- spec 066 FR3: baseline frames with one component or three, whose sizes are no multiple of 8, with and without restart intervals, and with their number of lines behind the first scan. -/
def baseline_pictures_come_back : Bool :=
  isNear [through (picture 20 13) one, through three plan, through three { plan with Ri := 2 }, through (picture 20 13) { one with linesLater := true },
    through three { plan with linesLater := true, Ri := 3 }]
#guard baseline_pictures_come_back

/-- spec 066 FR3: sequential frames of 8 and 12 bits with both coders. -/
def sequential_pictures_come_back : Bool :=
  let long := { one with P := 12, coding := coding .sequential, huffman := #[full 0 0, full 1 0] }
  let decisions := { plan with coding := coding .sequential true, huffman := #[] }
  isNear [through (picture 20 13 4096) long, through (picture 20 13 4096) { long with coding := coding .sequential true, huffman := #[] }, through three decisions,
    through three { decisions with linesLater := true, Ri := 3 }, through three { decisions with conditionings := #[⟨0, 0, 0x21⟩, ⟨1, 1, 9⟩] }]
#guard sequential_pictures_come_back

/-- Scans that begin with few bits of a coefficient and add one after the other. -/
def scans : Array Pass :=
  let of (component Ss Se Ah Al : Nat) : Pass := { members := #[(component, 0, 0)], Ss, Se, Ah, Al }
  #[together 3 0 0 0 1, of 0 1 5 0 2, of 1 1 63 0 1, of 2 1 63 0 1, of 0 6 63 0 2, of 0 1 63 2 1, together 3 0 0 1 0, of 0 1 63 1 0, of 1 1 63 1 0, of 2 1 63 1 0]

/-- spec 066 FR3: progressive frames with spectral selection and successive approximation, with both coders and restart intervals. -/
def progressive_pictures_come_back : Bool :=
  let codes := { plan with coding := coding .progressive, huffman := #[full 0 0, full 1 0, full 0 1], passes := scans }
  isNear [through three codes, through three { codes with Ri := 4 }, through three { codes with coding := coding .progressive true, huffman := #[] }]
#guard progressive_pictures_come_back

/-- A lossless frame of one component with a predictor and a point transform. -/
def lossless (isArithmetic : Bool) (selection : Nat) (Pt : Nat := 0) (P : Nat := 8) : Plan :=
  { coding := coding .lossless isArithmetic, P, components := componentsOf [(1, 1, 0)], huffman := if isArithmetic then #[] else #[full 0 0]
    passes := #[{ members := #[(0, 0, 0)], Ss := selection, Se := 0, Al := Pt }] }

/-- spec 066 FR3: lossless frames give every sample back, with each of the seven predictors and both coders, of 8 bits and of 16, and with several components and restart intervals. A point transform by 2 bits loses 3
at most. -/
def lossless_pictures_come_back_exactly : Bool :=
  let pairs := { lossless true 6 0 16 with components := componentsOf [(2, 1, 0), (1, 1, 0)], passes := #[{ members := #[(0, 0, 0), (1, 1, 0)], Ss := 6, Se := 0 }], Ri := 20 }
  ([false, true].all fun coder => (List.range 7).all fun s => through (picture 20 13) (lossless coder (s + 1)) = some 0 && through (picture 20 13 65536) (lossless coder (s + 1) 0 16) = some 0) &&
    through (picture 20 13 65536 [(2, 1), (1, 1)]) pairs = some 0 && through (picture 20 13) (lossless false 4 2) = some 3
#guard lossless_pictures_come_back_exactly

def differences (plan : Plan) (isLossless : Bool := false) : Plan :=
  { plan with coding := { plan.coding with isDifferential := true }, passes := if isLossless then #[{ members := #[(0, 0, 0)], Ss := 0, Se := 0 }] else plan.passes }

/-- spec 066 FR3: the hierarchical mode, whose first frame is a smaller picture and whose others are differences. With a lossless one at the end every sample comes back. -/
def hierarchical_pictures_come_back : Bool :=
  let through (p : Picture) (levels : Array Level) : Option Nat := match encodeLevels p levels with
    | .ok file => distance p (decode file)
    | .error _ => none
  let codes := { one with coding := coding .sequential, huffman := #[full 0 0, full 1 0] }
  let later := { differences { codes with huffman := #[] } with coding := { process := .progressive, isDifferential := true, isArithmetic := false }
                                                                passes := #[{ members := #[(0, 0, 0)], Ss := 0, Se := 0 }, { members := #[(0, 0, 0)], Ss := 1 }] }
  isNear [through (picture 33 17) #[{ plan := codes, smallerH := 1, smallerV := 1 }, { plan := differences { codes with huffman := #[] } }]] &&
    through (picture 33 17) #[{ plan := codes, smallerH := 2, smallerV := 1 }, { plan := later, smallerH := 1 }, { plan := differences (lossless false 1) true }] = some 0 &&
    through (picture 32 16) #[{ plan := lossless true 1, smallerH := 1, smallerV := 1 }, { plan := differences (lossless true 1) true }] = some 0
#guard hierarchical_pictures_come_back

/-- spec 066 FR3: tables in a file of their own serve the image behind it, and without them that has an error with a name. -/
def tables_can_come_before_the_image : Bool :=
  let of (own : ByteArray) : Installed := match tables own with
    | .ok (installed, _) => installed
    | .error _ => {}
  match encodeTables one with
  | .ok own => match encode (picture 9 9) { one with quantization := #[], huffman := #[] } #[] (of own) with
    | .ok image => distance (picture 9 9) (decode image {} (of own)) = some 1 && ((decode image).toOption.map (·.problems.toList.contains (.noQuantization 0))) = some true
    | .error _ => false
  | .error _ => false
#guard tables_can_come_before_the_image

/-- spec 066 FR3, FR17: a file that is cut gives what is there, and says that something is missing; what does not begin with SOI is no image. -/
def damaged_files_have_problems : Bool := match encode (picture 40 40) { one with Ri := 5 } with
  | .ok file =>
    let cut := decode (file.extract 0 (file.size - 300))
    let other := decode (file.set! (file.size - 200) (file[file.size - 200]! ^^^ 0x55))
    (match cut with
      | .ok d => !d.isWhole && !d.problems.isEmpty && (d.width, d.height) = (40, 40)
      | .error _ => false) && (other.toOption.map (·.isWhole)) = some true &&
      (decode (file.extract 2 file.size)).toOption.isNone && (decode .empty).toOption.isNone && (decode file { side := some 39 }).toOption.isNone
  | .error _ => false
#guard damaged_files_have_problems

/-- spec 066 FR3: a table of codes for values that come so often has no code of more than 16 bits, none of ones alone, and shorter codes for what comes more often (§K.2). -/
def tables_are_made_from_a_tally : Bool :=
  let often : Array Nat := .ofFn fun i : Fin 256 => if i.val < 30 then 2 ^ i.val else 0
  match tableFor 0 0 often with
  | .ok table => table.V.size = 30 && table.L.foldl (· + ·) 0 = 30 && !Decoder.hasTooManyCodes table && table.V[0]! = 29 && (Decoder.codesOf table).toOption.isSome
  | .error _ => false
#guard tables_are_made_from_a_tally

/-- Bytes of a file with others in the place of the first ones that begin so. -/
def replaced (file old new : ByteArray) : ByteArray :=
  match (List.range file.size).find? fun i => file.extract i (i + old.size) == old with
  | some i => file.extract 0 i ++ new ++ file.extract (i + old.size) file.size
  | none => file

def problemsOf (file : ByteArray) : Option (List Problem) := (decode file).toOption.map (·.problems.toList)

/-- spec 066 FR3: which frames can follow each other in one image (annex J): lossless ones only each other, a lossless one behind frames with a transform only at the end of a component, and one coder for
all, but for baseline frames. -/
def frames_go_together_by_annex_J : Bool :=
  let first (p : Process) (isArithmetic : Bool := false) : Coding := coding p isArithmetic
  let later (p : Process) (isArithmetic : Bool := false) : Coding := { coding p isArithmetic with isDifferential := true }
  let follows (next : Coding) (ids : List Nat) (past : List (Coding × List Nat)) : Bool := Decoder.follows next ids (past.map fun (own, ids) => { coding := own, precision := 8, ids })
  follows (later .sequential) [1] [(first .sequential, [1])] && follows (later .lossless) [1] [(first .progressive, [1]), (later .sequential, [1])] &&
    -- Behind the last one of a component, with a transform behind lossless frames, or with another coder.
    !follows (later .sequential) [1] [(first .sequential, [1]), (later .lossless, [1])] && follows (later .sequential) [2] [(first .sequential, [1, 2]), (later .lossless, [1])] &&
    !follows (later .sequential) [1] [(first .lossless, [1])] && !follows (first .sequential) [2] [(first .lossless, [1])] && !follows (first .lossless) [2] [(first .progressive, [1])] &&
    !follows (later .sequential true) [1] [(first .sequential, [1])] && follows (later .sequential true) [1] [(first .baseline, [1])] && follows (first .baseline) [2] [(first .sequential true, [1])]
#guard frames_go_together_by_annex_J

/-- spec 066 FR3: the process of a whole image in the hierarchical mode has its number from table J.1: the highest one of a frame with a transform, or that of the lossless frames without differences. -/
def hierarchical_images_have_a_process : Bool :=
  let of (all : List (Coding × Nat × Bool)) := hierarchicalProcess? (all.map fun (own, precision, isApproximated) => { coding := own, precision, ids := [1], isApproximated })
  let later (c : Coding) : Coding := { c with isDifferential := true }
  of [(coding .baseline, 8, false), (later (coding .sequential true), 8, false)] = some 2 && of [(coding .baseline, 8, false), (later (coding .lossless), 8, false)] = some 1 &&
    of [(coding .progressive, 12, true), (later (coding .sequential), 12, false)] = some 11 && of [(coding .lossless true, 8, false), (later (coding .lossless true), 8, false)] = some 14
#guard hierarchical_images_have_a_process

/-- spec 066 FR3: an EXP segment is there if and only if the next frame needs larger components, once, and in front of nothing else (§B.3.3, §B.6, §J.1.1). -/
def expansions_are_where_they_belong : Bool :=
  let codes := { one with coding := coding .sequential, huffman := #[full 0 0, full 1 0] }
  let (exp, eoi) : ByteArray × ByteArray := (⟨#[0xFF, 0xDF, 0, 3, 0x11]⟩, ⟨#[0xFF, 0xD9]⟩)
  match encodeLevels (picture 33 17) #[{ plan := codes, smallerH := 1, smallerV := 1 }, { plan := differences { codes with huffman := #[] } }], encode (picture 9 9) codes with
  | .ok file, .ok plain =>
    let sof1 : ByteArray := ⟨#[0xFF, 0xC1]⟩
    problemsOf file = some [] && (problemsOf (replaced file exp (exp ++ exp))) = some [.misplaced 0xDF] && (problemsOf (replaced file exp .empty)).any (·.contains .hierarchy) &&
      -- In front of the first frame, which has no differences, and in a file without a DHP segment.
      (problemsOf (replaced file sof1 (exp ++ sof1))).any (·.contains (.misplaced 0xDF)) && (problemsOf (replaced plain sof1 (exp ++ sof1))).any (·.contains (.misplaced 0xDF)) &&
      -- In front of a scan.
      (problemsOf (replaced file ⟨#[0xFF, 0xDA]⟩ (exp ++ ⟨#[0xFF, 0xDA]⟩))).any (·.contains (.misplaced 0xDF)) && (decode (file ++ eoi)).toOption.map (·.hierarchical) = some (some 1)
  | _, _ => false
#guard expansions_are_where_they_belong

/-! ## Colors and segments (T.871, T.872) -/

/-- spec 066 FR3: a small picture has a pixel at least, and one that is a JPEG image is a whole one of the baseline process with JFIF's components and without its segments (T.871 §10.3 to §10.5). -/
def small_pictures_are_what_they_say : Bool :=
  let of (code : UInt8) (rest : ByteArray) := Files.Extension.of? (⟨#[code]⟩ ++ rest)
  let colors : ByteArray := ⟨.replicate 768 7⟩
  match encode (picture 8 8) one, encode (picture 8 8) { one with coding := coding .sequential }, encode (picture 8 8) { one with components := #[⟨2, 1, 1, 0⟩] } with
  | .ok small, .ok sequential, .ok other =>
    let soi : ByteArray := ⟨#[0xFF, 0xD8]⟩
    let app0 : ByteArray := ⟨#[0xFF, 0xE0, 0, 7]⟩ ++ Files.jfxx
    of 0x10 small = some (.jpeg small) && (of 0x10 ⟨#[1, 2, 3]⟩).isNone && (of 0x10 (small.extract 0 (small.size - 2))).isNone && (of 0x10 sequential).isNone && (of 0x10 other).isNone &&
      (of 0x10 (replaced small soi (soi ++ app0))).isNone && (of 0x11 (⟨#[0, 5]⟩ ++ colors)).isNone && (of 0x13 ⟨#[5, 0]⟩).isNone && of 0x13 ⟨#[1, 1, 3, 4, 5]⟩ = some (.rgb 1 1 #[(3, 4, 5)]) &&
      of 0x11 (⟨#[1, 1]⟩ ++ colors ++ ⟨#[9]⟩) = some (.palette 1 1 (.replicate 256 (7, 7, 7)) ⟨#[9]⟩)
  | _, _, _ => false
#guard small_pictures_are_what_they_say

/-- spec 066 FR3, FR13: pieces of a profile with the ICC's numbers are put in their order, and without them no byte of them is lost (T.872 §6.5.2). One behind the first scan is none of the file's. -/
def profiles_keep_their_bytes : Bool :=
  let of (pieces : List (List UInt8)) := (Files.joined (pieces.map fun own => ⟨own.toArray⟩)).map (·.toList)
  let app2 (data : List UInt8) : ByteArray := ⟨#[0xFF, 0xE2, 0, (14 + data.length).toUInt8]⟩ ++ Files.iccProfile ++ ⟨data.toArray⟩
  of [[10, 20, 30, 40]] = some [10, 20, 30, 40] && of [[2, 2, 7], [1, 2, 6]] = some [6, 7] && of [[1, 2, 6], [1, 3, 7]] = some [1, 2, 6, 1, 3, 7] && of [[5]] = some [5] && of [] = none &&
    match encode (picture 8 8) one with
    | .ok file =>
      let (sos, eoi) : ByteArray × ByteArray := (⟨#[0xFF, 0xDA]⟩, ⟨#[0xFF, 0xD9]⟩)
      let profile (file : ByteArray) := (decode file).toOption.map fun d => d.said.profile.map (·.toList)
      profile (replaced file sos (app2 [1, 1, 9] ++ sos)) = some (some [9]) && profile (file.extract 0 (file.size - 2) ++ app2 [1, 1, 9] ++ eoi) = some none
    | .error _ => false
#guard profiles_keep_their_bytes

/-- spec 066 FR3: a JFIF file has JFIF's segment right behind the SOI marker and its extensions right behind that, and every other APP0 segment has a name with a zero behind it (T.871 §6.1 to §6.5). -/
def jfif_files_are_told : Bool :=
  let own : Files.Jfif := { version := 0x0102, units := 0, Hdensity := 1, Vdensity := 1, HthumbnailA := 0, VthumbnailA := 0, pixels := #[] }
  let app0 (data : List UInt8) : Marker × ByteArray := (.app 0, ⟨data.toArray⟩)
  let first : Marker × ByteArray := (.app 0, Files.Jfif.layout.write own)
  let extension : Marker × ByteArray := (.app 0, Files.jfxx ++ ⟨#[0x13, 1, 1, 0, 0, 0]⟩)
  -- The segments that are asked for stand behind the tables, and the others in front of them.
  let of (segments : List (Marker × ByteArray)) (plan : Plan := one) : Bool := match encode (picture 8 8) plan segments.toArray with
    | .ok file => Files.isJfif file
    | .error _ => false
  let bytesOf (segments : List (Marker × ByteArray)) : ByteArray := segments.foldl (init := .empty) fun out (marker, data) => out ++ ⟨#[0xFF, marker.byte, 0, (data.size + 2).toUInt8]⟩ ++ data
  let soi : ByteArray := ⟨#[0xFF, 0xD8]⟩
  let inFront (segments : List (Marker × ByteArray)) (plan : Plan := one) : Bool := match encode (picture 8 8) plan with
    | .ok file => Files.isJfif (soi ++ bytesOf segments ++ file.extract 2 file.size)
    | .error _ => false
  inFront [first] && inFront [first, extension, app0 [65, 66, 0, 1], (.app 1, .empty)] && !inFront [first, app0 [65, 66, 0, 1], extension] && !inFront [first, app0 [65, 66]] && !inFront [first, app0 [0, 65]] &&
    !inFront [first, app0 []] && !inFront [extension] && !inFront [] && !inFront [first] { one with components := #[⟨2, 1, 1, 0⟩] } &&
    -- Behind a table, or an extension behind one.
    inFront [first, (.dri, ⟨#[0, 0]⟩)] && !inFront [(.dri, ⟨#[0, 0]⟩), first] && !inFront [first, (.dri, ⟨#[0, 0]⟩), extension] && !of []
#guard jfif_files_are_told

/-- spec 066 FR3: what a file for printing has to be is asked of the file (T.872 §6.4, §6.5.2). -/
def files_for_printing_are_told : Bool :=
  let of (plan : Plan) (change : ByteArray → ByteArray := id) : Bool := match encode (picture 8 8) plan with
    | .ok file => Files.isForPrinting (change file)
    | .error _ => false
  let profile : ByteArray := ⟨#[0xFF, 0xE2, 0, 15]⟩ ++ Files.iccProfile ++ ⟨#[1]⟩
  of one && of { one with coding := coding .sequential } && !of { one with coding := coding .sequential true, huffman := #[] } && !of (lossless false 1) && !of { one with linesLater := true } &&
    of one (fun file => replaced file ⟨#[0xFF, 0xDA]⟩ (profile ++ ⟨#[0xFF, 0xDA]⟩)) && !of one (fun file => file.extract 0 (file.size - 2) ++ profile ++ ⟨#[0xFF, 0xD9]⟩)
#guard files_for_printing_are_told

/-- spec 066 FR3: a frame has the size of the components before it, once these have grown as the EXP segment says, and at the end each has its size in the DHP segment (§B.3.2, §B.3.3, §J.1.1). -/
def frames_have_the_size_of_their_components : Bool :=
  let codes := { one with coding := coding .sequential, huffman := #[full 0 0, full 1 0] }
  let later := differences { codes with huffman := #[] }
  let levels (all : List (Plan × Nat × Nat)) : Array Level := (all.map fun (plan, smallerH, smallerV) => { plan, smallerH, smallerV : Level }).toArray
  let isPlan (all : List (Plan × Nat × Nat)) : Bool := match encodeLevels (picture 32 16) (levels all) with
    | .ok file => problemsOf file = some [] && distance (picture 32 16) (decode file) ≠ none
    | .error why => why ≠ .plan
  -- The DHP segment has the width in its bytes 9 and 10, and the last frame header has it in the same ones.
  let withWidth (file : ByteArray) (marker : UInt8) (width : UInt8) : ByteArray := match (List.range file.size).reverse.find? fun i => file[i]! = 0xFF && file[i + 1]! = marker with
    | some at_ => (file.set! (at_ + 7) 0).set! (at_ + 8) width
    | none => file
  isPlan [(codes, 1, 1), (later, 0, 0)] && isPlan [(codes, 2, 1), (later, 1, 1), (later, 0, 0)] && isPlan [(codes, 0, 0), (later, 0, 0)] &&
    -- By four at once, smaller again, not the whole picture at the end, differences to nothing, and no frame.
    !isPlan [(codes, 2, 0), (later, 0, 0)] && !isPlan [(codes, 1, 0), (later, 2, 0), (later, 1, 0), (later, 0, 0)] && !isPlan [(codes, 1, 1)] && !isPlan [(later, 0, 0)] && !isPlan [] &&
    match encodeLevels (picture 32 16) (levels [(codes, 0, 0), (later, 0, 0)]) with
    | .ok file => (problemsOf (withWidth file 0xC5 16)).any (·.contains .hierarchy) && (problemsOf (withWidth file 0xDE 40)).any (·.contains .hierarchy)
    | .error _ => false
#guard frames_have_the_size_of_their_components

/-- spec 066 FR3: components with any two factors grow with their picture, whose size decides how large each of them is (§A.1.1, §J.1.1): every pair of factors and every size up to 9, across and down, where the
smaller picture's components are not half of them everywhere. An EXP segment that asks for more or less has a problem. -/
def components_of_all_factors_grow : Bool :=
  let codes := { lossless false 1 with huffman := #[full 0 0, full 0 1] }
  let of (a b size : Nat) (isAcross : Bool) : Bool :=
    let factors := if isAcross then [(a, 1), (b, 1)] else [(1, a), (1, b)]
    let source := if isAcross then picture size 2 256 factors else picture 2 size 256 factors
    let plan := { codes with components := componentsOf (factors.map fun (H, V) => (H, V, 0)), passes := #[{ members := #[(0, 0, 0), (1, 1, 0)], Ss := 1, Se := 0 }] }
    let later := { plan with coding := { plan.coding with isDifferential := true }, passes := #[{ members := #[(0, 0, 0), (1, 1, 0)], Ss := 0, Se := 0 }] }
    match encodeLevels source #[if isAcross then { plan, smallerH := 1 } else { plan, smallerV := 1 }, { plan := later }] with
    | .ok file =>
      let exp (H V : UInt8) : ByteArray := ⟨#[0xFF, 0xDF, 0, 3, 16 * H + V]⟩
      let own := if isAcross then exp 1 0 else exp 0 1
      distance source (decode file) = some 0 && (size = 1 || problemsOf (replaced file own (exp 1 1)) = some [.hierarchy]) && (replaced file own .empty == file) = (size = 1 : Bool)
    | .error _ => false
  [true, false].all fun isAcross => (List.range 4).all fun a => (List.range 4).all fun b => (List.range 9).all fun size => of (a + 1) (b + 1) (size + 1) isAcross
#guard components_of_all_factors_grow

/-- spec 066 FR3: the scans of a lossless frame can have a point transform each (§A.4, §B.2.3). None of them dequantizes, so a quantization table between them changes nothing that they need (§B.2.2); table B.4 has
no values for it there. -/
def scans_have_a_point_transform_each : Bool :=
  let source := picture 20 13 256 [(1, 1), (1, 1)]
  let of (first second : Nat) : Plan := { lossless false 1 with components := componentsOf [(1, 1, 0), (1, 1, 0)]
                                                                passes := #[{ members := #[(0, 0, 0)], Ss := 1, Se := 0, Al := first }, { members := #[(1, 0, 0)], Ss := 1, Se := 0, Al := second }] }
  let table : ByteArray := ⟨#[0xFF, 0xDB, 0, 67, 0] ++ .replicate 64 1⟩
  [(0, 0, 0), (1, 0, 1), (0, 2, 3), (2, 2, 3)].all (fun (first, second, most) => distance source (match encode source (of first second) with
    | .ok file => decode file
    | .error why => .error why) = some most) &&
    match encode source (of 0 0) with
    | .ok file => match (List.range file.size).reverse.find? fun i => file[i]! = 0xFF && file[i + 1]! = 0xDA with
      | some at_ => match decode (file.extract 0 at_ ++ table ++ file.extract at_ file.size) with
        | .ok d => d.problems.contains (.parameter .Pq) && !d.problems.contains .tableChanged && some (d.components.map (·.2)) = some source.components
        | .error _ => false
      | none => false
    | .error _ => false
#guard scans_have_a_point_transform_each

/-- spec 066 FR3: without a number of lines an image has as many as all of its first scan's samples are there for: one row of blocks of three lines in four is good for 10, for 11 would need nine. -/
def rows_say_how_many_lines_there_are : Bool :=
  let of (V : Nat) : Frame := { coding := coding .sequential, header := { P := 8, Y := 0, X := 8, components := #[⟨1, 1, 4, 0⟩, ⟨2, 1, V, 0⟩] }, lines := 0 }
  [(3, 10), (4, 8), (2, 16), (1, 32)].all fun (V, most) =>
    let f := of V
    f.linesOf #[1] 1 = most && lines f.headers most (f.headers[1]!) ≤ 8 && 8 < lines f.headers (most + 1) (f.headers[1]!) && f.linesOf #[0, 1] 1 = 32
#guard rows_say_how_many_lines_there_are

/-- spec 066 FR3: a frame whose number of lines comes later can be higher than the one before, and its EXP segment is then the right one (§B.3.3, §B.2.5). -/
def components_grow_by_a_later_number_of_lines : Bool :=
  let codes := { one with coding := coding .sequential, huffman := #[full 0 0, full 1 0] }
  let levels (linesLater : Bool) : Array Level := #[{ plan := codes, smallerV := 1 }, { plan := { differences { codes with huffman := #[] } with linesLater } }]
  [false, true].all fun linesLater => match encodeLevels (picture 16 32) (levels linesLater) with
    | .ok file => distance (picture 16 32) (decode file) = some 1 && (problemsOf (replaced file ⟨#[0xFF, 0xDF, 0, 3, 1]⟩ ⟨#[0xFF, 0xDF, 0, 3, 0x10]⟩)).any (·.contains .hierarchy)
    | .error _ => false
#guard components_grow_by_a_later_number_of_lines

/-- spec 066 FR3, FR13: a JFIF segment as T.871 has it, and the same one read again. -/
def jfif_segments_are_read : Bool :=
  let own : Files.Jfif := { version := 0x0102, units := 1, Hdensity := 72, Vdensity := 72, HthumbnailA := 1, VthumbnailA := 2, pixels := #[(1, 2, 3), (4, 5, 6)] }
  let bytes := Files.Jfif.layout.write own
  let icc (i : UInt8) (data : List UInt8) : Marker × ByteArray := (.app 2, Files.iccProfile ++ ⟨#[i, 2]⟩ ++ ⟨data.toArray⟩)
  let said := Files.said #[(.app 0, bytes), icc 2 [3, 4], icc 1 [1, 2], (.app 14, Files.adobe ++ ⟨#[0, 100, 0, 0, 0, 2]⟩)]
  bytes.size + 2 = own.Lp && said.jfif = some own && said.profile = some ⟨#[1, 2, 3, 4]⟩ && said.transform = some 2 && Files.colors? 4 said.transform = some .ycck
#guard jfif_segments_are_read

/-- spec 066 FR3, FR13: black, white and gray are what they are, every color comes back from its three numbers with a distance of 1 at most, and the short factors differ by 1 at most. -/
def colors_come_back : Bool :=
  let steps : List Int := [0, 51, 128, 200, 255]
  Files.ofRgb 0 0 0 = (0, 128, 128) && Files.ofRgb 255 255 255 = (255, 128, 128) && Files.ofCmyk 0 0 0 0 = (0, 128, 128, 255) &&
    steps.all fun r => steps.all fun g => steps.all fun b =>
      let near (a b : Int × Int × Int) := (a.1 - b.1).natAbs ≤ 1 && (a.2.1 - b.2.1).natAbs ≤ 1 && (a.2.2 - b.2.2).natAbs ≤ 1
      let (y, cb, cr) := Files.ofRgb r g b
      near (Files.toRgb y cb cr) (r, g, b) && near (Files.ofRgbShort r g b) (y, cb, cr) && near (Files.toRgbShort y cb cr) (Files.toRgb y cb cr)
#guard colors_come_back

/-- spec 066 FR3: on a slope the coefficients that §K.8 predicts are those of the slope, by both of its forms, and one that is known stays. -/
def smooth_blocks_are_predicted : Bool :=
  let slope (i : Fin 9) : Int := 64 * (i.val % 3 : Nat)
  let whole := Jpeg.Smoothing.predicted fun i => (slope i : Rat)
  let short := Jpeg.Smoothing.quantized slope fun _ => 8
  whole = [(1, -145.7728), (8, 0), (16, 0), (9, 0), (2, 0)] && short = [(1, -18), (8, 0), (16, 0), (9, 0), (2, 0)] && Jpeg.Smoothing.allowed 5 3 1 = 0 && Jpeg.Smoothing.allowed 0 (-18) 2 = -3
#guard smooth_blocks_are_predicted

end Images.JpegFilesTest
