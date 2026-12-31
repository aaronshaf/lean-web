import Shaders.DataFormat.Pvrtc
import Shaders.Wgsl.Blocks

/-!
# Tests of compressed formats

Blocks that the Khronos Data Format Specification works through itself, and what each decoder makes of them.
-/

namespace Shaders.Test.DataFormat

open Shaders.DataFormat Shaders.Wgsl Raster.Real

/-- A block with these numbers in the fields of a layout. -/
def blockOf (fields : Fields) (values : List (String × Nat)) : Nat := values.foldl (init := 0) fun block (name, n) =>
  let places := (fields.lookup name).getD []
  -- The last place has the lowest bits.
  (places.reverse.foldl (init := (block, n)) fun (block, n) (high, low) => (block ||| slice n (high - low) 0 <<< low, n >>> (high + 1 - low))).1

/-- The bytes of a number of 64 bits the other way round: the formats of ETC have the first one in memory as the highest. -/
def turned (n : Nat) : Nat := bigEndian n 0

/-- The first choice of a component as eighths of a bit of 8, so that a quotient over 255 is a whole number. -/
def byteOf : Component → Option Int
  | .over n 255 => some n
  | .over 0 1 => some 0
  | .over 1 1 => some 255
  | .either this _ | .anything this => byteOf this
  | _ => none

/-- The texels of a block as numbers from 0 to 255. -/
def bytesOf (all : Texels) : List (List Int) := all.toList.map fun own => own.filterMap byteOf

/-- The index of each pixel by its letter: `a` to `p`, down the columns. -/
def indicesOf (fields : Fields) (index : Nat → Nat → Nat) : Nat :=
  blockOf fields ((List.range 16).map fun i => (letterOf (i % 4) (i / 4), index (i % 4) (i / 4)))

/-! ## ETC2 (§22.1) -/

/-- “one base color is encoded as the 4-bit triple (4, 11, 9)” with the modifier table 4, and “The other base color is encoded as the 4-bit triple (14, 3, 8)” with the table 0. The two subblocks stand beside each other here. -/
def individual : Nat := blockOf Gen.etc2Individual [("R", 4), ("G", 11), ("B", 9), ("R2", 14), ("G2", 3), ("B2", 8), ("table1", 4), ("table2", 0)] ||| indicesOf Gen.etc2Indices fun _ y => y

/-- The paint colors of the example by the index of the pixel, whose order is “+a, +b, −a, −b”. Of the first table in the text the red for −18 is 58, and 68 − 18 is 50. -/
def individualColors : List (List (List Int)) := [
  [[86, 205, 171], [128, 247, 213], [50, 169, 135], [8, 127, 93]],
  [[240, 53, 138], [246, 59, 144], [236, 49, 134], [230, 43, 128]]]

/-- spec 067 FR8: the example of the mode `individual`. -/
def individual_blocks_are_decoded : Bool :=
  bytesOf (etc2 false (turned individual)) = (List.range 16).map fun i => ((individualColors.getD (i % 4 / 2) []).getD (i / 4) []) ++ [255]

#guard individual_blocks_are_decoded
#guard bytesOf (etc1 (turned individual)) = bytesOf (etc2 false (turned individual))

/-- “the first subblock's base color is encoded as the 5-bit triple (29, 26, 8)” with the offset “(−4, −3, +3)” and the modifier tables 2 and 3. The subblocks stand on top of each other. -/
def differential : Nat := blockOf Gen.etc2Differential [("R", 29), ("G", 26), ("B", 8), ("Rd", 4), ("Gd", 5), ("Bd", 3), ("table1", 2), ("table2", 3), ("FB", 1)] ||| 1 <<< 33 ||| indicesOf Gen.etc2Indices fun x _ => x

def differentialColors : List (List (List Int)) := [
  [[248, 223, 75], [255, 243, 95], [230, 205, 57], [210, 185, 37]],
  [[219, 202, 103], [248, 231, 132], [193, 176, 77], [164, 147, 48]]]

/-- spec 067 FR8: the example of the mode `differential`. -/
def differential_blocks_are_decoded : Bool :=
  bytesOf (etc2 false (turned differential)) = (List.range 16).map fun i => ((differentialColors.getD (i / 8) []).getD (i % 4) []) ++ [255]

#guard differential_blocks_are_decoded

/-- The bits that choose another mode: a sum of red that is below 0 for `T`, of green for `H`, of blue for `planar`. The bits that no field of the mode has are set for that. -/
def choosing (block : Nat) (mode : EtcMode) : Option Nat := ([63, 62, 61, 58, 55, 54, 53, 50, 47, 46, 45, 42].foldl (init := [block ||| 1 <<< 33]) fun all bit =>
  all ++ all.map (· ||| 1 <<< bit)).find? fun own => etcMode own false = mode

/-- “the first base color is defined as the triple of 4-bit RGB values (13, 1, 8)”, “The second base color is encoded as the triple of 4-bit RGB values (4, 12, 13)”, and the distance index is 5. -/
def tColors : List (List Int) := [[221, 17, 136], [100, 236, 253], [68, 204, 221], [36, 172, 189]]

/-- “Paint color id” with G of 1 “clamped to 0, giving (189, 0, 104)”. -/
def hColors : List (List Int) := [[253, 49, 168], [189, 0, 104], [100, 236, 253], [36, 172, 189]]

/-- A block of the mode with the fields of its layout, and with those bits beside them that choose the mode. -/
def inMode (fields : Fields) (values : List (String × Nat)) (mode : EtcMode) : Nat :=
  let own := blockOf fields values
  let taken := fields.foldl (fun n (name, places) => n ||| blockOf fields [(name, places.foldl (fun n (high, low) => n <<< (high + 1 - low) ||| (2 ^ (high + 1 - low) - 1)) 0)]) 0
  ((List.range 4096).findSome? fun i =>
    let more := ([63, 62, 61, 60, 59, 58, 55, 50, 47, 46, 45, 42].zipIdx.filter fun (bit, at_) => i.testBit at_ && !taken.testBit bit).foldl (fun n (bit, _) => n ||| 1 <<< bit) 0
    let block := own ||| more ||| 1 <<< 33
    if etcMode block false = mode then some block else none).getD 0

/-- spec 067 FR8: the examples of the modes `T` and `H`. -/
def t_and_h_blocks_are_decoded : Bool :=
  let indices := indicesOf Gen.etc2Indices fun x _ => x
  let colors (values : List (String × Nat)) := [("R", 13), ("G", 1), ("B", 8), ("R2", 4), ("G2", 12), ("B2", 13)] ++ values
  let t := inMode Gen.etc2T (colors [("da", 2), ("db", 1)]) .t ||| indices
  -- “The block encodes a distance index of 5 (this means that base color 1 must be greater than base color 2)”: its lowest bit is no bit of the block.
  let h := inMode Gen.etc2H (colors [("da", 1), ("db", 0)]) .h ||| indices
  let row (all : List (List Int)) : List (List Int) := all.map (· ++ [255])
  etcMode t false = .t ∧ etcMode h false = .h ∧ (bytesOf (etc2 false (turned t))).take 4 = row tColors ∧ (bytesOf (etc2 false (turned h))).take 4 = row hColors

#guard t_and_h_blocks_are_decoded

/-- “The resulting texel colors”, row by row. -/
def planarColors : List (List Int) := [
  [48, 129, 251], [87, 99, 226], [126, 70, 201], [164, 40, 175], [77, 153, 234], [115, 123, 209], [154, 94, 183], [193, 64, 158], [105, 177, 217], [144, 147, 191], [183, 118, 166], [221, 88, 141],
  [134, 201, 199], [172, 171, 174], [211, 142, 149], [250, 112, 124]]

/-- spec 067 FR8: the example of the mode `planar`, where “the origin (R, G, B) is encoded as the 6-7-6-bit value (12, 64, 62)”, and the two others are (50, 5, 37) and (40, 112, 45). -/
def planar_blocks_are_decoded : Bool :=
  let block := inMode Gen.etc2Planar [("R", 12), ("G", 64), ("B", 62), ("Rh", 50), ("Gh", 5), ("Bh", 37), ("Rv", 40), ("Gv", 112), ("Bv", 45)] .planar
  etcMode block false = .planar ∧ bytesOf (etc2 false (turned block)) = planarColors.map (· ++ [255])

#guard planar_blocks_are_decoded

/-- spec 067 FR8: where the bit `opaque` is not set, the index 2 is transparent black, the smaller modifiers are 0, and a block without it has no mode `individual` (§22.9). -/
def blocks_have_holes : Bool :=
  let block := (blockOf Gen.etc2Differential [("R", 28), ("G", 4), ("B", 3), ("Rd", 4), ("Gd", 2), ("table1", 2), ("table2", 2)]) ||| indicesOf Gen.etc2Indices fun x _ => x
  (bytesOf (etc2 true (turned block))).take 4 = [[231, 33, 24, 255], [255, 62, 53, 255], [0, 0, 0, 0], [169, 20, 0, 255]]

#guard blocks_have_holes

/-! ## EAC (§22.3, §22.5, §22.7) -/

/-- A block of EAC where each pixel has the index 3, the modifier −10 in the table 13. -/
def eac (base multiplier : Nat) : Nat := turned (blockOf Gen.eacFields [("basecodeword", base), ("multiplier", multiplier), ("tableindex", 13)] ||| indicesOf Gen.eacIndices fun _ _ => 3)

/-- spec 067 FR8: “We now add this to the base value and get 103 − 20 = 83” for 8 bits. For 11 bits “the 11-bit output value” is 668, and 818 with the multiplier 0; with a sign 320 and 470. -/
def eac_blocks_are_decoded : Bool :=
  ((etc2WithAlpha (eac 103 2)).all fun own => (own.map byteOf).getLast? = some (some 83)) ∧
  [(eac 103 2, false, 668), (eac 103 0, false, 818), (eac 60 2, true, 320), (eac 60 0, true, 470), (eac 0x80 0, true, -1023), (eac 0x81 0, true, -1023), (eac 0 0, false, 0)].all fun (block, isSigned, n) =>
    eacNumber (bigEndian block 0) isSigned 1 2 = n

#guard eac_blocks_are_decoded

/-- A number of `bits` bits with every number of bits up to 48: whether the lengths up to two copies of it reach as far as all others. The quotients are compared without dividing. -/
def reachesAll (bits n : Nat) : Bool :=
  let as (width : Nat) : Nat × Nat := (replicated n bits width, 2 ^ width - 1)
  let isLess (a b : Nat × Nat) : Bool := a.1 * b.2 ≤ b.1 * a.2
  let few := (List.range bits).map fun i => as (bits + i)
  (List.range (49 - bits)).all fun i => few.any (isLess · (as (bits + i))) && few.any (isLess (as (bits + i)) ·)

/-- spec 067 FR8: “the value 668 = 01010011100b should be extended to 0101001110001010b = 21386”, and “470 … to … 15054”. A texel can be all that comes of it with any number of bits, and nothing less than the least of
these; every 37th number is asked. -/
def numbers_are_extended : Bool :=
  let isBetween : Bool := match ofComponent false (.extended false 11 668), ofComponent false (.extended true 10 470) with
    | .float (.finite x) (some r) _, .float (.finite _) (some below) _ => x = binary32.nearest (quotient 64 668 2047).middle ∧ r.low ≤ (quotient 64 21386 65535).low ∧ (quotient 64 21386 65535).high ≤ r.high ∧
        below.low < below.high ∧ below.high < 0
    | _, _ => false
  replicated 668 11 16 = 21386 ∧ replicated 470 10 15 = 15054 ∧ isBetween ∧ (List.range 56).all (reachesAll 11 <| 37 * ·) ∧ (List.range 28).all (reachesAll 10 <| 37 * ·)

#guard numbers_are_extended

/-! ## BC1 to BC7 -/

/-- spec 067 FR8: the two examples of §18.2, with “two interpolated colors” and with “one interpolated color + black”: over 31 and 63, and the mixtures over three and two times as many. -/
def bc1_blocks_are_decoded : Bool :=
  let color (r g b : Nat) : Nat := r <<< 11 ||| g <<< 5 ||| b
  let (one, two) := (color 29 60 1, color 20 2 30)
  let row (block : Nat) : List (List Component) := (bc1 true (block ||| 0xE4 <<< 32)).toList.take 4
  row (one ||| two <<< 16) = [[.over 29 31, .over 60 63, .over 1 31, .one], [.over 20 31, .over 2 63, .over 30 31, .one], [.over 78 93, .over 122 189, .over 32 93, .one], [.over 69 93, .over 64 189, .over 61 93, .one]] ∧
  row (two ||| one <<< 16) = [[.over 20 31, .over 2 63, .over 30 31, .one], [.over 29 31, .over 60 63, .over 1 31, .one], [.over 49 62, .over 62 126, .over 31 62, .one], [.zero, .zero, .zero, .zero]] ∧
  ((bc1 false (two ||| one <<< 16 ||| 0xE4 <<< 32))[3]?.getD []) = [.zero, .zero, .zero, .one]

#guard bc1_blocks_are_decoded

/-- spec 067 FR8: with a sign, −128 is as −127: of 127 and −128 the codes 2 and 7 are (6 × 127 − 127) / 7 over 127, and the negative of it. But −128 is less than −127 when both are compared, which “may vary by
implementation”: then the code 7 is −1 with the first way to mix them, and 1 with the second one. -/
def signed_blocks_have_a_choice : Bool :=
  let block (red0 red1 : Nat) : Nat := red0 ||| red1 <<< 8 ||| 0x3A <<< 16
  let first (block : Nat) : List Component := ((bc4 true block).toList.take 2).filterMap List.head?
  first (block 0x7F 0x80) = [.over 635 889, .over (-635) 889] ∧ first (block 0x81 0x80) = [.either (.over (-889) 889) (.over (-635) 635), .either (.over (-889) 889) (.over 1 1)]

#guard signed_blocks_have_a_choice

/-- spec 067 FR8: the block of the note in §20.1: “a block encoded with mode 2 … partition pattern 6 … the texel at relative (x, y) offset (1, 2)” is in the subset 1, and its index is in “bits 115 and 116 of the block”. -/
def bc7_reads_its_indices : Bool :=
  (subsetsOf 3 6).getD 9 9 = 1 ∧ anchorsOf 3 6 = [0, 15, 3] ∧
  ((Gen.bc7Fields.getD 2 []).lookup "IB").map (·.1) = some 99 ∧ indexAt (3 <<< 115) 99 2 (anchorsOf 3 6) 9 = 3 ∧ indexAt (3 <<< 115) 99 2 (anchorsOf 3 6) 8 = 0 ∧ indexAt (3 <<< 115) 99 2 (anchorsOf 3 6) 10 = 0

#guard bc7_reads_its_indices

/-- spec 067 FR8: “These weights may also be calculated as follows” (§20.1), and the table has the same. -/
def weights_are_calculated : Bool := Gen.weights = [
  (2, (List.range 4).map fun index => index * 21 + index >>> 1), (3, (List.range 8).map fun index => index * 9 + index >>> 2),
  (4, (List.range 16).map fun index => index <<< 2 + index >>> 2 + (index >>> 1 &&& 1))]

#guard weights_are_calculated

/-- spec 067 FR8: a block of BC7 whose lowest byte is 0 is black, with an alpha of 0 or 1 (§20.1), and one of BC6H with a reserved mode is black and opaque (§20.2). -/
def reserved_blocks_are_black : Bool :=
  (bc7 0).all (· = [.zero, .zero, .zero, .either .zero .one]) ∧ [19, 23, 27, 31].all fun mode => (bc6h false mode).all (· = [.zero, .zero, .zero, .one]) ∧ (bc6h true mode).all (· = [.zero, .zero, .zero, .one])

#guard reserved_blocks_are_black

/-- spec 067 FR8: “The bit pattern that represents 65504.0 is integer 0x7BFF”, which is the greatest number of BC6H, and with a sign “the same unquantization formula maps 0x8000 to 0xFC00” (§20.2). -/
def bc6h_reaches_its_ends : Bool :=
  Gen.finishedUnsigned 0xFFFF = 0x7BFF ∧ Gen.finishedSigned 0x7FFF = 0x7BFF ∧ Gen.finishedSigned (-0x7FFF) = 0xFBFF ∧ Gen.finishedSigned (-0x8000) = 0xFC00 ∧
  [6, 7, 9, 10, 11, 12].all fun (bits : Nat) => Gen.unquantizedUnsigned (.ofNat bits) (.ofNat (2 ^ bits - 1)) = 0xFFFF ∧ Gen.unquantizedUnsigned (.ofNat bits) 0 = 0

#guard bc6h_reaches_its_ends

/-! ## ASTC (§23) -/

/-- A block of one color: “bits [8..0] of the block are "111111100"”, bits 10 and 11 are 1, and all coordinates are. -/
def voidExtent (isHDR : Bool) (color : List Nat) : Nat := color.zipIdx.foldl (init := 0x1FC ||| (if isHDR then 1 <<< 9 else 0) ||| 3 <<< 10 ||| (2 ^ 52 - 1) <<< 12) fun n (c, i) => n ||| c <<< (64 + 16 * i)

/-- spec 067 FR8: a block of one color has it in all texels; one of a high dynamic range is the error color or its numbers, and only the error color with sRGB; a reserved mode is the error color. -/
def astc_blocks_of_one_color : Bool :=
  let first (isSRGB : Bool) (block : Nat) : List Component := (Astc.decode 6 5 isSRGB block)[29]?.getD []
  let magenta : List Component := [.one, .zero, .one, .one]
  first true (voidExtent false [0xFFFF, 0x8000, 0, 0xFFFF]) = [.byte 255, .byte 128, .byte 0, .byte 255] ∧
  (first false (voidExtent false [0xFFFF, 0x8000, 0, 0xFFFF])).map (fun | .either own _ => own | own => own) = [.one, .over 0x8000 65536, .over 0 65536, .one] ∧
  first true (voidExtent true [0x3C00, 0, 0, 0x3C00]) = magenta ∧ first true 0 = magenta ∧
  first false (voidExtent true [0x3C00, 0, 0x4000, 0x3C00]) = (Astc.error false).zipWith .either [.half 0x3C00, .half 0, .half 0x4000, .half 0x3C00]

#guard astc_blocks_of_one_color

/-- spec 067 FR8: every integer of a range comes out of its sequence, and unquantized the least and the greatest are the ends of the standard range (§23.12, §23.13, §23.16). -/
def astc_sequences_have_every_integer : Bool :=
  (Astc.colorRanges.all fun r =>
    let all := (List.range r.count).map fun n => Astc.colorOf r (n >>> r.bits, n % 2 ^ r.bits)
    all.contains 0 ∧ all.contains 255 ∧ all.eraseDups.length = r.count) ∧
  ((List.range 256).map Gen.trits).all (fun all => all.length = 5 ∧ all.all (· < 3)) ∧ ((List.range 256).map Gen.trits).eraseDups.length = 243 ∧
  ((List.range 128).map Gen.quints).all (fun all => all.length = 3 ∧ all.all (· < 5)) ∧ ((List.range 128).map Gen.quints).eraseDups.length = 125

#guard astc_sequences_have_every_integer

/-! ## PVRTC1 (§24) -/

/-- spec 067 FR8: “the word at X=13, Y=2, W_13,2=54”, and every word of an image has its own place. -/
def pvrtc_words_have_their_places : Bool :=
  Pvrtc.offsetOf 16 4 13 2 = 54 ∧ [(16, 4), (4, 16), (8, 8), (2, 2), (2, 32)].all fun (columns, rows) =>
    ((List.range (columns * rows)).map fun i => Pvrtc.offsetOf columns rows (i % columns) (i / columns)).mergeSort = List.range (columns * rows)

#guard pvrtc_words_have_their_places

/-- An image of PVRTC1 whose words have the opaque colors `red` and white, and this modulation. -/
def pvrtcImage (hasTwoBits : Bool) (modulation : Nat) (isPunched : Bool) : List (List Int) :=
  bytesOf (Pvrtc.decode hasTwoBits true 16 16 (.replicate 16 (modulation ||| (if isPunched then 1 <<< 32 else 0) ||| 0x7FFF <<< 48 ||| 1 <<< 63 ||| 0x1F <<< 42 ||| 1 <<< 47)))

/-- spec 067 FR8: with one color in all words the images A and B are that color, the weights are 0, 3, 5 and 8 eighths, and with the flag M the third one has the alpha 0 (§24.2.5). With 2 bits for a texel one that has no weight has the
mean of those beside it (§24.3.3). -/
def pvrtc_images_are_decoded : Bool :=
  (pvrtcImage false 0xE4E4E4E4 false).take 4 = [[255, 0, 0, 255], [255, 95, 95, 255], [255, 159, 159, 255], [255, 255, 255, 255]] ∧
  (pvrtcImage false 0xE4E4E4E4 true).take 4 = [[255, 0, 0, 255], [255, 127, 127, 255], [255, 127, 127, 0], [255, 255, 255, 255]] ∧
  (pvrtcImage true 0xAAAAAAAA false).take 3 = [[255, 0, 0, 255], [255, 255, 255, 255], [255, 0, 0, 255]] ∧
  -- Bit 0 of the modulation is 0, so the texel at 0, 0 is of A, and the one beside it has the weight ⌊(0 + 3 + 3 + 3 + 2) / 4⌋ = 2.
  (pvrtcImage true 0x55555554 true).take 3 = [[255, 0, 0, 255], [255, 63, 63, 255], [255, 95, 95, 255]]

#guard pvrtc_images_are_decoded

/-! ## All formats -/

/-- spec 067 FR8: each block of a format has the size that its section says, also those that only WebGL has, and no format has a second name for sRGB that no interface knows. -/
def blocks_have_their_sizes : Bool :=
  let bytes (name : String) : Option Nat := (Blocks.named? name).map (·.bytes)
  ["bc1-rgba-unorm", "bc1-rgb-unorm-srgb", "bc4-r-snorm", "etc1-rgb8unorm", "etc2-rgb8unorm", "etc2-rgb8a1unorm-srgb", "eac-r11unorm"].all (bytes · = some 8) ∧
  ["bc2-rgba-unorm", "bc3-rgba-unorm", "bc5-rg-unorm", "bc6h-rgb-float", "bc7-rgba-unorm-srgb", "etc2-rgba8unorm", "eac-rg11snorm", "astc-4x4-unorm", "astc-12x12-unorm-srgb"].all (bytes · = some 16) ∧
  ["bc4-r-unorm-srgb", "bc6h-rgb-float-srgb", "etc1-rgb8unorm-srgb", "eac-r11unorm-srgb", "rgb9e5ufloat-srgb", "astc-7x7-unorm"].all (bytes · = none)

#guard blocks_have_their_sizes

/-- spec 067 FR8, FR11: what a browser may give for a choice is one of the two: for the error color of ASTC magenta or a NaN, and not black; and where a number is infinite, that and no other. -/
def choices_are_told_apart : Bool :=
  let bits (all : List Dyadic) : List Nat := all.map fun x => binary32.bitsOf x
  let error := Astc.error false
  let isAllowed (all : List Nat) : Bool := (error.zip all).all fun (x, bits) => allows false x bits
  isAllowed (bits [1, 0, 1, 1]) ∧ isAllowed [0x7FC00000, 0x7FC00000, 0x7FC00000, 0x7FC00000] ∧ ¬isAllowed (bits [0, 0, 0, 1]) ∧ ¬isAllowed [0x7F800000, 0, 0x3F800000, 0x3F800000] ∧
  allows false (.half 0xFC00) 0xFF800000 ∧ ¬allows false (.half 0xFC00) 0x7F800000 ∧ allows false (.anything .zero) 0x7FC00000 ∧
  allows false (.either .zero .one) 0x3F800000 ∧ ¬allows false (.either .zero .one) 0x3F000000

#guard choices_are_told_apart

/-- The formats that a texture of WebGPU can have in blocks (§26.1.2, §26.1.3). -/
def names : List String :=
  let withSRGB (all : List String) : List String := all.flatMap fun name => [name, name ++ "-srgb"]
  withSRGB (["bc1-rgba-unorm", "bc2-rgba-unorm", "bc3-rgba-unorm", "bc7-rgba-unorm", "etc2-rgb8unorm", "etc2-rgb8a1unorm", "etc2-rgba8unorm"] ++ DataFormat.Gen.footprints.map fun (w, h) => s!"astc-{w}x{h}-unorm") ++
  ["bc4-r-unorm", "bc4-r-snorm", "bc5-rg-unorm", "bc5-rg-snorm", "bc6h-rgb-ufloat", "bc6h-rgb-float", "eac-r11unorm", "eac-r11snorm", "eac-rg11unorm", "eac-rg11snorm", "rgb9e5ufloat"]

/-- spec 067 FR8: every format in blocks that WebGPU names is decoded, and gives as many texels as its blocks have, each with four components. -/
def compressed_format_vectors : Bool := names.length = 53 ∧ names.all fun name => match Blocks.named? name with
  | none => false
  | some b => [0, 2 ^ (8 * b.bytes) - 1, 0x0123456789ABCDEF0123456789ABCDEF % 2 ^ (8 * b.bytes)].all fun block =>
    let all := b.texels block
    all.size = b.width * b.height ∧ all.all fun | .numbers own => own.length = 4 | _ => false

#guard compressed_format_vectors

end Shaders.Test.DataFormat
