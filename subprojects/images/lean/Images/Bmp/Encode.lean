import Images.Bmp.Decode

/-!
# Bitmaps, written (Microsoft's pages on bitmaps and on `wingdi.h`)

`Picture.bitmap?` makes a bitmap of a picture by a `Plan`: with which header, how many bits, whether compressed, and which row comes first. `Bitmap.write` makes a file of it.
-/

namespace Images.Bmp

open Images.Gen.Bmp

/-- Which of the four headers a bitmap gets. -/
inductive Kind where
  | core
  | info
  | v4
  | v5
deriving Repr, DecidableEq, Inhabited

/-- How a picture is written. -/
structure Plan where
  kind : Kind := .info
  /-- 1, 4 or 8 with a table of colors, or 16, 24 or 32. -/
  bits : Nat := 24
  /-- `BI_RGB`, `BI_RLE8`, `BI_RLE4` or `BI_BITFIELDS`. -/
  compression : Compression := .BI_RGB
  /-- For `BI_BITFIELDS`. -/
  masks : Masks := { red := 0x00ff0000, green := 0x0000ff00, blue := 0x000000ff }
  topDown : Bool := false
  /-- Pixels in a meter to the right and down. -/
  resolution : Int × Int := (0, 0)
  /-- What its numbers mean, for the two later headers. -/
  colors : Colors := .sRgb
deriving Repr, Inhabited

/-- The header of a bitmap by a plan, without what `Bitmap.settled` finds itself. -/
def Plan.header (plan : Plan) (width height : Nat) : Header :=
  let down : Int := if plan.topDown then -height else height
  let compression := plan.compression.number
  let (right, below) := plan.resolution
  let (space, endpoints, red, green, blue) : Nat × CIEXYZTRIPLE × Nat × Nat × Nat := match plan.colors with
    | .sRgb => (ColorSpace.LCS_sRGB.number, default, 0, 0, 0)
    | .calibrated endpoints red green blue => (ColorSpace.LCS_CALIBRATED_RGB.number, endpoints, red, green, blue)
    | .profile _ => (ColorSpace.PROFILE_EMBEDDED.number, default, 0, 0, 0)
    | .linked _ => (ColorSpace.PROFILE_LINKED.number, default, 0, 0, 0)
    | .unknown type => (type, default, 0, 0, 0)
  match plan.kind with
  | .core => .core { bcSize := 0, bcWidth := width, bcHeight := height, bcPlanes := 1, bcBitCount := plan.bits }
  | .info => .info {
      (default : BITMAPINFOHEADER) with
      biWidth := width, biHeight := down, biBitCount := plan.bits, biCompression := compression, biXPelsPerMeter := right, biYPelsPerMeter := below }
  | .v4 => .v4 {
      (default : BITMAPV4HEADER) with
      bV4Width := width, bV4Height := down, bV4BitCount := plan.bits, bV4V4Compression := compression, bV4XPelsPerMeter := right, bV4YPelsPerMeter := below
      bV4CSType := space, bV4Endpoints := endpoints, bV4GammaRed := red, bV4GammaGreen := green, bV4GammaBlue := blue }
  | .v5 => .v5 {
      (default : BITMAPV5HEADER) with
      bV5Width := width, bV5Height := down, bV5BitCount := plan.bits, bV5Compression := compression, bV5XPelsPerMeter := right, bV5YPelsPerMeter := below
      bV5CSType := space, bV5Endpoints := endpoints, bV5GammaRed := red, bV5GammaGreen := green, bV5GammaBlue := blue, bV5Intent := Intent.LCS_GM_IMAGES.number }

/-- The colors of a picture, those with the most pixels first: "The colors in the `bmiColors` table appear in order of importance." (*BITMAPINFO*) A bitmap with a table has no alpha, so it counts for nothing. -/
def Picture.table (p : Picture) : Array UInt32 :=
  let counts : Array (UInt32 × Nat) := p.pixels.foldl (init := #[]) fun out pixel =>
    let c := pixel &&& 0x00ffffff
    match out.findIdx? (·.1 = c) with
    | some i => out.modify i fun (c, count) => (c, count + 1)
    | none => out.push (c, 1)
  (counts.toList.mergeSort fun a b => b.2 ≤ a.2).toArray.map (·.1)

/-- A color of the table from a number with 32 bits. -/
def entryOf (c : UInt32) : RGBQUAD := { rgbBlue := (c &&& 255).toNat, rgbGreen := (c >>> 8 &&& 255).toNat, rgbRed := (c >>> 16 &&& 255).toNat, rgbReserved := 0 }

/-- What a mask makes of a byte: the same share of its largest number, the nearest one, in its place. -/
def placed (mask byte : Nat) : Nat :=
  let shift := shiftOf mask
  ((2 * (mask >>> shift) * byte + 255) / 510) <<< shift

/-- The number of a pixel by masks. -/
def Masks.pixel (m : Masks) (c : UInt32) : Nat :=
  let of (mask : Nat) (shift : UInt32) : Nat := placed mask (c >>> shift &&& 255).toNat
  of m.red 16 ||| of m.green 8 ||| of m.blue 0 ||| of m.alpha 24

/-- Numbers with so many bits, the first in the highest ones of the first byte, or with several bytes the lowest one first, filled up to four bytes. -/
def rowBytes (bits : Nat) (row : List Nat) : ByteArray :=
  let bytes : ByteArray :=
    if bits ≤ 8 then
      let each := 8 / bits
      ⟨((List.range ((row.length + each - 1) / each)).map fun i => ((List.range each).foldl (fun byte k => byte * 2 ^ bits + row.getD (i * each + k) 0) 0).toUInt8).toArray⟩
    else row.foldl (fun out pixel => Raster.littleEndianBytes out (bits / 8) pixel) .empty
  bytes ++ ⟨.replicate (strideOf row.length bits - bytes.size) 0⟩

/-- A bitmap of a picture, or none when the plan is not one for it: more colors than the table can have, a compression that does not go with the bits, a row that comes first with one, a header that knows too little, or masks that overlap. Without a
mask for alpha it is lost, and so are the bits that a mask has too few for. -/
def Picture.bitmap? (p : Picture) (plan : Plan) : Option Bitmap := do
  let header := plan.header p.width p.height
  guard (0 < p.width && 0 < p.height && p.pixels.size = p.width * p.height && goesWith plan.compression plan.bits && plan.bits ≠ 0)
  let hasRuns := plan.compression = .BI_RLE8 || plan.compression = .BI_RLE4
  guard (!(plan.topDown && (hasRuns || plan.kind = .core)))
  guard (plan.kind ≠ .core || plan.compression = .BI_RGB && plan.bits ≠ 16 && plan.bits ≠ 32)
  let usesMasks := plan.compression = .BI_BITFIELDS
  let m := plan.masks
  guard (!usesMasks || m.red &&& m.green = 0 && (m.red ||| m.green) &&& m.blue = 0 && (m.red ||| m.green ||| m.blue) &&& m.alpha = 0 && m.red ||| m.green ||| m.blue ||| m.alpha < 2 ^ plan.bits)
  -- The first header with masks behind it has no place for one for alpha.
  guard (!usesMasks || plan.kind ≠ .info || m.alpha = 0)
  let table := if plan.bits ≤ 8 then p.table else #[]
  guard (table.size ≤ 2 ^ plan.bits)
  -- The first header says nothing of how many colors there are.
  let table' := if plan.bits ≤ 8 && plan.kind = .core then table ++ Array.replicate (2 ^ plan.bits - table.size) 0 else table
  let own := if usesMasks then m else plainMasks plan.bits
  let number (c : UInt32) : Nat := if plan.bits ≤ 8 then (table.findIdx? (· = c &&& 0x00ffffff)).getD 0 else own.pixel c
  let rowAt (y : Nat) : List Nat := (List.range p.width).map fun x => number p.pixels[y * p.width + x]!
  let rows := (List.range p.height).map fun y => rowAt (if plan.topDown then y else p.height - 1 - y)
  let bits := match plan.compression with
    | .BI_RLE8 => compressed .eight rows
    | .BI_RLE4 => compressed .four rows
    | _ => rows.foldl (fun out row => out ++ rowBytes plan.bits row) .empty
  return { header, masks := if usesMasks then some m else none, table := table'.map entryOf, bits, colors := plan.colors }

/-- A file of a picture by a plan. -/
def Picture.file? (p : Picture) (plan : Plan := {}) : Option ByteArray := do (← p.bitmap? plan).write

end Images.Bmp
