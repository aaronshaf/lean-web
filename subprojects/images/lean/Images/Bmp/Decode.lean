import Images.Bmp.File
import Images.Bmp.Inside

/-!
# The picture of a bitmap (Microsoft's pages on bitmaps and on `wingdi.h`)

`Bitmap.picture` gives each pixel as alpha, red, green and blue with 8 bits each. `Bitmap.sample?` gives the numbers of a pixel as the file has them, each with the largest one that its bits can say.
-/

namespace Images.Bmp

open Images.Gen.Bmp

/-- The width of a picture. -/
def Bitmap.width (b : Bitmap) : Nat := b.header.width.toNat

/-- Its height, whichever row comes first. -/
def Bitmap.height (b : Bitmap) : Nat := b.header.height.natAbs

/-- Whether the first row in the file is the topmost one: when the height is below 0. -/
def Bitmap.isTopDown (b : Bitmap) : Bool := b.header.height < 0

/-- Which row of the file is the row `y` of the picture, and the other way round. -/
def Bitmap.rowOf (b : Bitmap) (y : Nat) : Nat := if b.isTopDown then y else b.height - 1 - y

/-! ## Numbers of a pixel -/

/-- What a pixel is. -/
structure Color where
  red : Sample
  green : Sample
  blue : Sample
  /-- 1 of 1 where the pixel is opaque. -/
  alpha : Sample := ⟨1, 1⟩
deriving Repr, DecidableEq, Inhabited

/-- How many zeros a mask ends with. -/
def shiftOf (mask : Nat) : Nat := ((List.range 32).find? mask.testBit).getD 0

/-- The bits of a pixel that a mask has, as a number. -/
def masked (mask pixel : Nat) : Sample := ⟨(pixel &&& mask) >>> shiftOf mask, mask >>> shiftOf mask⟩

/-- The color of a pixel by masks. -/
def Masks.color (m : Masks) (pixel : Nat) : Color :=
  { red := masked m.red pixel, green := masked m.green pixel, blue := masked m.blue pixel, alpha := if m.alpha = 0 then ⟨1, 1⟩ else masked m.alpha pixel }

/-- The masks without a compression: five bits for each color with 16, blue in the lowest ones and the highest one unused, and a byte for each with 24 and 32, blue in the lowest one and the highest byte unused. -/
def plainMasks (bits : Nat) : Masks := if bits = 16 then { red := 0x7c00, green := 0x03e0, blue := 0x001f } else { red := 0xff0000, green := 0x00ff00, blue := 0x0000ff }

/-- A color of the table. An index behind its end is black: no page says what it means. -/
def colorOf (c : RGBQUAD) : Color := { red := ⟨c.rgbRed, 255⟩, green := ⟨c.rgbGreen, 255⟩, blue := ⟨c.rgbBlue, 255⟩ }

/-- What the bits of a pixel mean: an index into the table with up to 8 of them, and a color with more. -/
def Bitmap.colorOf (b : Bitmap) (pixel : Nat) : Color :=
  if b.header.bitCount ≤ 8 then (b.table[pixel]?.map Bmp.colorOf).getD (Bmp.colorOf ⟨0, 0, 0, 0⟩)
  else (b.masks.getD (plainMasks b.header.bitCount)).color pixel

/-- The bits of the pixel in the column `x` of a row that begins at byte `start`, if the file has them. The first pixel of a byte has its highest bits. With 16 bits and more the first byte has the lowest ones. -/
def pixelAt? (data : ByteArray) (start bits x : Nat) : Option Nat :=
  if bits ≤ 8 then
    if bits = 0 then none else
      let each := 8 / bits
      data[start + x / each]?.map fun byte => (byte.toNat >>> ((each - 1 - x % each) * bits)) % 2 ^ bits
  else
    let size := bits / 8
    let i := start + x * size
    if i + size ≤ data.size then some (Raster.littleEndian data i size) else none

/-! ## Pictures -/

/-- Why there is no picture. -/
inductive Stop where
  | file (why : Unreadable)
  | limit (which : Limit)
  /-- The JPEG or PNG file that stands in the place of the pixels has no picture (`BI_JPEG`, `BI_PNG`). -/
  | inside (compression : Compression)
deriving Repr, DecidableEq

/-- A color as a number with 32 bits. -/
def Color.argb (c : Color) : UInt32 := Bmp.argb c.alpha.byte c.red.byte c.green.byte c.blue.byte

/-- What the pixel in the column `x` and the row `y` of the picture is, as the file has it without a compression with runs. -/
def Bitmap.color? (b : Bitmap) (x y : Nat) : Option Color :=
  (pixelAt? b.bits (b.rowOf y * strideOf b.width b.header.bitCount) b.header.bitCount x).map b.colorOf

/-- Draw steps on rows of indices, of which the first one is the first of the file. What stands beyond the right edge or behind the last row is not there. -/
def draw (width height : Nat) : List Step → (x y : Nat) → (out : Array (Option Nat)) → Array (Option Nat)
  | [], _, _, out => out
  | .endOfBitmap :: _, _, _, out => out
  | .endOfLine :: rest, _, y, out => draw width height rest 0 (y + 1) out
  | .move right up :: rest, x, y, out => draw width height rest (x + right) (y + up) out
  | .pixels indices :: rest, x, y, out =>
    if height ≤ y then out
    else
      let (out, x) := indices.foldl (init := (out, x)) fun (out, x) index => (if x < width then out.set! (y * width + x) (some index) else out, x + 1)
      draw width height rest x y out

/-- The indices of compressed pixels in the rows of the file. -/
def Bitmap.indices (b : Bitmap) (depth : Depth) : Array (Option Nat) :=
  draw b.width b.height (steps depth b.bits (b.bits.size + 1) 0 #[]).1.toList 0 0 (.replicate (b.width * b.height) none)

/-- The limits of a picture for who names no others: 2^28 pixels, for a header of a few bytes can ask for 2^62. -/
def usual : Limits := { pixels := some (2 ^ 28) }

/-- The picture of a bitmap. Its numbers are those of the file, and `Bitmap.colors` says what they mean. -/
def Bitmap.picture (b : Bitmap) (limits : Limits := usual) : Except Stop Picture := do
  let (width, height) := (b.width, b.height)
  if let some which := limits.beyond? width height then throw (.limit which)
  -- Every pixel of a table is the same number each time.
  let table := (Array.range (if b.header.bitCount ≤ 8 then 2 ^ b.header.bitCount else 0)).map fun i => (b.colorOf i).argb
  let of (pixel : Nat) : UInt32 := if h : pixel < table.size then table[pixel] else (b.colorOf pixel).argb
  let runs (depth : Depth) : Picture :=
    let indices := b.indices depth
    { width, height, pixels := Nat.fold height (init := Array.emptyWithCapacity (width * height)) fun y _ out => Nat.fold width (init := out) fun x _ out =>
        out.push ((indices[b.rowOf y * width + x]!.map of).getD 0) }
  match b.header.compression? with
  | some .BI_RLE8 => return runs .eight
  | some .BI_RLE4 => return runs .four
  | some .BI_JPEG => (ofJpeg b.bits limits).getDM (throw (.inside .BI_JPEG))
  | some .BI_PNG => (ofPng b.bits limits).getDM (throw (.inside .BI_PNG))
  | _ =>
    let bits := b.header.bitCount
    let stride := strideOf width bits
    return { width, height, pixels := Nat.fold height (init := Array.emptyWithCapacity (width * height)) fun y _ out =>
      let start := b.rowOf y * stride
      Nat.fold width (init := out) fun x _ out => out.push (((pixelAt? b.bits start bits x).map of).getD 0) }

/-- The picture of a file. -/
def picture (data : ByteArray) (limits : Limits := usual) : Except Stop Picture := do (← (read data).mapError .file).picture limits

end Images.Bmp
