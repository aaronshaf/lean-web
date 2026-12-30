import Images.Bmp.Rle
import Images.Gen.Bmp.Structures
import Images.Limits
import Raster.Space

/-!
# A bitmap file as its parts (Microsoft's pages on bitmaps and on `wingdi.h`)

A file has a `BITMAPFILEHEADER`, one of four headers with the size and the colors of the picture, the masks of its colors, a table of colors, the bits of its pixels, and a profile. `Bitmap` is these parts, `read` finds them in a file, and
`Bitmap.write` puts them into one. `bitmapOf` reads the same without the first header, as it stands in memory and in an icon file. The pages are on <https://learn.microsoft.com/windows/win32/>, from the repositories `win32` and `sdk-api` of
MicrosoftDocs (CC-BY-4.0).
-/

namespace Images.Bmp

open Raster
open Images.Gen.Bmp

/-- What stands at the beginning of a bitmap. Which of the four it is says its first number, how many bytes it has (*Bitmap Header Types*). -/
inductive Header where
  | core (own : BITMAPCOREHEADER)
  | info (own : BITMAPINFOHEADER)
  | v4 (own : BITMAPV4HEADER)
  | v5 (own : BITMAPV5HEADER)
deriving Repr, DecidableEq, Inhabited

namespace Header

/-- How many bytes it has. -/
def size : Header → Nat
  | .core _ => BITMAPCOREHEADER.size
  | .info _ => BITMAPINFOHEADER.size
  | .v4 _ => BITMAPV4HEADER.size
  | .v5 _ => BITMAPV5HEADER.size

/-- How many it says that it has. -/
def saysSize : Header → Nat
  | .core own => own.bcSize
  | .info own => own.biSize
  | .v4 own => own.bV4Size
  | .v5 own => own.bV5Size

def width : Header → Int
  | .core own => own.bcWidth
  | .info own => own.biWidth
  | .v4 own => own.bV4Width
  | .v5 own => own.bV5Width

/-- Below 0 the first row is the topmost one. -/
def height : Header → Int
  | .core own => own.bcHeight
  | .info own => own.biHeight
  | .v4 own => own.bV4Height
  | .v5 own => own.bV5Height

def planes : Header → Nat
  | .core own => own.bcPlanes
  | .info own => own.biPlanes
  | .v4 own => own.bV4Planes
  | .v5 own => own.bV5Planes

/-- How many bits a pixel has. -/
def bitCount : Header → Nat
  | .core own => own.bcBitCount
  | .info own => own.biBitCount
  | .v4 own => own.bV4BitCount
  | .v5 own => own.bV5BitCount

/-- The number of its compression. The first header knows none. -/
def compressionNumber : Header → Nat
  | .core _ => Compression.BI_RGB.number
  | .info own => own.biCompression
  | .v4 own => own.bV4V4Compression
  | .v5 own => own.bV5Compression

def compression? (h : Header) : Option Compression := Compression.of? h.compressionNumber

/-- How many bytes the pixels have, or 0 when it is not said. -/
def imageSize : Header → Nat
  | .core _ => 0
  | .info own => own.biSizeImage
  | .v4 own => own.bV4SizeImage
  | .v5 own => own.bV5SizeImage

/-- How many colors the table has, or 0. -/
def colorsUsed : Header → Nat
  | .core _ => 0
  | .info own => own.biClrUsed
  | .v4 own => own.bV4ClrUsed
  | .v5 own => own.bV5ClrUsed

/-- How many entries the table of colors has: with up to 8 bits for a pixel as many as the header says, or all that so many bits can name; with more bits as many as it says, or none, for it is only advice then. The first header has no number
for them, and no table with 24 bits. A JPEG or PNG file in the place of the pixels has its colors itself. -/
def tableSize (h : Header) : Nat :=
  if h.bitCount = 0 ∨ 8 < h.bitCount ∨ h.colorsUsed ≠ 0 ∨ h.compression? = some .BI_JPEG ∨ h.compression? = some .BI_PNG then h.colorsUsed else 2 ^ h.bitCount

/-- How many of these are needed to show the bitmap, the first ones: "The colors in the `bmiColors` table appear in order of importance." (*BITMAPINFO*) "If this value is zero, all colors are required." (*BITMAPINFOHEADER*) -/
def colorsImportant (h : Header) : Nat :=
  let says := match h with
    | .core _ => 0
    | .info own => own.biClrImportant
    | .v4 own => own.bV4ClrImportant
    | .v5 own => own.bV5ClrImportant
  if says = 0 then h.tableSize else says

/-- How many pixels in a meter there are, to the right and down, if the header says it. -/
def resolution? : Header → Option (Int × Int)
  | .core _ => none
  | .info own => some (own.biXPelsPerMeter, own.biYPelsPerMeter)
  | .v4 own => some (own.bV4XPelsPerMeter, own.bV4YPelsPerMeter)
  | .v5 own => some (own.bV5XPelsPerMeter, own.bV5YPelsPerMeter)

/-- The bytes of a header. -/
def bytes : Header → ByteArray
  | .core own => BITMAPCOREHEADER.layout.write own
  | .info own => BITMAPINFOHEADER.layout.write own
  | .v4 own => BITMAPV4HEADER.layout.write own
  | .v5 own => BITMAPV5HEADER.layout.write own

/-- Whether each of its numbers fits into its member. -/
def fits : Header → Bool
  | .core own => BITMAPCOREHEADER.layout.fits own
  | .info own => BITMAPINFOHEADER.layout.fits own
  | .v4 own => BITMAPV4HEADER.layout.fits own
  | .v5 own => BITMAPV5HEADER.layout.fits own

end Header

/-- What is wrong with a file, so that nobody can say what its picture is. -/
inductive Unreadable where
  /-- It does not begin with the letters `BM`. -/
  | noBitmap
  /-- It ends within its headers. -/
  | short
  /-- No header has so many bytes. -/
  | header (size : Nat)
  /-- It has no width or no height. -/
  | empty
  /-- No pixel has so many bits. -/
  | bitCount (bits : Nat)
  /-- No compression has this number, or it is not one for so many bits. -/
  | compression (number bits : Nat)
deriving Repr, DecidableEq

/-- The header at byte `i`. -/
def headerAt (data : ByteArray) (i : Nat) : Except Unreadable Header := do
  let some (size, _) := (Layout.little 4).read data i data.size | throw .short
  let of {α : Type} (layout : Layout .own α) (to : α → Header) : Except Unreadable Header := match layout.read data i data.size with
    | some (own, _) => .ok (to own)
    | none => .error .short
  if size = BITMAPCOREHEADER.size then of BITMAPCOREHEADER.layout .core
  else if size = BITMAPINFOHEADER.size then of BITMAPINFOHEADER.layout .info
  else if size = BITMAPV4HEADER.size then of BITMAPV4HEADER.layout .v4
  else if size = BITMAPV5HEADER.size then of BITMAPV5HEADER.layout .v5
  else throw (.header size)

/-- Which bits of a pixel are for which color. Without a mask for alpha every pixel is opaque. -/
structure Masks where
  red : Nat
  green : Nat
  blue : Nat
  alpha : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- Three masks behind a header, red, green and blue. -/
def masksLayout : Layout .own (Nat × Nat × Nat) := .pair (.little 4) <| .pair (.little 4) <| .little 4

def Masks.colors (m : Masks) : Nat × Nat × Nat := (m.red, m.green, m.blue)

/-- Whether three masks stand behind a header: behind a `BITMAPINFOHEADER` with `BI_BITFIELDS`. The two later ones have members for them. -/
def Header.hasMasksBehind (h : Header) : Bool := match h with
  | .info _ => h.compression? = some .BI_BITFIELDS
  | _ => false

/-- The masks that a header has itself, where the compression says that they count. -/
def Header.masks? (h : Header) : Option Masks := if h.compression? ≠ some .BI_BITFIELDS then none else match h with
  | .v4 own => some { red := own.bV4RedMask, green := own.bV4GreenMask, blue := own.bV4BlueMask, alpha := own.bV4AlphaMask }
  | .v5 own => some { red := own.bV5RedMask, green := own.bV5GreenMask, blue := own.bV5BlueMask, alpha := own.bV5AlphaMask }
  | _ => none

/-- Which colors the numbers of a picture mean. -/
inductive Colors where
  /-- Nothing says it, or the header names sRGB. -/
  | sRgb
  /-- By the coordinates of the three colors, with 30 bits behind the point, and an exponent for each, with 16 bits behind the point. -/
  | calibrated (endpoints : CIEXYZTRIPLE) (red green blue : Nat)
  /-- By a profile in the file. -/
  | profile (data : ByteArray)
  /-- By a profile in another file, whose name is here in Windows' code page 1252. -/
  | linked (name : ByteArray)
  /-- A number that no page has, or a profile that is not in the file. -/
  | unknown (type : Nat)
deriving Repr, DecidableEq, Inhabited

/-- The numbers x, y and z of a color, which are the shares of X, Y and Z in their sum (*LOGCOLORSPACEA*). None when that is 0. -/
def chromaticity? (c : CIEXYZ) : Option (Rat × Rat × Rat) :=
  let sum := c.ciexyzX + c.ciexyzY + c.ciexyzZ
  if sum = 0 then none else some (mkRat c.ciexyzX 1 / sum, mkRat c.ciexyzY 1 / sum, mkRat c.ciexyzZ 1 / sum)

/-- What the numbers mean, for who draws the picture: "The values are translated using the endpoints specified by the lcsEndpoints member before being passed to the device." (*LOGCOLORSPACEA*) No page has a white point (`docs/open-points.md`). What the
file doesn't have says nothing. -/
def Colors.space : Colors → Space
  | .sRgb => .srgb
  | .calibrated endpoints red green blue =>
    let of (c : CIEXYZ) : Chromaticity := (chromaticity? c).elim ⟨0, 0⟩ fun (x, y, _) => ⟨x, y⟩
    let power (gamma : Nat) : Rat := mkRat gamma (2 ^ 16)
    .measured (some (.powers (power red) (power green) (power blue)))
      (some { white := ⟨mkRat 31271 100000, mkRat 32902 100000⟩, red := of endpoints.ciexyzRed, green := of endpoints.ciexyzGreen, blue := of endpoints.ciexyzBlue })
  | .profile data => .profile data
  | .linked _ | .unknown _ => .unsaid

/-- The bytes from byte `i` up to the first 0. -/
def untilZero (data : ByteArray) : (left i : Nat) → (out : ByteArray) → ByteArray
  | 0, _, out => out
  | left + 1, i, out => if data[i]! = 0 then out else untilZero data left (i + 1) (out.push data[i]!)

/-- The colors of a header that begins at byte `i`. A profile has its place from there on, and its size if it is in the file. The name of one in another file ends with a 0. -/
def Header.colors (h : Header) (data : ByteArray) (i : Nat) : Colors :=
  let of (type : Nat) (calibrated : Colors) (profile : Option (Nat × Nat)) : Colors :=
    let part := profile.bind fun (at_, size) => if at_ ≠ 0 && i + at_ + size ≤ data.size then some (data.extract (i + at_) (i + at_ + size)) else none
    let name := profile.bind fun (at_, _) => if at_ ≠ 0 && i + at_ < data.size then some (untilZero data (data.size - (i + at_)) (i + at_) .empty) else none
    match ColorSpace.of? type, part with
    | some .LCS_CALIBRATED_RGB, _ => calibrated
    | some .LCS_sRGB, _ | some .LCS_WINDOWS_COLOR_SPACE, _ => .sRgb
    | some .PROFILE_EMBEDDED, some part => .profile part
    | some .PROFILE_LINKED, _ => name.elim (.unknown type) .linked
    | _, _ => .unknown type
  match h with
  | .v4 own => of own.bV4CSType (.calibrated own.bV4Endpoints own.bV4GammaRed own.bV4GammaGreen own.bV4GammaBlue) none
  | .v5 own => of own.bV5CSType (.calibrated own.bV5Endpoints own.bV5GammaRed own.bV5GammaGreen own.bV5GammaBlue) (some (own.bV5ProfileData, own.bV5ProfileSize))
  | _ => .sRgb

/-- A bitmap by its parts. -/
structure Bitmap where
  header : Header
  /-- Which bits are for which color, when the compression is `BI_BITFIELDS`. -/
  masks : Option Masks := none
  /-- The table of colors. -/
  table : Array RGBQUAD := #[]
  /-- What there is of the pixels, from the first one in the file on. -/
  bits : ByteArray
  colors : Colors := .sRgb
deriving Repr, Inhabited

/-- An entry of a table with three bytes for each color. -/
def ofTriple (c : RGBTRIPLE) : RGBQUAD := { rgbBlue := c.rgbtBlue, rgbGreen := c.rgbtGreen, rgbRed := c.rgbtRed, rgbReserved := 0 }

/-- Up to `count` colors from byte `i` on, as many as there are before `stop`, and where they end. -/
def colorsAt (h : Header) (data : ByteArray) (stop : Nat) : (count i : Nat) → (out : Array RGBQUAD) → Array RGBQUAD × Nat
  | 0, i, out => (out, i)
  | count + 1, i, out =>
    let one := match h with
      | .core _ => (RGBTRIPLE.layout.read data i stop).map fun (c, i) => (ofTriple c, i)
      | _ => RGBQUAD.layout.read data i stop
    match one with
    | some (c, i) => colorsAt h data stop count i (out.push c)
    | none => (out, i)

/-- Whether pixels can have so many bits with a compression: 8 for `BI_RLE8`, 4 for `BI_RLE4`, 16 or 32 with masks, and 1, 4, 8, 16, 24 or 32 without any. Where the picture is a JPEG or PNG file, the number is 0, and one that isn't counts for
nothing (`docs/open-points.md`). -/
def goesWith (compression : Compression) (bits : Nat) : Bool := match compression with
  | .BI_RGB => bits ≠ 0 && bitCounts.contains bits
  | .BI_RLE8 => bits = 8
  | .BI_RLE4 => bits = 4
  | .BI_BITFIELDS => bits = 16 || bits = 32
  | .BI_JPEG | .BI_PNG => true

/-- What stands in front of the pixels of a bitmap whose header begins at byte `i`: the header, the masks and the table, and where the pixels begin. This is `bits`, or right behind the table, as in memory, where nothing says it. The table has
as many colors as there are bytes for in front of the pixels. -/
def beginning (data : ByteArray) (i : Nat) (bits : Option Nat := none) : Except Unreadable (Header × Option Masks × Array RGBQUAD × Nat) := do
  let header ← headerAt data i
  if header.width ≤ 0 || header.height = 0 then throw .empty
  if !bitCounts.contains header.bitCount then throw (.bitCount header.bitCount)
  let some compression := header.compression? | throw (.compression header.compressionNumber header.bitCount)
  if !goesWith compression header.bitCount then throw (.compression header.compressionNumber header.bitCount)
  let behind := i + header.size
  let (masks, behind) ← if !header.hasMasksBehind then pure (header.masks?, behind) else match masksLayout.read data behind data.size with
    | some ((red, green, blue), behind) => pure (some { red, green, blue }, behind)
    | none => throw .short
  let stop := (bits.filter (behind ≤ ·)).elim data.size (min data.size)
  let (table, behind) := colorsAt header data stop header.tableSize behind #[]
  return (header, masks, table, bits.getD behind)

/-- How many bytes a row has, filled up to a whole number of four bytes: `stride = ((((biWidth * biBitCount) + 31) & ~31) >> 3)` (*BITMAPINFOHEADER*). -/
def strideOf (width bits : Nat) : Nat := (width * bits + 31) / 32 * 4

/-- Where the pixels end that begin at byte `start`: with their last row, or with the step that ends compressed ones. Only of a JPEG or PNG file the header says it. A size that is not that of the rows or runs is one of `Bitmap.problems`, and counts for
nothing here (`docs/open-points.md`). -/
def Header.stop (h : Header) (data : ByteArray) (start : Nat) : Nat := min data.size <| match h.compression? with
  | some .BI_RLE8 => stepsEnd .eight data (data.size + 1) start
  | some .BI_RLE4 => stepsEnd .four data (data.size + 1) start
  | some .BI_JPEG | some .BI_PNG => if h.imageSize = 0 then data.size else start + h.imageSize
  | _ => start + strideOf h.width.toNat h.bitCount * h.height.natAbs

/-- A bitmap whose header begins at byte `i`. -/
def bitmapOf (data : ByteArray) (i : Nat) (bits : Option Nat := none) : Except Unreadable Bitmap := do
  let (header, masks, table, start) ← beginning data i bits
  return { header, masks, table, bits := data.extract start (header.stop data start), colors := header.colors data i }

/-- The number at the beginning of a file: `BM`. -/
def fileType : Nat := 0x4d42

/-- A bitmap file. -/
def read (data : ByteArray) : Except Unreadable Bitmap := do
  if data.extract 0 2 ≠ "BM".toUTF8 then throw .noBitmap
  let some (file, i) := BITMAPFILEHEADER.layout.read data 0 data.size | throw .short
  bitmapOf data i (some file.bfOffBits)

/-! ## Writing -/

/-- The bytes of a bitmap from its header to its pixels, as in memory: header, masks, table, pixels, profile. -/
def Bitmap.parts (b : Bitmap) : ByteArray × ByteArray × ByteArray :=
  let masks := if b.header.hasMasksBehind then masksLayout.write (b.masks.getD default).colors else .empty
  let table := b.table.foldl (init := .empty) fun out c => out ++ match b.header with
    | .core _ => RGBTRIPLE.layout.write { rgbtBlue := c.rgbBlue, rgbtGreen := c.rgbGreen, rgbtRed := c.rgbRed }
    | _ => RGBQUAD.layout.write c
  let profile := match b.colors with
    | .profile data => data
    | .linked name => name.push 0
    | _ => .empty
  (masks ++ table, b.bits, profile)

/-- The header with the numbers that the parts make: its size, that of the pixels where it has one, that of the table, the masks, and where the profile is. -/
def Bitmap.settled (b : Bitmap) : Header :=
  let (before, bits, profile) := b.parts
  let used := if b.table.size = (if b.header.bitCount ≤ 8 then 2 ^ b.header.bitCount else 0) then 0 else b.table.size
  let masks := b.masks.getD ⟨0, 0, 0, 0⟩
  match b.header with
  | .core own => .core { own with bcSize := BITMAPCOREHEADER.size, bcPlanes := 1 }
  | .info own => .info { own with biSize := BITMAPINFOHEADER.size, biPlanes := 1, biSizeImage := bits.size, biClrUsed := used }
  | .v4 own => .v4 { own with
      bV4Size := BITMAPV4HEADER.size, bV4Planes := 1, bV4SizeImage := bits.size, bV4ClrUsed := used
      bV4RedMask := masks.red, bV4GreenMask := masks.green, bV4BlueMask := masks.blue, bV4AlphaMask := masks.alpha }
  | .v5 own => .v5 { own with
      bV5Size := BITMAPV5HEADER.size, bV5Planes := 1, bV5SizeImage := bits.size, bV5ClrUsed := used, bV5Reserved := 0
      bV5RedMask := masks.red, bV5GreenMask := masks.green, bV5BlueMask := masks.blue, bV5AlphaMask := masks.alpha
      bV5ProfileData := if profile.size = 0 then 0 else BITMAPV5HEADER.size + before.size + bits.size, bV5ProfileSize := profile.size }

/-- The bytes of a bitmap without the header of a file. -/
def Bitmap.dib (b : Bitmap) : ByteArray :=
  let (before, bits, profile) := b.parts
  b.settled.bytes ++ before ++ bits ++ profile

/-- A file, or none when a number is too large for its member, or the table has more colors than the header can say. -/
def Bitmap.write (b : Bitmap) : Option ByteArray := do
  let (before, bits, profile) := b.parts
  let header := b.settled
  let start := BITMAPFILEHEADER.size + header.size + before.size
  let file : BITMAPFILEHEADER := { bfType := fileType, bfSize := start + bits.size + profile.size, bfReserved1 := 0, bfReserved2 := 0, bfOffBits := start }
  guard (BITMAPFILEHEADER.layout.fits file && header.fits && header.tableSize = b.table.size && b.table.all RGBQUAD.layout.fits && b.masks.all fun m => masksLayout.fits m.colors)
  return BITMAPFILEHEADER.layout.write file ++ b.dib

end Images.Bmp
