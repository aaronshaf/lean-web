import Fonts.Gen.Bitmap

/-!
# Glyphs as bitmaps: `EBDT`, `EBLC` and `EBSC`, and `CBDT` with `CBLC`

Where the image of a glyph is. The tables are in `Fonts.Gen.Bitmap`. -/

namespace Fonts.Bitmap

/-- An image in `EBDT` or `CBDT`: its format, where it begins there, and its size. -/
structure ImagePlace where
  format : Nat
  offset : Nat
  size : Nat
deriving Repr, DecidableEq, Inhabited

/-- How many images a subtable is about; `glyphCount` is how many glyphs its range has. -/
def IndexSubtable.imageCount (glyphCount : Nat) : IndexSubtable → Nat
  | .format1 t => t.sbitOffsets.count - 1
  | .format2 _ => glyphCount
  | .format3 t => t.sbitOffsets.count - 1
  | .format4 t => t.glyphArray.count - 1
  | .format5 t => t.numGlyphs

/-- Where an image of a subtable is, by its place among the glyphs. An image reaches up to where the next one begins
(`eblc#indexsubtable-formats:4`), and one of size 0 is none. -/
def IndexSubtable.image (t : IndexSubtable) (glyphCount k : Nat) : Read ImagePlace := do
  if k ≥ t.imageCount glyphCount then throw "an index beyond the end of an array"
  let between (h : IndexSubHeader) (offset : Nat → Read Nat) : Read ImagePlace := do
    let (first, next) := (← offset k, ← offset (k + 1))
    if next < first then throw "the offsets of images are not in order"
    return ⟨h.imageFormat, h.imageDataOffset + first, next - first⟩
  let every (h : IndexSubHeader) (size : Nat) : ImagePlace := ⟨h.imageFormat, h.imageDataOffset + k * size, size⟩
  match t with
  | .format1 t => between t.header t.sbitOffsets.get
  | .format2 t => return every t.header t.imageSize
  | .format3 t => between t.header t.sbitOffsets.get
  | .format4 t => between t.header fun k => return (← t.glyphArray.get k).sbitOffset
  | .format5 t => return every t.header t.imageSize

end Fonts.Bitmap
