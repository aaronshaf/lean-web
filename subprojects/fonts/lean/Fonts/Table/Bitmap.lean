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

/-- Where the images of a subtable are, in the order of their glyphs; `glyphCount` is how many its range has. An image reaches up to where
the next one begins (`eblc#indexsubtable-formats:4`), and one of size 0 is none. -/
def IndexSubtable.images (t : IndexSubtable) (glyphCount : Nat) : Read (Array ImagePlace) := do
  let between (h : IndexSubHeader) (offsets : Array Nat) : Read (Array ImagePlace) :=
    (Array.range (offsets.size - 1)).mapM fun k => do
      let (first, next) := (offsets[k]!, offsets[k + 1]!)
      if next < first then throw "the offsets of images are not in order"
      return ⟨h.imageFormat, h.imageDataOffset + first, next - first⟩
  let every (h : IndexSubHeader) (size count : Nat) : Array ImagePlace :=
    (Array.range count).map fun k => ⟨h.imageFormat, h.imageDataOffset + k * size, size⟩
  match t with
  | .format1 t => between t.header (← t.sbitOffsets.toArray)
  | .format2 t => return every t.header t.imageSize glyphCount
  | .format3 t => between t.header (← t.sbitOffsets.toArray)
  | .format4 t => between t.header ((← t.glyphArray.toArray).map (·.sbitOffset))
  | .format5 t => return every t.header t.imageSize t.numGlyphs

end Fonts.Bitmap
