import Images.Png.Filters
import Images.Png.Shape

/-!
# Filtering (PNG 3 §7.3, §9)

"Filtering transforms the PNG image with the goal of improving compression." (§9.1) The scanlines of an image as they are, one after the other,
become filtered ones with a byte before each, and the other way round. "The filter operation is deterministic, reversible, and lossless. This allows
the decompressed data to be reverse-filtered in order to obtain the original data." (§4.6.3) `Header.reconstruct_filter` proves it.
-/

namespace Images.Png

open Images.Gen.Png

/-! ## The bytes beside a byte -/

/-- How far the byte `a` is before `x`: a whole pixel, or one byte "when the bit depth is less than 8" (§9.2). -/
def Header.pixelBytes (h : Header) : Nat := (h.bitsPerPixel + 7) / 8

/-- The byte `a` of the one that is the byte `i` of its scanline and `n` of all: "For all filters, the bytes "to the left of" the first pixel in a
scanline shall be treated as being zero." (§9.2) -/
@[inline] def left (pixelBytes : Nat) (data : ByteArray) (n i : Nat) : UInt8 := if i < pixelBytes then 0 else data[n - pixelBytes]!

/-- The byte `b`: "For filters that refer to the prior scanline, the entire prior scanline and bytes "to the left of" the first pixel in the prior
scanline shall be treated as being zeroes for the first scanline of a reduced image." (§9.2) -/
@[inline] def above (rowBytes : Nat) (isFirst : Bool) (data : ByteArray) (n : Nat) : UInt8 := if isFirst then 0 else data[n - rowBytes]!

/-- The byte `c`. -/
@[inline] def corner (pixelBytes rowBytes : Nat) (isFirst : Bool) (data : ByteArray) (n i : Nat) : UInt8 :=
  if isFirst || i < pixelBytes then 0 else data[n - rowBytes - pixelBytes]!

/-! ## From filtered bytes to the original ones -/

/-- What came of filtered scanlines. -/
inductive Ended where
  /-- All of them are there. -/
  | done
  /-- The filtered bytes end before the last scanline does. -/
  | needsInput
  /-- A scanline has a filter type that the text does not define: "an invalid value for a row filter" is a syntax error (§13.1). "Filter method 0
  specifies exactly this set of five filter types and this shall not be extended." (§9.2) -/
  | filterType (number : Nat)
deriving Repr, DecidableEq

/-- The bytes of a scanline from the byte `i` on, behind all bytes before it. "To reverse the effect of a filter requires the decoded values of the
prior pixel on the same scanline, the pixel immediately above the current pixel on the prior scanline, and the pixel just to the left of the pixel
above." (§9.2) "Filters are applied to bytes, not to pixels, regardless of the bit depth or color type of the image. The filters operate on the byte
sequence formed by a scanline that has been represented as described in 7.2 Scanlines. If the image includes an alpha channel, the alpha data is
filtered in the same way as the image data." (§9.2) "Filters are applied to each byte regardless of bit depth." (§9.2) "To reverse the effect of a filter, the
decoder may need to use the decoded values of the prior pixel on the same line, the pixel immediately above the current pixel on the prior line, and the pixel
just to the left of the pixel above." (§13.9) -/
def reconRow (type : FilterType) (pixelBytes rowBytes : Nat) (isFirst : Bool) (data : ByteArray) :
    (more i start : Nat) → (out : ByteArray) → ByteArray
  | 0, _, _, out => out
  | more + 1, i, start, out =>
    let n := out.size
    let byte := type.recon data[start]! (left pixelBytes out n i) (above rowBytes isFirst out n) (corner pixelBytes rowBytes isFirst out n i)
    reconRow type pixelBytes rowBytes isFirst data more (i + 1) (start + 1) (out.push byte)

/-- So many scanlines of a reduced image, each behind its filter type. "Filtering transforms the byte sequence in a scanline to an equal length
sequence of bytes preceded by the filter type." (§9.1) "It transforms the byte sequence into an equal length sequence of bytes preceded by a filter type byte (see
Figure 18 for an example)." (§7.3) "The filter type byte is not considered part of the image data, but it is included in the
datastream sent to the compression step." (§7.3) Only whole scanlines are read. It gives the bytes, how each ended, and where the next one begins. -/
def reconRows (pixelBytes rowBytes : Nat) (data : ByteArray) :
    (rows : Nat) → (isFirst : Bool) → (start : Nat) → (out : ByteArray) → ByteArray × Ended × Nat
  | 0, _, start, out => (out, .done, start)
  | rows + 1, isFirst, start, out =>
    if start + 1 + rowBytes ≤ data.size then
      match FilterType.of? data[start]!.toNat with
      | none => (out, .filterType data[start]!.toNat, start)
      | some type =>
        reconRows pixelBytes rowBytes data rows false (start + 1 + rowBytes)
          (reconRow type pixelBytes rowBytes isFirst data rowBytes 0 (start + 1) out)
    else (out, .needsInput, start)

/-- The reduced images one after the other. -/
def reconPasses (pixelBytes : Nat) (data : ByteArray) : List Reduced → (start : Nat) → (out : ByteArray) → ByteArray × Ended
  | [], _, out => (out, .done)
  | r :: rest, start, out => match reconRows pixelBytes r.rowBytes data r.rows true start out with
    | (out, .done, start) => reconPasses pixelBytes data rest start out
    | (out, ended, _) => (out, ended)

/-- The scanlines of an image from the filtered ones, as many as there are. "Decoders are required to be able to read interlaced images." (§13.10) -/
def Header.reconstruct (h : Header) (data : ByteArray) : ByteArray × Ended :=
  reconPasses h.pixelBytes data (h.passes.map h.reduced) 0 .empty

/-! ## From the original bytes to filtered ones -/

/-- The bytes of a filtered scanline, from the byte `i` on, which is the byte `n` of the image: "The sequence of Filt values is transmitted as the
filtered scanline." (§9.2) -/
def filterRow (type : FilterType) (pixelBytes rowBytes : Nat) (isFirst : Bool) (data : ByteArray) :
    (more i n : Nat) → (out : ByteArray) → ByteArray
  | 0, _, _, out => out
  | more + 1, i, n, out =>
    let byte := type.filt data[n]! (left pixelBytes data n i) (above rowBytes isFirst data n) (corner pixelBytes rowBytes isFirst data n i)
    filterRow type pixelBytes rowBytes isFirst data more (i + 1) (n + 1) (out.push byte)

/-- So many scanlines of a reduced image, from the byte `n` of the image on. "The encoder shall use only a single filter method for an interlaced PNG
image, but may use different filter types for each scanline in a reduced image. An intelligent encoder can switch filters from one scanline to the
next. The method for choosing which filter to employ is left to the encoder." (§7.3) `types` is its choice, for each scanline by the number of its
first byte. -/
def filterRows (types : Nat → FilterType) (pixelBytes rowBytes : Nat) (data : ByteArray) :
    (rows : Nat) → (isFirst : Bool) → (n : Nat) → (out : ByteArray) → ByteArray
  | 0, _, _, out => out
  | rows + 1, isFirst, n, out =>
    filterRows types pixelBytes rowBytes data rows false (n + rowBytes)
      (filterRow (types n) pixelBytes rowBytes isFirst data rowBytes 0 n (out.push (types n).number.toUInt8))

/-- The reduced images one after the other. "All the reduced images in an interlaced image shall use a single filter method. Only filter method 0 is
defined by this specification. Other filter methods are reserved for future standardization. Filter method 0 provides a set of five filter types, and
individual scanlines in each reduced image may use different filter types. PNG imposes no additional restriction on which filter types can be applied to an
interlaced PNG image." (§9.1) -/
def filterPasses (types : Nat → FilterType) (pixelBytes : Nat) (data : ByteArray) : List Reduced → (n : Nat) → (out : ByteArray) → ByteArray
  | [], _, out => out
  | r :: rest, n, out =>
    filterPasses types pixelBytes data rest (n + r.rows * r.rowBytes) (filterRows types pixelBytes r.rowBytes data r.rows true n out)

/-- The filtered scanlines of an image, with the filter types that an encoder chooses. "Filtering: each scanline is transformed into a filtered
scanline using one of the defined filter types to prepare the scanline for image compression." (§4.6) -/
def Header.filter (h : Header) (types : Nat → FilterType) (data : ByteArray) : ByteArray :=
  filterPasses types h.pixelBytes data (h.passes.map h.reduced) 0 .empty

end Images.Png
