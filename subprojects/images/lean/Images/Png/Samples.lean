import Images.Png.Shape

/-!
# Scanlines from pixels, and pixels from scanlines (PNG 3 §4.6, §7.2, §8)

`Header.sample` finds a sample of a pixel in the scanlines of an image, and `Header.scanlines` makes them from the samples: "Pass extraction: to allow
for progressive display, the PNG image pixels can be rearranged to form several smaller images called reduced images or passes." (§4.6) "Scanline
serialization: the image is serialized a scanline at a time. Pixels are ordered left to right in a scanline and scanlines are ordered top to bottom."
(§4.6)
-/

namespace Images.Png

/-- The sample `c` of the pixel in the column `x` and the row `y`. -/
def Header.sample (h : Header) (scanlines : ByteArray) (x y c : Nat) : Nat :=
  let (start, pixel) := h.place x y
  sampleAt h.bitDepth scanlines start (pixel * h.channels + c)

/-- Whether all bits of a pixel are there, where only the first bytes of the scanlines are. -/
def Header.isThere (h : Header) (scanlines : ByteArray) (x y : Nat) : Bool :=
  let (start, pixel) := h.place x y
  start + h.rowBytes (pixel + 1) ≤ scanlines.size

/-! ## Scanlines from samples -/

/-- The byte `j` of a scanline whose samples have the values `sample 0`, `sample 1` and so on. -/
def packed (bitDepth : Nat) (sample : Nat → Nat) (j : Nat) : Nat :=
  if bitDepth = 16 then if j % 2 = 0 then sample (j / 2) / 256 else sample (j / 2) % 256
  else go (8 / bitDepth) 0
where
  /-- So many samples from the one with the number `m` in this byte on, the first one in the highest bits. -/
  go : (more m : Nat) → Nat
    | 0, _ => 0
    | more + 1, m => sample (j * (8 / bitDepth) + m) * 2 ^ (8 - bitDepth * (m + 1)) + go more (m + 1)

/-- So many bytes that a function gives, from the one with the number `j` on. -/
def pushAll (byte : Nat → Nat) : (more j : Nat) → (out : ByteArray) → ByteArray
  | 0, _, out => out
  | more + 1, j, out => pushAll byte more (j + 1) (out.push (byte j).toUInt8)

/-- The value of the sample `k` of the scanline `r` of a pass. "When there are multiple pixels per byte, some low-order bits of the last byte of a
scanline may go unused. The contents of these unused bits are not specified." (§7.2) They are 0 here. -/
def Header.sampleOf (h : Header) (sample : (x y c : Nat) → Nat) (p : Pass) (r k : Nat) : Nat :=
  let pixel := k / h.channels
  if pixel < p.width h.width then sample (p.column + pixel * p.columnStep) (p.row + r * p.rowStep) (k % h.channels) else 0

/-- So many scanlines of a pass, from the one with the number `r` on. -/
def Header.writeRows (h : Header) (sample : (x y c : Nat) → Nat) (p : Pass) : (more r : Nat) → (out : ByteArray) → ByteArray
  | 0, _, out => out
  | more + 1, r, out =>
    h.writeRows sample p more (r + 1) (pushAll (packed h.bitDepth (h.sampleOf sample p r)) (h.reduced p).rowBytes 0 out)

/-- The scanlines of some passes. -/
def Header.writePasses (h : Header) (sample : (x y c : Nat) → Nat) : List Pass → (out : ByteArray) → ByteArray
  | [], out => out
  | p :: rest, out => h.writePasses sample rest (h.writeRows sample p (h.reduced p).rows 0 out)

/-- The scanlines of an image, by the samples of its pixels. -/
def Header.scanlines (h : Header) (sample : (x y c : Nat) → Nat) : ByteArray := h.writePasses sample h.passes .empty

end Images.Png
