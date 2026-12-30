import Raster.Real.Format
import Raster.Space

/-!
# Pictures in memory

What a decoder gives and what is drawn on (spec 065 FR11): planes of pixels, "in left-to-right order, row by row from top to bottom, starting with 0
for the top left pixel" (HTML §8.11.1), with nothing between the rows. A `PixelFormat` says how the numbers of one pixel stand in its bytes, so the formats
of a canvas, of `ImageData`, of video frames and of engines are all values of one type, and nobody has to know which one a picture has to read it.

* `Bitmap` is one plane that can be drawn with and on: its colors are red, green and blue, or gray.
* `Picture` has several planes, which can have fewer samples than the picture has pixels, and says how luma and chroma are made of the colors.

Nothing here is rounded or converted: `Plane.value?` is the exact number that a sample stands for.
-/

namespace Raster

/-! ## Pixels -/

/-- What a number in a pixel is for. -/
inductive Channel where
  | red
  | green
  | blue
  | alpha
  /-- One number in the place of red, green and blue. -/
  | gray
  /-- What ITU-T H.273 calls Y, Cb and Cr. `Picture.matrix` says how they come from red, green and blue. -/
  | luma
  | blueChroma
  | redChroma
  | cyan
  | magenta
  | yellow
  | black
  /-- The place of a color in a palette. -/
  | index
  /-- Nothing. "The fourth element in each pixel is to be ignored, the image is always fully opaque." (WebCodecs §9.9) -/
  | unused
deriving Repr, DecidableEq, Inhabited

/-- How a number stands in some bits. -/
inductive Storage where
  /-- An unsigned number of so many bits, of which the largest one stands for 1: "unsigned normalized" (HTML §4.12.5.1). -/
  | unorm (bits : Nat)
  /-- An unsigned number whose range goes below 0 and above 1, which are at these two places. Skia has two such formats, `kBGR_101010x_XR_SkColorType` and
  `kBGRA_10101010_XR_SkColorType`. -/
  | extended (bits black white : Nat)
  /-- A number of IEEE 754's formats with 16 and with 32 bits. -/
  | float16
  | float32
deriving Repr, DecidableEq, Inhabited

namespace Storage

def bits : Storage → Nat
  | unorm bits => bits
  | extended bits _ _ => bits
  | float16 => 16
  | float32 => 32

/-- What some bits stand for. An infinity, and what is no number, is `none`. -/
def value? (s : Storage) (n : Nat) : Option Rat := match s with
  | unorm bits => some (n / (2 ^ bits - 1 : Nat))
  | extended _ black white => some (((n : Rat) - black) / ((white : Rat) - black))
  | float16 => (Real.binary16.ofBits n).map (·.toRat)
  | float32 => (Real.binary32.ofBits n).map (·.toRat)

/-- Whether it has bits, and they can stand for more than one number. -/
def isValid : Storage → Bool
  | unorm bits => 0 < bits
  | extended bits black white => 0 < bits && black ≠ white
  | float16 | float32 => true

end Storage

/-- A number in a pixel, and where it is: the pixel is one number, whose first byte is the lowest one, and `offset` the place of the lowest bit. -/
structure PixelFormat.Part where
  channel : Channel
  offset : Nat
  storage : Storage
deriving Repr, DecidableEq

/-- What stands in the bytes of a pixel. -/
structure PixelFormat where
  bytes : Nat
  parts : List PixelFormat.Part
deriving Repr, DecidableEq

namespace PixelFormat

/-- The bits of a part, of the number that a pixel is. -/
def Part.of (p : Part) (pixel : Nat) : Nat := pixel >>> p.offset % 2 ^ p.storage.bits

/-- Whether the bits of a part are all below those of another one. -/
def Part.isBefore (p q : Part) : Bool := p.offset + p.storage.bits ≤ q.offset

/-- Whether every part has bits, all of them inside of the pixel, and no two have one in common. -/
def isValid (f : PixelFormat) : Bool :=
  f.parts.all (fun p => p.storage.isValid && p.offset + p.storage.bits ≤ 8 * f.bytes) && f.parts.Pairwise fun p q => p.isBefore q || q.isBefore p

/-- The numbers of a pixel, one for each part. -/
def unpack (f : PixelFormat) (pixel : Nat) : List Nat := f.parts.map (·.of pixel)

/-- The number that has some numbers in its parts, each cut to the bits that are for it, and 0 everywhere else. -/
def together : List Part → List Nat → Nat
  | p :: parts, n :: numbers => (n % 2 ^ p.storage.bits) <<< p.offset ||| together parts numbers
  | _, _ => 0

/-- The pixel with some numbers, one for each part. -/
def pack (f : PixelFormat) (numbers : List Nat) : Nat := together f.parts numbers

/-- Whether some numbers can be those of a pixel. -/
def fits (f : PixelFormat) (numbers : List Nat) : Bool :=
  numbers.length = f.parts.length && (f.parts.zip numbers).all fun (p, n) => n < 2 ^ p.storage.bits

/-- Some numbers one after the other from the lowest bit on, in as many bytes as they need. -/
def packed (numbers : List (Channel × Storage)) : PixelFormat :=
  let (bits, parts) := numbers.foldl (init := (0, [])) fun (at_, parts) (channel, storage) =>
    (at_ + storage.bits, { channel, offset := at_, storage } :: parts)
  { bytes := (bits + 7) / 8, parts := parts.reverse }

/-- "The color components of each pixel must be stored in four sequential elements in the order of red, green, blue, and then alpha. Each element represents
the 8-bit unsigned normalized value for that component." (HTML §8.11.1) -/
def rgba8 : PixelFormat := packed [(.red, .unorm 8), (.green, .unorm 8), (.blue, .unorm 8), (.alpha, .unorm 8)]

/-- The same with a `Float16Array`: "Each element represents the value for that component." (HTML §8.11.1) A little-endian machine has the lower byte first. -/
def rgbaFloat16 : PixelFormat := packed [(.red, .float16), (.green, .float16), (.blue, .float16), (.alpha, .float16)]

/-- "This format is composed of a single plane, that encodes four components: Red, Green, Blue, and a padding value, present in this order." (WebCodecs §9.9) -/
def rgbx8 : PixelFormat := packed [(.red, .unorm 8), (.green, .unorm 8), (.blue, .unorm 8), (.unused, .unorm 8)]

/-- "This format is composed of a single plane, that encodes four components: Blue, Green, Red, and an alpha value, present in this order." (WebCodecs §9.9) -/
def bgra8 : PixelFormat := packed [(.blue, .unorm 8), (.green, .unorm 8), (.red, .unorm 8), (.alpha, .unorm 8)]

/-- "This format is composed of a single plane, that encodes four components: Blue, Green, Red, and a padding value, present in this order." (WebCodecs §9.9) -/
def bgrx8 : PixelFormat := packed [(.blue, .unorm 8), (.green, .unorm 8), (.red, .unorm 8), (.unused, .unorm 8)]

/-- Red, green, blue and alpha with 16 bits each, for images with more than 8 bits in a sample. -/
def rgba16 : PixelFormat := packed [(.red, .unorm 16), (.green, .unorm 16), (.blue, .unorm 16), (.alpha, .unorm 16)]

/-- One number of up to 16 bits: "Each sample in this format is 10 bits, encoded as a 16-bit integer in little-endian byte order." (WebCodecs §9.9) -/
def single (channel : Channel) (bits : Nat := 8) : PixelFormat := packed [(channel, .unorm bits)]

/-- The second plane of NV12: "Each element is composed of two Chroma samples, the U and V samples, in that order." (WebCodecs §9.9) -/
def chromaPair (bits : Nat := 8) : PixelFormat := packed [(.blueChroma, .unorm bits), (.redChroma, .unorm bits)]

/-! ### What is put into a pixel comes out of it -/

private theorem of_or (p : Part) (a b : Nat) : p.of (a ||| b) = p.of a ||| p.of b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Part.of, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or]
  by_cases h : i < p.storage.bits <;> simp [h]

private theorem of_own (p : Part) {n : Nat} (h : n < 2 ^ p.storage.bits) : p.of ((n % 2 ^ p.storage.bits) <<< p.offset) = n := by
  simp only [Part.of, Nat.shiftLeft_shiftRight, Nat.mod_eq_of_lt h]

private theorem of_other {p q : Part} (h : p.isBefore q || q.isBefore p) (n : Nat) : p.of ((n % 2 ^ q.storage.bits) <<< q.offset) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Part.of, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.zero_testBit]
  simp only [Part.isBefore, Bool.or_eq_true, decide_eq_true_eq] at h
  by_cases h1 : i < p.storage.bits
  · by_cases h2 : q.offset ≤ p.offset + i
    · simp [h1, h2, show ¬p.offset + i - q.offset < q.storage.bits by omega]
    · simp [h2]
  · simp [h1]

private theorem of_together {p : Part} {parts : List Part} (h : ∀ q ∈ parts, p.isBefore q || q.isBefore p) (numbers : List Nat) :
    p.of (together parts numbers) = 0 := by
  induction parts generalizing numbers with
  | nil => simp [together, Part.of]
  | cons q parts ih =>
    cases numbers with
    | nil => simp [together, Part.of]
    | cons n numbers =>
      rw [together, of_or, of_other (h q (by simp)), ih fun r hr => h r (by simp [hr])]
      rfl

private theorem map_of_together {parts : List Part} (hp : parts.Pairwise fun p q => p.isBefore q || q.isBefore p) {numbers : List Nat}
    (hl : numbers.length = parts.length) (hn : ∀ x ∈ parts.zip numbers, x.2 < 2 ^ x.1.storage.bits) :
    parts.map (·.of (together parts numbers)) = numbers := by
  induction parts generalizing numbers with
  | nil => exact (List.eq_nil_of_length_eq_zero hl).symm
  | cons p parts ih =>
    cases numbers with
    | nil => cases hl
    | cons n numbers =>
      obtain ⟨own, others⟩ := List.pairwise_cons.mp hp
      have tail := ih others (by simpa using hl) fun x hx => hn x (by simp [hx])
      rw [together, List.map_cons, of_or, of_own p (hn (p, n) (by simp)), of_together own, Nat.or_zero]
      congr 1
      refine Eq.trans (List.map_congr_left fun q hq => ?_) tail
      have := own q hq
      rw [of_or, of_other (by rwa [Bool.or_comm] at this), Nat.zero_or]

/-- spec 065 FR11: the numbers that are put into a pixel are those that it has. -/
theorem unpack_pack {f : PixelFormat} (hf : f.isValid) {numbers : List Nat} (h : f.fits numbers) : f.unpack (f.pack numbers) = numbers := by
  simp only [isValid, fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf h
  exact map_of_together hf.2 h.1 h.2

private theorem together_lt {bits : Nat} {parts : List Part} (h : ∀ p ∈ parts, p.offset + p.storage.bits ≤ bits) (numbers : List Nat) :
    together parts numbers < 2 ^ bits := by
  induction parts generalizing numbers with
  | nil => simp [together, Nat.two_pow_pos]
  | cons p parts ih =>
    cases numbers with
    | nil => simp [together, Nat.two_pow_pos]
    | cons n numbers =>
      refine Nat.or_lt_two_pow ?_ (ih (fun q hq => h q (by simp [hq])) numbers)
      have : n % 2 ^ p.storage.bits < 2 ^ p.storage.bits := Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [Nat.shiftLeft_eq]
      calc _ < 2 ^ p.storage.bits * 2 ^ p.offset := Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
        _ = 2 ^ (p.offset + p.storage.bits) := by rw [← Nat.pow_add, Nat.add_comm]
        _ ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) (h p (by simp))

/-- A pixel is a number of as many bytes as its format says. -/
theorem pack_lt {f : PixelFormat} (hf : f.isValid) (numbers : List Nat) : f.pack numbers < 256 ^ f.bytes := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  have := together_lt (fun p hp => (hf.1 p hp).2) numbers
  rwa [Nat.pow_mul] at this

end PixelFormat

/-! ## Planes -/

/-- Pixels of one format, row by row from the top, each from left to right, with nothing between them. -/
structure Plane where
  width : Nat
  height : Nat
  format : PixelFormat
  bytes : ByteArray
  size_eq : bytes.size = width * height * format.bytes
deriving Repr, DecidableEq

namespace Plane

instance : Inhabited Plane := ⟨⟨0, 0, ⟨0, []⟩, .empty, rfl⟩⟩

/-- The plane that some bytes are; `none` if they are too few or too many. -/
def of? (width height : Nat) (format : PixelFormat) (bytes : ByteArray) : Option Plane :=
  if size_eq : bytes.size = width * height * format.bytes then some { width, height, format, bytes, size_eq } else none

/-- The number that a pixel is, by its column and its row; `none` outside of the plane. -/
def pixel? (p : Plane) (x y : Nat) : Option Nat :=
  if x < p.width ∧ y < p.height then some (littleEndian p.bytes ((y * p.width + x) * p.format.bytes) p.format.bytes) else none

/-- Its numbers, one for each part of the format. -/
def numbers? (p : Plane) (x y : Nat) : Option (List Nat) := (p.pixel? x y).map p.format.unpack

/-- The bits of a channel of a pixel; `none` outside of the plane, and for a channel that its format does not have. -/
def sample? (p : Plane) (x y : Nat) (channel : Channel) : Option Nat := do
  let pixel ← p.pixel? x y
  let part ← p.format.parts.find? (·.channel = channel)
  return part.of pixel

/-- What they stand for. -/
def value? (p : Plane) (x y : Nat) (channel : Channel) : Option Rat := do
  let pixel ← p.pixel? x y
  let part ← p.format.parts.find? (·.channel = channel)
  part.storage.value? (part.of pixel)

/-- Some bytes behind each other, as many as `count`, each time the same number of them. -/
def rows (count bytes : Nat) (number : Nat → Nat) : ByteArray := count.fold (init := .empty) fun i _ out => littleEndianBytes out bytes (number i)

theorem size_rows (count bytes : Nat) (number : Nat → Nat) : (rows count bytes number).size = count * bytes := by
  induction count with
  | zero => simp [rows]
  | succ count ih =>
    rw [rows, Nat.fold_succ, size_littleEndianBytes, ← rows, ih, Nat.succ_mul]

/-- A number in the first part of some bytes is one of these bytes. -/
theorem littleEndian_append_left {a : ByteArray} (b : ByteArray) {i count : Nat} (h : i + count ≤ a.size) :
    littleEndian (a ++ b) i count = littleEndian a i count := by
  induction count generalizing i with
  | zero => rfl
  | succ count ih =>
    rw [littleEndian, littleEndian, ih (by omega), getElem!_pos (a ++ b) i (by rw [ByteArray.size_append]; omega), getElem!_pos a i (by omega),
      ByteArray.getElem_append_left (by omega)]

theorem littleEndian_rows {count bytes : Nat} {number : Nat → Nat} (small : ∀ i, number i < 256 ^ bytes) {i : Nat} (h : i < count) :
    littleEndian (rows count bytes number) (i * bytes) bytes = number i := by
  induction count with
  | zero => omega
  | succ count ih =>
    have all : rows (count + 1) bytes number = rows count bytes number ++ littleEndianBytes .empty bytes (number count) := by
      rw [rows, Nat.fold_succ, ← rows, littleEndianBytes_eq]
    rw [all]
    by_cases hi : i < count
    · rw [littleEndian_append_left _ (by rw [size_rows, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi), ih hi]
    · obtain rfl : i = count := by omega
      have := littleEndian_append (small i) (rows i bytes number) .empty
      rwa [size_rows, ByteArray.append_empty] at this

/-- The plane whose pixels have these numbers, one for each part of the format. -/
def build (width height : Nat) (format : PixelFormat) (numbers : (x y : Nat) → List Nat) : Plane where
  width
  height
  format
  bytes := rows (width * height) format.bytes fun i => format.pack (numbers (i % width) (i / width))
  size_eq := size_rows ..

/-- A plane has the pixels that it is built from, each in its column and its row, and none besides. -/
theorem pixel_of_build {format : PixelFormat} (hf : format.isValid) (width height : Nat) (numbers : (x y : Nat) → List Nat) (x y : Nat) :
    (build width height format numbers).pixel? x y = if x < width ∧ y < height then some (format.pack (numbers x y)) else none := by
  show (if x < width ∧ y < height then some (littleEndian (rows (width * height) format.bytes _) ((y * width + x) * format.bytes) format.bytes) else none) = _
  by_cases h : x < width ∧ y < height
  · rw [ite_eq_left h, ite_eq_left h]
    have hi : y * width + x < width * height := by
      calc _ < y * width + width := Nat.add_lt_add_left h.1 _
        _ = (y + 1) * width := by rw [Nat.succ_mul]
        _ ≤ height * width := Nat.mul_le_mul_right _ h.2
        _ = width * height := Nat.mul_comm ..
    rw [littleEndian_rows (fun i => PixelFormat.pack_lt hf _) hi, Nat.mul_comm y width, Nat.mul_add_mod, Nat.mod_eq_of_lt h.1,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt h.1, Nat.add_zero]
  · rw [ite_eq_right h, ite_eq_right h]

/-- spec 065 FR11: a plane has the numbers that it is built from, in their column and their row, and none besides. -/
theorem numbers_of_build {format : PixelFormat} (hf : format.isValid) (width height : Nat) {numbers : (x y : Nat) → List Nat} {x y : Nat}
    (h : format.fits (numbers x y)) :
    (build width height format numbers).numbers? x y = if x < width ∧ y < height then some (numbers x y) else none := by
  rw [numbers?, pixel_of_build hf]
  split
  · exact congrArg some (PixelFormat.unpack_pack hf h)
  · rfl

end Plane

/-! ## What can be drawn -/

/-- What becomes of the color of a pixel that is not opaque. -/
inductive AlphaStorage where
  /-- There is no alpha: every pixel is opaque, also where the format has a part for it. -/
  | none
  /-- "Under non-premultiplied alpha, the red, green, and blue components of a pixel represent that pixel's color, and its alpha component represents that
  pixel's opacity." (HTML §4.12.5.7) `ImageData` and the formats of images have it. -/
  | straight
  /-- "Under premultiplied alpha, however, the red, green, and blue components of a pixel represent the amounts of color that the pixel adds to the image, and
  its alpha component represents the amount that the pixel obscures whatever is behind it." (HTML §4.12.5.7) A canvas has it. -/
  | premultiplied
deriving Repr, DecidableEq, Inhabited

/-- A plane with colors that can be drawn as they are, or be drawn on. -/
structure Bitmap where
  plane : Plane
  alpha : AlphaStorage
  space : Space
deriving Repr, DecidableEq

/-! ## What is decoded -/

/-- One of the planes of a picture, and where its samples are. "Sub-sampling can be horizontal, vertical or both, and has a factor, that is the number of
final pixels in the image that are derived from a sub-sampled sample." (WebCodecs §9.9) -/
structure SampledPlane where
  plane : Plane
  /-- This factor, across and down: 2 and 2 for the chroma of 4:2:0. In a JPEG file it can be 4/3, too. -/
  across : Rat := 1
  down : Rat := 1
  /-- Where the center of the first sample is, from that of the first pixel on, in pixels to the right and down. `none` if nobody says it. -/
  first : Option (Rat × Rat) := some (0, 0)
deriving Repr, DecidableEq

/-- A part of a picture, in its pixels. -/
structure Crop where
  left : Nat
  top : Nat
  width : Nat
  height : Nat
deriving Repr, DecidableEq, Inhabited

/-- Which way up a picture is shown: "rotating clockwise by rotation degrees, flipping horizontally if flip is true" (WebCodecs §9.4.8), in this order. With
the eight of them a rectangle can be laid on itself or on its side in every way, so what Exif, AVIF and JPEG XL say of it is one of these. -/
structure Orientation where
  /-- How many quarters of a turn, clockwise. -/
  quarters : Fin 4 := 0
  isFlipped : Bool := false
deriving Repr, DecidableEq, Inhabited

namespace Orientation

/-- The width and the height as something is shown: the other way round after one quarter of a turn or three. -/
def size (o : Orientation) (width height : Nat) : Nat × Nat := match o.quarters with
  | 0 | 2 => (width, height)
  | 1 | 3 => (height, width)

/-- Which pixel of a rectangle with this width and height is shown in a column and a row. The flip comes last, so it is undone first. -/
def place (o : Orientation) (width height x y : Nat) : Nat × Nat :=
  let x := if o.isFlipped then (o.size width height).1 - 1 - x else x
  match o.quarters with
  | 0 => (x, y)
  | 1 => (y, height - 1 - x)
  | 2 => (width - 1 - x, height - 1 - y)
  | 3 => (width - 1 - y, x)

/-- Where a pixel is shown. -/
def shownAt (o : Orientation) (width height x y : Nat) : Nat × Nat :=
  let (u, v) := match o.quarters with
    | 0 => (x, y)
    | 1 => (height - 1 - y, x)
    | 2 => (width - 1 - x, height - 1 - y)
    | 3 => (y, width - 1 - x)
  (if o.isFlipped then (o.size width height).1 - 1 - u else u, v)

/-- spec 065 FR11: what is shown is a pixel of the rectangle, and it is shown only there. -/
theorem shownAt_place (o : Orientation) {width height x y : Nat} (hx : x < (o.size width height).1) (hy : y < (o.size width height).2) :
    (o.place width height x y).1 < width ∧ (o.place width height x y).2 < height ∧
      o.shownAt width height (o.place width height x y).1 (o.place width height x y).2 = (x, y) := by
  obtain ⟨quarters, isFlipped⟩ := o
  match quarters, isFlipped with
  | 0, false | 0, true | 1, false | 1, true | 2, false | 2, true | 3, false | 3, true =>
    simp [place, shownAt, size] at hx hy ⊢
    omega

/-- spec 065 FR11: every pixel of the rectangle is shown. -/
theorem place_shownAt (o : Orientation) {width height x y : Nat} (hx : x < width) (hy : y < height) :
    (o.shownAt width height x y).1 < (o.size width height).1 ∧ (o.shownAt width height x y).2 < (o.size width height).2 ∧
      o.place width height (o.shownAt width height x y).1 (o.shownAt width height x y).2 = (x, y) := by
  obtain ⟨quarters, isFlipped⟩ := o
  match quarters, isFlipped with
  | 0, false | 0, true | 1, false | 1, true | 2, false | 2, true | 3, false | 3, true =>
    simp [place, shownAt, size]
    omega

end Orientation

/-- What a decoder of images or of videos gives: the samples as they were coded. A channel is in one plane only. -/
structure Picture where
  width : Nat
  height : Nat
  planes : List SampledPlane
  alpha : AlphaStorage
  /-- What red, green and blue mean, also where the planes have luma and chroma. -/
  space : Space
  /-- How luma and chroma come from red, green and blue: the number of ITU-T H.273, 8.3. With 0 there is no luma, and the planes have the colors
  themselves. -/
  matrix : Nat := 0
  /-- Whether the samples of the colors use all their values. If not, the ends of the range are below black and above white, as H.273, 8.3 says. `none` if nobody
  says it. Alpha always uses all of them. -/
  isFull : Option Bool := some true
  /-- The part that is shown, where that is not all of it. -/
  shown? : Option Crop := none
  /-- How that part is laid down. The samples are as they were coded, for a plane with fewer of them could not be turned: its last column can be for one pixel. -/
  orientation : Orientation := {}
  /-- How large the picture is meant to be on the page, where a file says it: that is another shape than its own when its pixels are no squares. It is a
  width and a height after the turn, "the visible rectangle, rotating clockwise by rotation degrees, flipping horizontally if flip is true, and scaling to the
  display size" (WebCodecs §9.4.8). -/
  display? : Option (Nat × Nat) := none
  mastering? : Option Mastering := none
  light? : Option LightLevel := none
deriving Repr, DecidableEq

namespace Picture

/-- How many samples there are for so many pixels, by the factor: "a number of samples equal to the result of the division of codedWidth by 2, rounded up to
the nearest integer" (WebCodecs §9.9). -/
def samples (pixels : Nat) (factor : Rat) : Nat := (pixels / factor).ceil.toNat

/-- The channels of all planes, but for what is not used. -/
def channels (p : Picture) : List Channel := p.planes.flatMap fun own => (own.plane.format.parts.map (·.channel)).filter (· ≠ .unused)

/-- Whether every plane has the size that the picture asks for, no channel is there twice, luma has a matrix, and what is shown is a part of the picture. -/
def isValid (p : Picture) : Bool :=
  p.planes.all (fun own => own.plane.format.isValid && 0 < own.across && 0 < own.down &&
    own.plane.width = samples p.width own.across && own.plane.height = samples p.height own.down) &&
  p.channels.Nodup && (p.matrix ≠ 0 || !p.channels.contains .luma) && p.shown?.all fun part => part.left + part.width ≤ p.width && part.top + part.height ≤ p.height

/-- The sample of a channel that is for a pixel: "If a VideoFrame is in I420 format, then the very first component of the second plane (the U plane) corresponds
to four pixels, that are the pixels in the top-left corner of the image." (WebCodecs §9.9) An engine can draw it smoother, with samples around it. -/
def value? (p : Picture) (x y : Nat) (channel : Channel) : Option Rat := do
  let own ← p.planes.find? fun own => own.plane.format.parts.any (·.channel = channel)
  own.plane.value? (x / own.across).floor.toNat (y / own.down).floor.toNat channel

/-- The part that is shown. -/
def shown (p : Picture) : Crop := p.shown?.getD ⟨0, 0, p.width, p.height⟩

/-- How wide and how high the picture is as it is shown. -/
def size (p : Picture) : Nat × Nat := p.orientation.size p.shown.width p.shown.height

/-- Which of its pixels is shown in a column and a row; `none` outside of what is shown. -/
def place? (p : Picture) (x y : Nat) : Option (Nat × Nat) :=
  if x < p.size.1 ∧ y < p.size.2 then
    let (column, row) := p.orientation.place p.shown.width p.shown.height x y
    some (p.shown.left + column, p.shown.top + row)
  else none

end Picture

/-- A bitmap is a picture with one plane. -/
def Bitmap.picture (b : Bitmap) : Picture :=
  { width := b.plane.width, height := b.plane.height, planes := [{ plane := b.plane }], alpha := b.alpha, space := b.space }

/-! ## The formats of video frames -/

/-- A plane that a format asks for: what its samples are, and for how many pixels one is, across and down. -/
abbrev PlaneFormat := PixelFormat × Rat × Rat

/-- What a format with a plane for each channel is: "one plane of Luma and two planes of Chroma, denoted Y, U and V, and present in this order", and for some
"one plane of Alpha values" behind them (WebCodecs §9.9). -/
def planar (bits : Nat) (across down : Rat) (hasAlpha : Bool) : List PlaneFormat :=
  [(.single .luma bits, 1, 1), (.single .blueChroma bits, across, down), (.single .redChroma bits, across, down)] ++
  if hasAlpha then [(.single .alpha bits, 1, 1)] else []

/-- The planes of each `VideoPixelFormat`, in their order (WebCodecs §9.9). -/
def videoFormats : List (String × List PlaneFormat) :=
  -- I420: "The U and V planes are sub-sampled horizontally and vertically by a factor of 2 compared to the Y plane." I422: they are "sub-sampled horizontally by
  -- a factor of 2 compared to the Y plane, and not sub-sampled vertically". I444: "This format does not use sub-sampling."
  ([("I420", (2 : Rat), (2 : Rat)), ("I422", 2, 1), ("I444", 1, 1)].flatMap fun (name, across, down) =>
    [("", 8, false), ("P10", 10, false), ("P12", 12, false), ("A", 8, true), ("AP10", 10, true), ("AP12", 12, true)].map fun (kind, bits, hasAlpha) =>
      (name ++ kind, planar bits across down hasAlpha)) ++
  -- "The UV plane is composed of interleaved U and V values"
  [("NV12", [(.single .luma, 1, 1), (.chromaPair, 2, 2)]),
   ("RGBA", [(.rgba8, 1, 1)]), ("RGBX", [(.rgbx8, 1, 1)]), ("BGRA", [(.bgra8, 1, 1)]), ("BGRX", [(.bgrx8, 1, 1)])]

end Raster
