import Pdf.Fax.Decode
import Pdf.Jbig2.Bitmap
import Pdf.Jbig2.Huffman
import Pdf.Jbig2.Template

/-!
# Regions pixel by pixel (ITU-T T.88, 6.2 and 6.3)

A pixel is decoded in the context of the pixels around it that are known already, and where a picture is refined of those of that one, too.
`Region` says what such a region is made of, for whoever decodes it and for whoever encodes it: both go the same way over the pixels and
differ only in what they do with a context (`Ways`).
-/

namespace Pdf.Jbig2

/-- What a pixel is asked for, in its context: the decoder answers with the next decision, and the encoder writes the one that it knows. -/
structure Ways (m : Type → Type) where
  /-- Whether a row is typical, in the row with this number. -/
  row : (y context : Nat) → m Bool
  pixel : (x y context : Nat) → m Bool
  /-- So many pixels are about to come. -/
  spend : Nat → m Unit

def decoding (label : Label) : Ways Reader where
  row _ context := decision (label.base + context)
  pixel _ _ context := decision (label.base + context)
  spend := spend

/-- The pixel at a place from another one, in a picture whose rows up to there are known: 0 outside of it (6.2.5.2). -/
def around (width : Nat) (pixels : ByteArray) (x y : Nat) (place : Int × Int) : Nat :=
  let column := (x : Int) + place.1
  let row := (y : Int) + place.2
  if 0 ≤ column && column < width && 0 ≤ row then (pixels[row.toNat * width + column.toNat]?.getD 0).toNat else 0

/-- The values of some pixels as one number, the first one the highest (6.2.5.7, step 3 d; 6.3.5.6, step 3 c). -/
def gathered (width : Nat) (pixels : ByteArray) (x y : Nat) (places : List (Int × Int)) (before : Nat := 0) : Nat :=
  places.foldl (init := before) fun context place => 2 * context + around width pixels x y place

/-! ## Generic regions (6.2) -/

/-- What a generic region is made of (table 2), but for its size. -/
structure Generic where
  template : Nat := 0
  isExtended : Bool := false
  /-- Whether a value in front of each row says that it is as the one above it. -/
  isTypical : Bool := false
  /-- Where the adaptive pixels are. -/
  adaptive : List (Int × Int) := nominal template isExtended
  /-- Pixels that are 0 and not coded, where this has 1. -/
  skip : Option Bitmap := none
deriving Inhabited

/-- One row of a generic region behind those that are known, from the column `x` on. -/
def genericRow {m : Type → Type} [Monad m] (ways : Ways m) (width y : Nat) (places : List (Int × Int)) (skip : Option Bitmap) :
    (count x : Nat) → ByteArray → m ByteArray
  | 0, _, pixels => return pixels
  | count + 1, x, pixels => do
    let isSkipped := match skip with | some skip => skip.pixelAt x y == 1 | none => false
    let own ← if isSkipped then pure false else ways.pixel x y (gathered width pixels x y places)
    genericRow ways width y places skip count (x + 1) (pixels.push (if own then 1 else 0))

/-- The rows of a generic region from one on (6.2.5.7). A row above the first one is all 0 (6.2.5.2). -/
def genericRows {m : Type → Type} [Monad m] (ways : Ways m) (width : Nat) (g : Generic) (places : List (Int × Int)) :
    (count y : Nat) → (isLikeAbove : Bool) → ByteArray → m ByteArray
  | 0, _, _, pixels => return pixels
  | count + 1, y, isLikeAbove, pixels => do
    let isLikeAbove ← if g.isTypical then (isLikeAbove != ·) <$> ways.row y (typicalOf g.template) else pure false
    let pixels ←
      if isLikeAbove then pure (width.fold (init := pixels) fun x _ pixels => pixels.push (around width pixels x y (0, -1)).toUInt8)
      else genericRow ways width y places g.skip width 0 pixels
    genericRows ways width g places count (y + 1) isLikeAbove pixels

/-- A generic region (6.2.5). Its adaptive pixels are known where it needs them (6.2.5.4). -/
def generic {m : Type → Type} [Monad m] (ways : Ways m) (width height : Nat) (g : Generic) : m Bitmap := do
  ways.spend (width * height + height)
  let places := placed (templateOf g.template g.isExtended) g.adaptive
  return { width, height, pixels := ← genericRows ways width g places height 0 false .empty }

/-- A generic region by the arithmetic coder. -/
def readGeneric (width height : Nat) (g : Generic) : Reader Bitmap := do
  if g.adaptive.length ≠ adaptiveCount g.template g.isExtended || !g.adaptive.all isKnown then refuse "6.2.5.4"
  generic (decoding .generic) width height g

/-! ## MMR (6.2.6) -/

/-- A picture of a T.6 coder in the bytes from the reader on up to `last`: 1 is black. Its end has to be there where nobody has said how
long it is, and otherwise it can be. The reader is behind the last byte of it then. -/
def readMmr (width height last : Nat) (needsEnd : Bool) : Reader Bitmap := do
  align
  let s ← get
  let first := s.pos / 8
  spend (width * height + height)
  if width = 0 || height = 0 then return { width, height, pixels := .empty }
  let place (fault : Fault) : Stop := .wrong { fault with place := first + fault.place }
  let data := s.data.extract first last
  let next : Nat × Array Nat × ByteArray → Except Stop (Nat × Array Nat × ByteArray) := fun (pos, above, rows) =>
    match Fax.line data width true false above (16 * data.size + 16) pos (-1) 0 #[] none with
    | .ok (changes, pos, _) => .ok (pos, changes, rows ++ Fax.bytesOf { columns := width, blackIs1 := true } changes)
    | .error fault => .error (place fault)
  let (pos, _, rows) ← height.foldM (init := (0, #[], ByteArray.empty)) fun _ _ now => (next now : Except Stop _)
  -- The word for the end is that of T.6, two ends of a line.
  let behind := (Fax.endOfLine? data false pos).bind (Fax.endOfLine? data false)
  if needsEnd && behind.isNone then throw (place ⟨pos / 8, .dataEnd⟩)
  modify fun s => { s with pos := 8 * first + behind.getD pos }
  align
  return .ofRows width height rows

/-! ## Refinement (6.3) -/

/-- What a refinement is made of (table 6), but for its size. -/
structure Refinement where
  template : Nat := 0
  isTypical : Bool := false
  adaptive : List (Int × Int) := if template = 0 then nominalRefinement else []
  reference : Bitmap
  /-- Where its first pixel is from that of the picture that is decoded. -/
  dx : Int := 0
  dy : Int := 0
deriving Inhabited

/-- What the picture that is refined foretells of a pixel: the value of the nine around it, where they have one (6.3.5.6, step 3 d). -/
def Refinement.foretold? (r : Refinement) (x y : Int) : Option UInt8 :=
  let own := r.reference.pixelAt x y
  let isSame := [-1, 0, 1].all fun dy => [-1, 0, 1].all fun dx => r.reference.pixelAt (x + dx) (y + dy) = own
  if isSame then some own else none

/-- One row of a refinement (6.3.5.6, steps 3 c and 3 d). -/
def refinementRow {m : Type → Type} [Monad m] (ways : Ways m) (width y : Nat) (own others : List (Int × Int)) (r : Refinement)
    (isTypical : Bool) : (count x : Nat) → ByteArray → m ByteArray
  | 0, _, pixels => return pixels
  | count + 1, x, pixels => do
    let there := ((x : Int) - r.dx, (y : Int) - r.dy)
    let pixel ← match if isTypical then r.foretold? there.1 there.2 else none with
      | some value => pure value
      | none =>
        let before := gathered width pixels x y own
        let context := others.foldl (init := before) fun context (dx, dy) =>
          2 * context + (r.reference.pixelAt (there.1 + dx) (there.2 + dy)).toNat
        pure (if ← ways.pixel x y context then 1 else 0)
    refinementRow ways width y own others r isTypical count (x + 1) (pixels.push pixel)

def refinementRows {m : Type → Type} [Monad m] (ways : Ways m) (width : Nat) (own others : List (Int × Int)) (r : Refinement) :
    (count y : Nat) → (isTypical : Bool) → ByteArray → m ByteArray
  | 0, _, _, pixels => return pixels
  | count + 1, y, isTypical, pixels => do
    let isTypical ← if r.isTypical then (isTypical != ·) <$> ways.row y (typicalRefinementOf r.template) else pure false
    let pixels ← refinementRow ways width y own others r isTypical width 0 pixels
    refinementRows ways width own others r count (y + 1) isTypical pixels

/-- A picture that refines another one (6.3.5). -/
def refinement {m : Type → Type} [Monad m] (ways : Ways m) (width height : Nat) (r : Refinement) : m Bitmap := do
  ways.spend (width * height + height)
  let (own, others) := refinementOf r.template
  return { width, height, pixels := ← refinementRows ways width (placed own r.adaptive) (placed others r.adaptive) r height 0 false .empty }

/-- A refinement by the arithmetic coder. The first adaptive pixel is one of the picture itself, and the other one can be anywhere in the
picture that is refined (6.3.5.3). -/
def readRefinement (width height : Nat) (r : Refinement) : Reader Bitmap := do
  if r.template = 0 && (r.adaptive.length ≠ 2 || !(r.adaptive.take 1).all isKnown) then refuse "6.3.5.3"
  refinement (decoding .refinement) width height r

end Pdf.Jbig2
