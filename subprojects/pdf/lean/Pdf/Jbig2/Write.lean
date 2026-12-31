import Pdf.Fax.Encode
import Pdf.Jbig2.Encode
import Pdf.Jbig2.Page

/-!
# Writing JBIG2 (ITU-T T.88, clauses 6, 7 and 9)

What is written here goes the ways that the decoder goes, over the same pixels in the same order, and writes the decisions that it knows
(9, "essentially the inverse"). Numbers and symbols are written by the arithmetic coder, in the forms of annex A.
-/

namespace Pdf.Jbig2

namespace Encode

abbrev Writer := StateM Coder

def write (label : Label) (context : Nat) (isOne : Bool) : Writer Unit := modify fun coder => decision coder (label.base + context) isOne

/-- The way over a picture that is known: every pixel is what it has there. Whether a row is typical is asked of the picture, too: a generic
one is when it is as the row above it, and a refinement when every pixel that is foretold is as foretold. The value that is written is
whether that has changed (6.2.5.7, step 3 b; 6.3.5.6, step 3 b). -/
def knowing (label : Label) (picture : Bitmap) (isTypical : Nat → Bool) : Ways Writer where
  row y context := do
    let isOther := isTypical y != (y ≠ 0 && isTypical (y - 1))
    write label context isOther
    return isOther
  pixel x y context := do
    let own := picture.pixelAt x y = 1
    write label context own
    return own
  spend _ := pure ()

def writeGeneric (picture : Bitmap) (g : Generic) : Writer Unit := do
  let isTypical (y : Nat) : Bool := (List.range picture.width).all fun x => picture.pixelAt x y = picture.pixelAt x (y - 1 : Int)
  let _ ← generic (knowing .generic picture isTypical) picture.width picture.height g

def writeRefinement (picture : Bitmap) (r : Refinement) : Writer Unit := do
  let isTypical (y : Nat) : Bool := (List.range picture.width).all fun x =>
    (r.foretold? (x - r.dx) (y - r.dy)).all (· = picture.pixelAt x y)
  let _ ← refinement (knowing .refinement picture isTypical) picture.width picture.height r

/-- Some bits of a number, each in the context of those before it (A.2), and the context behind them. -/
def writeDigits (label : Label) : (count value before : Nat) → Writer Nat
  | 0, _, before => return before
  | count + 1, value, before => do
    let own := value.testBit count
    write label before own
    let next := 2 * before + if own then 1 else 0
    writeDigits label count value (if before < 256 then next else next % 512 ||| 256)

/-- A number, or `none` (table A.1): its sign, a 1 for each range that it is behind, a 0 but for the last one, and the number in its
range. -/
def writeInteger (label : Label) (value : Option Int) : Writer Unit := do
  let size := (value.map Int.natAbs).getD 0
  let i := (Gen.integers.takeWhile fun (least, _) => least ≤ size).length - 1
  let (least, count) := Gen.integers[i]?.getD (0, 0)
  let before ← writeDigits label 1 (if value.all (· < 0) then 1 else 0) 1
  let before ← writeDigits label i (2 ^ i - 1) before
  let before ← if i + 1 < Gen.integers.length then writeDigits label 1 0 before else pure before
  let _ ← writeDigits label count (size - least) before

/-- The number of a symbol (A.3). -/
def writeSymbolNumber (length value : Nat) : Writer Unit := do
  let _ ← length.foldM (init := 1) fun i _ before => do
    let own := value.testBit (length - 1 - i)
    write .symbol before own
    return 2 * before + if own then 1 else 0

/-- What some writer writes with new contexts, as the end of a segment has it (E.2, Figures E.1 and E.2): every decision, and then what is
left in the coder. -/
def output (symbolBits : Nat) (writer : Writer Unit) : ByteArray := finish (writer.run (start (newContexts symbolBits))).2

/-- A symbol dictionary whose symbols are coded one by one, all of the same way, and all handed on, but for those before them that others
have handed to it (6.5.5, 6.5.10). They are in the order of their heights. -/
def writeSymbols (symbols : List Bitmap) (g : Generic) (before : Nat := 0) : Writer Unit := do
  let heights := (symbols.map (·.height)).eraseDups
  let _ ← heights.foldlM (init := 0) fun (last height : Nat) => do
    writeInteger .classHeight (some ((height : Int) - last))
    let _ ← (symbols.filter (·.height = height)).foldlM (init := 0) fun (last : Nat) own => do
      writeInteger .width (some ((own.width : Int) - last))
      writeGeneric own g
      return own.width
    writeInteger .width none
    return height
  writeInteger .export (some before)
  writeInteger .export (some symbols.length)

/-- A symbol in a line of text: how far it is from the one before it, where it is in its strip, its number, and a picture that refines it,
with the offsets of that one (6.4.5, 6.4.11). -/
structure Instance where
  distance : Int
  inStrip : Nat := 0
  symbol : Nat
  refined : Option (Bitmap × Int × Int) := none
deriving Inhabited

/-- A text region by its strips, each with how many strips it is from the one before it (6.4.5). -/
def writeText (t : Text) (symbols : Array Bitmap) (strips : List (Int × List Instance)) : Writer Unit := do
  writeInteger .stripT (some 0)
  for (down, instances) in strips do
    writeInteger .stripT (some down)
    for (own, i) in instances.zipIdx do
      writeInteger (if i = 0 then .firstS else .nextS) (some own.distance)
      if t.stripBits ≠ 0 then writeInteger .instanceT (some own.inStrip)
      writeSymbolNumber t.symbolBits own.symbol
      if t.isRefining then
        writeInteger .isRefined (some (if own.refined.isSome then 1 else 0))
        if let some (picture, x, y) := own.refined then
          let reference := symbols[own.symbol]?.getD default
          let (width, height) := ((picture.width : Int) - reference.width, (picture.height : Int) - reference.height)
          for (label, value) in [(Label.refinedWidth, width), (.refinedHeight, height), (.refinedX, x), (.refinedY, y)] do
            writeInteger label (some value)
          let (dx, dy) := (width / 2 + x, height / 2 + y)
          writeRefinement picture { template := t.template, adaptive := t.adaptive, reference, dx, dy }
    writeInteger .nextS none

/-! ## Words (annex B) -/

/-- The bits of a number, the highest one first. -/
def bitsOf (count value : Nat) : List Bool := (List.range count).map fun i => value.testBit (count - 1 - i)

/-- Bits as bytes, with zeros behind them. -/
def packed (own : List Bool) : List UInt8 :=
  let bits := own.toArray
  (List.range ((bits.size + 7) / 8)).map fun i =>
    ((List.range 8).foldl (init := 0) fun byte k => 2 * byte + if bits[8 * i + k]?.getD false then 1 else 0).toUInt8

/-- A number, or none, by the lines of a table (B.4): the word of the line that has it, and how far it is from where that line begins. -/
def wordOf (lines : List Gen.Line) (value : Option Int) : List Bool :=
  let offset? (line : Gen.Line) : Option Int := match line.kind, value with
    | .none, none => some 0
    | .lower, some value => if value ≤ line.least then some (line.least - value) else none
    | .upper, some value => if line.least ≤ value then some (value - line.least) else none
    | .range, some value => if line.least ≤ value && value < line.least + 2 ^ line.rangeLength then some (value - line.least) else none
    | _, _ => none
  let found := (lines.zip (wordsOf (lines.map (·.wordLength)))).findSome? fun (line, word) => do
    return bitsOf line.wordLength (← word) ++ bitsOf line.rangeLength (← offset? line).toNat
  found.getD []

/-- A number as bytes, the highest one first. -/
def number (size value : Nat) : List UInt8 := (List.range size).map fun i => (value / 256 ^ (size - 1 - i)).toUInt8

/-- One that can be below 0, in four bytes. -/
def signed (value : Int) : List UInt8 := number 4 (value % 2 ^ 32).toNat

/-- A table as a segment has it (B.2): its lines with the numbers one behind the other, and then those for what is below, above and none. -/
def tableSegment (lines : List Gen.Line) : List UInt8 :=
  let size (all : List Nat) : Nat := (all.foldl max 1).log2 + 1
  let least (kind : Gen.Kind) : Int := ((lines.find? (·.kind = kind)).map (·.least)).getD 0
  let wordBits := size (lines.map (·.wordLength))
  let rangeBits := size ((lines.filter (·.kind = .range)).map (·.rangeLength))
  let hasNone := lines.any (·.kind = .none)
  number 1 ((if hasNone then 1 else 0) + 2 * (wordBits - 1) + 16 * (rangeBits - 1)) ++ signed (least .range) ++ signed (least .upper) ++
    packed (lines.flatMap fun line =>
      bitsOf wordBits line.wordLength ++ if line.kind = .range then bitsOf rangeBits line.rangeLength else [])

/-! ## Segments (7.2) -/

/-- A segment with its header: the number, the type, the page, the segments that it names, and its data (7.2.1). Whatever it names stays for
others, and so does the segment. -/
def segment (own type page : Nat) (others : List Nat) (data : List UInt8) : List UInt8 :=
  let count := others.length
  let flags := if count ≤ 4 then number 1 (count * 32 + 2 ^ (count + 1) - 1)
    else number 4 (7 * 2 ^ 29 + count) ++ (List.range (count / 8 + 1)).map fun i => (2 ^ min 8 (count + 1 - 8 * i) - 1).toUInt8
  number 4 own ++ number 1 (type + if page < 256 then 0 else 64) ++ flags ++ others.flatMap (number (numberSize own)) ++
    number (if page < 256 then 1 else 4) page ++ number 4 data.length ++ data

/-- Where a region is, and how it is drawn (7.4.1). -/
def info (own : Info) : List UInt8 :=
  let operator := [Operator.or, .and, .xor, .xnor, .replace].idxOf own.operator
  number 4 own.width ++ number 4 own.height ++ number 4 own.x ++ number 4 own.y ++ number 1 operator

/-- The places of adaptive pixels, whose negative numbers are 256 more (5.4.4). -/
def places (all : List (Int × Int)) : List UInt8 := all.flatMap fun (x, y) => [(x % 256).toNat.toUInt8, (y % 256).toNat.toUInt8]

/-- What a page is (7.4.8), without a resolution. -/
def page (own : PageInfo) : List UInt8 :=
  let operator := [Operator.or, .and, .xor, .xnor].idxOf own.operator
  let on (isOn : Bool) (bit : Nat) : Nat := if isOn then 2 ^ bit else 0
  let flags := on own.isLossless 0 + on own.hasRefinements 1 + 4 * own.pixel.toNat + 8 * operator + on own.needsBuffers 5 +
    on own.isOverridden 6
  number 4 own.width ++ number 4 (own.height.getD (2 ^ 32 - 1)) ++ number 4 own.resolution.1 ++ number 4 own.resolution.2 ++
    number 1 flags ++ number 2 (match own.stripe with | some most => 2 ^ 15 + most | none => 0)

/-- A generic region (7.4.6). -/
def genericSegment (own : Info) (picture : Bitmap) (g : Generic) : List UInt8 :=
  let flags := 2 * g.template + (if g.isTypical then 8 else 0) + if g.isExtended then 16 else 0
  info own ++ number 1 flags ++ places g.adaptive ++ (output 0 (writeGeneric picture g)).toList

/-- One that is coded by T.6 (6.2.6): every line by the one above it, with the word for the end or without it. -/
def mmrSegment (own : Info) (picture : Bitmap) (hasEnd : Bool) : List UInt8 :=
  let changes (y : Nat) : List Nat := (List.range picture.width).filter fun x => picture.pixelAt x y ≠ picture.pixelAt (x - 1 : Int) y
  let p : Fax.Parameters := { k := -1, columns := picture.width, rows := picture.height, endOfBlock := hasEnd }
  info own ++ number 1 1 ++ (Fax.Encode.picture p ((List.range picture.height).map changes)).toList

/-- A refinement (7.4.7). -/
def refinementSegment (own : Info) (picture : Bitmap) (r : Refinement) : List UInt8 :=
  info own ++ number 1 (r.template + if r.isTypical then 2 else 0) ++ places r.adaptive ++ (output 0 (writeRefinement picture r)).toList

/-- A symbol dictionary whose symbols are coded one by one (7.4.2). -/
def symbolSegment (symbols : List Bitmap) (g : Generic) : List UInt8 :=
  number 2 (2 ^ 10 * g.template) ++ places g.adaptive ++ number 4 symbols.length ++ number 4 symbols.length ++
    (output 0 (writeSymbols symbols g)).toList

/-- Pictures of one height side by side. -/
def beside (all : List Bitmap) : Bitmap :=
  let empty := Bitmap.filled (all.map (·.width)).sum ((all.head?.map (·.height)).getD 0) 0
  (all.foldl (init := (empty, 0)) fun (whole, x) own => (whole.draw own x 0 .or, x + own.width)).1

/-- A pattern dictionary (6.7.5, 7.4.4). -/
def patternSegment (template : Nat) (patterns : List Bitmap) : List UInt8 :=
  let first := patterns.head?.getD default
  let g : Generic := { template, adaptive := (-(first.width : Int), 0) :: (nominal template false).drop 1 }
  number 1 (2 * template) ++ number 1 first.width ++ number 1 first.height ++ number 4 (patterns.length - 1) ++
    (output 0 (writeGeneric (beside patterns) g)).toList

/-- A halftone region (6.6.5, 7.4.5) by the numbers of its patterns, row by row: planes from the highest one on, each with what is another
one than in the plane before it (C.5). -/
def halftoneSegment (own : Info) (h : Halftone) (patterns : List Bitmap) (values : List Nat) : List UInt8 :=
  let operator := [Operator.or, .and, .xor, .xnor, .replace].idxOf h.operator
  let first := patterns.head?.getD default
  let skip := if h.isSkipping then some (h.skip own.width own.height first.width first.height) else none
  let count := bitsFor patterns.length
  let planes : List Bitmap := (List.range count).map fun (i : Nat) =>
    { width := h.gridWidth, height := h.gridHeight, pixels := ⟨(values.map fun value =>
        if (value ^^^ (value >>> 1)).testBit (count - 1 - i) then (1 : UInt8) else 0).toArray⟩ }
  info own ++ number 1 (2 * h.template + (if h.isSkipping then 8 else 0) + 16 * operator + 128 * h.pixel.toNat) ++ number 4 h.gridWidth ++
    number 4 h.gridHeight ++ signed h.x ++ signed h.y ++ number 2 h.dx ++ number 2 h.dy ++
    (output 0 (planes.forM fun plane => writeGeneric plane { template := h.template, skip })).toList

/-- A text region (7.4.3). -/
def textSegment (own : Info) (t : Text) (symbols : Array Bitmap) (strips : List (Int × List Instance)) : List UInt8 :=
  let corner := [Corner.bottomLeft, .topLeft, .bottomRight, .topRight].idxOf t.corner
  let operator := [Operator.or, .and, .xor, .xnor].idxOf t.operator
  let flags := (if t.isRefining then 2 else 0) + 4 * t.stripBits + 16 * corner + (if t.isTransposed then 64 else 0) + 128 * operator +
    512 * t.pixel.toNat + 1024 * (t.offset % 32).toNat + 2 ^ 15 * t.template
  info own ++ number 2 flags ++ places t.adaptive ++ number 4 t.count ++ (output t.symbolBits (writeText t symbols strips)).toList

/-- A file of one page or several, whose segments are in order (D.1, D.4). -/
def file (pages : Nat) (segments : List UInt8) (isExtended : Bool := false) : ByteArray :=
  ⟨(signature.map (·.toUInt8) ++ number 1 (if isExtended then 5 else 1) ++ number 4 pages ++ segments).toArray⟩

end Encode

end Pdf.Jbig2
