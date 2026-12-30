import Images.Webp.Decode
import Std.Data.HashMap

/-!
# Images in WebP's lossless format, written (RFC 9649 §3)

`Picture.lossless` writes an image by a `Plan`: which transforms are taken, whether there is a color cache, and which blocks have prefix codes of their own. `lossless` reads the same image from it whatever the plan is, for "The lossless format
stores and restores the pixel values exactly, including the color values for pixels whose alpha value is 0." (§3.1)
-/

namespace Images.Webp

open Images.Gen.Webp

/-! ## Bits (§3.2) -/

/-- Bits as they are written, the lowest one of each byte first. -/
structure Written where
  out : ByteArray := .empty
  /-- The bits that have no byte yet, and how many: less than 8. -/
  bits : Nat := 0
  count : Nat := 0
deriving Inhabited

def Written.settle : (fuel : Nat) → Written → Written
  | 0, w => w
  | fuel + 1, w => if w.count < 8 then w else settle fuel { out := w.out.push w.bits.toUInt8, bits := w.bits / 256, count := w.count - 8 }

/-- What `ReadBits(n)` reads: the lowest `n` bits of a number. -/
def Written.number (w : Written) (n value : Nat) : Written := Written.settle 5 { w with bits := w.bits + value % 2 ^ n * 2 ^ w.count, count := w.count + n }

/-- All of it, with zeros behind the last bit. -/
def Written.finish (w : Written) : ByteArray := if w.count = 0 then w.out else w.out.push w.bits.toUInt8

/-! ## Prefix codes from how often each symbol comes (§3.7.1, §3.7.2.1) -/

/-- The two least of some nodes, by how often they come, and the others. -/
def twoLeast (nodes : Array (Nat × List Nat)) : (Nat × List Nat) × (Nat × List Nat) × Array (Nat × List Nat) :=
  let least (nodes : Array (Nat × List Nat)) : Nat := Nat.fold nodes.size (init := 0) fun i _ best => if nodes[i]!.1 < nodes[best]!.1 then i else best
  let i := least nodes
  let a := nodes[i]!
  let nodes := (nodes.set! i nodes.back!).pop
  let j := least nodes
  (a, nodes[j]!, (nodes.set! j nodes.back!).pop)

/-- Lengths by Huffman's algorithm: the two rarest nodes become one, until there is one, and each symbol below them is one bit longer. -/
def huffman : (fuel : Nat) → (nodes : Array (Nat × List Nat)) → (lengths : Array Nat) → Array Nat
  | 0, _, lengths => lengths
  | fuel + 1, nodes, lengths =>
    if nodes.size < 2 then lengths
    else
      let (a, b, nodes) := twoLeast nodes
      let below := a.2 ++ b.2
      huffman fuel (nodes.push (a.1 + b.1, below)) (below.foldl (fun lengths s => lengths.modify s (· + 1)) lengths)

/-- The code lengths for some symbols, `most` at most: where a code gets too long, rare symbols count as more frequent than they are. "When coding a single leaf node using the _normal code length code_, all but one code length are zeros, and the single
leaf node value is marked with the length of 1". Without any symbol it is a code for the symbol 0: "empty prefix codes can be coded as those containing a single symbol 0." -/
def lengthsFor (most : Nat) (counts : Array Nat) : (fuel : Nat) → (floor : Nat) → Array Nat
  | 0, _ => counts.map fun _ => 0
  | fuel + 1, floor =>
    let used := (List.range counts.size).filter (counts[·]! ≠ 0)
    let none_ := Array.replicate counts.size 0
    match used with
    | [] => none_.setIfInBounds 0 1
    | [one] => none_.set! one 1
    | _ =>
      let lengths := huffman counts.size (used.toArray.map fun s => (max floor counts[s]!, [s])) none_
      if lengths.all (· ≤ most) then lengths else lengthsFor most counts fuel (2 * floor)

/-- Each symbol's code, its first bit lowest, with its length: 0 bits when there is only one. -/
def codesFor (lengths : Array Nat) : Array (Nat × Nat) :=
  match Code.of? lengths with
  | none => lengths.map fun _ => (0, 0)
  | some code =>
    if (lengths.filter (· ≠ 0)).size = 1 then lengths.map fun _ => (0, 0)
    else (List.range 16).foldl (init := lengths.map fun _ => (0, 0)) fun out l => Nat.fold (if l = 0 then 0 else code.count[l]!) (init := out) fun i _ out =>
      out.set! code.symbols[code.place[l]! + i]!.toNat (reversed l (code.first[l]! + i), l)

/-- A symbol by its code. -/
def Written.symbol (w : Written) (codes : Array (Nat × Nat)) (s : Nat) : Written := let (code, length) := codes[s]!; w.number length code

/-- Code lengths as symbols of the code for lengths, each with its extra bits: runs of three and more by 16, 17 and 18. -/
def lengthSymbols : (fuel : Nat) → (lengths : List Nat) → (previous : Nat) → (out : Array (Nat × Nat × Nat)) → Array (Nat × Nat × Nat)
  | 0, _, _, out => out
  | _, [], _, out => out
  | fuel + 1, l :: rest, previous, out =>
    let run := 1 + (rest.takeWhile (· = l)).length
    if l = 0 && 11 ≤ run then
      let count := min run 138
      lengthSymbols fuel (rest.drop (count - 1)) previous (out.push (18, 7, count - 11))
    else if l = 0 && 3 ≤ run then lengthSymbols fuel (rest.drop (run - 1)) previous (out.push (17, 3, run - 3))
    else if l ≠ 0 && l = previous && 3 ≤ run then
      let count := min run 6
      lengthSymbols fuel (rest.drop (count - 1)) previous (out.push (16, 2, count - 3))
    else lengthSymbols fuel rest (if l = 0 then previous else l) (out.push (l, 0, 0))

/-- Write the lengths of a code: as a simple one for one or two symbols below 256, and else by a code for lengths. Zeros at the end are left out, by `max_symbol`. -/
def Written.lengths (w : Written) (lengths : Array Nat) : Written :=
  match (List.range lengths.size).filter (lengths[·]! ≠ 0) with
  | [a] => if a < 256 then ((((w.number 1 1).number 1 0).number 1 (if a < 2 then 0 else 1)).number (if a < 2 then 1 else 8) a) else normal w
  | [a, b] => if b < 256 then (((((w.number 1 1).number 1 1).number 1 (if a < 2 then 0 else 1)).number (if a < 2 then 1 else 8) a).number 8 b) else normal w
  | _ => normal w
where
  normal (w : Written) : Written :=
    let symbols := lengthSymbols lengths.size (lengths.toList.reverse.dropWhile (· = 0)).reverse 8 #[]
    let counts := symbols.foldl (fun counts (s, _) => counts.modify s (· + 1)) (Array.replicate codeLengthCodeOrder.size 0)
    let own := lengthsFor 7 counts 16 1
    let ordered := codeLengthCodeOrder.map (own[·]!)
    let num_code_lengths := max 4 ((List.range ordered.size).foldl (fun most i => if ordered[i]! = 0 then most else i + 1) 0)
    let w := (w.number 1 0).number 4 (num_code_lengths - 4)
    let w := (ordered.take num_code_lengths).foldl (fun w l => w.number 3 l) w
    -- `max_symbol` is 2 and a number with 2, 4, 6 or up to 16 bits.
    let w := if symbols.size < 2 then w.number 1 0 else
      let half := ((List.range 8).find? fun k => symbols.size - 2 < 2 ^ (2 + 2 * k)).getD 7
      ((w.number 1 1).number 3 half).number (2 + 2 * half) (symbols.size - 2)
    let codes := codesFor own
    symbols.foldl (fun w (s, bits, extra) => (w.symbol codes s).number bits extra) w

/-! ## Pixels (§3.6.2) -/

/-- "Each pixel is encoded using one of the three possible methods:" -/
inductive Piece where
  /-- "Prefix-coded literals: Each channel (green, red, blue, and alpha) is entropy-coded independently." -/
  | literal (color : UInt32)
  /-- "LZ77 backward reference: A sequence of pixels are copied from elsewhere in the image." -/
  | copy (length distance : Nat)
  /-- "Color cache code: Using a short multiplicative hash code (color cache index) of a recently seen color." -/
  | cached (index : Nat)
deriving Repr, DecidableEq, Inhabited

/-- How many pixels from two places on are the same, up to `most`. -/
def matched (image : Array UInt32) (from_ at_ : Nat) : (most : Nat) → Nat
  | 0 => 0
  | most + 1 => if at_ < image.size && image[from_]! == image[at_]! then 1 + matched image (from_ + 1) (at_ + 1) most else 0

/-- An image as pieces. A copy is taken for three pixels and more, from the pixel before, from the row above, or from the last place that has the same two pixels, whichever goes furthest. "The maximum backward reference length is limited to 4096." -/
def piecesOf (image : Array UInt32) (width cacheBits : Nat) (copies : Bool) : (fuel i : Nat) → (seen : Std.HashMap (UInt32 × UInt32) Nat) → Cache → (out : Array (Nat × Piece)) → Array (Nat × Piece)
  | 0, _, _, _, out => out
  | fuel + 1, i, seen, cache, out =>
    if image.size ≤ i then out
    else
      let color := image[i]!
      let pair := (color, image[i + 1]?.getD 0)
      let places := if !copies then [] else (if 0 < i then [1] else []) ++ (if width ≤ i then [width] else []) ++ (seen[pair]?.map (i - ·)).toList
      let (length, distance) := places.foldl (init := (0, 0)) fun best d => let n := matched image (i - d) i 4096; if best.1 < n then (n, d) else best
      if 3 ≤ length then
        let cache := Nat.fold length (init := cache) fun k _ cache => cache.insert image[i + k]!
        piecesOf image width cacheBits copies fuel (i + length) (seen.insert pair i) cache (out.push (i, .copy length distance))
      else
        let index := cacheIndex cacheBits color
        let piece := if cacheBits ≠ 0 && cache.colors[index]! == color then .cached index else .literal color
        piecesOf image width cacheBits copies fuel (i + 1) (seen.insert pair i) (cache.insert color) (out.push (i, piece))

/-- The prefix code of a value from 1 on, how many bits follow it, and these: what `prefixValue` takes back. -/
def prefixOf (value : Nat) : Nat × Nat × Nat :=
  if value ≤ 4 then (value - 1, 0, 0)
  else
    let highest := (value - 1).log2
    let extra_bits := highest - 1
    (2 * highest + (value - 1) / 2 ^ extra_bits % 2, extra_bits, (value - 1) % 2 ^ extra_bits)

/-- The distance code of a distance in pixels: that of a neighbor if there is one, and else the distance and 120. -/
def distanceCode (width distance : Nat) : Nat :=
  match (List.range distanceMap.size).find? fun k => distanceOf width (k + 1) = distance with
  | some k => k + 1
  | none => distance + distanceMap.size

/-- The symbols of a piece, each with the number of its code in the group and the extra bits behind it. -/
def Piece.symbols (width : Nat) : Piece → List (Nat × Nat × Nat × Nat)
  | .literal color => [(0, (GREEN color).toNat, 0, 0), (1, (RED color).toNat, 0, 0), (2, (BLUE color).toNat, 0, 0), (3, (ALPHA color).toNat, 0, 0)]
  | .copy length distance =>
    let (code, bits, extra) := prefixOf length
    let (far, more, rest) := prefixOf (distanceCode width distance)
    [(0, 256 + code, bits, extra), (4, far, more, rest)]
  | .cached index => [(0, 256 + lengthCodes + index, 0, 0)]

/-- `data = prefix-codes lz77-coded-image`, for pieces that have a number of their group each: how often each symbol comes in a group makes its codes. -/
def Written.pixels (w : Written) (width cacheBits : Nat) (groupOf : (i : Nat) → Nat) (groups : Nat) (pieces : Array (Nat × Piece)) : Written :=
  let sizes := #[256 + lengthCodes + (if cacheBits = 0 then 0 else 2 ^ cacheBits), 256, 256, 256, distanceCodes]
  let counts := pieces.foldl (init := Array.replicate groups (sizes.map fun size => Array.replicate size 0)) fun counts (i, piece) =>
    (piece.symbols width).foldl (fun counts (k, s, _) => counts.modify (groupOf i) (·.modify k (·.modify s (· + 1)))) counts
  let lengths := counts.map fun (group : Array (Array Nat)) => group.map fun own => lengthsFor 15 own 32 1
  let w := lengths.foldl (fun w group => group.foldl (fun w own => w.lengths own) w) w
  let codes := lengths.map fun group => group.map codesFor
  pieces.foldl (fun w (i, piece) => (piece.symbols width).foldl (fun w (k, s, bits, extra) => (w.symbol codes[groupOf i]![k]! s).number bits extra) w) w

/-- `color-cache-info` -/
def Written.cache (w : Written) (bits : Nat) : Written := if bits = 0 then w.number 1 0 else (w.number 1 1).number 4 bits

/-- An image inside of the format. -/
def Written.entropyCoded (w : Written) (width : Nat) (image : Array UInt32) : Written :=
  (w.cache 0).pixels width 0 (fun _ => 0) 1 (piecesOf image width 0 true image.size 0 {} {} #[])

/-! ## Transforms (§3.5) -/

/-- A transform that an encoder takes. What depends on the image it can find itself. -/
inductive Choice where
  /-- `size_bits`, from 2 to 9, and the mode of each block, or the best one for it. -/
  | predictor (size_bits : Nat) (modes : Option (Array Nat) := none)
  | color (size_bits : Nat) (elements : Array ColorTransformElement)
  | subtractGreen
  /-- A table of all colors, if there are 256 at most. -/
  | colorIndexing
deriving Repr, DecidableEq, Inhabited

/-- How much is left of a block with a mode: the sum of all components of the residuals, each as a number with a sign. -/
def costOf (image : Array UInt32) (width height size_bits bx by_ : Nat) (mode : Nat) : Nat :=
  let side := 1 <<< size_bits
  Nat.fold (min side (height - by_ * side)) (init := 0) fun j _ sum => Nat.fold (min side (width - bx * side)) (init := sum) fun i _ sum =>
    let (x, y) := (bx * side + i, by_ * side + j)
    let left := residualOf image[y * width + x]! (predictedAt image width x y (mode.toUInt32 <<< 8))
    [ALPHA left, RED left, GREEN left, BLUE left].foldl (fun sum c => sum + min c.toNat (256 - c.toNat)) sum

/-- The colors of an image in the order in which they come, if there are 256 at most. -/
def colorsOf (image : Array UInt32) : Option (Array UInt32) :=
  let (table, _) := image.foldl (init := (#[], ({} : Std.HashMap UInt32 Unit))) fun (table, seen) color =>
    if table.size > 256 || seen.contains color then (table, seen) else (table.push color, seen.insert color ())
  if table.size ≤ 256 then some table else none

/-- An image and its width behind a transform, and the transform as `Transform.undo` takes it; none when the transform isn't possible. -/
def Choice.apply (c : Choice) (width height : Nat) (image : Array UInt32) : Option (Transform × Nat × Array UInt32) :=
  match c with
  | .predictor size_bits modes =>
    let across := divRoundUp width (1 <<< size_bits)
    let blocks := across * divRoundUp height (1 <<< size_bits)
    let best (k : Nat) : Nat := (List.range modeCount).foldl (init := (0, costOf image width height size_bits (k % across) (k / across) 0)) (fun best mode =>
      let cost := costOf image width height size_bits (k % across) (k / across) mode
      if cost < best.2 then (mode, cost) else best) |>.1
    let modes := modes.getD ((Array.range blocks).map best)
    if modes.size ≠ blocks || modes.any (modeCount ≤ ·) then none
    else
      let own := modes.map fun mode => argb 255 0 mode.toUInt8 0
      some (.predictor size_bits own, width, image.mapIdx fun i pixel => residualOf pixel (predictedAt image width (i % width) (i / width) own[blockOf size_bits across (i % width) (i / width)]!))
  | .color size_bits elements =>
    let across := divRoundUp width (1 <<< size_bits)
    if elements.size ≠ across * divRoundUp height (1 <<< size_bits) then none
    else some (.color size_bits (elements.map (·.pixel)), width, image.mapIdx fun i pixel => colorTransform elements[blockOf size_bits across (i % width) (i / width)]! pixel)
  | .subtractGreen => some (.subtractGreen, width, image.map Images.Webp.subtractGreen)
  | .colorIndexing => do
    let table ← colorsOf image
    let places : Std.HashMap UInt32 Nat := table.zipIdx.foldl (fun places (own, i) => places.insert own i) {}
    let width_bits := widthBits table.size
    let bits := 8 >>> width_bits
    let narrow := divRoundUp width (1 <<< width_bits)
    -- "several pixels are bundled into a single pixel", the first one in the lowest bits.
    let bundled := Nat.fold height (init := Array.emptyWithCapacity (narrow * height)) fun y _ out => Nat.fold narrow (init := out) fun x _ out =>
      let green := (List.range (1 <<< width_bits)).foldl (init := 0) fun green k =>
        let at_ := (x <<< width_bits) + k
        if at_ < width then green + (places[image[y * width + at_]!]?.getD 0) * 2 ^ (k * bits) else green
      out.push (argb 255 0 green.toUInt8 0)
    return (.colorIndexing table, narrow, bundled)

/-- The data of a transform behind its type, for an image of a width: "The color table is always subtraction-coded to reduce image entropy." (§3.5.4) -/
def Written.transform (w : Written) (t : Transform) (width : Nat) : Written := match t with
  | .predictor size_bits modes => (w.number 3 (size_bits - 2)).entropyCoded (divRoundUp width (1 <<< size_bits)) modes
  | .color size_bits elements => (w.number 3 (size_bits - 2)).entropyCoded (divRoundUp width (1 <<< size_bits)) elements
  | .subtractGreen => w
  | .colorIndexing table => (w.number 8 (table.size - 1)).entropyCoded table.size (table.mapIdx fun i color => each (· - ·) color (if i = 0 then 0 else table[i - 1]!))

/-! ## Images -/

/-- How an image is written. Whatever it says, the same image is read. -/
structure Plan where
  /-- The transforms in the order in which they are taken, each type once at most. -/
  transforms : List Choice := [.subtractGreen, .predictor 4]
  /-- `color_cache_code_bits`, from 1 to 11, or 0 for no cache. -/
  cacheBits : Nat := 0
  /-- Whether pixels are copied. -/
  copies : Bool := true
  /-- `prefix_bits`, from 2 to 9, and the number of the prefix codes that each block has. Without it all have the same ones. -/
  groups : Option (Nat × Array Nat) := none
deriving Repr, Inhabited

/-- The number of a type of transforms. -/
def TransformType.number (type : TransformType) : Nat := transformTypes.toList.idxOf type

/-- `image-stream`: none when the plan is not one for this image. -/
def imageStreamOf (width height : Nat) (image : Array UInt32) (plan : Plan) (w : Written := {}) : Option Written := do
  let sizeIsRight (bits : Nat) : Bool := 2 ≤ bits && bits ≤ 9
  let rec transform : List Choice → List TransformType → Written → Nat → Array UInt32 → Option (Written × Nat × Array UInt32)
    | [], _, w, width, image => some (w.number 1 0, width, image)
    | c :: rest, seen, w, width, image => do
      let isRight : Bool := match c with | .predictor bits _ | .color bits _ => sizeIsRight bits | _ => true
      guard isRight
      let (t, narrowed, image) ← c.apply width height image
      guard (!seen.contains t.type)
      transform rest (t.type :: seen) (((w.number 1 1).number 2 (TransformType.number t.type)).transform t width) narrowed image
  let (w, width, image) ← transform plan.transforms [] w width image
  guard (plan.cacheBits ≤ 11 && image.size = width * height)
  let w := w.cache plan.cacheBits
  let cache : Cache := if plan.cacheBits = 0 then {} else { bits := plan.cacheBits, colors := .replicate (2 ^ plan.cacheBits) 0 }
  let pieces := piecesOf image width plan.cacheBits plan.copies image.size 0 {} cache #[]
  match plan.groups with
  | none => return (w.number 1 0).pixels width plan.cacheBits (fun _ => 0) 1 pieces
  | some (prefix_bits, meta_) =>
    let across := divRoundUp width (1 <<< prefix_bits)
    guard (sizeIsRight prefix_bits && meta_.size = across * divRoundUp height (1 <<< prefix_bits) && meta_.all (· < 2 ^ 16))
    let w := ((w.number 1 1).number 3 (prefix_bits - 2)).entropyCoded across (meta_.map fun group => argb 255 (group / 256).toUInt8 group.toUInt8 0)
    return w.pixels width plan.cacheBits (fun i => meta_[blockOf prefix_bits across (i % width) (i / width)]!) (meta_.foldl max 0 + 1) pieces

/-- The data of a 'VP8L' chunk for a picture; none when it is wider or higher than 16384 pixels, or empty, or the plan is not one for it. "It SHOULD be set to 0 when all alpha values are 255 in the picture and 1 otherwise." (§3.4, of the
alpha_is_used bit) -/
def Picture.lossless (p : Picture) (plan : Plan := {}) : Option ByteArray := do
  guard (0 < p.width && p.width ≤ 2 ^ 14 && 0 < p.height && p.height ≤ 2 ^ 14 && p.pixels.size = p.width * p.height)
  let alpha_is_used := p.pixels.any (ALPHA · ≠ 255)
  let w := ((((({} : Written).number 8 signature).number 14 (p.width - 1)).number 14 (p.height - 1)).number 1 alpha_is_used.toNat).number 3 0
  return (← imageStreamOf p.width p.height p.pixels plan w).finish

/-- An alpha chunk for the alpha values of a lossy picture, with a filtering method, and compressed or as it is (§2.7.1.2). -/
def alphaChunk (values : ByteArray) (width height : Nat) (filteringMethod : Nat := 0) (isCompressed : Bool := true) : Option ALPH := do
  guard (values.size = width * height && filteringMethod < 4)
  let data := filtered filteringMethod width height values
  let alphaBitstream ← if !isCompressed then some data else
    let image := data.foldl (fun out v => out.push (argb 255 0 v 0)) #[]
    (imageStreamOf width height image { transforms := [] }).map Written.finish
  return { reserved := 0, preprocessing := 0, filteringMethod, compressionMethod := if isCompressed then 1 else 0, alphaBitstream }

/-- A file with one lossless picture: "This layout SHOULD be used if the image requires lossless encoding (with an optional transparency channel) and does not require advanced features provided by the extended format." (§2.6) -/
def Picture.file (p : Picture) (plan : Plan := {}) : Option ByteArray := do
  File.write { still := some { isLossless := true, bitstream := ← p.lossless plan } }

end Images.Webp
