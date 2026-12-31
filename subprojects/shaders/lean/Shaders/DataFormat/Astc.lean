import Shaders.DataFormat.Block
import Shaders.DataFormat.Gen.Astc
import Shaders.DataFormat.Gen.Code

/-!
# ASTC

Blocks of 128 bits for 4×4 to 12×12 texels (Khronos Data Format Specification, §23), in two dimensions: neither WebGPU nor WebGL has a format with blocks in three.

A decoder of the LDR profile gives the error color where a block has numbers of a high dynamic range (§23.24), and one of the HDR profile can decode them: “implementations may treat linear LDR operation mode as HDR
operation mode if not restricted by other configuration” (§23.3). WebGPU does not say which profile there is, and WebGL has it from `getSupportedProfiles()` of `WEBGL_compressed_texture_astc`, "ldr" and "hdr". So both
are allowed here, and the first one is taken, as both browsers do on SwiftShader.
-/

namespace Shaders.DataFormat.Astc

/-! ## Integer sequences (§23.12) -/

/-- The integers of a sequence, each as its trit or quint and its other bits. In a packed block the bits of each value stand behind each other, and some of the trits' or quints' behind each of them. “If there
are insufficient bits in the stream to fill the final block, then unused (higher-order) bits are assumed to be 0 when decoding.” -/
def sequence (r : Range) (stream count : Nat) : List (Nat × Nat) :=
  let stream := stream % 2 ^ r.size count
  let pieces := if r.trits = 1 then Gen.tritPieces else if r.quints = 1 then Gen.quintPieces else [0]
  let perBlock := pieces.length
  let width := perBlock * r.bits + pieces.sum
  (List.range count).map fun i =>
    let block := stream >>> (i / perBlock * width)
    -- Where the bits of the value `k` begin, and those that are packed behind them.
    let place (k : Nat) : Nat := k * r.bits + (pieces.take k).sum
    let packed := (List.range perBlock).foldl (fun n k => n ||| (block >>> (place k + r.bits) % 2 ^ pieces.getD k 0) <<< (pieces.take k).sum) 0
    let digits := if r.trits = 1 then Gen.trits packed else if r.quints = 1 then Gen.quints packed else [0]
    (digits.getD (i % perBlock) 0, block >>> place (i % perBlock) % 2 ^ r.bits)

/-- Bits that are written out from those of a value, the highest first. -/
def spread (value : Nat) (bits : List (Option Nat)) : Nat := join (bits.map fun
  | some i => (if value.testBit i then 1 else 0, 1)
  | none => (0, 1))

/-- §23.13: “the values must be unquantized from their storage range, returning them to a standard range of 0..255”. -/
def colorOf (r : Range) (value : Nat × Nat) : Int32 := match Gen.colorUnquantization.lookup r with
  | some u => Gen.unquantizedColor (.ofNat (spread value.2 u.a)) (.ofNat (spread value.2 u.b)) (.ofNat u.c) (.ofNat value.1)
  | none => .ofNat (replicated value.2 r.bits 8)

/-- §23.16: “the values must be unquantized from their storage range, returning them to a standard range of 0..64”. -/
def weightOf (r : Range) (value : Nat × Nat) : Nat :=
  let unquantized := match Gen.weightUnquantization.lookup r, Gen.weightsWithoutBits.lookup r with
    | some u, _ => Gen.unquantizedWeight (.ofNat (spread value.2 u.a)) (.ofNat (spread value.2 u.b)) (.ofNat u.c) (.ofNat value.1)
    | _, some all => .ofNat (all.getD value.1 0)
    | _, _ => .ofNat (replicated value.2 r.bits 6)
  (Gen.upTo64 unquantized).toNatClampNeg

/-! ## The configuration of a block -/

/-- What the block mode says (§23.10). -/
structure Grid where
  width : Nat
  height : Nat
  range : Range
  isDual : Bool
deriving Repr, Inhabited

/-- The row of the layouts that a block mode has. The first one that fits is it: “bits ρ2 and ρ1 cannot both be zero, which disambiguates the first five rows from the rest of the table”. -/
def modeOf? (mode : Nat) : Option (BlockMode × (ModeBit → Bool)) :=
  let bit (row : BlockMode) (own : ModeBit) : Bool := (row.bits.idxOf? own).any fun i => mode.testBit (10 - i)
  let isIt (row : BlockMode) : Bool := (List.range 11).all fun i => match row.bits.getD i .any with
    | .is value => mode.testBit (10 - i) = value
    | _ => true
  let hasRange (row : BlockMode) : Bool := row.width.isNone ∨ bit row (.range 2) ∨ bit row (.range 1)
  (Gen.blockModes.find? fun row => isIt row ∧ hasRange row).map fun row => (row, bit row)

/-- The size, the range and the planes of the weights. -/
def gridOf? (mode : Nat) : Option Grid := do
  let (row, bit) ← modeOf? mode
  let number (letter : Nat → ModeBit) (count : Nat) : Nat := (List.range count).foldl (fun n i => if bit (letter i) then n ||| 1 <<< i else n) 0
  let side (own : Nat × Bool) (letter : Nat → ModeBit) : Nat := own.1 + if own.2 then number letter 2 else 0
  let range ← (← (Gen.weightRanges[(if bit .precision then 1 else 0)]?).bind (·[number .range 3]?))
  return { width := side (← row.width) .width, height := side (← row.height) .height, range, isDual := bit .dual }

/-- The ranges that the values of the endpoints can have: “each possible CEM range in descending order of size” (§23.21), down to 0..5, for below it “color integers” have “a range smaller than 0..5, which is
not supported” (§23.23). -/
def colorRanges : List Range :=
  let bits := (List.range 8).map fun n => ({ trits := 0, quints := 0, bits := n + 1 } : Range)
  let all := (bits ++ Gen.colorUnquantization.map (·.1)).filter (·.count ≥ 6)
  all.mergeSort fun a b => b.count ≤ a.count

/-- What a block says besides its weights (§23.9). -/
structure Configuration where
  grid : Grid
  partitions : Nat
  seed : Nat
  /-- The color endpoint mode of each partition. -/
  modes : List Nat
  /-- The channel that has weights of its own, if there are two planes. -/
  selector : Nat
  /-- Where the values of the endpoints begin, how many there are, and their range. -/
  first : Nat
  count : Nat
  range : Range
deriving Repr, Inhabited

/-- The bits that the weights take. -/
def weightBits (g : Grid) : Nat := g.range.size (g.width * g.height * if g.isDual then 2 else 1)

/-- The configuration of a block for `width`×`height` texels, or none where the encoding is illegal (§23.23) or reserved. -/
def configurationOf? (block width height : Nat) : Option Configuration := do
  let grid ← gridOf? (slice block 10 0)
  let partitions := slice block 12 11 + 1
  let weights := grid.width * grid.height * if grid.isDual then 2 else 1
  let taken := weightBits grid
  -- “A block mode has been specified that would require more than 64 weights total”, “more than 96 bits”, “fewer than 24 bits”; “The size of the weight grid exceeds the size of the block footprint in any
  -- dimension”; “Dual-weight mode is enabled for a block with 4 partitions.”
  guard (weights ≤ 64 ∧ taken ≤ 96 ∧ 24 ≤ taken ∧ grid.width ≤ width ∧ grid.height ≤ height ∧ ¬(grid.isDual ∧ partitions = 4))
  -- The bits directly below the weights: those of the endpoint modes that have no place above, and below them the selector.
  let selection := slice block 24 23
  let isSingle := partitions = 1 ∨ selection = 0
  let more := if isSingle then 0 else 3 * partitions - 4
  let above := 128 - taken
  let modes := if partitions = 1 then [slice block 16 13] else if isSingle then .replicate partitions (slice block 28 25)
    else
      -- “C_i is the class selector bit, choosing between the two possible CEM classes (0 indicates the lower of the two classes), and M_i is a two-bit field specifying the low bits of the color endpoint mode
      -- within that class.” They stand in the bits 25 to 28 and then below the weights.
      let bits := slice block 28 25 ||| slice block (above - 1) (above - more) <<< 4
      (List.range partitions).map fun i => 4 * (selection - 1 + bits >>> i % 2) + bits >>> (partitions + 2 * i) % 4
  let selector := if grid.isDual then slice block (above - more - 1) (above - more - 2) else 4
  let first := if partitions = 1 then 17 else 29
  -- Of each partition as many as its mode says. The code of §23.21 counts those of one partition alone (`docs/spec-issues/khronos-data-format-slips.md`).
  let count := (modes.map fun mode => (Gen.endpointModes.getD mode (false, 0)).2).sum
  -- What it gives of the bits that remain for the values of the endpoints.
  let (_, _, remaining, _) := Gen.dataSizes (.ofNat partitions) (if isSingle then 1 else 0) (.ofNat grid.width) (.ofNat grid.height) 1 (if grid.isDual then 1 else 0)
    (.ofNat grid.range.trits) (.ofNat grid.range.quints) (.ofNat grid.range.bits) 0 0
  -- “Color endpoint modes have been specified such that the color integer sequence encoding would require more than 18 integers.” “The number of bits available for color endpoint encoding after all the other
  -- fields have been counted is less than ⌈13 × C / 5⌉ where C is the number of color endpoint integers”.
  guard (count ≤ 18 ∧ (13 * count + 4) / 5 ≤ remaining.toNatClampNeg)
  let range ← colorRanges.find? fun r => r.size count ≤ remaining.toNatClampNeg
  return { grid, partitions, seed := slice block 22 13, modes, selector, first, count, range }

/-! ## Texels -/

/-- The endpoints of a color endpoint mode of a low dynamic range (§23.14.1), or none for the others. -/
def endpointsOf? (mode : Nat) (v : List Int32) : Option (Color × Color) := match mode, v with
  | 0, [a, b] => some (Gen.mode0 a b)
  | 1, [a, b] => some (Gen.mode1 a b)
  | 4, [a, b, c, d] => some (Gen.mode4 a b c d)
  | 5, [a, b, c, d] => some (Gen.mode5 a b c d)
  | 6, [a, b, c, d] => some (Gen.mode6 a b c d)
  | 8, [a, b, c, d, e, f] => some (Gen.mode8 a b c d e f)
  | 9, [a, b, c, d, e, f] => some (Gen.mode9 a b c d e f)
  | 10, [a, b, c, d, e, f] => some (Gen.mode10 a b c d e f)
  | 12, [a, b, c, d, e, f, g, h] => some (Gen.mode12 a b c d e f g h)
  | 13, [a, b, c, d, e, f, g, h] => some (Gen.mode13 a b c d e f g h)
  | _, _ => none

/-- Those of a mode of a high dynamic range (§23.14.2), “represented in a 12-bit pseudo-logarithmic representation”. -/
def endpointsOfHDR? (mode : Nat) (v : List Int32) : Option (Color × Color) := match mode, v with
  | 2, [a, b] => some (Gen.mode2 a b)
  | 3, [a, b] => some (Gen.mode3 a b)
  | 7, [a, b, c, d] => some (Gen.mode7 a b c d)
  | 11, [a, b, c, d, e, f] => some (Gen.decode_mode_11 a b c d e f)
  | 14, [a, b, c, d, e, f, g, h] => some (Gen.mode14 a b c d e f g h)
  | 15, [a, b, c, d, e, f, g, h] => some (Gen.mode15 a b c d e f g h)
  | _, _ => none

/-- “The magenta error color is opaque fully-saturated magenta (R,G,B,A) = (1.0, 0.0, 1.0, 1.0).” In the linear mode it can be “_NaNs_” as well where the texels are numbers of 16 bits (§23.5). -/
def error (isSRGB : Bool) : List Component :=
  if isSRGB then [.one, .zero, .one, .one] else [.one, .zero, .one, .one].map fun own => .either own (.half 0xFFFF)

/-- A number of 16 bits as the result (§23.18.1): for sRGB “the top 8 bits of the interpolation result … are treated as an unsigned, normalized 8-bit value”. Otherwise “if C = 65535 the final result is 1.0 (0x3C00);
otherwise C is divided by 65536 and the infinite-precision result of the division is converted to FP16 with round-to-zero semantics”, or “the top 8 bits … are used as the final result”, as the decode mode says,
which the interfaces leave to who decodes. -/
def resultOf (isSRGB : Bool) (c : Nat) : Component :=
  if isSRGB then .byte (c / 256)
  else
    -- Eleven digits from the first one on: the others are below 2⁻²⁴ only where there are none.
    let unit := Nat.log2 c + 1 - 11
    .either (if c = 65535 then .one else .over (c >>> unit <<< unit) 65536) (.byte (c / 256))

/-- A component between two of a high dynamic range (§23.18.2): “the color components from each endpoint, C0 and C1, are initially shifted left 4 bits to become 16-bit integer values and these are interpolated in the
same way as LDR”, and then processed as the code says. “If the result is +Inf or NaN, it is converted to the bit pattern 0x7BFF, which is the largest representable finite value.” -/
def resultOfHDR (c0 c1 weight : Int32) : Component := .half (min 0x7BFF (Gen.interpolatedHDR (c0 <<< 4) (c1 <<< 4) weight).toNatClampNeg)

/-- What a decoder gives that has the one profile or the other. In the sRGB mode, “the error color is returned”. -/
def errorOr (isSRGB : Bool) (hdr : List Component) : List Component :=
  if isSRGB then error true else (error false).zipWith .either hdr

/-- A block of ASTC. -/
def decode (width height : Nat) (isSRGB : Bool) (block : Nat) : Texels :=
  let mode := slice block 10 0
  -- “If bits [8..0] of the block are "111111100", then the block is a void-extent block” (§23.9.3).
  if (modeOf? mode).any (·.1.isVoidExtent) then
    let coordinate (i : Nat) : Nat := slice block (13 * i + 24) (13 * i + 12)
    let isIgnored := (List.range 4).all (coordinate · = 2 ^ 13 - 1)
    -- “Bits 10 and 11 are reserved and must be 1.” “Void-extent blocks where the low coordinate for some texture axis is greater than or equal to the high coordinate” are illegal. Bit 9: “A 0 value indicates LDR,
    -- and a 1 indicates HDR”, and “If a void-extent block with HDR values is decoded in LDR operation mode, then the result will be the error color”.
    let isLegal := block.testBit 10 ∧ block.testBit 11 ∧ (isIgnored ∨ coordinate 0 < coordinate 1 ∧ coordinate 2 < coordinate 3)
    let color := (List.range 4).map fun i => slice block (16 * i + 79) (16 * i + 64)
    .replicate (width * height)
      -- “For HDR encodings the color components are stored as FP16 values.” “If the color component values are infinity or NaN, this will result in undefined behavior.”
      (if ¬isLegal then error isSRGB
       else if block.testBit 9 then errorOr isSRGB (color.map fun c => if c % 0x8000 < 0x7C00 then .half c else .anything (.half c))
       else color.map (resultOf isSRGB))
  else match configurationOf? block width height with
  | none => .replicate (width * height) (error isSRGB)
  | some c =>
    let grid := c.grid
    let planes := if grid.isDual then 2 else 1
    -- “The weight information is stored as a stream of bits, growing downwards from the most significant bit in the block. Bit n in the stream is thus bit 127-n in the block.” (§23.15)
    let taken := weightBits grid
    let stream := (List.range taken).foldl (fun n i => if block.testBit (127 - i) then n ||| 1 <<< i else n) 0
    let weights := ((sequence grid.range stream (grid.width * grid.height * planes)).map (weightOf grid.range)).toArray
    let values := ((sequence c.range (block >>> c.first) c.count).map (colorOf c.range)).toArray
    -- The mode of each partition, with its values.
    let endpoints := ((c.modes.foldl (init := (([] : List (Nat × List Int32)), 0)) fun (all, at_) mode =>
      let count := (Gen.endpointModes.getD mode (false, 0)).2
      (all ++ [(mode, (values.extract at_ (at_ + count)).toList)], at_ + count)).1).toArray
    let isSmall : Int32 := if width * height < 31 then 1 else 0
    -- “D_s = ⌊(1024 + ⌊B_s / 2⌋) / (B_s − 1)⌋” (§23.17)
    let scale (side : Nat) : Int32 := .ofNat ((1024 + side / 2) / (side - 1))
    texelsOf width height fun x y =>
      let partition := if c.partitions = 1 then 0 else (Gen.select_partition (.ofNat c.seed) (.ofNat x) (.ofNat y) 0 (.ofNat c.partitions) isSmall).toNatClampNeg
      let (mode, values) := endpoints.getD partition (0, [])
      let weight (plane : Nat) : Int32 := Gen.infilled (scale width) (scale height) 0 (.ofNat x) (.ofNat y) 0 (.ofNat grid.width) (.ofNat grid.height) 1
        fun i => .ofNat (weights.getD (i.toNatClampNeg * planes + plane) 0)
      let first := weight 0
      let second := if grid.isDual then weight 1 else first
      let result (c0 c1 : Int32) (weight : Int32) : Component :=
        let (c0, c1) := if isSRGB then Gen.widenedForSRGB c0 c1 else Gen.widened c0 c1
        resultOf isSRGB (Gen.interpolated c0 c1 weight).toNatClampNeg
      let each (e0 e1 : Color) (of : Nat → Int32 → Int32 → Int32 → Component) : List Component :=
        ([e0.r, e0.g, e0.b, e0.a].zip [e1.r, e1.g, e1.b, e1.a]).zipIdx.map fun ((c0, c1), i) => of i c0 c1 (if i = c.selector then second else first)
      match endpointsOf? mode values, endpointsOfHDR? mode values with
      | some (e0, e1), _ => each e0 e1 fun _ => result
      -- “Color endpoint mode 14 is special in that the alpha values are interpolated linearly, but the color components are interpolated logarithmically.” (§23.14)
      | none, some (e0, e1) => errorOr isSRGB (each e0 e1 fun i => if mode = 14 ∧ i = 3 then result else resultOfHDR)
      | none, none => error isSRGB

end Shaders.DataFormat.Astc
