import Shaders.DataFormat.Block
import Shaders.DataFormat.Gen.Bptc
import Shaders.DataFormat.Gen.Code

/-!
# BPTC

BC7 (Khronos Data Format Specification, §20.1) and BC6H (§20.2), for blocks of 4×4 texels in 16 bytes.
-/

namespace Shaders.DataFormat

/-- The subset of each texel: “A texel in a block with one subset is always considered to be in subset zero. Otherwise, a number encoded in the partition bits is used to look up a partition pattern”. -/
def subsetsOf (count partition : Nat) : List Nat := match count with
  | 2 => Gen.partitions2.getD partition []
  | 3 => Gen.partitions3.getD partition []
  | _ => .replicate 16 0

/-- “Each index has the number of bits indicated by the mode except for one special index per subset called the anchor index.” These are the texels that have it. -/
def anchorsOf (count partition : Nat) : List Nat := match count with
  | 2 => [0, Gen.anchors2.getD partition 0]
  | 3 => [0, Gen.anchors3Second.getD partition 0, Gen.anchors3Third.getD partition 0]
  | _ => [0]

/-- The index of the texel `i`, of `bits` bits, where the indices begin at `first`: “The index bits are stored in y-major order”, and each anchor before it has one bit less. -/
def indexAt (block first bits : Nat) (anchors : List Nat) (i : Nat) : Nat :=
  let low := first + bits * i - anchors.countP (· < i)
  if bits = 0 then 0 else slice block (low + bits - (if i ∈ anchors then 2 else 1)) low

/-- The weight of an index: “Interpolation is always performed using a 6-bit interpolation factor.” -/
def weightOf (bits index : Nat) : Nat := ((Gen.weights.lookup bits).getD []).getD index 0

/-- “interpolated value = ((64 − weight) × E0 + weight × E1 + 32) ≫ 6” -/
def interpolate (weight : Nat) (e0 e1 : Int) : Int := ((64 - weight) * e0 + weight * e1 + 32) >>> 6

/-- “This interpolated color is remapped according to” the rotation: the alpha changes places with a channel. -/
def rotated (rotation : Nat) (color : List Int) : List Int := match rotation, color with
  | 1, [r, g, b, a] => [a, g, b, r]
  | 2, [r, g, b, a] => [r, a, b, g]
  | 3, [r, g, b, a] => [r, g, a, b]
  | _, _ => color

/-- A block of BC7. -/
def bc7 (block : Nat) : Texels := match (List.range 8).find? block.testBit with
  -- “Hardware decoders processing a texel block with a low byte of 0 should return 0 for all channels of all texels, but may return 1.0 in the A channel.”
  | none => .replicate 16 [.zero, .zero, .zero, .either .zero .one]
  | some number =>
    let mode := Gen.bc7Modes.getD number default
    let fields := Gen.bc7Fields.getD number []
    let place (name : String) : Nat := ((fields.lookup name).map (·.1)).getD 0
    let field (name : String) : Nat := ((fields.lookup name).map fun (first, last) => slice block last first).getD 0
    let partition := field "PB"
    let subsets := (subsetsOf mode.subsets partition).toArray
    let anchors := anchorsOf mode.subsets partition
    -- “If not, alpha is overridden to 255.”
    let endpoint (letter : String) (i : Nat) : Int := match Gen.bc7Sources.find? fun (own, name, _) => own = number ∧ name = letter ++ toString i with
      | some (_, _, bits) => join (bits.map fun bit => (slice block bit bit, 1))
      | none => 255
    let endpoints := ((List.range (2 * mode.subsets)).map fun i => ["R", "G", "B", "A"].map (endpoint · i)).toArray
    let isSwapped := mode.selection = 1 ∧ field "ISB" = 1
    texelsOf 4 4 fun x y =>
      let i := 4 * y + x
      let subset := subsets.getD i 0
      let first := weightOf mode.index (indexAt block (place "IB") mode.index anchors i)
      let second := weightOf mode.second (indexAt block (place "IB2") mode.second anchors i)
      -- “The index value for interpolating color comes from the secondary index bits for the texel if the mode has an index selection bit and its value is one, and from the primary index bits otherwise. The alpha
      -- index comes from the secondary index bits if the block has a secondary index and the block either doesn't have an index selection bit or that bit is zero, and from the primary index bits otherwise.”
      let ofColor := if isSwapped then second else first
      let ofAlpha := if mode.second > 0 ∧ ¬isSwapped then second else first
      let color := (([ofColor, ofColor, ofColor, ofAlpha].zip (endpoints.getD (2 * subset) [])).zip (endpoints.getD (2 * subset + 1) [])).map fun ((w, e0), e1) => interpolate w e0 e1
      (rotated (field "RB") color).map .byte

/-- The variables of a block of BC6H: “If a ≥ b, this indicates extracting b - a + 1 bits from the block at that location and put them in the corresponding bits of the variable v. If a < b, then the bits are reversed.” -/
def variables (block : Nat) (mode : Bc6hMode) : List (String × Nat) :=
  (mode.elements.foldl (init := (([] : List (String × Nat)), mode.modeBits)) fun (all, at_) (name, last, first) =>
    let count := max last first + 1 - min last first
    let bits := (List.range count).foldl (fun n i => if block.testBit (at_ + i) then n ||| 1 <<< (if last ≥ first then first + i else first - i) else n) 0
    let old := (all.lookup name).getD 0
    ((name, old ||| bits) :: all.filter (·.1 ≠ name), at_ + count)).1

/-- A block of BC6H, whose channels are floating point numbers of 16 bits. “If a block uses a reserved or invalid encoding, the return value is (0.0, 0.0, 0.0, 1.0).” -/
def bc6h (isSigned : Bool) (block : Nat) : Texels :=
  -- “If the low two bits are less than two, that is the mode number, otherwise the low five bits is the mode number.”
  let number := if block % 4 < 2 then block % 4 else block % 32
  match Gen.bc6hModes.find? (·.number = number) with
  | none => .replicate 16 [.zero, .zero, .zero, .one]
  | some mode =>
    let all := variables block mode
    let count := if mode.partition = 0 then 1 else 2
    let partition := (all.lookup "PB").getD 0
    let subsets := (subsetsOf count partition).toArray
    let anchors := anchorsOf count partition
    let (first, bits) := if count = 1 then (65, 4) else (82, 3)
    let endpoint (letter : String) (delta i : Nat) : Int :=
      let own (i : Nat) : Nat := (all.lookup (letter ++ toString i)).getD 0
      let of (count n : Nat) : Int := if isSigned then signed count n else n
      let whole : Int :=
        if i = 0 ∨ ¬mode.isTransformed then of mode.endpoint (own i)
        -- “the values from E0 are used as a base to offset all other endpoints, wrapped at the number of endpoint bits.” What comes out has a sign again
        -- where the format has one (`docs/spec-issues/khronos-data-format-slips.md`).
        else of mode.endpoint (((of mode.endpoint (own 0) + signed delta (own i)) % 2 ^ mode.endpoint).toNat)
      let unquantized := if isSigned then Gen.unquantizedSigned else Gen.unquantizedUnsigned
      (unquantized (.ofNat mode.endpoint) (.ofInt whole)).toInt
    let endpoints := ((List.range (2 * count)).map fun i => (["R", "G", "B"].zip mode.deltas).map fun (letter, delta) => endpoint letter delta i).toArray
    texelsOf 4 4 fun x y =>
      let i := 4 * y + x
      let subset := subsets.getD i 0
      let weight := weightOf bits (indexAt block first bits anchors i)
      let color := ((endpoints.getD (2 * subset) []).zip (endpoints.getD (2 * subset + 1) [])).map fun (e0, e1) =>
        let finished := if isSigned then Gen.finishedSigned else Gen.finishedUnsigned
        .half (finished (.ofInt (interpolate weight e0 e1))).toNatClampNeg
      color ++ [.one]

end Shaders.DataFormat
