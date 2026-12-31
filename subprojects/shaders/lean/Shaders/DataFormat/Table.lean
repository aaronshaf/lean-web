import Std

/-!
# What the tables and the code of the Khronos Data Format Specification are made of

The types that the generated modules of `Gen/` have, and the few functions that the code of the text uses and doesn't write down.
-/

namespace Shaders.DataFormat

/-! ## Bits -/

/-- The bits of a number between two places: “`T[7:5]`” (§23.12). -/
def slice (n high low : Nat) : Nat := n >>> low % 2 ^ (high + 1 - low)

/-- Bits beside each other, the highest first, each with their number: “`{ T[7:5], T[1:0] }`” (§23.12). -/
def join (all : List (Nat × Nat)) : Nat := all.foldl (fun n (bits, count) => n <<< count ||| bits) 0

/-- A layout of bits: the names of its fields, each with the places of its bits, the highest first. -/
abbrev Fields := List (String × List (Nat × Nat))

/-- A field of a block with this layout; 0 where it has none of that name. -/
def Fields.get (fields : Fields) (block : Nat) (name : String) : Nat :=
  join (((fields.lookup name).getD []).map fun (high, low) => (slice block high low, high + 1 - low))

/-- How many bits a field has. -/
def Fields.width (fields : Fields) (name : String) : Nat := ((fields.lookup name).getD []).foldl (fun n (high, low) => n + (high + 1 - low)) 0

/-! ## Mixtures -/

/-- What the code of a texel stands for in S3TC and RGTC (§18, §19): so many parts of the one and of the other of two values, or the least or the greatest number that there is. -/
inductive Mixture where
  | between (first second : Nat)
  | least
  | greatest
deriving DecidableEq, Repr

/-! ## BPTC -/

/-- §20.1: “Full descriptions of the BPTC mode columns”. Each is a number of bits, but for the first. -/
structure Bc7Mode where
  subsets : Nat
  partition : Nat
  rotation : Nat
  selection : Nat
  color : Nat
  alpha : Nat
  ownParity : Nat
  sharedParity : Nat
  index : Nat
  second : Nat
deriving Repr, Inhabited

/-- §20.2: a mode of BC6H, with the elements of its blocks behind the number of the mode. -/
structure Bc6hMode where
  number : Nat
  modeBits : Nat
  isTransformed : Bool
  /-- The bits that choose the partition: a mode without them has one subset. -/
  partition : Nat
  /-- The bits of each channel of the first endpoint, and of all endpoints after they are transformed. -/
  endpoint : Nat
  /-- Those of red, green and blue of the other endpoints, where these are differences. -/
  deltas : List Nat
  /-- “Each element is of the form v^a..b.” -/
  elements : List (String × Nat × Nat)
deriving Repr, Inhabited

/-! ## ASTC -/

/-- The range of the integers of a sequence, from 0 up to one less than `3 ^ trits * 5 ^ quints * 2 ^ bits` (§23.12). -/
structure Range where
  trits : Nat
  quints : Nat
  bits : Nat
deriving DecidableEq, Repr, Inhabited

/-- How many integers there are. -/
def Range.count (r : Range) : Nat := 3 ^ r.trits * 5 ^ r.quints * 2 ^ r.bits

/-- How many bits a sequence of integers has: “ceil( num_weights * 8 * trits_in_weight_range / 5 ) + ceil( num_weights * 7 * quints_in_weight_range / 3 ) + num_weights * bits_in_weight_range” (§23.21). -/
def Range.size (r : Range) (count : Nat) : Nat := (count * 8 * r.trits + 4) / 5 + (count * 7 * r.quints + 2) / 3 + count * r.bits

/-- A bit of the block mode (§23.10). -/
inductive ModeBit where
  | is (value : Bool)
  /-- “Bit positions with a value of x are ignored for purposes of determining if a block is a void-extent block or reserved”. -/
  | any
  /-- “The D_P bit is set to indicate dual-plane mode.” -/
  | dual
  /-- “a low/high-precision bit P” -/
  | precision
  | width (bit : Nat)
  | height (bit : Nat)
  /-- “a 3-bit range value ρ” -/
  | range (bit : Nat)
deriving DecidableEq, Repr

/-- A row of the layouts of the block mode: the bits 10 to 0, and the size of the weight grid, each side with whether the bits of the layout are added. -/
structure BlockMode where
  bits : List ModeBit
  width : Option (Nat × Bool)
  height : Option (Nat × Bool)
  isVoidExtent : Bool
deriving Repr, Inhabited

/-- §23.13: “The initial inputs to the procedure are denoted A (9 bits), B (9 bits), C (9 bits) and D (3 bits)”. A and B say of each of their bits, the highest first, which bit of the value it is. -/
structure Unquantization where
  a : List (Option Nat)
  b : List (Option Nat)
  c : Nat
deriving Repr, Inhabited

/-- `color` in the code of §23.14: four integers. -/
structure Color where
  r : Int32
  g : Int32
  b : Int32
  a : Int32
deriving DecidableEq, Repr, Inhabited

/-! ## What the code of the text uses -/

/-- `clamp( red, 0, 0xFFF )`. -/
def clamp (x low high : Int32) : Int32 := if x < low then low else if high < x then high else x

/-- `signextend( vd0, 7 )`: the two's-complement number of so many bits. -/
def signextend (x bits : Int32) : Int32 :=
  let up := 32 - bits
  (x <<< up) >>> up

/-- `count_bits( n )`: how many bits of a number are set. -/
def count_bits (n : Int32) : Int32 := (List.range 32).foldl (fun count i => count + ((n >>> Int32.ofNat i) &&& 1)) 0

/-- `floor( a / b )`, where the quotient of two integers without a sign is one already. -/
def floor (n : Int32) : Int32 := n

/-- `ceil( a / b )`. -/
def ceiling (a b : Int32) : Int32 := (a + b - 1) / b

end Shaders.DataFormat
