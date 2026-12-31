import Shaders.DataFormat.Table

/-!
# What a decoder gives

A block is a number whose lowest byte is the first one in memory. Decoding it gives all of its texels, along the rows, each with red, green, blue and alpha.
-/

namespace Shaders.DataFormat

/-- A channel of a texel that was decoded. -/
inductive Component where
  /-- A quotient. -/
  | over (n : Int) (d : Nat)
  /-- `n * 2 ^ e`. -/
  | scaled (n : Nat) (e : Int)
  /-- The bits of a floating point number of 16 bits. -/
  | half (bits : Nat)
  /-- A number of `bits` bits, or the negative of it, which whoever decodes may extend to more bits before it is divided by the greatest one of as many bits (§22.5, §22.7). -/
  | extended (isNegative : Bool) (bits n : Nat)
  /-- The text leaves a choice; the first one is taken here. -/
  | either (this other : Component)
  /-- The text says that it can be anything; this one is taken here. -/
  | anything (this : Component)
deriving DecidableEq, Repr, Inhabited

namespace Component

def zero : Component := .over 0 1
def one : Component := .over 1 1

/-- “divided by 255 for the final floating point representation” (§22.1). -/
def byte (n : Int) : Component := .over n 255

end Component

/-- The texels of a block, along its rows. -/
abbrev Texels := Array (List Component)

/-- The texels of a block of this size, each from its place. -/
def texelsOf (width height : Nat) (of : Nat → Nat → List Component) : Texels :=
  .ofFn fun (i : Fin (width * height)) => of (i.val % width) (i.val / width)

/-- A number of `count` bits in two's complement. -/
def signed (count n : Nat) : Int := if n ≥ 2 ^ (count - 1) then (n : Int) - 2 ^ count else n

/-- “256 × (256 × (… (256 × q0 + q1) …) + q6) + q7” (§22): the eight bytes from `first` on, where the first one in memory is the highest. -/
def bigEndian (block first : Nat) : Nat := (List.range 8).foldl (fun n i => n * 256 + slice block (8 * (first + i) + 7) (8 * (first + i))) 0

def clampTo (low high x : Int) : Int := max low (min high x)

/-- “simple bit replication from the most significant bit of the value” (§23.13): the bits of a number of `bits` bits again and again, up to `width` of them. -/
def replicated (value bits width : Nat) : Nat := if bits = 0 then 0 else join ((List.range width).map fun i => (if value.testBit (bits - 1 - i % bits) then 1 else 0, 1))

end Shaders.DataFormat
