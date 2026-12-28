import Crypto.Basic.Bytes
import Crypto.Curve.Point

/-!
# Points as strings of bytes

SEC 1, 2.3.3 and 2.3.4: the point at infinity as one byte 0, other points with both coordinates after the byte 4, or compressed:
the x-coordinate after 2 or 3, which says whether y is even.
-/

namespace Crypto

/-- How many bytes a coordinate has, ⌈log₂ p / 8⌉ (SEC 1, 2.3.5). -/
def Curve.fieldSize (c : Curve) : Nat := (c.p.log2 + 8) / 8

namespace Point

variable {c : Curve}

/-- The bytes of a point (SEC 1, 2.3.3), compressed or not. -/
def encode (compressed : Bool) : Point c → ByteArray
  | .infinity => ByteArray.empty.push 0
  | .affine x y _ =>
    if compressed then (ByteArray.empty.push (if y.val % 2 = 0 then 2 else 3)) ++ ofNatBE c.fieldSize x.val
    else ByteArray.empty.push 4 ++ ofNatBE c.fieldSize x.val ++ ofNatBE c.fieldSize y.val

/-- A coordinate from its bytes (SEC 1, 2.3.6): `none` when it is not below `p`. -/
def coordinate? (bytes : ByteArray) : Option (Field c.p) :=
  let n := toNatBE bytes
  if h : n < c.p then some ⟨n, h⟩ else none

/-- The point of two coordinates, if they are below `p` and on the curve. -/
def ofCoordinates? (x y : Nat) : Option (Point c) :=
  if hx : x < c.p then
    if hy : y < c.p then
      let (x, y) : Field c.p × Field c.p := (⟨x, hx⟩, ⟨y, hy⟩)
      if h : y * y = x * x * x + c.a * x + c.b then some (.affine x y h) else none
    else none
  else none

/-- The point whose x-coordinate is `x` and whose y is even or odd as `odd` says (SEC 1, 2.3.4, step 2.4.1): `none` when
x³ + ax + b has no square root. When the root is 0, the other one would be p - 0, which is no field element: then only an even
y is a point. -/
def withX (x : Field c.p) (odd : Bool) : Option (Point c) :=
  match h : (x * x * x + c.a * x + c.b).sqrt? with
  | none => none
  | some beta =>
    have square := Field.mul_self_of_sqrt h
    if (beta.val % 2 = 1) = odd then some (.affine x beta square)
    else if beta = 0 then none
    else some (.affine x (-beta) (by grind))

/-- The point of a string of bytes (SEC 1, 2.3.4), or `none` for a string that is no point of the curve: of another length,
with another first byte, with a coordinate that is not below `p`, or off the curve. -/
def decode (m : ByteArray) : Option (Point c) :=
  let l := c.fieldSize
  if m.size = 1 then
    if m.get! 0 = 0 then some .infinity else none
  else if m.size = l + 1 then
    if m.get! 0 = 2 ∨ m.get! 0 = 3 then
      (coordinate? (m.extract 1 m.size)).bind fun x => withX x (m.get! 0 = 3)
    else none
  else if m.size = 2 * l + 1 then
    if m.get! 0 = 4 then
      (coordinate? (m.extract 1 (l + 1))).bind fun x =>
        (coordinate? (m.extract (l + 1) m.size)).bind fun y =>
          if h : y * y = x * x * x + c.a * x + c.b then some (.affine x y h) else none
    else none
  else none

end Point

end Crypto
