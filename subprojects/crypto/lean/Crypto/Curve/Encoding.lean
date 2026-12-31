import Crypto.Basic.Bytes
import Crypto.Basic.Lemmas
import Crypto.Curve.Point

/-!
# Points as strings of bytes

SEC 1, 2.3.3 and 2.3.4: the point at infinity as one byte 0, other points with both coordinates after the byte 4, or compressed:
the x-coordinate after 2 or 3, which says whether y is even.
-/

namespace Crypto

/-- How many bytes a coordinate has, ⌈log₂ p / 8⌉ (see SEC 1, 2.3.5). -/
def Curve.fieldSize (c : Curve) : Nat := (c.p.log2 + 8) / 8

/-- A coordinate has at least one byte. -/
theorem Curve.fieldSize_pos (c : Curve) : 0 < c.fieldSize := by
  unfold Curve.fieldSize; omega

/-- A number below `p` has room in the bytes of a coordinate. -/
theorem Curve.lt_fieldSize {c : Curve} (x : Field c.p) : x.val < 256 ^ c.fieldSize := by
  refine Nat.lt_trans x.lt (Nat.lt_of_lt_of_le Nat.lt_log2_self ?_)
  rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right Nat.two_pos (by unfold Curve.fieldSize; omega)

namespace Point

variable {c : Curve}

/-- The bytes of a point (SEC 1, 2.3.3), compressed or not. -/
def encode (compressed : Bool) : Point c → ByteArray
  | .infinity => ByteArray.empty.push 0
  | .affine x y _ =>
    if compressed then (ByteArray.empty.push (if y.val % 2 = 0 then 2 else 3)) ++ ofNatBE c.fieldSize x.val
    else ByteArray.empty.push 4 ++ ofNatBE c.fieldSize x.val ++ ofNatBE c.fieldSize y.val

/-- A coordinate from its bytes (see SEC 1, 2.3.6): `none` when it is not below `p`. -/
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
    if m[0]! = 0 then some .infinity else none
  else if m.size = l + 1 then
    if m[0]! = 2 ∨ m[0]! = 3 then
      (coordinate? (m.extract 1 m.size)).bind fun x => withX x (m[0]! = 3)
    else none
  else if m.size = 2 * l + 1 then
    if m[0]! = 4 then
      (coordinate? (m.extract 1 (l + 1))).bind fun x =>
        (coordinate? (m.extract (l + 1) m.size)).bind fun y =>
          if h : y * y = x * x * x + c.a * x + c.b then some (.affine x y h) else none
    else none
  else none

/-- A coordinate is read back from its bytes. -/
theorem coordinate?_ofNatBE {c : Curve} (x : Field c.p) : coordinate? (ofNatBE c.fieldSize x.val) = some x := by
  unfold coordinate?
  simp only [toNatBE_ofNatBE (Curve.lt_fieldSize x)]
  rw [dite_eq_left x.lt]

/-- A point is its coordinates. -/
theorem affine_eq {c : Curve} {x y z : Field c.p} {hy : y * y = x * x * x + c.a * x + c.b} {hz : z * z = x * x * x + c.a * x + c.b}
    (h : y = z) : Point.affine x y hy = Point.affine x z hz := by
  subst h; rfl

/-- A point is found from its x and whether its y is odd. -/
theorem withX_self {c : Curve} {x y : Field c.p} (on : y * y = x * x * x + c.a * x + c.b) {odd : Bool}
    (h : (y.val % 2 = 1) = odd) : withX x odd = some (.affine x y on) := by
  have three := c.three_mod_four
  have root := Field.sqrt_isSome three y
  rw [on] at root
  unfold withX
  split
  · next none => rw [none] at root; exact absurd root (by simp)
  · next beta found =>
    have square := Field.mul_self_of_sqrt found
    have either : beta = y ∨ beta = -y := by
      have : (beta - y) * (beta + y) = 0 := by grind
      rcases Lean.Grind.Field.of_mul_eq_zero this with a | a
      · left; grind
      · right; grind
    dsimp only
    by_cases same : beta = y
    · rw [ite_eq_left (by rw [same]; exact h)]
      exact congrArg some (affine_eq same)
    · -- The root is the other one, so that neither is 0 and their last bits differ.
      have opposite := either.resolve_left same
      have nonzero : y ≠ 0 := fun zero => same (by rw [opposite, zero]; grind)
      have parity := Field.neg_val_mod_two (by omega) nonzero
      have other : ¬(beta.val % 2 = 1) = (odd = true) := by
        rw [← h, opposite, parity]
        intro eq
        have := Iff.of_eq eq
        omega
      rw [ite_eq_right other, ite_eq_right fun zero => nonzero (by grind)]
      exact congrArg some (affine_eq (by grind))

/-- spec 063 FR5: decoding the bytes of a point gives the point, compressed or not, whatever the curve and the point are: no
point is refused. -/
theorem decode_encode {c : Curve} (compressed : Bool) (P : Point c) : decode (encode compressed P) = some P := by
  have pos := c.fieldSize_pos
  -- The first byte, and the bytes after it.
  have first (b : UInt8) (rest : ByteArray) : (ByteArray.empty.push b ++ rest)[0]! = b :=
    getElem!_append_left (a := ByteArray.empty.push b) (i := 0) (by simp)
  cases P with
  | infinity => rfl
  | affine x y on =>
    have sx : (ofNatBE c.fieldSize x.val).size = c.fieldSize := size_ofNatBE _ _
    have sy : (ofNatBE c.fieldSize y.val).size = c.fieldSize := size_ofNatBE _ _
    cases compressed with
    | true =>
      have size (b : UInt8) : (ByteArray.empty.push b ++ ofNatBE c.fieldSize x.val).size = c.fieldSize + 1 := by
        rw [ByteArray.size_append, sx, ByteArray.size_push, ByteArray.size_empty]; omega
      have rest (b : UInt8) : (ByteArray.empty.push b ++ ofNatBE c.fieldSize x.val).extract 1 (c.fieldSize + 1) =
          ofNatBE c.fieldSize x.val :=
        ByteArray.extract_append_eq_right (by simp) (by rw [sx, ByteArray.size_push, ByteArray.size_empty]; omega)
      simp only [encode, decode, ite_true, size, first, rest]
      rw [ite_eq_right (by omega), ite_eq_left (by split <;> decide), coordinate?_ofNatBE, Option.bind_some]
      refine withX_self on ?_
      split
      · next even => simp [even]
      · next odd => simp; omega
    | false =>
      have size : (ByteArray.empty.push 4 ++ ofNatBE c.fieldSize x.val ++ ofNatBE c.fieldSize y.val).size =
          2 * c.fieldSize + 1 := by
        rw [ByteArray.size_append, ByteArray.size_append, sx, sy, ByteArray.size_push, ByteArray.size_empty]; omega
      have restX : (ByteArray.empty.push 4 ++ ofNatBE c.fieldSize x.val ++ ofNatBE c.fieldSize y.val).extract 1
          (c.fieldSize + 1) = ofNatBE c.fieldSize x.val := by
        rw [ByteArray.append_assoc, Nat.add_comm c.fieldSize 1]
        exact (ByteArray.extract_append_size_add' (a := ByteArray.empty.push 4) (i := 0) (by simp)).trans
          (ByteArray.extract_append_eq_left sx.symm)
      have restY : (ByteArray.empty.push 4 ++ ofNatBE c.fieldSize x.val ++ ofNatBE c.fieldSize y.val).extract
          (c.fieldSize + 1) (2 * c.fieldSize + 1) = ofNatBE c.fieldSize y.val :=
        ByteArray.extract_append_eq_right (by rw [ByteArray.size_append, sx, ByteArray.size_push, ByteArray.size_empty]; omega)
          (by rw [ByteArray.size_append, sx, sy, ByteArray.size_push, ByteArray.size_empty]; omega)
      have head : (ByteArray.empty.push 4 ++ ofNatBE c.fieldSize x.val ++ ofNatBE c.fieldSize y.val)[0]! = 4 := by
        rw [ByteArray.append_assoc]; exact first _ _
      simp only [encode, decode, Bool.false_eq_true, ite_false, size, head, restX, restY]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_true, ite_true, coordinate?_ofNatBE,
        coordinate?_ofNatBE, Option.bind_some, Option.bind_some, dite_eq_left on]

end Point

end Crypto
