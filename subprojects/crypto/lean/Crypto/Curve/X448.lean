import Crypto.Curve.X25519

/-!
# X448

RFC 7748, 5: the u-coordinate of a multiple on Curve448, by the same ladder as X25519's with the constants of this curve: "The
constant a24 is (486662 - 2) / 4 = 121665 for curve25519/X25519 and (156326 - 2) / 4 = 39081 for curve448/X448."
-/

namespace Crypto.X448

/-- The modulus of Curve448 (see RFC 7748, 4.2). -/
abbrev p : Nat := 2 ^ 448 - 2 ^ 224 - 1

set_option exponentiation.threshold 600 in
instance : IsPrime p := ⟨Primes.p448⟩

/-- (156326 - 2) / 4 (RFC 7748, 5). -/
def a24 : Nat := 39081

/-- A u-coordinate from 56 bytes, of which no bit is masked; what is not below p is taken modulo p (RFC 7748, 5). -/
def decodeU (u : ByteArray) : Nat := toNatLE u % p

/-- A scalar from 56 bytes: "set the two least significant bits of the first byte to 0, and the most significant bit of the last
byte to 1" (RFC 7748, 5). -/
def decodeScalar (k : ByteArray) : Nat :=
  toNatLE (tabulate 56 fun i => if i = 0 then k[0]! &&& 252 else if i = 55 then k[55]! ||| 128 else k[i]!)

/-- The state of the ladder: x₂, z₂, x₃, z₃ and `swap`. -/
structure Ladder where
  (x2 z2 x3 z3 : Field p)
  swap : Bool

/-- The two pairs, swapped when `swap` is true (cswap). -/
def cswap (swap : Bool) (a b : Field p) : Field p × Field p := if swap then (b, a) else (a, b)

/-- One step of the ladder for the bit `kt` of the scalar (5). -/
def step (x1 : Field p) (state : Ladder) (kt : Bool) : Ladder :=
  let swap := state.swap ^^ kt
  let (x2, x3) := cswap swap state.x2 state.x3
  let (z2, z3) := cswap swap state.z2 state.z3
  let A := x2 + z2
  let AA := A ^ 2
  let B := x2 - z2
  let BB := B ^ 2
  let E := AA - BB
  let C := x3 + z3
  let D := x3 - z3
  let DA := D * A
  let CB := C * B
  ⟨AA * BB, E * (AA + (a24 : Field p) * E), (DA + CB) ^ 2, x1 * (DA - CB) ^ 2, kt⟩

/-- The steps for the bits from `t - 1` down to 0. -/
def ladder (k : Nat) (x1 : Field p) : (t : Nat) → Ladder → Ladder
  | 0, state => state
  | t + 1, state => ladder k x1 t (step x1 state (k.testBit t))

/-- The u-coordinate of the k-th multiple of the point with u-coordinate u (5): the ladder over 448 bits, the last swap, and x₂
· z₂^(p - 2). -/
def scalarMult (k u : Nat) : Nat :=
  let x1 : Field p := u
  let state := ladder k x1 448 ⟨1, 0, x1, 1, false⟩
  let (x2, _) := cswap state.swap state.x2 state.x3
  let (z2, _) := cswap state.swap state.z2 state.z3
  (x2 * z2 ^ (p - 2)).val

/-- X448(k, u) (RFC 7748, 5): 56 bytes, or `none` when the scalar or the u-coordinate has another length. -/
def derive (k u : ByteArray) : Option ByteArray :=
  if k.size = 56 ∧ u.size = 56 then some (ofNatLE 56 (scalarMult (decodeScalar k) (decodeU u))) else none

/-- The u-coordinate of the base point, 5 (see RFC 7748, 4.2). -/
def basePoint : ByteArray := ofNatLE 56 5

end Crypto.X448
