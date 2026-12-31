import Crypto.Basic.Bytes
import Crypto.Number.Field
import Crypto.Number.Primes

/-!
# X25519

RFC 7748, 5: the u-coordinate of a multiple on Curve25519, by the Montgomery ladder as the RFC writes it, with the scalar and the
coordinate decoded from 32 bytes in little-endian order.
-/

namespace Crypto.X25519

/-- The modulus of Curve25519 (see RFC 7748, 4.1). -/
abbrev p : Nat := 2 ^ 255 - 19

instance : IsPrime p := ⟨Primes.p25519⟩

/-- (486662 - 2) / 4 (RFC 7748, 5). -/
def a24 : Nat := 121665

/-- A u-coordinate from 32 bytes: the most significant bit of the last one is masked, and what is not below p is taken modulo p,
since the RFC asks that non-canonical values be accepted (5). -/
def decodeU (u : ByteArray) : Nat := toNatLE (tabulate 32 fun i => if i = 31 then u[31]! &&& 0x7f else u[i]!) % p

/-- A scalar from 32 bytes: the three least significant bits of the first one and the most significant of the last cleared, and
the second most significant of the last set (5). -/
def decodeScalar (k : ByteArray) : Nat :=
  toNatLE (tabulate 32 fun i => if i = 0 then k[0]! &&& 248 else if i = 31 then (k[31]! &&& 127) ||| 64 else k[i]!)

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

/-- The u-coordinate of the k-th multiple of the point with u-coordinate u (5): the ladder over 255 bits, the last swap, and
x₂ · z₂^(p - 2). -/
def scalarMult (k u : Nat) : Nat :=
  let x1 : Field p := u
  let state := ladder k x1 255 ⟨1, 0, x1, 1, false⟩
  let (x2, _) := cswap state.swap state.x2 state.x3
  let (z2, _) := cswap state.swap state.z2 state.z3
  (x2 * z2 ^ (p - 2)).val

/-- X25519(k, u) (RFC 7748, 5): 32 bytes, or `none` when the scalar or the u-coordinate has another length. -/
def derive (k u : ByteArray) : Option ByteArray :=
  if k.size = 32 ∧ u.size = 32 then some (ofNatLE 32 (scalarMult (decodeScalar k) (decodeU u))) else none

/-- The u-coordinate of the base point, 9 (see RFC 7748, 4.1). -/
def basePoint : ByteArray := ofNatLE 32 9

/-- The shared secret of Diffie-Hellman with X25519 (6.1), with the check that it is not all zeros, which the RFC leaves to
the protocol: as a function of its own, since Web Crypto asks for it and TLS does too. -/
def isAllZero (secret : ByteArray) : Bool := secret.toList.all (· == 0)

end Crypto.X25519
