import Crypto.Curve.Ecdh
import Crypto.Curve.Nist

/-!
# Examples of the curves

What the kernel computes of P-256: the public key of RFC 6979's example, in eight parts that each theorem checks by itself, since
a whole multiplication takes more memory than a module may; points read and written; and a case on each side of each limit.
NIST's and Wycheproof's vectors run in the suites `crypto/cavp`, `crypto/acvp` and `crypto/wycheproof`.
-/

namespace Crypto.Test.Curve

open Crypto Crypto.Curves

/-- The private key of RFC 6979, A.2.5. -/
def x : Nat := 0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721

/-- A point of P-256 by its coordinates. -/
def pointAt (px py : Nat) : Point P256 := (Point.ofCoordinates? px py).getD .infinity

/-- The points after each 32 bits of x, by double-and-add from the most significant one. -/
def checkpoint : Nat → Point P256
  | 1 => pointAt 0x7e99ffc2a617a781320b7851483551a228c6087959d44f8864166ff209c88643
    0x2c72912c2b4ea7a6d13ac35dd3385d4f8eea7a737bcfd0df3de2051bb421485d
  | 2 => pointAt 0xa6d3161d761d59ee91db963c2ee3d19f8e419bb387d0d835d2670b50de78983d
    0x186ab4f272a25c4b6ac5af30bd7f2fc360f7f629a0b69f18abdb00ca8d2a4e2b
  | 3 => pointAt 0x4bf4dec70ac26d6ccfe3193589603f83025d4dbb027ec4236edfdd90d9cc163
    0x1b78be14a29c597ac09b868596844de967838249ba3d4b0260d9dfa246396a58
  | 4 => pointAt 0xcb996a390b707820d346cd1d350b6fc59278049bbe8a19cec59b0feb8218d76f
    0xb6b2df57556f5f26df9359df887eca6ff1ba63bf47c0116921816c94d87eaa5
  | 5 => pointAt 0x8c9881833911871acbe9ca52fd6c7872d4e7b4cab919263929860bfbcf982a5f
    0x8f1beecae91fd9f3b2b717f72c2e0d9213121ce06611fe5bc772a1893085c9bb
  | 6 => pointAt 0xbf36c92b345dcad08125e8a9d0bcc5df21dbcb7161ed14f43b979a9fc39968b9
    0x29e504e614c0412e1385b24cc79abb037b1fef1dd5aa173221e20ba9b55871fd
  | 7 => pointAt 0xea14ba701904016a456d27776ae917dc47a98ab50fe24e560729f3dbc89a76ea
    0xd64aa764cfd65afbe60cf326984025e8a8f866f6ea0100c4b83335b1d4d8357c
  | 8 => pointAt 0x60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6
    0x7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299
  | _ => .infinity

set_option maxRecDepth 100000 in
theorem part1 : Point.mulGo (Point.base P256) (x >>> 224) 32 .infinity = checkpoint 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem part2 : Point.mulGo (Point.base P256) (x >>> 192) 32 (checkpoint 1) = checkpoint 2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem part3 : Point.mulGo (Point.base P256) (x >>> 160) 32 (checkpoint 2) = checkpoint 3 := by decide +kernel

set_option maxRecDepth 100000 in
theorem part4 : Point.mulGo (Point.base P256) (x >>> 128) 32 (checkpoint 3) = checkpoint 4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem part5 : Point.mulGo (Point.base P256) (x >>> 96) 32 (checkpoint 4) = checkpoint 5 := by decide +kernel

set_option maxRecDepth 100000 in
theorem part6 : Point.mulGo (Point.base P256) (x >>> 64) 32 (checkpoint 5) = checkpoint 6 := by decide +kernel

set_option maxRecDepth 100000 in
theorem part7 : Point.mulGo (Point.base P256) (x >>> 32) 32 (checkpoint 6) = checkpoint 7 := by decide +kernel

set_option maxRecDepth 100000 in
theorem part8 : Point.mulGo (Point.base P256) (x >>> 0) 32 (checkpoint 7) = checkpoint 8 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The last point is RFC 6979's public key U (A.2.5), with both coordinates there. -/
theorem checkpoint_eight : (Point.ofCoordinates? 0x60FED4BA255A9D31C961EB74C6356D68C049B8923B61FA6CE669622E60F29FB6
    0x7903FE1008B8BC99A41AE9E95628BC64F2F1B20C2D7E9F5177A3C294D4462299 : Option (Point P256)) = some (checkpoint 8) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR3, FR5: the public key of RFC 6979's private key on P-256 (A.2.5), as the kernel computes it. -/
theorem public_key : (P256.publicKey x : Option (Point P256)) = some (checkpoint 8) := by
  have range : 0 < x ∧ x < P256.n := by decide +kernel
  rw [Curve.publicKey, ite_eq_left range, Point.mul, show x.log2 + 1 = 224 + 32 by decide +kernel, Point.mulGo_add, part1,
    show 224 = 192 + 32 from rfl, Point.mulGo_add, part2, show 192 = 160 + 32 from rfl, Point.mulGo_add, part3,
    show 160 = 128 + 32 from rfl, Point.mulGo_add, part4, show 128 = 96 + 32 from rfl, Point.mulGo_add, part5,
    show 96 = 64 + 32 from rfl, Point.mulGo_add, part6, show 64 = 32 + 32 from rfl, Point.mulGo_add, part7,
    show 32 = 0 + 32 from rfl, Point.mulGo_add, part8]
  rfl

set_option maxRecDepth 100000 in
/-- spec 063 FR3: the generator of P-256 in both encodings, and back (SEC 1, 2.3.3 and 2.3.4). -/
theorem encodings :
    (Point.base P256).encode true = ofNatBE 33 0x036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296 ∧
      (Point.decode ((Point.base P256).encode true) : Option (Point P256)) = some (Point.base P256) ∧
      (Point.decode ((Point.base P256).encode false) : Option (Point P256)) = some (Point.base P256) ∧
      (Point.decode (ByteArray.empty.push 0) : Option (Point P256)) = some .infinity := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR15: what is no point of the curve (SEC 1, 2.3.4): another first byte; another length; a coordinate that is p, not
below it; a point off the curve; and an x for which x³ - 3x + b has no square root, which 4 is. -/
theorem points_refused :
    let none? (m : ByteArray) := (Point.decode m : Option (Point P256)).isNone
    none? ((Point.base P256).encode true |>.set! 0 5) ∧ none? (ByteArray.empty.push 1) ∧
      none? (((Point.base P256).encode true).extract 0 32) ∧
      none? (ByteArray.empty.push 2 ++ ofNatBE 32 p256) ∧
      none? ((Point.base P256).encode false |>.set! 64 0) ∧
      none? (ByteArray.empty.push 2 ++ ofNatBE 32 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR15: a private key is from 1 to n - 1 (SEC 1, 3.2.1), for ECDH too (3.3.1), and the point at infinity is no valid
public key (3.2.2.1). -/
theorem key_limits :
    P256.publicKey 0 = none ∧ P256.publicKey P256.n = none ∧ Ecdh.derive P256 0 (Point.base P256) = none ∧
      Ecdh.derive P256 P256.n (Point.base P256) = none ∧ (Point.infinity : Point P256).isValid = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Crypto.Test.Curve
