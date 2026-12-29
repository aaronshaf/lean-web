import Crypto.Curve.Ecdh
import Crypto.Curve.Nist

/-!
# Examples of the curves

What the kernel computes of P-256: the public key of RFC 6979's example, in eight parts that each theorem checks by itself, since
a whole multiplication takes more memory than a module may. `Test/CurveKey.lean` has the last four and the key, and
`Test/CurvePoints.lean` the points and the limits. NIST's and Wycheproof's vectors run in the suites `crypto/cavp`, `crypto/acvp`
and `crypto/wycheproof`.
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

end Crypto.Test.Curve
