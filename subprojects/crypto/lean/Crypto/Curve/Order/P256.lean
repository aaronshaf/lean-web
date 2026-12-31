import Crypto.Curve.Order.Parts

/-!
# The order of the base point of P-256

The kernel computes the multiple n·G by double-and-add, 64 bits in a theorem (`After`).
-/

namespace Crypto.Curves

set_option maxRecDepth 100000 in
private theorem P256.after192 : After P256 192 (pointAt P256
    0xb9cdba7bfd6dadb74e360dbd5aa41547daa0afb084de8807cd635be8e4398ffc
    0x6422e5623a2035b7f4c596afa4bde2261698be60c7b910bdeee0554b1882c80) :=
  .next (count := 64) (After.start P256) (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P256.after128 : After P256 128 (pointAt P256
    0x8748c7d085779cd58a8899e9edeae71b210c293b42286c1cd5da5cd76d1d1bd3
    0xed9665185905b41dab7f4487caf56539c968ff826be42303b0d2bc6a71773d50) :=
  .next (count := 64) P256.after192 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P256.after64 : After P256 64 (pointAt P256
    0xeaef3f9397aa11eae181bcd301a4f0cd2cd3a385d7f55475ec244615723ffd73
    0xa7adfad21fd25aa843cc606fde459f266a68121774d939ffba876525f3cb6ff0) :=
  .next (count := 64) P256.after128 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem P256.after0 : After P256 0 .infinity :=
  .next (count := 64) P256.after64 (by decide +kernel)

/-- spec 063 FR5: the base point of P-256 has the order n that the curve says (SP 800-186, 3.2.1.3). -/
theorem P256.order : (Point.base P256).mul P256.n = .infinity := P256.after0.mul

end Crypto.Curves
