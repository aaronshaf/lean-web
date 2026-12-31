import Crypto.Curve.Nist

/-!
# The order of the base point of P-521

The kernel computes the multiple n·G by double-and-add, a module for each curve, for that takes it some time.
-/

namespace Crypto.Curves

/-- Whether a point is the one at infinity, for the kernel to look at that alone and not at a proof that a point lies on the curve. -/
private def isInfinity {c : Curve} : Point c → Bool
  | .infinity => true
  | .affine .. => false

private theorem eq_infinity {c : Curve} : {q : Point c} → isInfinity q = true → q = .infinity
  | .infinity, _ => rfl

set_option maxRecDepth 100000 in
/-- spec 063 FR5: the base point of P-521 has the order n that the curve says (SP 800-186, 3.2.1). -/
theorem P521.order : (Point.base P521).mul P521.n = .infinity := eq_infinity (by decide +kernel)

end Crypto.Curves
