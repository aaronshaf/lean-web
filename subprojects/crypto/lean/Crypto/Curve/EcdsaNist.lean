import Crypto.Curve.AssocProof
import Crypto.Curve.EcdsaProof
import Crypto.Curve.Order.P256
import Crypto.Curve.Order.P384
import Crypto.Curve.Order.P521

/-!
# ECDSA on the curves of NIST: verification accepts what signing gives

`Ecdsa.verify_sign` with nothing left to assume. Points are added associatively (`Point.add_assoc`), which needs that the curve is smooth; n is prime
(`Crypto.Number.Primes`); and n·G is the point at infinity (`Crypto.Curve.Order`).
-/

namespace Crypto.Curves

/-- spec 063 FR5: on P-256, P-384 and P-521 verification accepts every signature that signing gives with the private key of a public key, for every hash
function, message and number k. -/
theorem verify_sign {c : Curve} (nist : c = P256 ∨ c = P384 ∨ c = P521) {hash : Hash} {d k : Nat} {q : Point c} {message : ByteArray}
    {r s : Nat} (key : c.publicKey d = some q) (signed : Ecdsa.sign c hash d k message = some (r, s)) :
    Ecdsa.verify c hash q message r s = true := by
  rcases nist with rfl | rfl | rfl
  · exact Ecdsa.verify_sign (Point.add_assoc (by decide +kernel)) P256.order key signed
  · exact Ecdsa.verify_sign (Point.add_assoc (by decide +kernel)) P384.order key signed
  · exact Ecdsa.verify_sign (Point.add_assoc (by decide +kernel)) P521.order key signed

/-- spec 063 FR5: and it accepts every signature of deterministic ECDSA on them. -/
theorem verify_signDeterministic {c : Curve} (nist : c = P256 ∨ c = P384 ∨ c = P521) {hash : Hash} {d : Nat} {q : Point c} {message : ByteArray}
    {r s : Nat} (key : c.publicKey d = some q) (signed : Ecdsa.signDeterministic c hash d message = some (r, s)) :
    Ecdsa.verify c hash q message r s = true := by
  rcases nist with rfl | rfl | rfl
  · exact Ecdsa.verify_signDeterministic (Point.add_assoc (by decide +kernel)) P256.order key signed
  · exact Ecdsa.verify_signDeterministic (Point.add_assoc (by decide +kernel)) P384.order key signed
  · exact Ecdsa.verify_signDeterministic (Point.add_assoc (by decide +kernel)) P521.order key signed

end Crypto.Curves
