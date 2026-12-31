import Crypto.Curve.Nist

/-!
# A long multiplication in parts

That n·G is the point at infinity takes the kernel a double-and-add for each bit of n, and all of it at once takes twelve gigabytes for P-521. Here it is said after which bits
there is which point (`After`), so that each part is a theorem of its own, which takes one. The points between are only named: whoever names a wrong one has no proof.
-/

namespace Crypto.Curves

/-- The coordinates of a point, for the kernel to compare these and no proof that they are on the curve. -/
def coordinates {c : Curve} : Point c → Option (Nat × Nat)
  | .infinity => none
  | .affine x y _ => some (x.val, y.val)

theorem coordinates_inj {c : Curve} : {p q : Point c} → coordinates p = coordinates q → p = q
  | .infinity, .infinity, _ => rfl
  | .infinity, .affine .., h | .affine .., .infinity, h => by simp [coordinates] at h
  | .affine x y _, .affine x' y' _, h => by
    simp only [coordinates, Option.some.injEq, Prod.mk.injEq] at h
    have hx : x = x' := by cases x; cases x'; simp_all
    have hy : y = y' := by cases y; cases y'; simp_all
    subst hx hy
    rfl

/-- The point with these coordinates; the one at infinity where they are none of the curve. -/
def pointAt (c : Curve) (x y : Nat) : Point c :=
  let (x, y) := (Field.ofNat x, Field.ofNat y)
  if on : y * y = x * x * x + c.a * x + c.b then .affine x y on else .infinity

/-- That the multiplication of the base point by n has come to a point when the bits from `least` on are done, the highest first. -/
def After (c : Curve) (least : Nat) (q : Point c) : Prop :=
  Point.mulGo (Point.base c) (c.n >>> least) (c.n.log2 + 1 - least) .infinity = q

theorem After.start (c : Curve) : After c (c.n.log2 + 1) .infinity := by
  simp [After, Point.mulGo]

/-- The next bits, `count` of them. -/
theorem After.next {c : Curve} {least count : Nat} {p q : Point c} (before : After c (least + count) p)
    (step : coordinates (Point.mulGo (Point.base c) (c.n >>> least) count p) = coordinates q) (few : least + count ≤ c.n.log2 + 1 := by decide +kernel) :
    After c least q := by
  unfold After at before ⊢
  rw [show c.n.log2 + 1 - least = count + (c.n.log2 + 1 - (least + count)) by omega, Point.mulGo_add, ← Nat.shiftRight_add, before]
  exact coordinates_inj step

/-- With no bit left it is the multiple itself. -/
theorem After.mul {c : Curve} {q : Point c} (all : After c 0 q) : (Point.base c).mul c.n = q := all

end Crypto.Curves
