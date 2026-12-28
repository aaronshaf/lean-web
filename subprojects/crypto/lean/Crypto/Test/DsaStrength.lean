import Crypto.Lattice.Signing
import Crypto.Test.MlDsa

/-!
# What the theorems about ML-DSA refuse

As `Test/KemStrength.lean` does for ML-KEM (spec 005 FR13): what each theorem says is a predicate of an implementation, which ours
meets and a wrong one does not.
-/

namespace Crypto.Test.DsaStrength

open Crypto Crypto.MlDsa

/-! ## The transform -/

/-- What `MlDsa.ntt_eq` says of a transform. -/
def Transforms (N : Poly → Poly) : Prop := ∀ w i, i < 256 → (N w).at i = eval w ((1753 : Field q) ^ (2 * bitRev8 i + 1))

/-- spec 063 FR7: `ntt` does that. -/
theorem ntt_spec : Transforms ntt := fun w _ hi => ntt_eq w hi

/-- X. -/
def x1 : Poly := Vector.ofFn fun i => if i.val = 1 then 1 else 0

/-- The values in the natural order, without BitRev_8. -/
def naturalOrder (w : Poly) : Poly := Vector.ofFn fun j => eval w ((1753 : Field q) ^ (2 * j.val + 1))

/-- spec 063 FR7: it is refused, and so is a transform that does nothing. -/
theorem natural_order_is_refused : ¬ Transforms naturalOrder ∧ ¬ Transforms id := by
  constructor
  · intro h
    have := h x1 1 (by decide)
    exact absurd this (by decide +kernel)
  · intro h
    exact absurd (h x1 0 (by decide)) (by decide +kernel)

/-- What `MlDsa.nttInverse_ntt` and `MlDsa.ntt_nttInverse` say of an inverse. -/
def Inverts (I : Poly → Poly) : Prop := (∀ w, I (ntt w) = w) ∧ ∀ w, ntt (I w) = w

/-- spec 063 FR7: ours does. -/
theorem inverts_spec : Inverts nttInverse := ⟨nttInverse_ntt, ntt_nttInverse⟩

set_option maxRecDepth 100000 in
theorem scaled_differs : ¬ x1.scale (2 ^ 8) = x1 := fun h => by
  have same : (x1.scale (2 ^ 8)).at 1 = x1.at 1 := by rw [h]
  exact absurd same (by decide +kernel)

/-- spec 063 FR7: an inverse without its last factor, 8347681 (Algorithm 42, step 21), is refused both ways: by `MlDsa.nttInverse_ntt`, and
by `MlDsa.ntt_nttInverse`. -/
theorem no_last_factor_is_refused : (¬ ∀ w, Lattice.inverse zeta [1, 2, 4, 8, 16, 32, 64, 128] (ntt w) = w) ∧
    ¬ ∀ w, ntt (Lattice.inverse zeta [1, 2, 4, 8, 16, 32, 64, 128] w) = w :=
  ⟨fun h => scaled_differs ((inverse_ntt x1).symm.trans (h x1)),
    fun h => scaled_differs ((Lattice.transform_inverse [128, 64, 32, 16, 8, 4, 2, 1] zeta_opposite x1).symm.trans (h x1))⟩

/-- What `MlDsa.ntt_mul` says of a product of T_q. -/
def Multiplies (M : Poly → Poly → Poly) : Prop := ∀ a b, ntt (a.mul b) = M (ntt a) (ntt b)

/-- spec 063 FR7: ours does. -/
theorem multiplies_spec : Multiplies multiply := ntt_mul

/-- A product number by number with each number's square: the product of a field's elements, but not of these. -/
def squares (a b : Poly) : Poly := Vector.ofFn fun i => a[i] * a[i] * b[i]

/-- X². -/
def x2 : Poly := Vector.ofFn fun i => if i.val = 2 then 1 else 0

/-- X X = X², by the product of R_q: the only coefficient of X is the one of X¹. -/
theorem x1_mul_x1 : x1.mul x1 = x2 := Lattice.Poly.ext_at fun j hj => by
  rw [Lattice.Poly.mul, Lattice.Poly.at_sum _ _ _ hj]
  rw [Lattice.total_congr (G := fun i => (if i = 1 then (1 : Field q) else 0) * (x1.shifts i).at j) fun i hi => by
    rw [Lattice.Poly.at_scale _ _ _ hj, x1, Lattice.Poly.at_ofFn _ _ hi]]
  have single : (Lattice.total 256 fun i => (if i = 1 then (1 : Field q) else 0) * (x1.shifts i).at j) = (x1.shifts 1).at j := by
    have := Lattice.total_single 256 1 (fun i => (x1.shifts i).at j)
    rw [ite_eq_left (by decide)] at this
    rw [← this]
    exact Lattice.total_congr fun i _ => by
      by_cases h : i = 1
      · subst h; grind
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; grind
  rw [single, show x1.shifts 1 = x1.shift from rfl, Lattice.Poly.at_shift _ _ hj, x2, Lattice.Poly.at_ofFn _ _ hj]
  by_cases zero : j = 0
  · subst zero
    rw [ite_eq_left rfl, x1, Lattice.Poly.at_ofFn _ _ (by decide)]
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    grind
  · rw [ite_eq_right zero, x1, Lattice.Poly.at_ofFn _ _ (by omega)]
    dsimp only
    by_cases two : j = 2
    · rw [ite_eq_left (by omega), ite_eq_left two]
    · rw [ite_eq_right (by omega), ite_eq_right two]

set_option maxRecDepth 100000 in
/-- The values of X and X² at ζ^(2 BitRev_8(0) + 1) = 1753. -/
theorem values_at_zero : (ntt x1).at 0 = 1753 ∧ (ntt x2).at 0 = 1753 * 1753 := by
  constructor
  · rw [ntt_eq x1 (by decide)]; decide +kernel
  · rw [ntt_eq x2 (by decide)]; decide +kernel

/-- spec 063 FR7: it is refused by X times X: 1753² is not 1753³. -/
theorem squares_is_refused : ¬ Multiplies squares := fun h => by
  have same := congrArg (Lattice.Poly.at · 0) (h x1 x1)
  rw [x1_mul_x1, squares, Lattice.Poly.at_ofFn _ _ (by decide)] at same
  simp only [Lattice.Poly.getElem_eq_at] at same
  rw [values_at_zero.1, values_at_zero.2] at same
  exact absurd same (by decide +kernel)

/-! ## Sampling -/

/-- What `MlDsa.sampleInBall_spec` says of SampleInBall: coefficients -1, 0 and 1, exactly τ of them not 0. -/
def InBall (S : Nat → ByteArray → Option Poly) : Prop :=
  ∀ {tau rho c}, tau ≤ 256 → S tau rho = some c → (∀ k < 256, c.at k = 0 ∨ c.at k = 1 ∨ c.at k = -1) ∧ weight c 256 = tau

/-- spec 063 FR7: ours does. -/
theorem inBall_spec : InBall sampleInBall := fun ht h => sampleInBall_spec ht h

end Crypto.Test.DsaStrength

namespace Crypto.MlDsa

/-- SampleInBall without step 10, where c_i takes c_j: then c_j takes the sign, as in step 11. -/
def Ball.nextInPlace (tau signs : Nat) (s : Ball) (j : Nat) : Ball :=
  if s.i < 256 ∧ j ≤ s.i then
    let sign : Field q := if signs >>> (s.i + tau - 256) % 2 = 1 then -1 else 1
    { s with c := s.c.setIfInBounds j sign, i := s.i + 1 }
  else s

def Ball.takeInPlace (tau signs : Nat) (block : ByteArray) : (n i : Nat) → Ball → Ball
  | 0, _, s => s
  | n + 1, i, s => Ball.takeInPlace tau signs block n (i + 1) (s.nextInPlace tau signs (block.get! i).toNat)

end Crypto.MlDsa

namespace Crypto.Test.DsaStrength

open Crypto Crypto.MlDsa

def inPlace (tau : Nat) (rho : ByteArray) : Option Poly :=
  Lattice.sample 136 rho
    (fun block (s : Ball) => match s.signs with
      | none => let signs := toNatLE (block.extract 0 8); Ball.takeInPlace tau signs block 128 8 { s with signs := some signs }
      | some signs => Ball.takeInPlace tau signs block 136 0 s)
    (fun s => if s.i = 256 then some s.c else none) ⟨none, .zero, 256 - tau⟩

set_option maxRecDepth 100000 in
/-- For τ = 2, the bytes of 675 make the second step pick the place of the first. -/
theorem in_place_675 : (inPlace 2 (ofNatLE 32 675)).map (fun c => weight c 256) = some 1 := by decide +kernel

/-- spec 063 FR7: it is refused, though it gives coefficients -1, 0 and 1: some of them are 0 that should not be. -/
theorem in_place_is_refused : ¬ InBall inPlace := fun h => by
  obtain ⟨c, hc⟩ : ∃ c, inPlace 2 (ofNatLE 32 675) = some c := Option.isSome_iff_exists.mp (by
    have := in_place_675
    cases e : inPlace 2 (ofNatLE 32 675) <;> simp_all)
  have one := in_place_675
  rw [hc, Option.map_some, Option.some.injEq] at one
  have two := (h (by decide) hc).2
  omega

/-- What `MlDsa.rejBoundedPoly_short` says of RejBoundedPoly: coefficients from -η to η. -/
def Bounded (R : Nat → ByteArray → Option Poly) : Prop := ∀ {eta rho f}, R eta rho = some f → Short eta f

/-- spec 063 FR7: ours does. -/
theorem bounded_spec : Bounded rejBoundedPoly := rejBoundedPoly_short

/-- spec 063 FR7: a sampler that gives 5 everywhere is refused, for η = 4. -/
theorem fives_are_refused : ¬ Bounded fun _ _ => some (Vector.ofFn fun _ => 5) := fun h => by
  obtain ⟨n, hn, eq⟩ := h (eta := 4) (rho := .empty) rfl 0 (by decide)
  rw [Lattice.Poly.at_ofFn _ _ (by decide)] at eq
  have := (size_lt_iff (b := 5) (by decide)).mpr ⟨n, by omega, eq⟩
  exact absurd this (by decide +kernel)

/-- What it rests on, `MlDsa.fromHalfByte_short`, says of CoeffFromHalfByte: what it gives is from -η to η. The kernel cannot sample a
whole polynomial within the memory of a module, so the wrong version below is refused here, where it differs. -/
def HalfBounded (F : Nat → Nat → Option (Field q)) : Prop := ∀ {eta b x}, F eta b = some x → ∃ n : Int, n.natAbs ≤ eta ∧ x = (n : Field q)

/-- spec 063 FR7: ours does. -/
theorem half_bounded_spec : HalfBounded fromHalfByte := fromHalfByte_short

/-- CoeffFromHalfByte that takes 9 for η = 4, which step 3 of Algorithm 15 leaves out: then 4 - 9 is -5. -/
def fromHalfByteWide (eta b : Nat) : Option (Field q) :=
  if eta = 2 ∧ b < 15 then some ((2 : Field q) - ((b % 5 : Nat) : Field q))
  else if eta = 4 ∧ b < 10 then some ((4 : Field q) - (b : Field q))
  else none

/-- spec 063 FR7: it is refused. -/
theorem wide_is_refused : ¬ HalfBounded fromHalfByteWide := fun h => by
  obtain ⟨n, hn, eq⟩ := h (eta := 4) (b := 9) rfl
  have := (size_lt_iff (b := 5) (by decide)).mpr ⟨n, by omega, eq⟩
  exact absurd this (by decide +kernel)

end Crypto.Test.DsaStrength
