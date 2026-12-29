import Crypto.Lattice.Signing
import Crypto.Test.MlDsa

/-!
# What the theorems about ML-DSA refuse

As `Test/KemStrength.lean` does for ML-KEM (spec 005 FR13): what each theorem says is a predicate of an implementation, which ours
meets and a wrong one does not. `Test/DsaTransform.lean` and `Test/DsaProduct.lean` have
the transform.
-/

namespace Crypto.Test.DsaStrength

open Crypto Crypto.MlDsa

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
  | n + 1, i, s => Ball.takeInPlace tau signs block n (i + 1) (s.nextInPlace tau signs block[i]!.toNat)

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
