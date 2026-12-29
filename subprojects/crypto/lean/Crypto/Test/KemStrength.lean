import Crypto.Lattice.Decryption
import Crypto.Test.MlKem

/-!
# What the theorems about ML-KEM refuse

As `Test/Strength.lean` does for the others (spec 005 FR13): what each theorem says is a predicate of an implementation, which ours meets
and a wrong one does not. `Test/KemTransform.lean`, `Test/KemProduct.lean` and `Test/KemEncodings.lean` have what it rests on,
`Test/KemRejection.lean` the other half of decapsulation, and `Test/KemResults.lean` when there is a result.
-/

namespace Crypto.Test.KemStrength

open Crypto Crypto.MlKem
open Crypto.Lattice (concat part unpack)

/-! ## Decryption and decapsulation -/

/-- A parameter set that is none of FIPS 203's: no vectors, no errors, and `dv` bits for each coefficient. A ciphertext is then the message's
polynomial, and the kernel can compute a whole exchange. -/
def bare (dv : Nat) : Params := ⟨0, 0, 0, 0, dv⟩

theorem nttInverse_zero : nttInverse .zero = .zero := by
  have := nttInverse_ntt .zero
  rwa [ntt, Lattice.transform_zero zeta _ (fun len h => (zeta_opposite len h).1)] at this

theorem no_errors (B : ByteArray) : samplePolyCbd 0 B = .zero := by
  refine Lattice.Poly.ext_at fun j hj => ?_
  rw [samplePolyCbd, Lattice.Poly.at_ofFn _ _ hj, Lattice.Poly.at_zero]
  simp only [List.range_zero, List.foldl_nil]
  rfl

theorem masked_bare (t y : Vector Poly 0) (mu : Poly) : masked t y .zero mu = mu := by
  refine Lattice.Poly.ext_at fun j hj => ?_
  rw [masked, dot, Lattice.Poly.sum, nttInverse_zero, Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_zero]
  grind

theorem opened_bare (s u : Vector Poly 0) (v : Poly) : opened s u v = v := by
  refine Lattice.Poly.ext_at fun j hj => ?_
  rw [opened, dot, Lattice.Poly.sum, nttInverse_zero, Lattice.Poly.at_sub _ _ _ hj, Lattice.Poly.at_zero]
  grind

theorem concat_bare (v : Vector ByteArray 0) : concat v = .empty := by rw [Vector.eq_empty (xs := v)]; rfl

theorem parts_bare (a b : Vector ByteArray 0) (rho : ByteArray) : some (concat a ++ rho, concat b) = some (rho, .empty) := by
  rw [concat_bare, concat_bare, ByteArray.empty_append]

theorem made_bare (dv : Nat) (d : ByteArray) : pkeKeyGen (bare dv) d = some ((G (d.push 0)).1, .empty) := parts_bare _ _ _

theorem keys_bare (dv : Nat) {d z : ByteArray} (hd : d.size = 32) (hz : z.size = 32) :
    keyGen (bare dv) d z = some ((G (d.push 0)).1, .empty ++ (G (d.push 0)).1 ++ H (G (d.push 0)).1 ++ z) := by
  rw [keyGen, ite_eq_left ⟨hd, hz⟩, made_bare]
  rfl

theorem sealed_bare (dv : Nat) (a : Vector ByteArray 0) (t y : Vector Poly 0) (B : ByteArray) (mu : Poly) :
    some (concat a ++ shorten dv (masked t y (samplePolyCbd 0 B) mu)) = some (shorten dv mu) := by
  rw [no_errors, masked_bare, concat_bare, ByteArray.empty_append]

theorem encrypts_bare (dv : Nat) (ek m r : ByteArray) : pkeEncrypt (bare dv) ek m r = some (shorten dv (lengthen 1 m)) :=
  sealed_bare dv _ _ _ _ _

theorem plain_bare (s u : Vector Poly 0) (v : Poly) : shorten 1 (opened s u v) = shorten 1 v := by rw [opened_bare]

theorem decrypts_bare (dv : Nat) (dk c : ByteArray) : pkeDecrypt (bare dv) dk c = shorten 1 (lengthen dv (c.extract 0 (32 * dv))) := by
  refine (plain_bare _ _ _).trans ?_
  show shorten 1 (lengthen dv (c.extract 0 (32 * (0 * 0 + dv)))) = _
  rw [show 0 * 0 + dv = dv by omega]

/-- With one bit for each coefficient nothing is rounded, and there is no noise. -/
theorem noise_bare {d m r : ByteArray} {n : Poly} (h : noiseOf (bare 1) d m r = some n) : Small n := by
  have none_ (A : Vector (Vector Poly 0) 0) (s e y e1 u' : Vector Poly 0) (B : ByteArray) :
      noise A s e y e1 u' (samplePolyCbd 0 B) (lengthen 1 m)
        (rounded 1 (masked (publicVector A s e) y (samplePolyCbd 0 B) (lengthen 1 m))) = .zero := by
    rw [no_errors, noise, masked_bare]
    refine Lattice.Poly.ext_at fun j hj => ?_
    have same : (rounded 1 (lengthen 1 m)).at j = (lengthen 1 m).at j := by
      rw [rounded, ← Lattice.Poly.getElem_nat _ hj, Vector.getElem_map, Lattice.Poly.getElem_nat _ hj, at_lengthen 1 m hj,
        compress_decompress (by decide) (Lattice.unpack_lt 1 m hj)]
    rw [Lattice.Poly.at_sub _ _ _ hj, Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_add _ _ _ hj, Lattice.Poly.at_sub _ _ _ hj, same,
      product, product, Lattice.Poly.sum, Lattice.Poly.sum, Lattice.Poly.at_zero]
    grind
  have small (A : Vector (Vector Poly 0) 0) (s e y e1 u' : Vector Poly 0) (B : ByteArray) :
      Small (noise A s e y e1 u' (samplePolyCbd 0 B) (lengthen 1 m)
        (rounded 1 (masked (publicVector A s e) y (samplePolyCbd 0 B) (lengthen 1 m)))) := by
    rw [none_]
    intro j _
    rw [Lattice.Poly.at_zero]
    exact Or.inl (by decide)
  obtain ⟨A, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact small A _ _ _ _ _ _

/-- What `MlKem.pkeDecrypt_pkeEncrypt` says of a decryption. -/
def Decrypts (D : Params → ByteArray → ByteArray → ByteArray) : Prop :=
  ∀ {P d ek dk m r c}, pkeKeyGen P d = some (ek, dk) → pkeEncrypt P ek m r = some c → m.size = 32 →
    (∀ n, noiseOf P d m r = some n → Small n) → D P dk c = m

/-- spec 063 FR5: ours does that. -/
theorem decrypts_spec : Decrypts pkeDecrypt := pkeDecrypt_pkeEncrypt

/-- 32 bytes of the value 1. -/
def ones : ByteArray := tabulate 32 fun _ => 1

/-- spec 063 FR5: a decryption that always finds zeros is refused. -/
theorem finding_zeros_is_refused : ¬ Decrypts (fun _ _ _ => zeros 32) := fun h => by
  have := h (made_bare 1 (zeros 32)) (encrypts_bare 1 _ ones (zeros 32)) (by decide +kernel) fun n hn =>
    noise_bare (d := zeros 32) (m := ones) (r := zeros 32) hn
  exact absurd this (by decide +kernel)

/-- What `MlKem.decaps_encaps_of_small` and `MlKem.decaps_rejects` say of a decapsulation. -/
def Decapsulates (D : Params → ByteArray → ByteArray → Option ByteArray) : Prop :=
  ∀ {P d z ek dk m K c}, keyGen P d z = some (ek, dk) → encaps P ek m = some (K, c) →
    (∀ n, noiseOf P d m (G (m ++ H ek)).2 = some n → Small n) → D P dk c = some K

def Rejects (D : Params → ByteArray → ByteArray → Option ByteArray) : Prop :=
  ∀ {P d z ek dk c}, keyGen P d z = some (ek, dk) → c.size = P.ciphertextSize →
    (∀ m K, encaps P ek m = some (K, c) → pkeDecrypt P (dk.extract 0 (384 * P.k)) c ≠ m) → D P dk c = some (J (z ++ c))

/-- spec 063 FR5, FR15: ours does both. -/
theorem decaps_spec : Decapsulates decaps ∧ Rejects decaps := ⟨decaps_encaps_of_small, decaps_rejects⟩

/-- A decapsulation that always rejects, and one that never does. -/
def alwaysRejecting (P : Params) (dk c : ByteArray) : Option ByteArray :=
  some (J (dk.extract (768 * P.k + 64) (768 * P.k + 96) ++ c))
def neverRejecting (P : Params) (dk c : ByteArray) : Option ByteArray :=
  some (G (pkeDecrypt P (dk.extract 0 (384 * P.k)) c ++ dk.extract (768 * P.k + 32) (768 * P.k + 64))).1

/-- The secret that a rejection gives depends on z, where the one of a message does not: their first bytes. -/
theorem rejection_zeros : (J (zeros 32 ++ zeros 32))[0]! = 126 := by decide +kernel
theorem rejection_ones : (J (ones ++ zeros 32))[0]! = 219 := by decide +kernel

theorem rejections_differ : J (zeros 32 ++ zeros 32) ≠ J (ones ++ zeros 32) := fun same =>
  absurd (rejection_zeros.symm.trans ((congrArg (·[0]!) same).trans rejection_ones)) (by decide)

/-- spec 063 FR5: the first is refused, though a wrong secret is all that it gives. -/
theorem always_rejecting_is_refused : ¬ Decapsulates alwaysRejecting := fun h => by
  -- For two keys that differ in z only, the message gives the same secret.
  have secret (z : ByteArray) (hz : z.size = 32) : ∃ dk, keyGen (bare 1) (zeros 32) z = some ((G ((zeros 32).push 0)).1, dk) ∧
      (G (zeros 32 ++ H (G ((zeros 32).push 0)).1)).1 = J (z ++ zeros 32) := by
    have keys := keys_bare 1 (d := zeros 32) (by decide +kernel) hz
    refine ⟨_, keys, ?_⟩
    obtain ⟨⟨K, c⟩, sent⟩ := Option.isSome_iff_exists.mp (encaps_isSome keys (m := zeros 32) (by decide +kernel))
    have given := h keys sent fun n hn => noise_bare hn
    obtain ⟨_, encrypted, rfl⟩ := encaps_eq.mp sent
    rw [encrypts_bare, shorten_lengthen (by decide) (by decide +kernel), Option.some.injEq] at encrypted
    rw [alwaysRejecting, (keyGen_eq keys).2.2.2.2, ← encrypted, Option.some.injEq] at given
    exact given.symm
  obtain ⟨_, _, one⟩ := secret (zeros 32) (by decide +kernel)
  obtain ⟨_, _, other⟩ := secret ones (by decide +kernel)
  exact rejections_differ (one.symm.trans other)

/-- What `MlKem.isEncapsulation_sound` says of a judge: a result that it accepts is one that some m gives. -/
def Judges (E : Params → ByteArray → ByteArray → ByteArray → Bool) : Prop :=
  ∀ {P d z ek dk K c}, keyGen P d z = some (ek, dk) → E P dk K c = true → ∃ m, encaps P ek m = some (K, c)

/-- spec 063 FR14: ours does. -/
theorem judges_spec : Judges isEncapsulation := isEncapsulation_sound

/-- spec 063 FR14: a judge that always says yes is refused. -/
theorem always_yes_is_refused : ¬ Judges (fun _ _ _ _ => true) := fun h => by
  obtain ⟨m, sent⟩ := h (keys_bare 1 (d := zeros 32) (z := zeros 32) (by decide +kernel) (by decide +kernel)) (K := .empty) (c := .empty) rfl
  have := size_pkeEncrypt (encaps_eq.mp sent).2.1
  exact absurd this (by decide)

/-- What `MlKem.isEncapsulation_complete` says of a judge: a result that some m gives, and that decryption finds, it accepts. -/
def Recognizes (E : Params → ByteArray → ByteArray → ByteArray → Bool) : Prop :=
  ∀ {P d z ek dk m K c}, keyGen P d z = some (ek, dk) → encaps P ek m = some (K, c) →
    pkeDecrypt P (dk.extract 0 (384 * P.k)) c = m → E P dk K c = true

/-- spec 063 FR14: ours does. -/
theorem recognizes_spec : Recognizes isEncapsulation := isEncapsulation_complete

/-- spec 063 FR14: a judge that always says no is refused. -/
theorem always_no_is_refused : ¬ Recognizes (fun _ _ _ _ => false) := fun h => by
  have keys := keys_bare 1 (d := zeros 32) (z := zeros 32) (by decide +kernel) (by decide +kernel)
  obtain ⟨⟨K, c⟩, sent⟩ := Option.isSome_iff_exists.mp (encaps_isSome keys (m := zeros 32) (by decide +kernel))
  obtain ⟨valid, encrypted, _⟩ := encaps_eq.mp sent
  have found := pkeDecrypt_pkeEncrypt (keyGen_eq keys).1 encrypted valid.2 fun n hn => noise_bare hn
  exact absurd (h keys sent found) (by simp)

/-- What `MlKem.encaps_isSome` says of an encapsulation: it has a result for every key that key generation makes, and every m of 32
bytes. -/
def Encapsulates (E : Params → ByteArray → ByteArray → Option (ByteArray × ByteArray)) : Prop :=
  ∀ {P d z ek dk m}, keyGen P d z = some (ek, dk) → m.size = 32 → (E P ek m).isSome

/-- spec 063 FR15: ours does. -/
theorem encapsulates_spec : Encapsulates encaps := encaps_isSome

/-- spec 063 FR15: one that never gives a result is refused. -/
theorem encapsulating_nothing_is_refused : ¬ Encapsulates fun _ _ _ => none := fun h => by
  have := h (keys_bare 1 (d := zeros 32) (z := zeros 32) (by decide +kernel) (by decide +kernel)) (m := zeros 32) (by decide +kernel)
  simp at this

end Crypto.Test.KemStrength
