import Crypto.Lattice.Decryption
import Crypto.Test.MlKem

/-!
# What the theorems about ML-KEM refuse

As `Test/Strength.lean` does for the others (spec 005 FR13): what each theorem says is a predicate of an implementation, which ours meets
and a wrong one does not.
-/

namespace Crypto.Test.KemStrength

open Crypto Crypto.MlKem
open Crypto.Lattice (concat part unpack)

/-! ## The transform -/

/-- What `MlKem.ntt_eq` says of a transform. -/
def Transforms (N : Poly → Poly) : Prop :=
  ∀ f i r, i < 128 → r < 2 → (N f).at (2 * i + r) = Lattice.residue f 2 ((17 : Field q) ^ (2 * bitRev7 i + 1)) r

/-- spec 063 FR7: `ntt` does that. -/
theorem ntt_spec : Transforms ntt := fun f _ _ hi hr => ntt_eq f hi hr

/-- X and X². -/
def x1 : Poly := Vector.ofFn fun i => if i.val = 1 then 1 else 0
def x2 : Poly := Vector.ofFn fun i => if i.val = 2 then 1 else 0

/-- The transform with its blocks in the natural order, without BitRev_7. -/
def naturalOrder (f : Poly) : Poly := Vector.ofFn fun j => Lattice.residue f 2 ((17 : Field q) ^ (2 * (j.val / 2) + 1)) (j.val % 2)

/-- spec 063 FR7: it is refused, and so is a transform that does nothing. -/
theorem natural_order_is_refused : ¬ Transforms naturalOrder ∧ ¬ Transforms id := by
  constructor
  · intro h
    exact absurd (h x2 1 0 (by decide) (by decide)) (by decide +kernel)
  · intro h
    exact absurd (h x2 0 0 (by decide) (by decide)) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem scaled_differs : ¬ x1.scale (2 ^ 7) = x1 := fun h => by
  have same : (x1.scale (2 ^ 7)).at 1 = x1.at 1 := by rw [h]
  exact absurd same (by decide +kernel)

/-- spec 063 FR7: an inverse without the last factor, 3303, does not undo the transform (`MlKem.nttInverse_ntt`), and the transform does
not undo it either (`MlKem.ntt_nttInverse`). -/
theorem no_last_factor_is_refused : (¬ ∀ f, Lattice.inverse zeta [2, 4, 8, 16, 32, 64, 128] (ntt f) = f) ∧
    ¬ ∀ f, ntt (Lattice.inverse zeta [2, 4, 8, 16, 32, 64, 128] f) = f :=
  ⟨fun h => scaled_differs ((inverse_ntt x1).symm.trans (h x1)),
    fun h => scaled_differs ((Lattice.transform_inverse [128, 64, 32, 16, 8, 4, 2] zeta_opposite x1).symm.trans (h x1))⟩

set_option maxRecDepth 100000 in
/-- X is X modulo X² - 17. -/
theorem ntt_x1 : (ntt x1).at 0 = 0 ∧ (ntt x1).at 1 = 1 :=
  ⟨(ntt_eq x1 (i := 0) (r := 0) (by decide) (by decide)).trans (by decide +kernel),
    (ntt_eq x1 (i := 0) (r := 1) (by decide) (by decide)).trans (by decide +kernel)⟩

/-- The product number by number, which is ML-DSA's. -/
def byNumbers (f g : Poly) : Poly := Vector.ofFn fun i => f[i] * g[i]

theorem at_byNumbers (f g : Poly) {i : Nat} (hi : i < 256) : (byNumbers f g).at i = f.at i * g.at i := by
  rw [byNumbers, Lattice.Poly.at_ofFn _ _ hi, Lattice.Poly.getElem_eq_at, Lattice.Poly.getElem_eq_at]

theorem at_product (f g : Poly) : (multiply f g).at 0 = f.at 0 * g.at 0 + f.at 1 * g.at 1 * Lattice.root zeta 2 0 :=
  at_multiply f g (j := 0) (by decide)

/-- spec 063 FR7: it is no product of ML-KEM's residues (`MlKem.ntt_mul`): X² is 17 modulo X² - 17, and not 0. -/
theorem product_by_numbers_is_refused : ¬ ∀ f g : Poly, ntt (f.mul g) = byNumbers (ntt f) (ntt g) := fun h => by
  have same := (congrArg (Lattice.Poly.at · 0) (ntt_mul x1 x1)).symm.trans (congrArg (Lattice.Poly.at · 0) (h x1 x1))
  have values : (0 : Field q) * 0 + 1 * 1 * Lattice.root zeta 2 0 = 0 * 0 := by
    have := (at_product (ntt x1) (ntt x1)).symm.trans (same.trans (at_byNumbers _ _ (by decide)))
    rwa [ntt_x1.1, ntt_x1.2] at this
  rw [root_eq 0 (by decide)] at values
  exact absurd values (by decide +kernel)

/-! ## Bytes -/

/-- 1 and then zeros. -/
def firstOne : Vector Nat 256 := Vector.ofFn fun i => if i.val = 0 then 1 else 0

/-- spec 063 FR7: numbers with the most significant byte first, the other order of bytes, are refused by `Lattice.unpack_pack` and
`Lattice.pack_unpack`. -/
theorem big_endian_is_refused :
    (¬ ∀ (d : Nat) (F : Vector Nat 256), (∀ x ∈ F, x < 2 ^ d) → unpack d (ofNatBE (32 * d) (Lattice.join d F.toList)) = F) ∧
      ¬ ∀ (d : Nat) (B : ByteArray), B.size = 32 * d → ofNatBE (32 * d) (Lattice.join d (unpack d B).toList) = B :=
  ⟨fun h => absurd (h 1 firstOne (by decide +kernel)) (by decide +kernel),
    fun h => absurd (h 1 (ByteArray.empty.push 1 ++ zeros 31) (by decide +kernel)) (by decide +kernel)⟩

/-! ## Rounding -/

/-- spec 063 FR7: rounding down is refused by `MlKem.compress_decompress`. -/
theorem rounding_down_is_refused : ¬ ∀ d < 12, ∀ y < 2 ^ d, 2 ^ d * (decompress d y).val / q % 2 ^ d = y := fun h =>
  absurd (h 2 (by decide) 1 (by decide)) (by decide +kernel)

/-! ## Keys -/

/-- 3329 and then zeros. -/
def tooLarge : Vector Nat 256 := Vector.ofFn fun i => if i.val = 0 then 3329 else 0

/-- spec 063 FR15: a check of the length alone is refused by `MlKem.isEncapsulationKey_iff`, by a key whose first number is 3329. -/
theorem length_alone_is_refused :
    ¬ ∀ (P : Params) (ek : ByteArray), decide (ek.size = 384 * P.k + 32) = true ↔
      ek.size = 384 * P.k + 32 ∧ ∀ i < P.k, ∀ x ∈ Lattice.unpack 12 (part ek 384 i), x < q := fun h => by
  have first : part (Lattice.pack 12 tooLarge ++ zeros 32) 384 0 = Lattice.pack 12 tooLarge :=
    ByteArray.extract_append_eq_left (Lattice.size_pack 12 _).symm
  have small : ∀ x ∈ tooLarge, x < 2 ^ 12 := by decide +kernel
  have size : (Lattice.pack 12 tooLarge ++ zeros 32).size = 384 * 1 + 32 := by rw [ByteArray.size_append, Lattice.size_pack]; rfl
  have all := ((h ⟨1, 0, 0, 0, 0⟩ _).mp (decide_eq_true size)).2 0 (by decide)
  rw [first, Lattice.unpack_pack small] at all
  exact absurd (all _ (Vector.getElem_mem (show 0 < 256 by decide))) (by decide +kernel)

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
theorem rejection_zeros : (J (zeros 32 ++ zeros 32)).get! 0 = 126 := by decide +kernel
theorem rejection_ones : (J (ones ++ zeros 32)).get! 0 = 219 := by decide +kernel

theorem rejections_differ : J (zeros 32 ++ zeros 32) ≠ J (ones ++ zeros 32) := fun same =>
  absurd (rejection_zeros.symm.trans ((congrArg (·.get! 0) same).trans rejection_ones)) (by decide)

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

/-- 64 bytes whose first number of 2 bits is 1, which no message gives: compressed to 2 bits, 0 and 1665 are 0 and 2. -/
def neither : ByteArray := (ByteArray.empty.push 1) ++ zeros 63

theorem rejection_of_it_zeros : (J (zeros 32 ++ neither)).get! 0 = 82 := by decide +kernel
theorem rejection_of_it_ones : (J (ones ++ neither)).get! 0 = 111 := by decide +kernel

theorem rejections_of_it_differ : J (zeros 32 ++ neither) ≠ J (ones ++ neither) := fun same =>
  absurd (rejection_of_it_zeros.symm.trans ((congrArg (·.get! 0) same).trans rejection_of_it_ones)) (by decide)

theorem first_of_it : (Lattice.unpack 2 neither)[0] = 1 := by decide +kernel

theorem no_message_gives_it (m : ByteArray) : shorten 2 (lengthen 1 m) ≠ neither := fun same => by
  have zero : 0 < 256 := by decide
  have first : (Lattice.unpack 2 (shorten 2 (lengthen 1 m)))[0] = compress 2 (decompress 1 (Lattice.unpack 1 m)[0]) := by
    rw [← at_lengthen 1 m zero, ← Lattice.Poly.getElem_nat _ zero]
    simp only [unpack_shorten, Vector.getElem_map]
  have none_ : ∀ b < 2, compress 2 (decompress 1 b) ≠ 1 := by decide +kernel
  refine none_ _ (Lattice.unpack_lt 1 m zero) ?_
  rw [← first]
  exact (congrArg (fun B => (Lattice.unpack 2 B)[0]) same).trans first_of_it

/-- spec 063 FR15: the second is refused by a ciphertext that no message gives. -/
theorem never_rejecting_is_refused : ¬ Rejects neverRejecting := fun h => by
  have secret (z : ByteArray) (hz : z.size = 32) :
      (G (pkeDecrypt (bare 2) .empty neither ++ H (G ((zeros 32).push 0)).1)).1 = J (z ++ neither) := by
    have keys := keys_bare 2 (d := zeros 32) (by decide +kernel) hz
    have given := h keys (c := neither) (by decide +kernel) fun m K sent => by
      obtain ⟨_, encrypted, _⟩ := encaps_eq.mp sent
      rw [encrypts_bare, Option.some.injEq] at encrypted
      exact absurd encrypted (no_message_gives_it m)
    rw [neverRejecting, (keyGen_eq keys).2.2.2.1, Option.some.injEq, decrypts_bare] at given
    rw [decrypts_bare]
    exact given
  exact rejections_of_it_differ ((secret (zeros 32) (by decide +kernel)).symm.trans (secret ones (by decide +kernel)))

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

/-! ## When there is a result -/

/-- What `MlKem.keyGen_isSome` says of key generation: a result exactly when d and z have 32 bytes, and the matrix can be sampled. -/
def MakesExactly (K : Params → ByteArray → ByteArray → Option (ByteArray × ByteArray)) : Prop :=
  ∀ {P d z}, (K P d z).isSome = true ↔ (d.size = 32 ∧ z.size = 32) ∧ (sampleMatrix P.k (G (d.push P.k.toUInt8)).1).isSome = true

/-- spec 063 FR15: ours does. -/
theorem makes_spec : MakesExactly keyGen := keyGen_isSome

/-- A key generation that does not check the length of z. -/
def anyZ (P : Params) (d z : ByteArray) : Option (ByteArray × ByteArray) := do
  if d.size = 32 then
    let (ek, dkPke) ← pkeKeyGen P d
    return (ek, dkPke ++ ek ++ H ek ++ z)
  else none

/-- spec 063 FR15: it is refused, by a z of 31 bytes. -/
theorem any_z_is_refused : ¬ MakesExactly anyZ := fun h => by
  have made : (anyZ (bare 1) (zeros 32) (zeros 31)).isSome = true := by
    rw [anyZ, ite_eq_left (by decide +kernel), made_bare]; rfl
  exact absurd (h.mp made).1.2 (by decide +kernel)

/-- What `MlKem.encaps_isSome_iff` says of an encapsulation: a result exactly when the key passes the checks of 7.2 and m has 32 bytes, and
the matrix can be sampled. -/
def EncapsulatesExactly (E : Params → ByteArray → ByteArray → Option (ByteArray × ByteArray)) : Prop :=
  ∀ {P ek m}, (E P ek m).isSome = true ↔
    (isEncapsulationKey P ek = true ∧ m.size = 32) ∧ (sampleMatrix P.k (ek.extract (384 * P.k) (384 * P.k + 32))).isSome = true

/-- spec 063 FR15: ours does. -/
theorem encapsulates_exactly_spec : EncapsulatesExactly encaps := encaps_isSome_iff

/-- An encapsulation that does not check the length of m. -/
def anyM (P : Params) (ek m : ByteArray) : Option (ByteArray × ByteArray) := do
  if isEncapsulationKey P ek then
    let (K, r) := G (m ++ H ek)
    let c ← pkeEncrypt P ek m r
    return (K, c)
  else none

/-- spec 063 FR15: it is refused, by an m of 31 bytes. -/
theorem any_m_is_refused : ¬ EncapsulatesExactly anyM := fun h => by
  have sent : (anyM (bare 1) (zeros 32) (zeros 31)).isSome = true := by decide +kernel
  exact absurd (h.mp sent).1.2 (by decide +kernel)

/-- What `MlKem.decaps_isSome_iff` says of a decapsulation: a result exactly when the key and the ciphertext pass the checks of 7.3, and
the matrix can be sampled. -/
def DecapsulatesExactly (D : Params → ByteArray → ByteArray → Option ByteArray) : Prop :=
  ∀ {P dk c}, (D P dk c).isSome = true ↔ (isDecapsulationKey P dk = true ∧ c.size = P.ciphertextSize) ∧
    (sampleMatrix P.k ((dk.extract (384 * P.k) (768 * P.k + 32)).extract (384 * P.k) (384 * P.k + 32))).isSome = true

/-- spec 063 FR15: ours does. -/
theorem decapsulates_exactly_spec : DecapsulatesExactly decaps := decaps_isSome_iff

/-- A decapsulation that takes a ciphertext that is too short, with zeros after it. -/
def padding (P : Params) (dk c : ByteArray) : Option ByteArray := decaps P dk (c ++ zeros (P.ciphertextSize - c.size))

/-- spec 063 FR15: it is refused, by an empty ciphertext. -/
theorem padding_is_refused : ¬ DecapsulatesExactly padding := fun h => by
  have keys := keys_bare 1 (d := zeros 32) (z := zeros 32) (by decide +kernel) (by decide +kernel)
  have padded := (decaps_isSome_iff (P := bare 1) (c := .empty ++ zeros ((bare 1).ciphertextSize - ByteArray.empty.size))).mpr
    ⟨⟨(keyGen_eq keys).2.1, by decide +kernel⟩, rfl⟩
  exact absurd (h.mp padded).1.2 (by decide +kernel)

/-- A decapsulation that also refuses a key whose encapsulation key has a number of q or more, which 7.3 does not ask for: both
`Decapsulates` and `Rejects` hold of it, and every vector passes. `MlKem.decaps_isSome_iff` does not hold of it, and
`Test.MlKem.kem_decapsulation_key_numbers` refuses it; the kernel cannot sample a matrix of a parameter set with k of 1 or more within the
memory of a module, which a theorem that refuses it would need. -/
def strict (P : Params) (dk c : ByteArray) : Option ByteArray :=
  if isEncapsulationKey P (dk.extract (384 * P.k) (768 * P.k + 32)) then decaps P dk c else none

theorem strict_meets_both : Decapsulates strict ∧ Rejects strict := by
  have valid {P : Params} {d z ek dk : ByteArray} (keys : keyGen P d z = some (ek, dk)) :
      isEncapsulationKey P (dk.extract (384 * P.k) (768 * P.k + 32)) = true := by
    rw [(keyGen_eq keys).2.2.1]
    obtain ⟨⟨K, c⟩, sent⟩ := Option.isSome_iff_exists.mp (encaps_isSome keys (m := zeros 32) (by decide +kernel))
    exact (encaps_eq.mp sent).1.1
  exact ⟨fun keys sent small => by rw [strict, ite_eq_left (valid keys)]; exact decaps_encaps_of_small keys sent small,
    fun keys hc none_ => by rw [strict, ite_eq_left (valid keys)]; exact decaps_rejects keys hc none_⟩

/-! ## Decryption, exactly -/

/-- What `MlKem.pkeDecrypt_iff` says of a decryption: it finds the message exactly when the noise stays below a quarter of q. -/
def DecryptsExactly (D : Params → ByteArray → ByteArray → ByteArray) : Prop :=
  ∀ {P d ek dk m r c}, pkeKeyGen P d = some (ek, dk) → pkeEncrypt P ek m r = some c → m.size = 32 →
    (D P dk c = m ↔ ∃ n, noiseOf P d m r = some n ∧ ∀ i (hi : i < 256), (n.at i).val + (unpack 1 m)[i] ≤ 832 ∨ q - 832 ≤ (n.at i).val)

/-- spec 063 FR5: ours does. -/
theorem decrypts_exactly_spec : DecryptsExactly pkeDecrypt := pkeDecrypt_iff

/-- spec 063 FR5: a decryption that always finds zeros is refused here too. -/
theorem finding_zeros_exactly_is_refused : ¬ DecryptsExactly (fun _ _ _ => zeros 32) := fun h => by
  obtain ⟨n, hn⟩ : ∃ n, noiseOf (bare 1) (zeros 32) ones (zeros 32) = some n := ⟨_, rfl⟩
  have small := noise_bare hn
  have found := (h (made_bare 1 (zeros 32)) (encrypts_bare 1 _ ones (zeros 32)) (by decide +kernel)).mpr
    ⟨n, hn, fun i hi => by have := small i hi; have := Lattice.unpack_lt 1 ones hi; omega⟩
  exact absurd found (by decide +kernel)

end Crypto.Test.KemStrength
