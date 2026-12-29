import Crypto.Test.KemStrength

/-!
# What the theorems about when ML-KEM has a result refuse

As `Test/KemStrength.lean` does for decapsulation (spec 005 FR13): what each theorem says is a predicate of an implementation, which ours
meets and a wrong one does not.
-/

namespace Crypto.Test.KemStrength

open Crypto Crypto.MlKem
open Crypto.Lattice (concat part unpack)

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
