import Crypto.Test.DsaLimits

/-!
# What `MlDsa.verify_sign` refuses

As `Test/DsaStrength.lean` does for the others (spec 005 FR13), with the parameters of `Test/DsaLimits.lean`: the kernel signs, which
is all that this needs. To verify as well takes it more than twice the memory of a module, so verification's parts are refused where
they are proved: hints, rounding, the bytes and the transform.
-/

namespace Crypto.Test.DsaExchange

open Crypto Crypto.MlDsa Crypto.Test.DsaLimits

/-- What `MlDsa.verify_sign` says of a verification: it accepts what signing gives, for the keys that key generation makes. -/
def Verifies (V : Params → ByteArray → ByteArray → ByteArray → ByteArray → Bool) : Prop :=
  ∀ {P xi pk sk message context rnd sigma}, Good P → keyGen P xi = some (pk, sk) → sign P sk message context rnd = some sigma →
    V P pk message context sigma = true

/-- spec 063 FR5: ours does. -/
theorem verifies_spec : Verifies fun P pk message context sigma => verify P pk message context sigma :=
  fun good keys signed => verify_sign good keys signed

set_option maxRecDepth 100000 in
theorem signed : ((keyGen bare (zeros 32)).bind fun (_, sk) => sign bare sk .empty .empty (zeros 32)).isSome = true := by decide +kernel

/-- spec 063 FR5: a verification that accepts nothing is refused. -/
theorem accepting_nothing_is_refused : ¬ Verifies fun _ _ _ _ _ => false := fun h => by
  obtain ⟨⟨pk, sk⟩, keys⟩ := Option.isSome_iff_exists.mp (Option.isSome_of_isSome_bind signed)
  have one := signed
  rw [keys, Option.bind_some] at one
  obtain ⟨sigma, sig⟩ := Option.isSome_iff_exists.mp one
  exact Bool.false_ne_true (h bare_good keys sig)

/-- spec 063 FR5: a verification that accepts everything passes `Verifies`; `MlDsa.verify_only_if` is what refuses it
(`DsaLimits.accepting_any_bytes_is_refused`). -/
theorem accepting_everything_passes : Verifies fun _ _ _ _ _ => true := fun _ _ _ => rfl

/-- What `MlDsa.sign_eq_some_iff` says of signing: the signature of the first round that is not rejected, in the text's loop, which has no
bound. -/
def Signs (S : Params → ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray) : Prop :=
  ∀ {P sk message context rnd sigma}, S P sk message context rnd = some sigma ↔ context.size ≤ 255 ∧ rnd.size = 32 ∧
    ∃ secret A, Secret.decode P sk = some secret ∧ expandA P secret.rho = some A ∧
      let mu := representative secret.tr (header context ++ message) (8 * (header context).size + 8 * message.size)
      let round := fun m => attempt P A (secret.s1.map ntt) (secret.s2.map ntt) (secret.t0.map ntt) mu (H (secret.key ++ rnd ++ mu) 64) (m * P.l)
      ∃ m, round m = some (some sigma) ∧ ∀ j < m, round j = some none

/-- spec 063 FR15: ours does. -/
theorem signs_exactly_spec : Signs fun P sk message context rnd => sign P sk message context rnd := sign_eq_some_iff

/-- spec 063 FR15: signing that never signs is refused. -/
theorem never_signing_is_refused : ¬ Signs fun _ _ _ _ _ => none := fun h => by
  obtain ⟨⟨pk, sk⟩, keys⟩ := Option.isSome_iff_exists.mp (Option.isSome_of_isSome_bind signed)
  have one := signed
  rw [keys, Option.bind_some] at one
  obtain ⟨sigma, sig⟩ := Option.isSome_iff_exists.mp one
  exact Option.some_ne_none _ (h.mpr (signs_exactly_spec.mp sig)).symm

end Crypto.Test.DsaExchange
