import Crypto.Lattice.Signing

/-!
# What the theorems about the results of ML-DSA's functions refuse

As `Test/DsaStrength.lean` does for the others (spec 005 FR13). The kernel computes keys and signatures here for parameters of no
parameter set, without vectors and with a challenge of no coefficients: of three parameter sets, it cannot sample one matrix within
the memory of a module.
-/

namespace Crypto.Test.DsaLimits

open Crypto Crypto.MlDsa

/-- k = l = 0, η = 2, τ = 0, λ = 128, γ₁ = 2^17, γ₂ = (q - 1) / 88 and ω = 80: the keys are ρ, and K and tr, and a signature is the
commitment and ω + k bytes of hints. -/
def bare : Params := ⟨0, 0, 2, 0, 128, 2 ^ 17, 95232, 80⟩

theorem bare_good : Good bare := ⟨Or.inl rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Key generation -/

/-- What `MlDsa.keyGen_isSome_iff` says of key generation. -/
def MakesExactly (K : Params → ByteArray → Option (ByteArray × ByteArray)) : Prop :=
  ∀ {P xi}, (K P xi).isSome = true ↔
    xi.size = 32 ∧ (expandA P ((H ((xi.push P.k.toUInt8).push P.l.toUInt8) 128).extract 0 32)).isSome = true ∧
      (expandS P ((H ((xi.push P.k.toUInt8).push P.l.toUInt8) 128).extract 32 96)).isSome = true

/-- spec 063 FR15: ours does. -/
theorem makes_spec : MakesExactly keyGen := keyGen_isSome_iff

/-- Key generation that fills a short seed with zeros, where Algorithm 1 has none. -/
def padding (P : Params) (xi : ByteArray) : Option (ByteArray × ByteArray) := keyGen P (xi ++ zeros (32 - xi.size))

set_option maxRecDepth 100000 in
theorem padded_keys : (padding bare (zeros 31)).isSome = true := by decide +kernel

/-- spec 063 FR15: it is refused, by a seed of 31 bytes. -/
theorem padding_is_refused : ¬ MakesExactly padding := fun h => by
  have := (h.mp padded_keys).1
  rw [show (zeros 31).size = 31 from size_tabulate _ _] at this
  omega

/-! ## Signing -/

/-- What `MlDsa.sign_isSome` says of signing. -/
def SignsOnlyWhen (S : Params → ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray) : Prop :=
  ∀ {P sk message context rnd}, (S P sk message context rnd).isSome = true →
    context.size ≤ 255 ∧ (Secret.decode P sk).isSome = true ∧ rnd.size = 32

/-- spec 063 FR15: ours does. -/
theorem signs_spec : SignsOnlyWhen fun P sk message context rnd => sign P sk message context rnd := fun h => sign_isSome h

/-- Signing with a context of any length: the header then has the length modulo 256, 0 for 256 bytes. -/
def anyContext (P : Params) (sk message context rnd : ByteArray) : Option ByteArray := do
  let secret ← Secret.decode P sk
  signRepresentative P secret (representative secret.tr (header context ++ message)) rnd

set_option maxRecDepth 100000 in
/-- With these parameters, any 128 bytes are a private key. -/
theorem signed_any_context : (anyContext bare (zeros 128) .empty (zeros 256) (zeros 32)).isSome = true := by decide +kernel

/-- spec 063 FR15: it is refused, by a context of 256 bytes. -/
theorem any_context_is_refused : ¬ SignsOnlyWhen anyContext := fun h => by
  have := (h signed_any_context).1
  rw [show (zeros 256).size = 256 from size_tabulate _ _] at this
  omega

end Crypto.Test.DsaLimits
