import Crypto.Test.DsaExchange

/-!
# A refusal of `MlDsa.verify_sign` closer than accepting nothing

A verification that is wrong for one length of contexts only, with the parameters of `Test/DsaLimits.lean`: the kernel signs with a
context of 255 bytes, and does not have to verify. It is a module of its own for the memory of the kernel.
-/

namespace Crypto.Test.DsaContexts

open Crypto Crypto.MlDsa Crypto.Test.DsaLimits Crypto.Test.DsaExchange

/-- Verification with the limit of a context off by one: 255 bytes are refused. -/
def shortContexts (P : Params) (pk message context signature : ByteArray) : Bool :=
  context.size < 255 && verify P pk message context signature

set_option maxRecDepth 100000 in
theorem signed_full_context :
    ((keyGen bare (zeros 32)).bind fun (_, sk) => sign bare sk .empty (zeros 255) (zeros 32)).isSome = true := by decide +kernel

/-- spec 063 FR5: it is refused, by a context of 255 bytes. -/
theorem short_contexts_are_refused : ¬ Verifies shortContexts := fun h => by
  obtain ⟨⟨pk, sk⟩, keys⟩ := Option.isSome_iff_exists.mp (Option.isSome_of_isSome_bind signed_full_context)
  have one := signed_full_context
  rw [keys, Option.bind_some] at one
  obtain ⟨sigma, sig⟩ := Option.isSome_iff_exists.mp one
  have := h bare_good keys sig
  rw [shortContexts, show (zeros 255).size = 255 from size_tabulate _ _] at this
  simp at this

end Crypto.Test.DsaContexts
