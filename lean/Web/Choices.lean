import Host.Machine
import Web.Laws

/-!
# The choices of a page

`Web.choices_complete` (spec 050 FR3): where a page waits, the choices the machine accepts are exactly
the ones `State.offers` lists, so a checker that tries those neither misses a run within the scenario
nor explores an impossible one.
-/

namespace Web

open Ecma Ecma.Machine Host

variable {M : Model} {P : Program}

/-- spec 050 FR3: where the run waits, a choice is accepted exactly when the page offers it. -/
theorem choices_complete {c c₀ : Config M (environment M).toOps}
    {k : Choice → Option (Config M (environment M).toOps)}
    (h : step P (environment M).toOps c = .needs c₀ k) (ch : Choice) :
    (k ch).isSome ↔ ch ∈ State.offers c.host := by
  obtain ⟨alg, args, σ, answer, ho, hk⟩ := needs_from_op h
  rw [hk ch]
  exact (good_op alg args).offers ho ch

end Web
