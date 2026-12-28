import Ecma.Utf16
import Host.Test.Laws

/-!
# The test host's operations on small inputs
-/

namespace Host.Test
open Ecma

/-- spec 014 FR9: a module specifier is relative to the directory of the file that names it. -/
theorem resolve_cases :
    ([(u%"/a/b/t.js", u%"./dep.js", u%"/a/b/dep.js"), (u%"/a/b/t.js", u%"./c/./dep.js", u%"/a/b/c/dep.js"),
      (u%"/a/b/t.js", u%"../dep.js", u%"/a/dep.js"), (u%"/t.js", u%"../dep.js", u%"/dep.js"),
      (u%"t.js", u%"./dep.js", u%"dep.js"), (u%"a/t.js", u%"../../dep.js", u%"../dep.js"),
      (u%"a/t.js", u%"/dep.js", u%"/dep.js"), (u%"", u%"./dep.js", u%"dep.js")].all
        fun (base, specifier, path) => resolve base.units specifier.units == path.units) = true := by
  decide +kernel

/-- spec 014 FR3, FR9: the choices that a run of the test host takes, and what they do. The result of a read is for the agent
that waits for it, a time is never before the last one, and a random number changes nothing in the host. Every other choice
is refused; which agent goes on is a choice of the cluster (`Cluster.step`). -/
theorem choices_of_the_test_host {M : Model} {alg : AlgId} {args : List (Value M)} {step : Nat}
    {σ σ' : M.Store} {s s' : State M} {answer} {ch : Choice} {v : Value M}
    (h : (environment M).op alg args step σ s = .choose answer) (ha : answer ch = some (v, σ', s')) :
    (∃ read path result, ch = .io read result ∧ s.reading = some (read, path) ∧ s'.reading = none) ∨
      (∃ ns, ch = .now ns ∧ s.waiting.now ≤ ns ∧ s'.waiting.now = ns) ∨ ∃ bits, ch = .random bits ∧ s' = s := by
  have := (good_op alg args _ _ _).choice _ h _ _ _ _ ha
  cases ch with
  | io read result => obtain ⟨⟨path, hp⟩, hr⟩ := this; exact .inl ⟨read, path, result, rfl, hp, hr⟩
  | now ns => exact .inr (.inl ⟨ns, rfl, this⟩)
  | random bits => exact .inr (.inr ⟨bits, rfl, this⟩)
  | _ => exact this.elim

/-- spec 014 FR3, FR9: `need` says exactly which choices an operation allows. So the runner, which gives an agent what it
needs, never makes a choice that is refused, and an agent that needs something from others has no choice at all. -/
theorem need_exact {M : Model} {alg : AlgId} {args : List (Value M)} {step : Nat} {σ : M.Store} {s : State M} {answer}
    (h : (environment M).op alg args step σ s = .choose answer) (ch : Choice) :
    (answer ch).isSome = (need alg args s).allows s ch :=
  (good_op alg args step σ s).exact_ _ h ch

end Host.Test
