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

/-- spec 013 FR5, FR6: garbage is collected for one agent, and the host's references are those that it has for this one: the jobs of
others would lead to their WeakRefs. The agent 1 runs here, and the last job of each kind is of the agent 0. -/
theorem references_for_the_agent_that_runs {M : Model} (r : CauseId) :
    let job (k : Name) : PendingJob M := ⟨.enum k, .null, r⟩
    ({ running := 1, jobs := [job 1], resting := [{ jobs := [job 2] }, {}], tasks := [(1, job 3), (0, job 4)]
       timers := [⟨1, 0, 0, job 5⟩, ⟨0, 1, 0, job 6⟩], waiting := { lists := [(7, 0, 8)] } } : State M).values =
      [.enum 1, .null, .enum 3, .null, .enum 5, .null, .record 7, .record 8] := rfl

/-- spec 014 FR3, FR9: the choices that a run of the test host takes, and what they do. The result of a read is for the agent
that waits for it, a time is never before the last one, and neither a random number nor what is collected of the garbage changes
anything in the host. Every other choice is refused; which agent goes on is a choice of the cluster (`Cluster.step`). -/
theorem choices_of_the_test_host {M : Model} {alg : AlgId} {args : List (Value M)} {step : Nat}
    {σ σ' : M.Store} {s s' : State M} {answer} {ch : Choice} {v : Value M}
    (h : (environment M).op alg args step σ s = .choose answer) (ha : answer ch = some (v, σ', s')) :
    (∃ read path result, ch = .io read result ∧ s.reading = some (read, path) ∧ s'.reading = none) ∨
      (∃ ns, ch = .now ns ∧ s.waiting.now ≤ ns ∧ s'.waiting.now = ns) ∨ (∃ bits, ch = .random bits ∧ s' = s) ∨
      ∃ objs, ch = .collect objs ∧ s' = s := by
  have := (good_op alg args _ _ _).choice _ h _ _ _ _ ha
  cases ch with
  | io read result => obtain ⟨⟨path, hp⟩, hr⟩ := this; exact .inl ⟨read, path, result, rfl, hp, hr⟩
  | now ns => exact .inr (.inl ⟨ns, rfl, this⟩)
  | random bits => exact .inr (.inr (.inl ⟨bits, rfl, this⟩))
  | collect objs => exact .inr (.inr (.inr ⟨objs, rfl, this⟩))
  | _ => exact this.elim

/-- spec 014 FR3, FR9: `need` says exactly which choices an operation allows. So the runner, which gives an agent what it
needs, never makes a choice that is refused, and an agent that needs something from others has no choice at all. -/
theorem need_exact {M : Model} {alg : AlgId} {args : List (Value M)} {step : Nat} {σ : M.Store} {s : State M} {answer}
    (h : (environment M).op alg args step σ s = .choose answer) (ch : Choice) :
    (answer ch).isSome = (need alg args σ s).allows s ch :=
  (good_op alg args step σ s).exact_ _ h ch

end Host.Test
