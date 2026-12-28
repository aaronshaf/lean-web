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

/-- spec 014 FR3, FR9: the only choice that a run of the test host takes is the result of the read it is
waiting for. -/
theorem read_is_the_only_choice {M : Model} {alg : AlgId} {args : List (Value M)} {step : Nat}
    {σ σ' : M.Store} {s s' : State M} {answer} {ch : Choice} {v : Value M}
    (h : (environment M).op alg args step σ s = .choose answer) (ha : answer ch = some (v, σ', s')) :
    ∃ read path result, ch = .io read result ∧ s.reading = some (read, path) ∧ s'.reading = none := by
  obtain ⟨hs, hr⟩ := (good_op alg args).choice h ha
  subst hs
  unfold isResult at hr
  split at hr
  · next n result =>
    cases hp : s.reading with
    | none => rw [hp] at hr; cases hr
    | some r =>
      obtain ⟨m, path⟩ := r
      rw [hp] at hr
      obtain rfl := Nat.eq_of_beq_eq_true hr
      exact ⟨_, _, _, rfl, rfl, rfl⟩
  · cases hr

end Host.Test
