import Ecma.Utf16
import Host.Test.Laws

/-!
# Tests of the test host's operations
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
    let job (k : Name) : PendingJob M := { job := .enum k, realm := .null, cause := r, scriptOrModule := .undefined }
    ({ running := 1, jobs := [job 1], resting := [{ jobs := [job 2] }, {}], tasks := [(1, job 3), (0, job 4)]
       timers := [⟨1, 0, 0, job 5⟩, ⟨0, 1, 0, job 6⟩], waiting := { lists := [(7, 0, 8)] } } : State M).values =
      [.enum 1, .null, .undefined, .enum 3, .null, .undefined, .enum 5, .null, .undefined, .record 7, .record 8] := rfl

end Host.Test
