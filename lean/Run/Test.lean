import Run.Test262

/-! # Cases for the runner's command line -/

namespace Run.Test262.Test
open EcmaEngine (Profile)

/-- spec 004 FR18, spec 012 FR8: `--profile` can stand anywhere among the arguments, and the others stay as they
are. A run that names no profile answers as test262 asserts (spec 002 FR1), and a name that no profile has is an
error. -/
theorem profile_cases :
    (takeProfile ["--profile", "v8", "--batch"]).toOption = some (.v8, ["--batch"]) ∧
    (takeProfile ["--steps", "5", "--profile", "javascriptcore", "a.js"]).toOption =
      some (.javascriptcore, ["--steps", "5", "a.js"]) ∧
    (takeProfile ["a.js"]).toOption = some (.test262, ["a.js"]) ∧
    (takeProfile ["--profile", "v9", "a.js"]).toOption = none := by
  decide +kernel

/-- spec 012 FR9: Annex B is on in every profile but `strict-spec`, whose program and parser are the ones without
it. -/
theorem annex_b_profiles :
    (Profile.all.filter fun x => !x.2.annexB).map (·.1) = ["strict-spec"] := by
  decide +kernel

end Run.Test262.Test
