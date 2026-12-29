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

/-- When and what a runner that gets these arguments lets go of, and the arguments that are left. -/
def droppingOf (args : List String) : Option (Option Nat × Bool × List String) :=
  (takeDropping args).toOption.map fun (d, as) => (d.every, d.all, as)

/-- spec 004 FR18, spec 011 FR15: `--drop-every` and `--drop-all` can stand anywhere among the arguments too, and without them the runner finds
the number of steps itself. -/
theorem dropping_cases :
    droppingOf ["--batch"] = some (none, false, ["--batch"]) ∧
    droppingOf ["--drop-every", "1000", "--batch"] = some (some 1000, false, ["--batch"]) ∧
    droppingOf ["--strict", "--drop-all", "--drop-every", "7", "a.js"] = some (some 7, true, ["--strict", "a.js"]) ∧
    droppingOf ["--drop-every", "often", "a.js"] = none ∧ droppingOf ["--drop-every", "-1", "a.js"] = none := by
  decide +kernel

open Ecma in
/-- A closure with two others in it, and each of these with two others, `n` times: but every two are the same one. -/
def nested : Nat → Val (EcmaEngine.model .v8).toSorts
  | 0 => .obj 7
  | n + 1 => let v := nested n; .closure 1 [v, .record (n + 100), v]

open Ecma in
/-- Values of every kind that can have others in them, and of every kind that has an address. -/
def somewhat : List (Val (EcmaEngine.model .v8).toSorts) :=
  let shared : List (Val (EcmaEngine.model .v8).toSorts) :=
    [.sym 1, .obj 2, .completion 3 (.list 4) (.closure 5 [.record 6]), .prop 7 (.sym 8), .undefined, .math (.int 9)]
  [.closure 1 shared, .rest shared, .closure 2 [.closure 1 shared, .obj 10], .list 11, nested 5, .rest [], .null]

open Ecma in
/-- spec 011 FR15, spec 005 FR5: the search finds in compiled code what its definition says (`docs/compiled-overrides.md`), in whatever order it comes
to the values. And it goes through what values have in common once: there are 2 ^ 100 ways to the innermost of 100 closures. -/
def looks_at_everything_once : Bool :=
  let sorted (l : List Ref) := l.eraseDups.mergeSort
  let found (vs : List (Val (EcmaEngine.model .v8).toSorts)) := (vs.foldl (Val.addRefsBy look) ({}, [])).2
  sorted (found somewhat) == sorted (Val.refsOfList somewhat) && sorted (found somewhat.reverse) == sorted (Val.refsOfList somewhat) &&
    (Val.refsOfList somewhat).length == 83 && (found somewhat).length == 15 &&
    sorted (found [nested 100]) == 7 :: (List.range 100).map (· + 100)
#guard looks_at_everything_once

/-- spec 015 FR17, spec 004 FR18: the stack that a runner asks for, in KiB, is as large as a text of millions of nested nodes
needs — about a kilobyte for each level — and small enough for the addresses of a machine. -/
theorem room_for_deep_texts : 4 * 1024 * 1024 < stackRoom ∧ stackRoom < 2 ^ 37 := by decide

/-- What a request says about how its test runs. -/
def ways (r : Except String Request) : Option (String × Bool × Nat) :=
  r.toOption.map fun r => (r.mode, r.canBlock, r.steps)

/-- The request that a line asks. -/
def asked (line : String) : Except String Request := (Protocol.Json.read line).bind readRequest

/-- spec 004 FR18: what a request asks for, on a line and on the command line. The agent that runs the test can block
unless the request says otherwise. -/
theorem request_cases :
    ways (asked "{\"test\": \"a.js\", \"mode\": \"strict\", \"preludes\": [], \"steps\": 7}") = some ("strict", true, 7) ∧
    ways (asked
      "{\"test\": \"a.js\", \"mode\": \"module\", \"preludes\": [], \"steps\": 7, \"canBlock\": false}") =
        some ("module", false, 7) ∧
    ways (asked "{\"test\": \"a.js\", \"mode\": \"strict\", \"preludes\": [], \"steps\": 7, \"canBlock\": 0}") = none ∧
    ways (readArgs ["--cannot-block", "--strict", "--steps", "7", "a.js"] { test := "" }) = some ("strict", false, 7) ∧
    ways (readArgs ["a.js"] { test := "" }) = some ("non-strict", true, 100000000) := by
  decide +kernel

/-- spec 004 FR18: a request is refused that says something the runner does not know, for the runner would do something else than it
was asked: a key, a mode, or a value of the wrong kind. So is one that lacks something or says it twice, and what is no
object. -/
theorem unknown_requests_are_refused :
    ["{\"test\": \"a.js\", \"mode\": \"strict\", \"preludes\": [], \"steps\": 7, \"canblock\": false}",
      "{\"test\": \"a.js\", \"mode\": \"strict\", \"preludes\": [], \"steps\": 7, \"\": 1}",
      "{\"test\": \"a.js\", \"mode\": \"strict\", \"preludes\": [], \"steps\": 7, \"test\": \"b.js\"}",
      "{\"test\": \"a.js\", \"mode\": \"sloppy\", \"preludes\": [], \"steps\": 7}",
      "{\"test\": \"a.js\", \"mode\": \"\", \"preludes\": [], \"steps\": 7}",
      "{\"test\": \"a.js\", \"mode\": \"strict\", \"preludes\": \"b.js\", \"steps\": 7}",
      "{\"test\": \"a.js\", \"mode\": \"strict\", \"preludes\": [], \"steps\": -7}",
      "{\"test\": \"a.js\", \"mode\": \"strict\", \"preludes\": []}", "{\"mode\": \"strict\", \"preludes\": [], \"steps\": 7}", "{}", "[]",
      "7", ""].all (fun line => (ways (asked line)).isNone) = true := by
  decide +kernel

/-- What runs before the test of a request, and whether the test is only parsed. -/
def before (r : Except String Request) : Option (List String × Bool) := r.toOption.map fun r => (r.before, r.parse)

/-- spec 004 FR18, spec 015 FR7: a test that is only parsed has no preludes. -/
theorem parse_cases :
    before (asked "{\"test\": \"a.js\", \"mode\": \"strict\", \"preludes\": [\"b.js\"], \"steps\": 7, \"parse\": true}") =
      some ([], true) ∧
    before (asked "{\"test\": \"a.js\", \"mode\": \"strict\", \"preludes\": [\"b.js\"], \"steps\": 7}") =
      some (["b.js"], false) ∧
    before (readArgs ["--parse", "--prelude", "b.js", "a.js"] { test := "" }) = some ([], true) := by
  decide +kernel

/-- spec 012 FR9: Annex B is on in every profile but `strict-spec`, whose program and parser are the ones without
it. -/
theorem annex_b_profiles :
    (Profile.all.filter fun x => !x.2.annexB).map (·.1) = ["strict-spec"] := by
  decide +kernel

end Run.Test262.Test
