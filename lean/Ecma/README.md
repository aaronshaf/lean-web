# Ecma

The L0 language: the notation's Lean types, ECMA-262 generated from its transcription (`Gen/`, not committed), the abstract model and its laws, and the machine. Specs [010](../../specs/010-ecma262-as-data/spec.md) and [011](../../specs/011-machine-and-model/spec.md).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); to run JavaScript, build `cargo xtask build Run`.

**Run a script.** The runner is in `Run.Test262`. This function gives what a script prints, and how it ended if it did not end normally:

```lean
import Run.Test262

open Run Run.Test262 EcmaEngine

/-- What a script prints, and how it ended if not normally. -/
def js (source : String) (p : Profile := .test262) (steps : Nat := 100000000) : IO (List String) := do
  let .ok program := program? p | return []
  let limits : Limits (M p) := { budget := steps, dropping := {} }
  let ran : Run.Test262.Run (Live (M p)) := do
    let (context, start) ← newRealm program limits
    runScript program { limits with held := [context] } context "script.js" (unitsOf source) start
  match ← ran.run with
  | .ok run => return Host.Test.printed run.state.ledger
  | .error stop => return stop.printed ++ [stop.completion] ++ (stop.error.elim [] fun (name, message) => [name, message])

#eval js "print([1, 2, 3].map(x => x * x).join())"
-- ["1,4,9"]
#eval js "print(0.1 + 0.2); print([10, 9, 1].sort())"
-- ["0.30000000000000004", "1,10,9"]

-- an exception, a syntax error, and a script that doesn't end
#eval js "print('before'); null.x"
-- ["before", "throw", "TypeError", ""]
#eval js "let x = ;"
-- ["parse-error", "SyntaxError", ""]
#eval js "while (true) {}" (steps := 100000)
-- ["out-of-steps", "out-of-steps", ""]

-- as V8 does it, where the standard leaves the choice to engines
#eval js "print(new Date(0).toISOString()); Promise.resolve(7).then(print)" (p := .v8)
-- ["1970-01-01T00:00:00.000Z", "7"]
```

`print` is how a script says something; there is no `console` and no page. The profiles are `.v8`, `.spidermonkey`, `.javascriptcore`, and `.test262`, which does what the standard's test suite expects. Each `#eval` takes about a second, because it starts a new world in Lean's interpreter. The compiled runner is faster: `lake exe lean-web-run --host test262 script.js`. The first time, that compiles it, which takes a few minutes.

**What runs is the standard's own text:** each algorithm of ECMA-262 is data in Lean, generated from its transcription (`Ecma/Gen/`), and the machine runs their steps one by one.

**Not there yet:** a shorter way to run a script, examples of proofs about a program, and how to look at one algorithm of the standard by its name. They come to this page next.
